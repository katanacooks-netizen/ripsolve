/- Proof tool, not part of any promise. The reader runs any `SolanaM Unit` term from the start of a transaction, and builds the decision tree of the handler
together with the proof that the handler does exactly what the tree says. Nothing here is trusted: a wrong step gives a proof
that Lean rejects. A step without a rule stops the reader with the term that it could not run.
-/
import Percolator.Verify.Ripsolve.Rules
open Lean Meta Elab
namespace Ripsolve.Any.Read
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Ripsolve.Any


/-- What never changes during a run. -/
structure Env where
  S : Expr
  hl : Expr
  x : Expr
  n : Nat
  ms : Expr
  ix : Expr
  pid : Expr
  pre : Expr
  cpi : Expr
  /-- `c ms sg ix pid n S hl H`, the first arguments of every rule -/
  base : Array Expr
  /-- instruction bytes fixed by a premise: (byte offset, value, proof) -/
  known : List (Nat × Expr × Expr)
  simp : Simp.Context
  procs : Simp.SimprocsArray
  /-- calls that the reader does not enter -/
  stops : List Name
  /-- how many accounts there are at least, and the proof -/
  count : Nat
  countH : Expr
  /-- only a refusal is to be shown -/
  refuse : Bool := false
  /-- the first account that repeats another one, and the proof -/
  again : Option (Nat × Expr) := none

def Env.lem (e : Env) (l : Name) (xs : Array Expr) : Expr := mkAppN (mkAppN (mkConst l) e.base) xs
/-- `At S H hl ws room t`. -/
def Env.at_ (e : Env) (ws : Expr) (room : Nat) (t : Expr) : Expr :=
  mkAppN (mkConst ``At) (e.base.extract 0 7 ++ #[e.cpi, e.hl, ws, mkRawNatLit room, t])

/-- A known part of a stack buffer: offset, length, value, the lemma that loads it, the proof of `Cell`. -/
structure Known where
  off : Nat
  len : Nat
  val : Expr
  lem : Name
  pf : Expr
/-- A stack buffer: its address (a variable), size, the proof of `Buf`, what is known of its contents, and for each older buffer the proof that it lies above. -/
structure Buffer where
  p : Expr
  size : Nat
  pf : Expr
  cells : List Known := []
  above : List (Expr × Expr) := []

/-- What changes: the state, the writes so far (newest first), the free stack, the proof of `At`, the checks passed. -/
structure Now where
  t : Expr
  ws : Expr
  room : Nat
  h : Expr
  facts : List (Expr × Expr)
  /-- the newest stack buffer: address, size, cells, proof of `Stk` -/
  stk : Option (Expr × Nat × Expr × Expr) := none
  /-- all stack buffers, newest first -/
  bufs : List Buffer := []

structure Stats where
  leaves : Nat := 0
  steps : Nat := 0

abbrev M := ReaderT Env (StateRefT Stats MetaM)

def refuse {α} (what : String) (e : Expr) : M α := do throwError "ANYLEAN cannot read this ({what}):{indentExpr e}"

/-- Progress lines, when ANYLEAN_TRACE names a file. -/
def trace (s : String) : MetaM Unit := do
  if let some f ← IO.getEnv "ANYLEAN_TRACE" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"{← IO.monoMsNow} {s}"

/-- Lean's kernel on one declaration, now (`addDecl` checks in the background). -/
def kernel (d : Declaration) : MetaM Unit := do
  match (← getEnv).toKernelEnv.addDecl (← getOptions) d with
  | .ok _ => pure ()
  | .error e => throwKernelException e

def lit? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  let t ← whnfR (← inferType e)
  let e ← if t.isConstOf ``UInt64 then mkAppM ``UInt64.toNat #[e] else pure e
  return (← withTransparency .all (whnf e)).rawNatLit?

def rflNat (n : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit n)
def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Beta, known projections, known matches. Only computation, so Lean sees the same term. -/
def clean (e : Expr) (zeta := true) : MetaM Expr := do
  Core.transform (← instantiateMVars e)
    (pre := fun e => do
      let e := e.consumeMData.headBeta
      if let .letE _ _ v b _ := e then if zeta || !v.isLambda then return .visit (b.instantiate1 v)
      return .continue e)
    (post := fun e => do
      let e := e.headBeta
      if let .proj _ i s := e then
        if let some (c, as) := (← ctor? s) then return .visit as[c.numParams + i]!
      if let .const f _ := e.getAppFn then
        if let some p ← getProjectionFnInfo? f then
          if !p.fromClass && e.getAppNumArgs > p.numParams then
            if let some (c, as) := (← ctor? (e.getArg! p.numParams)) then
              return .visit (mkAppN as[c.numParams + p.i]! e.getAppArgs[p.numParams + 1:])
        if (← isMatcher f) && !e.hasLooseBVars then
          if let .reduced e' ← reduceMatcher? e then return .visit e'
      return .done e)
where
  ctor? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
    let .const f _ := e.consumeMData.getAppFn | return none
    let some (.ctorInfo c) := (← getEnv).find? f | return none
    return some (c, e.consumeMData.getAppArgs)

/-! ### Pointers -/

inductive Base | data (i : Nat) | slot (k : Nat) | after | ix | program | stack (p : FVarId)
  deriving BEq

def monadBind : Expr := mkApp2 (mkConst ``Monad.toBind [0, 0]) (mkConst ``SolanaM) (mkConst ``LeanSVM.SolanaM.instMonad)

def le (a b : Nat) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit a) (mkRawNatLit b) rflTrue

/-- The buffers after a step `m : Moved ..` that wrote `len` bytes at offset `k` of the buffer `into`, or nothing. What was overwritten is forgotten. -/
def moved (bufs : List Buffer) (m : Expr) (into : Option (Buffer × Nat × Nat) := none) : MetaM (List Buffer) := bufs.mapM fun b => do
  let cells ← b.cells.filterMapM fun c => show MetaM (Option Known) from do
    let fit := le (c.off + c.len) b.size
    let go (l : Name) (xs : Array Expr) : MetaM (Option Known) := return some { c with pf := ← mkAppM l (#[c.pf, b.pf, m, fit] ++ xs) }
    let some (r, k, len) := into | go ``Cell.quiet #[]
    if r.p == b.p then
      let side (l : Name) (x y a b' : Nat) := mkApp3 (mkConst l) (mkNatLE x y) (mkNatLE a b') (if l == ``Or.inl then le x y else le a b')
      if c.off + c.len ≤ k then go ``Cell.beside #[side ``Or.inl (c.off + c.len) k (k + len) c.off]
      else if k + len ≤ c.off then go ``Cell.beside #[side ``Or.inr (c.off + c.len) k (k + len) c.off]
      else return none
    else match r.above.lookup b.p, b.above.lookup r.p with
      | some h, _ => go ``Cell.above #[h, le (k + len) r.size]
      | _, some h => go ``Cell.below #[h]
      | _, _ => return none
  return { b with cells, pf := ← mkAppM ``Buf.keep #[b.pf, m] }
where mkNatLE (a b : Nat) : Expr := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) (mkRawNatLit a) (mkRawNatLit b)

def fin (i : Nat) : M Expr := do
  match (← read).n with
  | 0 => throwError "no accounts"
  | n + 1 => return toExpr (Fin.ofNat (n + 1) i)

def u64 (n : Nat) : Expr := toExpr (UInt64.ofNat n)

partial def baseExpr (b : Base) : M Expr := do
  let S := (← read).S
  match b with
  | .data i => mkAppM ``AccountView.dataPtr #[← mkAppM ``slotp #[S, ← fin i]]
  | .slot k => mkAppM ``TxSlotBundle.slotPtr #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S], mkNatLit k]
  | .after => mkAppM ``afterAccsPtr #[mkConst ``ACC_MEM_LO, ← mkAppM ``TxSlotBundle.specs #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S]]]
  | .ix => mkAppM ``HAdd.hAdd #[← baseExpr .after, u64 8]
  | .stack p => return .fvar p
  | .program => mkAppM ``TxSlotBundle.progIdPtr #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S]]

/-- `p = base + offset`, with the offset term, its number if it is fixed, and the proof. -/
partial def ptrRaw (p : Expr) : M (Base × Expr × Expr) := do
  let p := p.consumeMData
  let whole (b : Base) : M (Base × Expr × Expr) := return (b, u64 0, ← mkAppM ``off0 #[p])
  if let .fvar x := p then if (← x.getUserName) == `buf then return ← whole (.stack x)
  match p.getAppFnArgs with
  | (``TxSlotBundle.slotPtr, as) =>
    let some k ← lit? as.back! | refuse "account number" p
    whole (.slot k)
  | (``afterAccsPtr, _) => whole .after
  | (``AccountView.dataPtr, #[s]) =>
    let (.slot k, o, _) ← ptrRaw s | refuse "pointer" p
    unless (← lit? o) == some 0 do refuse "pointer" p
    unless k < (← read).n do refuse "account beyond the given account count" p
    whole (.data k)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let (B, o, h) ← ptrRaw a
    let o' ← mkAppM ``HAdd.hAdd #[o, b]
    if B == .after && (← lit? o) == some 0 && (← lit? b) == some 8 then return (.ix, u64 0, ← mkAppM ``off0 #[p])
    if B == .ix && (← lit? o) == some 0 && b.isAppOf ``UInt64.ofNat then if ← isDefEq b.appArg! (← mkAppM ``ByteArray.size #[(← read).ix]) then
      return (.program, u64 0, ← mkAppM ``off0 #[p])
    if (← lit? o) == some 0 then
      -- `a` is the base itself
      return (B, b, ← mkEqRefl p)
    return (B, o', ← mkAppOptM ``add_off #[none, some b, none, none, some h])
  | (``Neg.neg, _) => refuse "pointer" p
  | _ => match ← unfoldDefinition? p with
    | some p' => ptrRaw (← clean p')
    | none => refuse "pointer" p

def ptr (p : Expr) : M (Base × Expr × Expr) := do
  let (b, o, h) ← ptrRaw p
  if let .slot i := b then if let some k ← lit? o then if 88 ≤ k && i < (← read).n then
    let q := u64 (k - 88)
    return (.data i, q, ← mkAppM ``in_data #[h, ← mkDecideProof (← mkEq o (← mkAppM ``HAdd.hAdd #[mkConst ``ABI.accDataOffset, q]))])
  return (b, o, h)

/-! ### Facts -/

/-- From the passed checks: the largest known `k` with `k ≤ size`, as (k, proof of `k ≤ size`). -/
partial def bound (size : Expr) : List (Expr × Expr) → M (Option (Nat × Expr))
  | [] => return none
  | (C, h) :: r => do
    let a ← one C h
    let b ← bound size r
    match a, b with
    | some x, some y => return some (if x.1 ≥ y.1 then x else y)
    | some x, none => return some x
    | none, b => return b
where
  one (C h : Expr) : M (Option (Nat × Expr)) := do
    let isSize (e : Expr) : MetaM Bool := do
      if e.isAppOf ``UInt64.ofNat then withReducible (isDefEq e.appArg! size) else return false
    let fin (l : Name) (b : Expr) (d : Nat) : M (Option (Nat × Expr)) := do
      let some k ← lit? b | return none
      let h ← mkAppM l #[h]
      return some (k + d, ← mkExpectedTypeHint h (← mkAppM ``LE.le #[mkRawNatLit (k + d), size]))
    match C.getAppFnArgs with
    | (``Eq, #[_, a, b]) => if ← isSize a then fin ``fact_len b 0 else return none
    | (``LE.le, #[_, _, a, b]) => if ← isSize b then fin ``fact_le a 0 else return none
    | (``LT.lt, #[_, _, a, b]) => if ← isSize b then fin ``fact_lt a 1 else return none
    | (``And, #[_, _]) => bound size [(C.getArg! 0, ← mkAppM ``And.left #[h]), (C.getArg! 1, ← mkAppM ``And.right #[h])]
    | (``Or, #[p, q]) =>
      let side (p : Expr) : M (Option (Nat × Expr)) := withLocalDeclD `h p fun x => do
        let some (k, e) ← bound size [(p, x)] | return none
        return some (k, ← mkLambdaFVars #[x] e)
      let (some (a, ha), some (b, hb)) := (← side p, ← side q) | return none
      let e ← mkAppM ``fact_or #[h, ha, hb]
      return some (min a b, ← mkExpectedTypeHint e (← mkAppM ``LE.le #[mkRawNatLit (min a b), size]))
    | _ => return none

/-- Proof of `need ≤ size`, or stop. -/
def fits (now : Now) (need : Nat) (size : Expr) (at_ : Expr) : M Expr := do
  let some (k, h) ← bound size now.facts | refuse "no check before this access gives a length" at_
  unless need ≤ k do refuse s!"access needs {need} bytes, the checks give {k}" at_
  mkAppOptM ``fit_of #[mkRawNatLit need, none, none, h, rflTrue]

def factFor (now : Now) (C : Expr) : M (Option Expr) :=
  now.facts.findSomeM? fun (D, h) => do if ← withReducible (isDefEq C D) then return some h else return none

/-! ### Reading back the program's own writes -/

def width : Name → Nat | ``byteArrayRead => 1 | ``byteArrayReadU32 => 4 | ``byteArrayReadU64 => 8 | _ => 32

/-- The length of the bytes of a write. -/
def lenOf (bs : Expr) : Option Nat :=
  match bs.getAppFnArgs with
  | (``u64ToLeBytes, _) => some 8
  | (``u32ToLeBytes, _) => some 4
  | (``pubkeyToBytes, _) => some 32
  | (``List.cons, _) => some 1
  | (``List.replicate, #[_, m, _]) => m.rawNatLit?
  | _ => none

/-- `f (dat d i ws) k = v`, with `v` as far back as the writes allow. -/
partial def back (f : Name) (d i : Expr) (iv : Nat) (k : Nat) (fitd : Expr) (ws : Expr) : M (Expr × Expr) := do
  let here ← mkAppM f #[← mkAppM ``dat #[d, i, ws], mkRawNatLit k]
  let ws' ← whnfR ws
  match ws'.getAppFnArgs with
  | (``List.nil, _) =>
    let v ← mkAppM f #[d, mkRawNatLit k]
    return (v, ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq here v))
  | (``List.cons, #[_, w, r]) =>
    let #[_, j, o, bs] := w.getAppArgs | refuse "write" w
    let some jv ← lit? (← mkAppM ``Fin.val #[j]) | refuse "write" w
    let some ov ← lit? o | refuse "write" w
    let some len := lenOf bs
      | refuse "write" w
    let wd := width f
    if jv ≠ iv then
      let (v, h) ← back f d i iv k fitd r
      let ne ← mkDecideProof (← mkAppM ``Ne #[j, i])
      let e ← mkAppOptM ``dat_other #[none, d, i, j, o, bs, r, ne]
      let e ← mkCongrArg (← withLocalDeclD `a (← inferType d) fun a => do mkLambdaFVars #[a] (← mkAppM f #[a, mkRawNatLit k])) e
      return (v, ← mkEqTrans e h)
    if k + wd ≤ ov || ov + len ≤ k then
      let (v, h) ← back f d i iv k fitd r
      let l := match f with | ``byteArrayRead => ``miss_8 | ``byteArrayReadU32 => ``miss_32 | ``byteArrayReadU64 => ``miss_64 | _ => ``miss_key
      let A := mkNatLE (mkRawNatLit (k + wd)) (mkRawNatLit ov)
      let B := mkNatLE (mkRawNatLit (ov + len)) (mkRawNatLit k)
      let le (a b : Nat) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit a) (mkRawNatLit b) rflTrue
      let p := if k + wd ≤ ov then mkApp3 (mkConst ``Or.inl) A B (le (k + wd) ov) else mkApp3 (mkConst ``Or.inr) A B (le (ov + len) k)
      let e ← mkAppOptM l #[none, d, i, j, o, mkRawNatLit k, bs, r, p]
      return (v, ← mkEqTrans e h)
    if k == ov && wd == len && wd == 8 then
      return (bs.appArg!, ← mkAppOptM ``hit_64 #[none, d, i, o, r, bs.appArg!, fitd])
    if bs.isAppOf ``List.replicate && wd == 8 && ov ≤ k && k + wd ≤ ov + len then
      let v := u64 0
      let le (a b : Nat) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit a) (mkRawNatLit b) rflTrue
      return (v, ← mkAppOptM ``zero_64 #[none, d, i, o, mkRawNatLit k, r, mkRawNatLit len, fitd, le ov k, le (k + wd) (ov + len)])
    if k == ov && wd == len && wd == 1 && bs.isAppOf ``List.cons then
      return (bs.getArg! 1, ← mkAppOptM ``hit_8 #[none, d, i, o, r, bs.getArg! 1, fitd])
    return (here, ← mkEqRefl here)
  | _ => return (here, ← mkEqRefl here)
where mkNatLE (a b : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) a b

/-- `lam l i ws = v`: the balance of account `i` after the writes. -/
partial def balance (l i : Expr) (iv : Nat) (ws : Expr) : MetaM (Expr × Expr) := do
  let here ← mkAppM ``lam #[l, i, ws]
  let (``List.cons, #[_, w, r]) := (← whnfR ws).getAppFnArgs | return (l, ← mkExpectedTypeHint (← mkEqRefl l) (← mkEq here l))
  let #[_, j, o, bs] := w.getAppArgs | throwError "write"
  let isLam := (← lit? o) == some LAM
  if isLam && (← lit? (← mkAppM ``Fin.val #[j])) == some iv then
    return (bs.appArg!, ← mkExpectedTypeHint (← mkAppOptM ``lam_hit #[none, r, l, bs.appArg!, i]) (← mkEq here bs.appArg!))
  let (v, h) ← balance l i iv r
  let ne ← mkDecideProof (mkApp (mkConst ``Not) (← mkAppM ``And #[← mkEq j i, ← mkEq o (mkConst ``LAM)]))
  return (v, ← mkEqTrans (← mkAppOptM ``lam_miss #[none, r, l, i, w, ne]) h)

/-! ### Steps -/

inductive Step
  /-- `m t = .ok v t` -/
  | val (v r : Expr)
  /-- `Eff S hl m t v ws' room'` -/
  | eff (v ws' : Expr) (room' : Nat) (r : Expr)
  /-- `m t = if C then .ok v t else .err e t` -/
  | guard (C v e r : Expr)
  /-- the check cannot pass -/
  | dead (e hb : Expr)

def acct (i : Nat) : M (Expr × Expr × Expr) := do
  let i ← fin i
  let a ← mkAppM ``Query.Inputs.acct #[(← read).x, i]
  let d ← mkAppM ``ChainAcct.data #[a]
  return (i, d, ← mkAppM ``ByteArray.size #[d])

/-- The parts of a compound condition. -/
partial def parts? (C : Expr) : List Expr := match C.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) => parts? a ++ parts? b
  | (``Not, #[a]) => parts? a
  | _ => [C]
/-- What the passed checks say about one part of a condition: `(True or False, proof of the equation)`. -/
partial def settled (now : Now) (P : Expr) : M (Option (Expr × Expr)) := do
  if let some f ← factFor now P then return some (mkConst ``True, ← mkAppM ``eq_true #[f])
  if let some f ← factFor now (mkApp (mkConst ``Not) P) then return some (mkConst ``False, ← mkAppM ``eq_false #[f])
  let (``Eq, #[_, a, k]) := P.getAppFnArgs | return none
  if let (``Query.Inputs.key, #[_, _, i]) := a.getAppFnArgs then if let (``Query.Inputs.key, #[_, _, j]) := k.getAppFnArgs then
    let e ← read
    if (← lit? (← mkAppM ``Fin.val #[i])) != (← lit? (← mkAppM ``Fin.val #[j])) then
      return some (mkConst ``False, ← mkExpectedTypeHint (← mkAppOptM ``keys_differ #[none, none, none, none, none, none, e.S, e.hl, i, j, rflFalse]) (← mkEq P (mkConst ``False)))
  if k.hasFVar || !a.hasFVar then return none
  let rec look : List (Expr × Expr) → M (Option Expr)
    | [] => return none
    | (F, h) :: r => do
      match F.getAppFnArgs with
      | (``And, #[p, q]) => look ((p, ← mkAppM ``And.left #[h]) :: (q, ← mkAppM ``And.right #[h]) :: r)
      | (``Eq, #[_, a', k']) => 
        if k'.hasFVar then return ← look r
        if !(← withReducible (isDefEq a' a)) then return ← look r
        if (← withTransparency .all (whnf (← mkDecide (← mkEq k' k)))).isConstOf ``Bool.false then return h else look r
      | _ => look r
  let some h ← look now.facts | return none
  return some (mkConst ``False, ← mkAppOptM ``other_const #[none, none, none, none, k, h, rflFalse])
where rflFalse := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)

/-- `C` and a proof of `(b = true) = C`, in the plain form used in the tree. -/
def condition (now : Now) (p : Expr) : M (Expr × Expr) := do
  let e ← read
  let (r, _) ← Meta.simp p e.simp e.procs
  let C := r.expr
  let h ← r.getProof
  let final (C' h' : Expr) : M (Expr × Expr) := return (C', ← mkEqTrans h h')
  if C.isTrue || C.isFalse then return (C, h)
  if !C.hasFVar then
    -- a comparison of constants: computed
    let d ← mkDecide C
    match (← withTransparency .all (whnf d)).constName? with
    | some ``Bool.true => return ← final (mkConst ``True) (← mkAppM ``eq_true #[mkApp3 (mkConst ``of_decide_eq_true) C d.appArg! rflTrue])
    | some ``Bool.false => return ← final (mkConst ``False) (← mkAppM ``eq_false #[mkApp3 (mkConst ``of_decide_eq_false) C d.appArg! (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))])
    | _ => pure ()
  if let some f ← factFor now C then return ← final (mkConst ``True) (← mkAppM ``eq_true #[f])
  let mut C := C
  let mut h := h
  let mut any := false
  for P in parts? C do
    let some (v, eq) ← settled now P | continue
    let f := C.replace fun s => if s == P then some (.bvar 0) else none
    if !f.hasLooseBVars then continue
    any := true
    h ← mkEqTrans h (← mkExpectedTypeHint (← mkCongrArg (.lam `a (mkSort 0) f .default) eq) (← mkEq C (f.instantiate1 v)))
    C := f.instantiate1 v
  if any then
    let (r, _) ← Meta.simp C e.simp e.procs
    return (r.expr, ← mkEqTrans h (← r.getProof))
  return (C, h)

/-- A key operand: its value and the proof that memory holds it. -/
partial def key (now : Now) (p : Expr) : M (Expr × Expr) := do
  let e ← read
  -- a DSL key: which account, header key or stored key it is
  if p.isAppOf ``LeanSVM.Verify.Query.Key.ptr then
    if let some p' ← unfoldDefinition? p then return ← key now (← clean (← whnfCore p'))
  let slotOf (s : Expr) : M Expr := do
    let (.slot k, o, _) ← ptr s | refuse "key" p
    unless (← lit? o) == some 0 do refuse "key" p
    unless k < e.n do refuse "account beyond the given account count" p
    fin k
  let val (h : Expr) : M (Expr × Expr) := do return ((← instantiateMVars (← inferType h)).appArg!, h)
  match p.getAppFnArgs with
  | (``AccountView.keyPtr, #[s]) => val (← mkAppM ``key_account #[now.h, ← slotOf s])
  | (``AccountView.ownerPtr, #[s]) => val (← mkAppM ``key_owner #[now.h, ← slotOf s])
  | _ => match ← ptr p with
    | (.stack x, o, hp) =>
      let some k ← lit? o | refuse "computed offset" p
      let some c := (now.bufs.find? (·.p == .fvar x)).bind (·.cells.find? fun c => c.off == k && c.lem == ``cell_key) | refuse "key read from a stack buffer that does not hold one there" p
      return (c.val, ← mkAppM ``cell_key #[c.pf, hp, rflNat k])
    | (.program, _, _) => val (← mkAppM ``key_program #[now.h])
    | (.data i, o, hp) =>
      let some k ← lit? o | refuse "computed offset" p
      let (iE, d, size) ← acct i
      let fit ← fits now (k + 32) size p
      let (v, hv) ← back ``byteArrayReadPubkey d iE i k fit now.ws
      return (v, ← mkAppOptM ``raw_key ((Array.replicate 12 none).push (some now.h) ++ #[some iE, none, some o, some (mkRawNatLit k), some hp, some (rflNat k), none, some fit, some hv]))
    | _ => refuse "key" p


/-- Where a key is copied from: the proof of `High`, and for a target that of `Away`. -/
def source (now : Now) (q : Expr) : M (Expr × (Expr → Nat → M Expr)) := do
  let e ← read
  let (b, o, hp) ← ptr q
  let some k ← lit? o | refuse "computed offset" q
  match b with
  | .slot j =>
    let jE ← fin j
    unless k + 32 ≤ 88 do refuse "source of a key copy" q
    return (← mkAppM ``high_slot #[e.S, e.hl, o, rflNat k, jE, hp, le (k + 32) 88], fun i k' => do mkAppM ``away_slot #[e.S, e.hl, o, rflNat k, i, jE, mkRawNatLit k', hp, le (k + 32) 88])
  | .data j =>
    let (jE, _, size) ← acct j
    let fit ← fits now (k + 32) size q
    return (← mkAppM ``high_data #[e.S, e.hl, o, rflNat k, jE, hp, fit], fun i k' => do
      let off ← mkDecideProof (mkOr (← mkAppM ``Ne #[i, jE]) (mkOr (← mkAppM ``LE.le #[mkRawNatLit (k' + 32), mkRawNatLit k]) (← mkAppM ``LE.le #[mkRawNatLit (k + 32), mkRawNatLit k'])))
      mkAppM ``away_data #[e.S, e.hl, o, rflNat k, i, jE, mkRawNatLit k', hp, fit, off])
  | .ix | .program =>
    let r ← if b == .program then mkAppM ``prog_at #[e.S] else mkAppM ``ix_at #[e.S, o, rflNat k, hp, ← fits now (k + 32) (← mkAppM ``ByteArray.size #[e.ix]) q]
    return (← mkAppM ``And.left #[r], fun i k' => do mkAppM ``after_all #[e.S, e.hl, i, ← mkAppM ``And.right #[r], mkRawNatLit k'])
  | _ => refuse "source of a key copy" q

/-- `readPubkey t p = v`. Where only a refusal is to be shown, a key of an unknown account is just what memory holds. -/
def keyOr (now : Now) (p : Expr) : M Expr := do
  try return (← key now p).2
  catch err => if (← read).refuse then mkEqRefl (← mkAppM ``readPubkey #[now.t, p]) else throw err

/-- The rule for a primitive, if it has one. -/
def rule (now : Now) (m : Expr) : M (Option Step) := do
  let e ← read
  let slotOf (s : Expr) : M Nat := do
    let (.slot k, o, _) ← ptr s | refuse "account" m
    unless (← lit? o) == some 0 do refuse "account" m
    return k
  let slotIn (s : Expr) : M Expr := do
    let k ← slotOf s
    unless k < e.n do refuse "account beyond the given account count" m
    fin k
  let okVal (r : Expr) : M (Option Step) := do
    -- `r : m t = .ok v t`
    let ty ← instantiateMVars (← inferType r)
    return some (.val (ty.appArg!.getArg! 1) r)
  let start : M Unit := do
    unless ← withReducible (isDefEq now.t e.pre) do refuse "account parsing after the state changed" m
  let load (w : Nat) (p : Expr) (f raw : Name) (rawIx : Option Name) : M (Option Step) := do
    let (b, o, hp) ← ptr p
    if b == .after && (← lit? o) == some 0 && w == 8 then
      start
      return ← okVal (← mkAppM ``ix_len #[e.cpi, e.S])
    let some k ← lit? o | refuse "computed offset" m
    match b with
    | .stack x =>
      let some c := (now.bufs.find? (·.p == .fvar x)).bind (·.cells.find? fun c => c.off == k && c.len == w) | refuse "read from a stack buffer where nothing of this width was stored" m
      okVal (← mkAppM c.lem #[c.pf, hp, rflNat k])
    | .slot i =>
      if w == 1 && k == 0 && (e.again.map (·.1)) == some i then
        return ← okVal (← mkAppM ``again_raw #[now.h, ← isThere e, hp, rflNat 0])
      let l ← match w, k with
        | 1, 0 => pure ``rd_marker | 1, 1 => pure ``hdr_signer | 1, 2 => pure ``hdr_writable | 1, 3 => pure ``hdr_executable
        | 8, 40 => pure ``hdr_owner0 | 8, 48 => pure ``hdr_owner1 | 8, 56 => pure ``hdr_owner2 | 8, 64 => pure ``hdr_owner3
        | 8, 72 => pure ``hdr_lamports | 8, 80 => pure ``hdr_size | 8, 8 => pure ``key_w0 | 8, 16 => pure ``key_w1 | 8, 24 => pure ``key_w2 | 8, 32 => pure ``key_w3
        | _, _ => refuse "header field" m
      unless i < e.n do refuse "account beyond the given account count" m
      if l == ``hdr_lamports then
        let iE ← fin i
        let (v, hv) ← balance (← mkAppM ``ChainAcct.lamports #[← mkAppM ``Query.Inputs.acct #[e.x, iE]]) iE i now.ws
        return some (.val v (← mkAppM l #[now.h, iE, hp, rflNat k, hv]))
      okVal (← mkAppM l #[now.h, ← fin i, hp, rflNat k])
    | .data i =>
      let (iE, d, size) ← acct i
      let fit ← fits now (k + w) size m
      let (v, hv) ← back f d iE i k fit now.ws
      return some (.val v (← mkAppOptM raw ((Array.replicate 12 none).push (some now.h) ++
        #[some iE, none, some o, some (mkRawNatLit k), some hp, some (rflNat k), none, some fit, some hv])))
    | .ix =>
      let some rawIx := rawIx | refuse "instruction data of this width" m
      let fit ← fits now (k + w) (← mkAppM ``ByteArray.size #[e.ix]) m
      let v ← mkAppM f #[e.ix, mkRawNatLit k]
      let (v, hv) ← match (if w == 1 then e.known.lookup k else none) with
        | some (v, h) => pure (v, h)
        | none => pure (v, ← mkEqRefl v)
      return some (.val v (← mkAppOptM rawIx ((Array.replicate 12 none).push (some now.h) ++
        #[none, some o, some (mkRawNatLit k), some hp, some (rflNat k), none, some fit, some hv])))
    | _ => refuse "load address" m
  let target (w : Nat) (p : Expr) : M (Nat × Expr × Expr × Expr × Expr × Expr × Expr) := do
    let (b, o, hp) ← ptr p
    let some k ← lit? o | refuse "computed offset" m
    let .data i := b | refuse "store address" m
    let (iE, _, size) ← acct i
    let fit ← fits now (k + w) size m
    let wrC ← mkEq (← mkAppM ``Query.Inputs.writable #[e.x, iE]) (mkConst ``Bool.true)
    let some wr ← factFor now wrC | refuse "store to an account that was not checked writable" m
    let ownC ← mkEq (← mkAppM ``ChainAcct.owner #[← mkAppM ``Query.Inputs.acct #[e.x, iE]]) e.pid
    let some own ← factFor now ownC | refuse "store to an account that was not checked to belong to the program" m
    return (k, iE, o, hp, wr, own, fit)
  let wrote (r : Expr) : M (Option Step) := do
    let ty ← instantiateMVars (← inferType r)
    return some (.eff (mkConst ``Unit.unit) (ty.getAppArgs[ty.getAppNumArgs - 2]!) now.room r)
  let store (w : Nat) (p v : Expr) (l : Name) : M (Option Step) := do
    let (k, iE, o, hp, wr, own, fit) ← target w p
    wrote (← mkAppOptM l ((Array.replicate 12 none).push (some now.h) ++
      #[some iE, none, some o, some (mkRawNatLit k), some hp, some (rflNat k), some wr, some own, some v, some fit]))
  match m.getAppFnArgs with
  | (``SolanaM.require, #[b, er]) =>
    let p ← mkEq b (mkConst ``Bool.true)
    let (C, hb) ← condition now p
    if C.isTrue then return some (.val (mkConst ``Unit.unit) (← mkAppOptM ``require_ok #[now.t, er, b, hb]))
    if C.isFalse then return some (.dead er hb)
    let inst ← synthInstance (mkApp (mkConst ``Decidable) C)
    return some (.guard C (mkConst ``Unit.unit) er (← mkAppOptM ``require_if #[now.t, er, C, inst, b, hb]))
  | (``Input.numAccounts, #[_]) => start; okVal (← mkAppM ``num_accounts #[e.cpi, e.S])
  | (``AccountView.nextCursor, #[s]) =>
    start
    let k ← slotOf s
    unless k < e.count do
      if e.refuse then throwError "the program also goes on with fewer accounts: it accepts more than one account count"
      refuse "account beyond the given account count" m
    return some (.val (mkSlot e (k + 1)) (← mkAppM ``next_at #[e.cpi, e.S, e.countH, mkNatLit k, rflTrue]))
  | (``Input.skipAccounts, #[s, r]) =>
    start
    let k ← slotOf s
    if r.isAppOf ``UInt64.ofNat then
      unless k == 0 do refuse "account parsing" m
      return ← okVal (← mkAppM ``skip_all #[e.cpi, e.S])
    let (``HSub.hSub, #[_, _, _, _, _, d]) := r.getAppFnArgs | refuse "account parsing" m
    unless (← lit? d) == some k do refuse "account parsing" m
    unless k ≤ e.count do refuse "account beyond the given account count" m
    okVal (← mkAppM ``skip_at #[e.cpi, e.S, e.countH, mkRawNatLit k, ← mkExpectedTypeHint (rflNat k) (← mkEq (← mkAppM ``UInt64.toNat #[d]) (mkRawNatLit k)), rflTrue])
  | (``AccountView.requireNonDup, #[s, er]) =>
    if e.refuse then
      let (b, o, _) ← ptr s
      if let .slot k := b then if e.n ≤ k && (← lit? o) == some 0 then
        let C ← mkEq (← mkAppM ``SvmState.mem #[now.t, s]) (mkConst ``ABI.nonDupMarker)
        return some (.guard C (mkConst ``Unit.unit) er (← mkAppM ``nonDup_if #[s, er, now.t]))
    okVal (← mkAppM ``rd_nonDup #[now.h, ← slotIn s, er])
  | (``AccountView.isSigner, #[s]) => okVal (← mkAppM ``rd_signer #[now.h, ← slotIn s])
  | (``AccountView.isWritable, #[s]) => okVal (← mkAppM ``rd_writable #[now.h, ← slotIn s])
  | (``AccountView.dataLen, #[s]) => okVal (← mkAppM ``rd_size #[now.h, ← slotIn s])
  | (``pubkeyEq, #[p, q]) =>
    let ha ← keyOr now p
    let hb ← keyOr now q
    okVal (← mkAppM ``rd_keyEq #[ha, hb])
  | (``rawLoadU8, #[p]) => load 1 p ``byteArrayRead ``raw_8 (some ``raw_ix8)
  | (``rawLoadU32, #[p]) => load 4 p ``byteArrayReadU32 ``raw_32 none
  | (``rawLoadU64, #[p]) => load 8 p ``byteArrayReadU64 ``raw_64 (some ``raw_ix64)
  | (``rawStoreU8, #[p, v]) => store 1 p v ``raw_st8
  | (``rawStoreU32, #[p, v]) => store 4 p v ``raw_st32
  | (``rawStoreU64, #[p, v]) =>
    if let (.slot i, o, hp) ← ptr p then if (← lit? o) == some 72 && i < e.n then
      let iE ← fin i
      let some wr ← factFor now (← mkEq (← mkAppM ``Query.Inputs.writable #[e.x, iE]) (mkConst ``Bool.true)) | refuse "store to an account that was not checked writable" m
      return ← wrote (← mkAppM ``raw_pay #[now.h, iE, hp, rflNat 72, wr, v])
    store 8 p v ``raw_st64
  | (``pubkeyCopy, #[p, q]) =>
    let (k, iE, o, hp, wr, own, fit) ← target 32 p
    let (_, hv) ← key now q
    let (high, away) ← source now q
    wrote (← mkAppM ``raw_copy #[now.h, iE, hp, rflNat k, wr, own, fit, hv, ← mkAppM ``And.right #[high], ← away iE k])
  | (``CPI.zeroWords, #[p, r, cnt]) =>
    let some words ← lit? cnt | refuse "computed length" m
    let some r' ← lit? r | refuse "computed offset" m
    let z := mkRawNatLit (words * 8)
    let (k, iE, o, hp, wr, own, fit) ← target (words * 8) (← mkAppM ``HAdd.hAdd #[p, r])
    let (.data _, o', _) ← ptr p | refuse "store address" m
    let some off ← lit? o' | refuse "computed offset" m
    unless off == 0 do refuse "zeroWords away from the start of the data" m
    let nw ← pure <| mkAppN (mkConst ``no_wrap) <| e.base.pop ++ #[iE, r, cnt, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit (r' + words * 8)) (mkRawNatLit 10240) rflTrue]
    wrote (← mkAppOptM ``raw_zero ((Array.replicate 12 none).push (some now.h) ++
      #[some iE, some p, some o, some r, some cnt, some (mkRawNatLit k), some z, some hp, some (rflNat k), some wr, some own, some nw, some (rflNat (words * 8)), some fit]))
  | (``Math.mulDiv64, #[a, b, d]) =>
    let r ← mkAppOptM ``mulDiv_if #[now.t, a, b, d]
    let ty ← instantiateMVars (← inferType r)
    let #[_, C, _, o, x] := ty.appArg!.getAppArgs | refuse "mulDiv" m
    return some (.guard C (o.getArg! 1) (x.getArg! 1) r)
  | (``log64, #[a, b, c, d, f]) => return some (.eff (mkConst ``Unit.unit) now.ws now.room (← mkAppM ``ef_log64 #[now.h, a, b, c, d, f]))
  | (n, #[]) =>
    if n.componentsRev.head? == some `getClockSlot then
      trace "clock"
      let E ← mkFreshExprMVar (← mkArrow (mkConst ``UInt64) (mkConst ``UInt64))
      let own := m.isConstOf ``LeanSVM.getClockSlot
      if ← pure own <||> isDefEq m (mkApp (mkConst ``clockWith) E) then
        trace "clock ok"
        unless 41 ≤ now.room do refuse "stack" m
        let le := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit 41) (mkRawNatLit now.room) rflTrue
        let r ← if own then mkAppM ``ef_getClock #[now.h, le] else mkAppM ``ef_clock #[← instantiateMVars E, now.h, le]
        trace "clock done"
        let ty ← instantiateMVars (← inferType r)
        let as := ty.getAppArgs
        return some (.eff as[as.size - 3]! now.ws (now.room - 40) r)
    return none
  | _ => return none
where
  /-- slot `i` exists -/
  isThere (e : Env) (i : Nat := e.n) : MetaM Expr := do mkAppM ``Nat.lt_of_lt_of_le #[← mkExpectedTypeHint (le (i + 1) e.count) (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit e.count]), e.countH]
  mkSlot (e : Env) (k : Nat) : Expr :=
  let s := e.pre  -- `S.slots.sPreCpi cpi`
  mkAppN (mkConst ``TxSlotBundle.slotPtr) (s.getAppArgs.pop.push (mkNatLit k))

/-- The rule for `m`. Where only a refusal is to be shown, a load from an unknown address gives an unknown value. -/
def ruleOr (now : Now) (m : Expr) : M (Option Step) := do
  if !(← read).refuse then return ← rule now m
  try rule now m catch err =>
    let r ← whnf (mkApp m now.t)
    unless r.isAppOfArity ``SvmStep.ok 3 do throw err
    unless ← withReducible (isDefEq r.appArg! now.t) do throw err
    return some (.val (r.getArg! 1) (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq (mkApp m now.t) r)))

/-- Open the definition at the head, unless it is recursive. -/
def openDef (m : Expr) : M Expr := do
  -- a field of a record: reduce to that field
  let f := m.getAppFn
  let field ← match f with
    | .proj .. => pure true
    | .const c _ => isProjectionFn c
    | _ => pure false
  if field then
    let m' ← whnfCore (← if f.isProj then pure m else return (← unfoldDefinition? m).getD m)
    if m' != m && !m'.isLambda then return m'
    if let .proj s i r := m'.getAppFn then
      let r' ← whnf r
      if r' != r then return ((Expr.proj s i r').beta m'.getAppArgs)
  let .const n _ := m.getAppFn | refuse "no rule for this term" m
  if (``SvmStep.ok) == n then refuse "raw state" m
  let env ← getEnv
  if env.find? n |>.any (·.isInductive) then refuse "no rule for this term" m
  let some (.defnInfo d) := env.find? n | refuse "no rule for this constant" m
  if d.value.getUsedConstants.any fun c => c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || c == ``Nat.rec || (`brecOn).isSuffixOf c || (`rec).isSuffixOf c || (`fix).isSuffixOf c then
    refuse "loop or recursion: needs a summary" m
  let some m' ← unfoldDefinition? m | refuse "no rule for this constant" m
  if m'.isLambda then refuse "works on the raw state: needs a rule" m
  return m'

/-- `firstAccount input` is the first slot: `m = f (firstAccount input)`, or none if it does not occur. -/
def first? (m : Expr) : M (Option Expr) := do
  let p := mkApp (mkConst ``Input.firstAccount) (mkConst ``ACC_MEM_LO)
  let f ← kabstract m p
  return if f.hasLooseBVars then some (.lam `a (mkConst ``LeanSVM.Ptr) f .default) else none

/-- A run that only reads: the value, and the proof of `m t = .ok v t`. -/
partial def pureVal (now : Now) (m : Expr) : M (Option (Expr × Expr)) := do
  let m ← clean m
  match m.getAppFnArgs with
  | (``Pure.pure, as) => let v := as.back!; return some (v, ← mkEqRefl (← mkAppM ``SvmStep.ok #[v, now.t]))
  | (``Bind.bind, #[_, _, _, _, m, f]) =>
    let some (u, r) ← pureVal now m | return none
    let some (v, k) ← pureVal now (f.beta #[u]) | return none
    return some (v, ← mkAppOptM ``val_bind #[now.t, none, none, v, m, f, u, r, k])
  | (``ite, #[_, D, i, a, b]) =>
    let (C, hb) ← condition now D
    if C.isTrue || C.isFalse then return none
    let side (C m : Expr) : M (Option (Expr × Expr)) := withLocalDeclD `hc C fun hc => do
      let some (u, r) ← pureVal { now with facts := (C, hc) :: now.facts } m | return none
      return some (u, ← mkLambdaFVars #[hc] r)
    let some (u, ha) ← side C a | return none
    let some (w, hb') ← side (mkApp (mkConst ``Not) C) b | return none
    let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
    let v ← mkAppOptM ``ite #[none, C, ic, u, w]
    return some (v, ← mkAppOptM ``val_if #[now.t, none, C, ic, D, i, a, b, u, w, hb, ha, hb'])
  | (``SolanaM.fail, _) | (``SolanaM.require, _) => return none
  | _ => match ← ruleOr now m with
    | some (.val v r) => return some (v, r)
    | some _ => return none
    | none => pureVal now (← openDef m)

/-- Runs `m` in state `now.t`; gives the tree and the proof of `Sim S H hl (m t) tree`. -/
partial def run (now : Now) (m : Expr) : M (Expr × Expr) := do
  let e ← read
  let m ← clean m (zeta := false)
  modify fun s => { s with steps := s.steps + 1 }
  if (← IO.getEnv "ANYLEAN_TRACE").isSome then trace s!"{(← ppExpr m).pretty.take 160}"
  let sim (T : Expr) : Expr := mkAppN (mkConst ``Sim) (e.base.extract 0 7 ++ #[e.cpi, e.hl, mkApp m now.t, T])
  let hint (T p : Expr) : M (Expr × Expr) := do
    let ty := sim T
    if (← IO.getEnv "ANYLEAN_CHECK").isSome then
      -- check every step on its own, innermost first, to find the one Lean cannot follow
      let ty' ← instantiateMVars (← mkForallFVars (← getLCtx).getFVars ty)
      let p' ← instantiateMVars (← mkLambdaFVars (← getLCtx).getFVars p)
      trace s!"checking {(← ppExpr m).pretty.take 160}"
      kernel (.thmDecl { name := ← mkFreshUserName `step, levelParams := [], type := ty', value := p' })
      trace "ok"
    let p ← mkExpectedTypeHint p ty
    if e.refuse && !T.isAppOf ``Res.fails then
      let T' := mkApp (mkConst ``Res.fails) (mkNatLit e.n)
      return (T', ← mkExpectedTypeHint (← weaken (mkApp m now.t) p T) (sim T'))
    return (T, p)
  let leaf : M Unit := modify fun s => { s with leaves := s.leaves + 1 }
  let nE := mkNatLit e.n
  let err (er : Expr) : Expr := mkApp2 (mkConst ``Res.err) nE er
  -- only inside a do-block: elsewhere the pointer may occur in a proof, whose type would no longer fit
  if let some f ← (if m.isAppOf ``Bind.bind then first? m else pure none) then
    let (T, p) ← run now (f.beta #[rule.mkSlot e 0])
    return ← hint T (← mkAppOptM ``run_congr #[none, none, none, none, none, none, e.S, e.hl, e.cpi, now.t, none, none, none, ← mkAppM ``first_ptr #[e.S], f, none, p])
  if let .letE _ _ J body _ := m then
    -- a join point `J`: one path if both sides only pick its argument, else one path per side
    if let some (v, r) ← (try joined now J body catch x => do trace s!"no join: {← x.toMessageData.toString}"; pure none) then
      let (T, p) ← run now (J.beta #[v])
      return ← hint T (r T p)
    let (T, p) ← run now (body.instantiate1 J)
    return ← hint T p
  match m.getAppFnArgs with
  | (``Pure.pure, _) =>
    if e.refuse then
      if let some (j, _) := e.again then throwError "account {j} may repeat an earlier one: on some path to a success the program never checks its duplicate marker. If that path can be taken, the statement needs another role than .distinct for it"
      throwError "the program also succeeds with fewer accounts"
    leaf
    let T := mkApp2 (mkConst ``Res.done) nE now.ws
    hint T (← mkAppM ``ends #[now.h])
  | (``SolanaM.fail, #[_, er]) =>
    leaf
    hint (err er) (e.lem ``fails #[now.t, er])
  | (``ite, #[_, D, i, a, b]) =>
    branch now D (fun hb T => do hint T.1 (← mkAppOptM ``run_eq #[none, none, none, none, none, none, e.S, e.hl, e.cpi, now.t, none, none, none, ← mkAppOptM ``ite_pick #[none, D, i, a, b, hb], T.2]))
      (fun hb T => do hint T.1 (← mkAppOptM ``run_eq #[none, none, none, none, none, none, e.S, e.hl, e.cpi, now.t, none, none, none, ← mkAppOptM ``ite_skip #[none, D, i, a, b, hb], T.2]))
      a b fun C ic hb T k T' k' => do
        let R ← mkAppOptM ``ite #[none, C, ic, T, T']
        hint R (e.lem ``split_if #[now.t, T, T', C, ic, D, i, a, b, hb, k, k'])
  | (``Bind.bind, #[_, _, α, _, q, f]) =>
    if let .letE _ _ J body _ := q.consumeMData then
      let (T, p) ← run now (← mkBind (body.instantiate1 J) f)
      return ← hint T p
    match q.getAppFnArgs with
    | (``Bind.bind, #[_, _, β, _, q', g]) =>
      let inner ← withLocalDeclD `a β fun a => do mkLambdaFVars #[a] (← mkBind (g.beta #[a]) f)
      let (T, p) ← run now (← mkBind q' inner)
      hint T (e.lem ``assoc #[now.t, α, β, f, T, q', g, p])
    | (``Pure.pure, as) =>
      let (T, p) ← run now (f.beta #[as.back!])
      hint T (e.lem ``bind_pure #[now.t, α, f, T, as.back!, p])
    | (``SolanaM.fail, #[_, er]) =>
      leaf
      hint (err er) (e.lem ``bind_fails #[now.t, α, f, er])
    | (``ite, #[_, D, i, a, b]) =>
      if let some (v, r) ← (try pureVal now q catch x => do trace s!"no merge: {(← x.toMessageData.toString).take 400}"; pure none) then
        let (T, p) ← run now (f.beta #[v])
        return ← hint T (e.lem ``bind_val #[now.t, α, q, f, T, v, r, p])
      let ty ← inferType m
      let via (l : Name) (hb : Expr) (T : Expr × Expr) : M (Expr × Expr) := do
        let fn ← withLocalDeclD `q (← inferType q) fun z => do mkLambdaFVars #[z] (← mkBind z f)
        let _ := ty
        hint T.1 (← mkAppOptM ``run_congr #[none, none, none, none, none, none, e.S, e.hl, e.cpi, now.t, none, none, none, ← mkAppOptM l #[none, D, i, a, b, hb], fn, none, T.2])
      branch now D (via ``ite_pick) (via ``ite_skip) (← mkBind a f) (← mkBind b f) fun C ic hb T k T' k' => do
        let R ← mkAppOptM ``ite #[none, C, ic, T, T']
        hint R (e.lem ``split_bind #[now.t, α, f, T, T', C, ic, D, i, a, b, hb, k, k'])
    | (``stackAlloc, #[sz]) | (``rawStackAlloc, #[sz]) =>
      let some raw ← lit? sz | refuse "computed stack size" q
      let s := (raw + 7) / 8 * 8
      unless s + 1 ≤ now.room do refuse "stack" q
      let room' := now.room - s
      withLocalDeclD `buf (mkConst ``LeanSVM.Ptr) fun p' => withLocalDeclD `t (mkConst ``SvmState) fun t' => do
        withLocalDeclD `h (e.at_ now.ws room' t') fun h' => do
          let cells ← mkAppOptM ``List.nil #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``UInt64]]
          withLocalDeclD `b (← mkAppM ``Stk #[t', p', mkRawNatLit s, cells]) fun b' => do
            withLocalDeclD `u (← mkAppM ``Buf #[t', p', mkRawNatLit s]) fun u => do
            withLocalDeclD `m (← mkAppM ``Moved #[mkRawNatLit 0, mkRawNatLit 0, now.t, t']) fun mv => do
            let atTop ← mkEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``UInt64.toNat #[p'], mkRawNatLit s]) (← mkAppM ``UInt64.toNat #[← mkAppM ``SvmState.stackSp #[now.t]])
            withLocalDeclD `q atTop fun q' => do
            let above ← now.bufs.mapM fun b => return (b.p, ← mkAppM ``newer #[q', b.pf])
            let bufs := { p := p', size := s, pf := u, above } :: (← moved now.bufs mv)
            let (T, p) ← run { now with t := t', room := room', h := h', stk := some (p', s, cells, b'), bufs } (f.beta #[p'])
            if T.containsFVar p'.fvarId! then refuse "the outcome depends on a stack address" q
            let k ← mkLambdaFVars #[p', t', h', b', u, mv, q'] p
            hint T (e.lem ``bind_alloc #[now.ws, mkRawNatLit now.room, now.t, T, f, now.h, sz, mkRawNatLit s, mkRawNatLit room',
              rflNat s, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit (s + 1)) (mkRawNatLit now.room) rflTrue, rflNat 0, rflNat room', k])
    | _ =>
      let st? := match q.getAppFnArgs with
        | (``rawStoreU8, #[q', v]) => some (q', v, 1, ``puts_8, ``cell_8)
        | (``rawStoreU32, #[q', v]) => some (q', v, 4, ``puts_32, ``cell_32)
        | (``rawStoreU64, #[q', v]) => some (q', v, 8, ``puts_64, ``cell_64)
        | (``pubkeyCopy, #[q', v]) => some (q', v, 32, ``puts_key, ``cell_key)
        | (``sysGetClock, #[q']) => some (q', q', 40, ``puts_clock, ``cell_64)
        | _ => none
      if let some (q', v, w, l, cl) := st? then
        if let some (.stack x, o, hp) ← (try some <$> ptr q' catch _ => pure none) then
          let some k ← lit? o | refuse "computed offset" q
          let some b := now.bufs.find? (·.p == .fvar x) | refuse "store to the stack" q
          unless k + w ≤ b.size do refuse "store outside the stack buffer" q
          let (v, r) ← if l == ``puts_key then do
              let (val, hv) ← key now v
              pure (val, ← mkAppM l #[now.h, b.pf, hp, rflNat k, hv, (← source now v).1, le (k + w) b.size])
            else if l == ``puts_clock then do
              unless k % 8 == 0 do refuse "clock at an address that is not a multiple of 8" q
              pure (e.base[0]!, ← mkAppM l #[now.h, b.pf, hp, rflNat k, le (k + w) b.size, rflNat 0])
            else pure (v, ← mkAppM l #[now.h, b.pf, hp, rflNat k, v, le (k + w) b.size])
          let bytes := (← instantiateMVars (← inferType r)).appArg!
          -- the newest buffer is also kept as a list of words, for a call that the reader does not enter
          let list ← match now.stk with
            | some (p₀, size, cells, sp) => if p₀ == b.p && w == 8 && !(b.cells.any fun c => c.off < k + w && k < c.off + c.len) then pure (some (size, cells, sp)) else pure none
            | none => pure none
          return ← withLocalDeclD `t (mkConst ``SvmState) fun t' => do
            withLocalDeclD `h (e.at_ now.ws now.room t') fun h' => do
            withLocalDeclD `c (← mkAppM ``Cell #[t', b.p, mkRawNatLit k, bytes]) fun c => do
            let start ← mkAppM ``HAdd.hAdd #[← mkAppM ``UInt64.toNat #[b.p], mkRawNatLit k]
            withLocalDeclD `m (← mkAppM ``Moved #[start, mkRawNatLit w, now.t, t']) fun mv => do
            let fields := [``Chain.slot, ``Chain.epochStartTimestamp, ``Chain.epoch, ``Chain.leaderScheduleEpoch, ``Chain.unixTimestamp]
            let mut new : List Known := [{ off := k, len := w, val := v, lem := cl, pf := c }]
            if l == ``puts_clock then
              new := []
              let mut rest := c
              for i in [0:5] do
                let two ← if i < 4 then some <$> mkAppM ``cell_split #[rest] else pure none
                let pf ← match two with | some x => mkAppM ``And.left #[x] | none => pure rest
                let val := mkApp (mkConst fields[i]!) v
                let pf ← mkExpectedTypeHint pf (← mkAppM ``Cell #[t', b.p, mkRawNatLit (k + 8 * i), ← mkAppM ``u64ToLeBytes #[val]])
                new := { off := k + 8 * i, len := 8, val, lem := cl, pf } :: new
                if let some x := two then rest ← mkAppM ``And.right #[x]
            let bufs := (← moved now.bufs mv (some (b, k, w))).map fun b' => if b'.p == b.p then { b' with cells := new ++ b'.cells } else b'
            let now' := { now with t := t', h := h', bufs, stk := none }
            let res := if l == ``puts_clock then u64 0 else mkConst ``Unit.unit
            let next := f.beta #[res]
            if let some (size, cells, sp) := list then
              let cells' ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[mkRawNatLit k, v], cells]
              withLocalDeclD `b (← mkAppM ``Stk #[t', b.p, mkRawNatLit size, cells']) fun sp' => do
                let (T, p) ← run { now' with stk := some (b.p, size, cells', sp') } next
                hint T (← mkAppOptM ``bind_push ((e.base ++ #[now.ws, mkRawNatLit now.room, now.t, T, f, b.p, q', o, mkRawNatLit size, cells, sp, v, mkRawNatLit k, hp, rflNat k, r, le (k + w) b.size, rflTrue, ← mkLambdaFVars #[t', h', c, mv, sp'] p]).map some))
            else
              let (T, p) ← run now' next
              hint T (← mkAppOptM ``bind_puts ((e.base ++ #[now.ws, mkRawNatLit now.room, now.t, ← inferType res, q, f, T, res, b.p, mkRawNatLit k, mkRawNatLit w, bytes, r, ← mkLambdaFVars #[t', h', c, mv] p]).map some))
      if let some (j, a) := e.again then if let (``AccountView.requireNonDup, #[s, er]) := q.getAppFnArgs then
        let (b, o, _) ← ptr s
        if b == .slot j && (← lit? o) == some 0 then
          leaf
          return ← hint (err er) (← mkAppOptM ``again_no ((e.base ++ #[now.ws, mkRawNatLit now.room, now.t, now.h, ← rule.isThere e, a, f, er]).map some))
      if let .const g _ := q.getAppFn then if e.stops.contains g then
        let some (p₀, _, _, b) := now.stk | refuse "call without a stack buffer" q
        leaf
        let k ← mkLambdaFVars #[p₀] m
        if k.hasAnyFVar (· == now.t.fvarId!) then refuse "the call depends on the machine state" q
        let cells := now.stk.get!.2.2.1
        let T ← mkAppOptM ``Res.call #[nE, now.ws, cells, k]
        unless 2048 ≤ now.room do refuse "less than 2048 bytes of stack left at the call" m
        return ← hint T (e.lem ``stops #[now.ws, mkRawNatLit now.room, now.t, k, p₀, mkRawNatLit now.stk.get!.2.1, cells, now.h, b, mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit 2048) (mkRawNatLit now.room) rflTrue])
      if let (``sysTryFindProgramAddress, #[table, cnt, prog, out, bump]) := q.getAppFnArgs then
        let some number ← lit? cnt | refuse "computed number of seeds" q
        unless number < 16 do refuse "number of seeds" q
        let cell (p : Expr) (len : Nat) : M (Option (Buffer × Known × Expr)) := do
          let (.stack x, o, hp) ← ptr p | return none
          let some b := now.bufs.find? (·.p == .fvar x) | return none
          let some k ← lit? o | return none
          let some c := b.cells.find? fun c => c.off == k && c.len == len | return none
          return some (b, c, hp)
        -- one seed: `Seed t addr len bytes`
        let seed (a : Expr) (l : Nat) : M Expr := do
          if l == 0 then return ← mkAppOptM ``seed_none #[now.t, a]
          let nz ← nonzero now a l
          if let some (_, c, hp) ← cell a l then return ← mkAppM ``seed_cell #[c.pf, hp, rflNat c.off, le l 32, nz]
          match l with
          | 32 => mkAppM ``seed_key #[← keyOr now a, nz]
          | 8 =>
            let some (.val _ r) ← rule now (← mkAppM ``rawLoadU64 #[a]) | refuse "seed" a
            mkAppM ``seed_64 #[r, nz]
          | _ => refuse "seed of this length" a
        let (.stack x, o, hp) ← ptr table | refuse "seed table" q
        let some k₀ ← lit? o | refuse "computed offset" q
        let some b := now.bufs.find? (·.p == .fvar x) | refuse "seed table" q
        let mut pf ← mkAppOptM ``seeds_nil #[now.t, some (← mkAppM ``HAdd.hAdd #[b.p, ← mkAppM ``UInt64.ofNat #[mkRawNatLit (k₀ + 16 * number)]])]
        for i in (List.range number).reverse do
          let k := k₀ + 16 * i
          let some a := b.cells.find? fun c => c.off == k && c.lem == ``cell_64 | refuse "seed table" q
          let some l := b.cells.find? fun c => c.off == k + 8 && c.lem == ``cell_64 | refuse "seed table" q
          let some len ← lit? l.val | refuse "computed seed length" q
          let sd ← seed a.val len
          pf ← mkAppM ``seeds_cons #[b.pf, a.pf, l.pf, le (k + 16) b.size, rflNat len, sd, pf]
        -- the seeds as `a ++ b ++ c`
        let rec flat (e : Expr) : List Expr := match e.getAppFnArgs with
          | (``HAppend.hAppend, #[_, _, _, _, a, b]) => if a.isAppOf ``List.nil then flat b else a :: flat b
          | _ => []
        let raw := (← instantiateMVars (← inferType pf)).appArg!.appArg!
        if let some (hd :: tl) := some (flat raw) then
          let seeds ← tl.foldlM (fun a b => mkAppM ``HAppend.hAppend #[a, b]) hd
          let g ← mkFreshExprMVar (← mkEq raw seeds)
          let ctx ← Simp.mkContext (simpTheorems := #[← [``List.append_assoc, ``List.append_nil].foldlM (fun (s : SimpTheorems) n => s.addConst n) {}])
          let (left, _) ← simpTarget g.mvarId! ctx
          if let some g := left then g.refl
          pf ← mkAppM ``seeds_as #[pf, ← instantiateMVars g]
        let (.stack y, oa, hoa) ← ptr out | refuse "address of the result" q
        let (.stack z, ob, hob) ← ptr bump | refuse "address of the result" q
        let some ka ← lit? oa | refuse "computed offset" q
        let some kb ← lit? ob | refuse "computed offset" q
        let some ba := now.bufs.find? (·.p == .fvar y) | refuse "address of the result" q
        unless y == z && x == y && (kb + 1 ≤ ka || ka + 32 ≤ kb) && ka + 32 ≤ b.size && kb + 1 ≤ b.size do refuse "addresses of the result" q
        let (.program, _, hprog) ← ptr prog | refuse "address for another program" q
        let apart ← mkDecideProof (← mkAppM ``Or #[← mkAppM ``LE.le #[mkRawNatLit (kb + 1), mkRawNatLit ka], ← mkAppM ``LE.le #[mkRawNatLit (ka + 32), mkRawNatLit kb]])
        let r ← mkAppM ``pda_step #[table, cnt, prog, out, bump, now.h, ba.pf, pf, hp, rflNat k₀, rflTrue, hprog, hoa, rflNat ka, hob, rflNat kb, le (ka + 32) b.size, le (kb + 1) b.size, apart]
        -- `r : Pda S H hl q t ws room p ka kb seeds`
        let as := (← instantiateMVars (← inferType r)).getAppArgs
        let seeds := as.back!
        let found ← mkAppM ``pda #[seeds, e.pid]
        let C ← mkEq (← mkAppM ``Option.isSome #[found]) (mkConst ``Bool.true)
        let addr ← mkAppM ``pdaKey #[seeds, e.pid]
        let bmp ← mkAppM ``pdaBump #[seeds, e.pid]
        let (T', k') ← withLocalDeclD `hc (mkApp (mkConst ``Not) C) fun hc => do
          let (T, p) ← run { now with facts := (mkApp (mkConst ``Not) C, hc) :: now.facts } (f.beta #[u64 1])
          return (T, ← mkLambdaFVars #[hc] p)
        let (T, k) ← withLocalDeclD `hc C fun hc => withLocalDeclD `t₁ (mkConst ``SvmState) fun t₁ => withLocalDeclD `t (mkConst ``SvmState) fun t' => do
          withLocalDeclD `h (e.at_ now.ws now.room t') fun h' => do
          let at_ (k : Nat) : MetaM Expr := do mkAppM ``HAdd.hAdd #[← mkAppM ``UInt64.toNat #[b.p], mkRawNatLit k]
          withLocalDeclD `m (← mkAppM ``Moved #[← at_ kb, mkRawNatLit 1, now.t, t₁]) fun m₁ => do
          withLocalDeclD `m (← mkAppM ``Moved #[← at_ ka, mkRawNatLit 32, t₁, t']) fun m₂ => do
          let kbytes ← mkAppM ``pubkeyToBytes #[addr]
          let bbytes ← mkAppM ``List.cons #[bmp, ← mkAppOptM ``List.nil #[mkConst ``UInt8]]
          withLocalDeclD `c (← mkAppM ``Cell #[t', b.p, mkRawNatLit ka, kbytes]) fun ca => do
          withLocalDeclD `c (← mkAppM ``Cell #[t', b.p, mkRawNatLit kb, bbytes]) fun cb => do
          let bufs ← moved (← moved now.bufs m₁ (some (b, kb, 1))) m₂ (some (b, ka, 32))
          let bufs := bufs.map fun b' => if b'.p == b.p then { b' with cells := ⟨ka, 32, addr, ``cell_key, ca⟩ :: ⟨kb, 1, bmp, ``cell_8, cb⟩ :: b'.cells } else b'
          let (T, p) ← run { now with t := t', h := h', bufs, stk := none, facts := (C, hc) :: now.facts } (f.beta #[u64 0])
          return (T, ← mkLambdaFVars #[hc, t₁, t', h', m₁, m₂, ca, cb] p)
        let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
        let R ← mkAppOptM ``ite #[none, C, ic, T, T']
        return ← hint R (e.lem ``bind_pda #[now.ws, mkRawNatLit now.room, now.t, T, q, f, b.p, mkRawNatLit ka, mkRawNatLit kb, seeds, T', r, k, k'])
      match ← ruleOr now q with
      | some (.val v r) =>
        let (T, p) ← run now (f.beta #[v])
        hint T (e.lem ``bind_val #[now.t, α, q, f, T, v, r, p])
      | some (.dead er hb) =>
        leaf
        hint (err er) (← mkAppOptM ``require_no #[none, none, none, none, none, none, e.S, e.hl, e.cpi, now.t, none, er, f, hb])
      | some (.guard C v er r) =>
        leaf
        let (T, k) ← withLocalDeclD `hc C fun hc => do
          let (T, p) ← run { now with facts := (C, hc) :: now.facts } (f.beta #[v])
          return (T, ← mkLambdaFVars #[hc] p)
        let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
        let R ← mkAppOptM ``ite #[none, C, ic, T, err er]
        hint R (e.lem ``bind_if #[now.t, α, q, f, T, v, er, C, ic, r, k])
      | some (.eff v ws' room' r) =>
        withLocalDeclD `t (mkConst ``SvmState) fun t' => do
          let ty := e.at_ ws' room' t'
          withLocalDeclD `h ty fun h' => do
            withLocalDeclD `m (← mkAppM ``Moved #[mkRawNatLit 0, mkRawNatLit 0, now.t, t']) fun mv => do
            let (T, p) ← run { now with t := t', ws := ws', room := room', h := h', stk := none, bufs := ← moved now.bufs mv } (f.beta #[v])
            let k ← mkLambdaFVars #[t', h', mv] p
            hint T (e.lem ``bind_eff #[now.t, α, q, f, T, v, ws', mkRawNatLit room', r, k])
      | none =>
        let (T, p) ← run now (← mkBind (← openDef q) f)
        hint T p
  | _ =>
    if (← rule now m).isSome then
      let unit := mkConst ``Unit
      let f := .lam `u unit (← mkAppOptM ``Pure.pure #[mkConst ``SolanaM, none, unit, mkConst ``Unit.unit]) .default
      let (T, p) ← run now (← mkBind m f)
      hint T (e.lem ``unit_right #[now.t, T, m, p])
    else
      let (T, p) ← run now (← openDef m)
      hint T p
where
  /-- `p.toNat ≠ 0`, for an address of which `l` bytes can be read. -/
  nonzero (now : Now) (p : Expr) (l : Nat) : M Expr := do
    let e ← read
    let (b, o, hp) ← ptr p
    let some k ← lit? o | refuse "computed offset" p
    match b with
    | .stack x =>
      let some b := now.bufs.find? (·.p == .fvar x) | refuse "address" p
      mkAppM ``nz_stack #[b.pf, hp, rflNat k, le k b.size]
    | .slot i =>
      if e.refuse && e.n ≤ i && i < e.count then return ← mkAppM ``nz_next #[e.S, ← rule.isThere e i, hp, rflNat k, le k 40]
      mkAppM ``nz_slot #[e.S, e.hl, ← fin i, hp, rflNat k, le k 88]
    | .data i =>
      let (iE, _, size) ← acct i
      mkAppM ``nz_data #[e.S, e.hl, iE, mkRawNatLit l, hp, rflNat k, ← fits now (k + l) size p]
    | .ix => mkAppM ``nz_ix #[e.S, mkRawNatLit l, hp, rflNat k, ← fits now (k + l) (← mkAppM ``ByteArray.size #[e.ix]) p]
    | _ => refuse "address" p
  /-- From a tree in which every end is an error to `.fails`. -/
  weaken (r p T : Expr) : M Expr := do
    let e ← read
    let sim (T : Expr) : Expr := mkAppN (mkConst ``Sim) (e.base.extract 0 7 ++ #[e.cpi, e.hl, r, T])
    match T.getAppFnArgs with
    | (``Res.err, _) => mkAppM ``fails_err #[p]
    | (``Res.fails, _) => return p
    | (``ite, #[_, _, _, A, B]) =>
      let side (A : Expr) : M Expr := withLocalDeclD `s (sim A) fun s => do mkLambdaFVars #[s] (← weaken r s A)
      mkAppM ``fails_ite #[p, ← side A, ← side B]
    | _ => throwError "refusal"
  joined (now : Now) (J body : Expr) : M (Option (Expr × (Expr → Expr → Expr))) := do
    let e ← read
    let .lam _ α _ _ := J | return none
    let jt ← inferType J
    withLocalDeclD `j jt fun j => do
      let (``ite, #[_, D, i, a, b]) := (body.instantiate1 j).headBeta.getAppFnArgs | return none
      -- `a = q >>= j`
      let rec tail (a : Expr) : M (Option Expr) := do
        let a := a.headBeta.consumeMData
        if a.getAppFn == j && a.getAppNumArgs == 1 then return some (← mkAppOptM ``Pure.pure #[mkConst ``SolanaM, none, α, a.appArg!])
        let (``Bind.bind, #[_, _, β, _, q, f]) := a.getAppFnArgs | return none
        withLocalDeclD `x β fun x => do
          let some r ← tail (f.beta #[x]) | return none
          if r.isAppOf ``Pure.pure && r.appArg! == x then return some q
          return some (mkAppN (mkConst ``Bind.bind [0, 0]) #[mkConst ``SolanaM, monadBind, β, α, q, ← mkLambdaFVars #[x] r])
      let (some a, some b) := (← tail a, ← tail b) | return none
      if a.containsFVar j.fvarId! || b.containsFVar j.fvarId! || D.containsFVar j.fvarId! then return none
      let (C, hb) ← condition now D
      if C.isTrue || C.isFalse then return none
      let side (C m : Expr) : M (Option (Expr × Expr)) := withLocalDeclD `hc C fun hc => do
        let some (u, r) ← pureVal { now with facts := (C, hc) :: now.facts } m | return none
        return some (u, ← mkLambdaFVars #[hc] r)
      let some (u, ha) ← side C a | return none
      let some (w, hb') ← side (mkApp (mkConst ``Not) C) b | return none
      let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
      let v ← mkAppOptM ``ite #[none, C, ic, u, w]
      return some (v, fun T p => e.lem ``join #[now.t, α, T, C, ic, D, i, a, b, J, u, w, hb, ha, hb', p])
  mkBind (q f : Expr) : M Expr := do
    let α := (← inferType f).bindingDomain!
    return mkAppN (mkConst ``Bind.bind [0, 0]) #[mkConst ``SolanaM, monadBind, α, mkConst ``Unit, q, f]
  branch (now : Now) (D : Expr) (yes no : Expr → Expr × Expr → M (Expr × Expr)) (a b : Expr)
      (both : (C ic hb T k T' k' : Expr) → M (Expr × Expr)) : M (Expr × Expr) := do
    let (C, hb) ← condition now D
    if C.isTrue then return ← yes hb (← run now a)
    if C.isFalse then return ← no hb (← run now b)
    let side (C m : Expr) : M (Expr × Expr) := withLocalDeclD `hc C fun hc => do
      let (T, p) ← run { now with facts := (C, hc) :: now.facts } m
      return (T, ← mkLambdaFVars #[hc] p)
    let ic ← synthInstance (mkApp (mkConst ``Decidable) C)
    let (T, k) ← side C a
    let (T', k') ← side (mkApp (mkConst ``Not) C) b
    both C ic hb T k T' k'

/-! ### The command -/

def simpNames : List Name := [``decide_eq_true_eq, ``false_and, ``and_false, ``true_and, ``and_true, ``beq_iff_eq, ``bne_iff_ne, ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true',
  ``Bool.not_eq_true, ``Bool.not_eq_false', ``decide_eq_false_iff_not, ``beq_eq_false_iff_ne, ``ge_iff_le, ``gt_iff_lt, ``ne_eq, ``Bool.decide_eq_true, ``eq_self, ``Bool.true_eq_false, ``true_and, ``and_true, ``Bool.false_eq_true, ``or_true, ``true_or, ``or_false, ``false_or, ``not_true_eq_false, ``not_false_eq_true]

def opEq (ix : Expr) (k : Nat) : MetaM (Expr × Expr) := do
  let v := mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``UInt8) (mkRawNatLit k) (.app (mkConst ``UInt8.instOfNat) (mkRawNatLit k))
  return (v, ← mkEq (← mkAppM ``byteArrayRead #[ix, mkRawNatLit 0]) v)

partial def parts (e : Expr) : List Expr := if e.isAppOfArity ``Prod.mk 4 then e.getArg! 2 :: parts (e.getArg! 3) else [e]

/-- What the reader rewrites conditions with: the plain rules, and what is known about the number of accounts. -/
def rewriting (counts : List (Nat × Expr)) : MetaM Simp.Context := do
  let thms ← simpNames.foldlM (fun (s : SimpTheorems) n => s.addConst n) {}
  let thms ← counts.foldlM (fun (s : SimpTheorems) (k, h) => s.add (.other (`count ++ .mkSimple (toString k))) #[] h) thms
  Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
def countIs (ms : Expr) (k : Nat) (r : Name) : MetaM Expr := do
  mkEq (← mkAppM ``LE.le #[u64 k, ← mkAppM ``UInt64.ofNat #[← mkAppM ``List.length #[ms]]]) (mkConst r)

/-- What is known about the transaction before the run: at least `lo` accounts, rewrite rules for the count, and conditions. -/
structure Given where
  lo : Nat
  loH : Expr
  counts : List (Nat × Expr)
  facts : List (Expr × Expr) := []

/-- The parts of a condition with their proofs, definitions opened. -/
partial def openedParts (P h : Expr) : MetaM (List (Expr × Expr)) := do
  let P ← whnfCore P
  match P.getAppFnArgs with
  | (``And, #[a, b]) => return (← openedParts a (← mkAppM ``And.left #[h])) ++ (← openedParts b (← mkAppM ``And.right #[h]))
  | (``True, _) => return []
  | (f, _) =>
    if [``Eq, ``Ne, ``Not, ``Or, ``LE.le, ``LT.lt].contains f then
      -- words that the statement's own file defines
      let env ← getEnv
      return [((← Core.betaReduce (← deltaExpand (← instantiateMVars P) fun n => (env.getModuleIdxFor? n).isNone)), h)]
    match ← unfoldDefinition? P with
    | some P' => openedParts P' (← mkExpectedTypeHint h P')
    | none => return [(P, h)]

/-- The number in `k ≤ m` or `m = k`, and whether it is exact. -/
def countIn (m P : Expr) : MetaM (Nat × Bool) := do
  match P.getAppFnArgs with
  | (``LE.le, #[_, _, a, m']) => if m == m' then if let some k ← lit? a then return (k, false)
  | (``Eq, #[_, m', a]) => if m == m' then if let some k ← lit? a then return (k, true)
  | _ => pure ()
  throwError "the account count of a case must be `(k ≤ ·)` or `(· = k)`:{indentExpr P}"
/-- The smallest number of accounts in a transaction of the case. -/
def caseCount (K : Expr) : MetaM Nat := withLocalDeclD `m (mkConst ``Nat) fun m => do
  let P ← mkAppM ``Case.lenOk #[K, m]
  return (← (← withLocalDeclD `h P fun h => return (← openedParts P h).map (·.1)).mapM (countIn m)).foldl (fun a (k, _) => max a k) 0

/-- `h : ms.length` is allowed, `hl : n ≤ ms.length`. -/
def givenCount (S b ms : Expr) (n : Nat) (hl : Expr) (lenOk : Option (Expr × Expr)) : MetaM Given := do
  let mut lo := n
  let mut loH := hl
  let mut hi : Option (Nat × Expr) := none
  let len ← mkAppM ``List.length #[ms]
  if let some (P, h) := lenOk then for (P, h) in ← openedParts P h do
    let (k, exact_) ← countIn len P
    if k > lo then
      lo := k
      loH ← mkExpectedTypeHint (← if exact_ then do mkAppM ``Nat.le_of_eq #[← mkEqSymm h] else pure h) (← mkAppM ``LE.le #[mkNatLit k, len])
    if exact_ then hi := some (k + 1, ← mkExpectedTypeHint (← mkAppM ``Nat.lt_succ_of_le #[← mkAppM ``Nat.le_of_eq #[h]]) (← mkAppM ``LT.lt #[len, mkNatLit (k + 1)]))
  let ge ← (List.range (lo + 1)).mapM fun k => do
    return (k, ← mkExpectedTypeHint (← mkAppOptM ``count_ge #[none, none, none, none, none, none, some S, none, some loH, some (u64 k), some rflTrue]) (← countIs ms k ``True))
  let few ← match hi with
    | none => pure []
    | some (N, h) => (List.range (N + 1)).mapM fun d => do
      return (N + d, ← mkExpectedTypeHint (← mkAppOptM ``count_few #[none, none, none, none, some b, none, some h, some (u64 (N + d)), some rflTrue]) (← countIs ms (N + d) ``False))
  return { lo, loH, counts := ge ++ few }

/-- The condition of a case, about the first `j` accounts as in `xj`: a part that names a later account is left out. -/
def givenFacts (j : Nat) (xj P h : Expr) (simp : Simp.Context) : MetaM (List (Expr × Expr)) := do
  let jT := mkApp (mkConst ``Fin) (mkNatLit j)
  let xj ← instantiateMVars xj
  let mut out := []
  for (P, h) in ← openedParts P h do
    let P' ← Meta.transform (← instantiateMVars P) (pre := fun e => do
      let as := e.getAppArgs
      if e.getAppFn.isConst && as.size ≥ 2 && as[1]!.isAppOf ``inp then
        if as.size == 2 then return .done (mkAppN e.getAppFn #[jT, xj])
        if let some i ← lit? (← mkAppM ``Fin.val #[as[2]!]) then if i < j then
          return .done (mkAppN e.getAppFn (#[jT, xj, ← mkAppOptM ``OfNat.ofNat #[some jT, some (mkRawNatLit i), none]] ++ as.extract 3 as.size))
      return .continue)
    if (P'.find? fun e => e.isAppOfArity ``inp 7 && e != xj).isSome then continue
    unless ← isDefEq P P' do throwError "the condition of a case names an account in a way that is not read:{indentExpr P}"
    let (r, _) ← Meta.simp P' simp #[← Simp.getSimprocs]
    if r.expr.isTrue then continue
    out := out ++ (← openedParts r.expr (← mkAppM ``Eq.mp #[← r.getProof, ← mkExpectedTypeHint h P']))
  return out

/-- `name.refuses`: too few accounts, or a repeated one among the first `N`, end in an error. The run is read once for a list that is too short,
and once for each account that can be the first to repeat an earlier one; before that one, all is as usual. -/
def refusals (prog : Expr) (N : Nat) (op : Option Nat) (k : Option Expr) (name : Name) : MetaM Unit := do
  let me ← Term.TermElabM.run' do
    let me ← Term.elabTerm (← `(fun (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (b : AgaveTxBounds c ms sg ix) (cpi : VerifyCpiHandler) =>
      (ms.length < $(quote N), $(quote N) ≤ ms.length, HandlerContract.StrictInput.Aliased $(quote N) ms))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars me
  lambdaTelescope me fun xs body => do
    let #[c, ms, sg, ix, pid, b, cpi] := xs | throwError "setup"
    let [shortT, longT, aliasT] := parts body | throwError "setup"
    let len := longT.appArg!
    -- with a case: its smallest account count, and that the transaction belongs to it
    let some few_ ← (match k with | some k => do lit? (← mkAppM ``Case.minLen #[k]) | none => pure (some N)) | throwError "minLen must be a number"
    let shortT ← if k.isNone then pure shortT else mkAppM ``LT.lt #[len, mkNatLit few_]
    let longT ← match k with | some k => mkAppM ``Case.Has #[k, c, pid, ms, sg, ix] | none => pure longT
    let long (l : Expr) : MetaM Expr := if k.isSome then mkAppM ``case_long #[l] else pure l
    let S₀ ← mkAppOptM ``anyone #[none, none, none, none, some pid, some b]
    let go (hop : Array (Nat × Expr × Expr)) : MetaM Unit := do
      let procs := #[← Simp.getSimprocs]
      -- `∃ e t, .. = .err e t`, spelled for the untouched input
      let fails (pf : Expr) : MetaM Expr := do
        let ty ← instantiateMVars (← inferType pf)
        mkExpectedTypeHint (← instantiateMVars pf) (← whnfD ty)
      -- the run with the first `n` accounts readable
      let one (n : Nat) (S hl : Expr) (simp : Simp.Context) (count : Nat) (countH : Expr) (again : Option (Nat × Expr)) (facts : List (Expr × Expr)) (hs : Array Expr) : MetaM Expr := do
        let inp ← mkAppOptM ``inp #[none, c, ms, sg, ix, pid, hl]
        let pre ← mkAppM ``TxSlotBundle.sPreCpi #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S], cpi]
        let env : Env := { base := xs.extract 0 5 ++ #[mkNatLit n, S, hl, cpi], cpi, S, hl, x := inp, n, ms, ix, pid, pre, known := hop.toList, stops := [], simp, procs, count, countH, refuse := true, again }
        let h ← mkAppM ``At.start #[S, cpi, hl]
        let ws ← mkAppOptM ``List.nil #[← mkAppM ``Wr #[mkNatLit n]]
        let ((_, pf), _) ← (run { t := pre, ws, room := 4096, h, facts := (← again.toList.mapM fun (_, a) => return (← whnfD (← inferType a), a)) ++ facts } (prog.beta #[mkConst ``ACC_MEM_LO])).run env |>.run {}
        mkLambdaFVars hs (← fails pf)
      let short ← withLocalDeclD `h shortT fun h => do
        let few ← (List.range (few_ + 1)).mapM fun d => do
          let k := few_ + d
          return (k, ← mkExpectedTypeHint (← mkAppOptM ``count_few #[none, none, none, none, some b, none, some h, some (u64 k), some rflTrue]) (← countIs ms k ``False))
        let none_ ← mkAppM ``Nat.zero_le #[len]
        one 0 S₀ none_ (← rewriting few) 0 none_ none [] #[h]
      let goal := (← inferType short).bindingBody!
      let Q ← withLocalDeclD `j (mkConst ``Nat) fun j => do
        let St ← mkAppM ``HandlerContract.StrictInput.Prefix #[j, c, ms, sg, ix, pid]
        let T ← withLocalDeclD `S St fun S => do mkForallFVars #[S] (← mkArrow (← mkAppM ``Again #[S, j]) goal)
        mkLambdaFVars #[j] (← mkArrow longT T)
      let mut all ← mkAppOptM ``cases_none #[some Q]
      for j in [0:N] do
        let part ← withLocalDeclD `l longT fun l => do
          if j == 0 then return ← withLocalDeclD `S (← mkAppM ``HandlerContract.StrictInput.Prefix #[mkNatLit j, c, ms, sg, ix, pid]) fun S => do
            withLocalDeclD `a (← mkAppM ``Again #[S, mkNatLit j]) fun a => do
              let pos ← mkAppM ``Nat.lt_of_lt_of_le #[← mkExpectedTypeHint (le 1 N) (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit N]), ← long l]
              mkLambdaFVars #[l, S, a] (← mkAppOptM ``again_zero #[none, none, none, none, none, none, S, pos, goal, a])
          withLocalDeclD `S (← mkAppM ``HandlerContract.StrictInput.Prefix #[mkNatLit j, c, ms, sg, ix, pid]) fun S => do
            withLocalDeclD `a (← mkAppM ``Again #[S, mkNatLit j]) fun a => do
              let hN ← long l
              let hl ← mkAppOptM ``fit_of #[mkNatLit j, none, none, hN, rflTrue]
              let hl ← mkExpectedTypeHint hl (← mkAppM ``LE.le #[mkNatLit j, len])
              let own ← match k with
                | some k => do
                  let r ← mkAppM ``case_rest #[l]
                  let xN ← mkAppOptM ``inp #[none, c, ms, sg, ix, pid, hN]
                  pure (some (← mkAppM ``Case.lenOk #[k, len], ← mkAppM ``And.left #[r], ← mkAppM ``Case.When #[k, xN], ← mkAppM ``And.right #[r]))
                | none => pure none
              let g ← givenCount S₀ b ms N hN (own.map fun (P, h, _) => (P, h))
              let simp ← rewriting g.counts
              let facts ← match own with
                | some (_, _, W, hW) => do givenFacts j (← mkAppOptM ``inp #[none, c, ms, sg, ix, pid, hl]) W hW simp
                | none => pure []
              one j S hl simp g.lo g.loH (some (j, a)) facts #[l, S, a]
        all ← mkAppOptM ``cases_next #[some Q, some (mkNatLit j), some all, some part]
      let hyps := xs ++ hop.map (·.2.2)
      let ty ← mkForallFVars hyps (← mkArrow (mkOr shortT (mkAnd longT aliasT)) goal)
      let pf ← instantiateMVars (← mkLambdaFVars hyps (← mkAppOptM ``split_refused #[none, none, none, none, some pid, none, none, none, none, some b, some short, some all]))
      let d := .thmDecl { name := name ++ `refuses, levelParams := [], type := ← instantiateMVars ty, value := pf }
      kernel d; addDecl d
    match op with
    | none => go #[]
    | some k =>
      let (v, ty) ← opEq ix k
      withLocalDeclD `hop ty fun h => go #[(0, v, h)]

/-- `#read_handler name n [op k] [case C] [until f g] := prog` defines `name.tree` and proves `name.reads`, for the case `C` only if it is given. -/
syntax "#read_handler " ident num (&"op" num)? (&"case" ident)? (&"until" ident+)? " := " term : command

elab_rules : command
  | `(#read_handler $nm:ident $k:num $[op $o:num]? $[case $cs:ident]? $[until $stops:ident*]? := $p:term) => Command.liftTermElabM do
    let t0 ← IO.monoMsNow
    let stops := (← (stops.getD #[]).mapM fun s => realizeGlobalConstNoOverloadWithInfo s).toList
    let n := k.getNat
    let prog ← Term.elabTermEnsuringType p (← mkArrow (mkConst ``LeanSVM.Ptr) (mkApp (mkConst ``SolanaM) (mkConst ``Unit)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let prog ← instantiateMVars prog
    let kase ← cs.mapM fun k => do
      let k ← Term.elabTermEnsuringType k (mkApp (mkConst ``Case) (mkNatLit n))
      instantiateMVars k
    let me ← `(fun (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (hl : $(quote n) ≤ ms.length) =>
      fun (S : HandlerContract.StrictInput.Prefix $(quote n) c ms sg ix pid) (cpi : VerifyCpiHandler) => (inp c ms sg ix pid hl, S.slots.sPreCpi cpi))
    let me ← Term.elabTerm me none
    Term.synthesizeSyntheticMVarsNoPostponing
    lambdaTelescope (← instantiateMVars me) fun xs body => do
      let #[_, ms, _, ix, pid, hl, S, cpi] := xs | throwError "setup"
      let (_, #[_, _, x, pre]) := body.getAppFnArgs | throwError "setup"
      let go (hop : Option (Expr × Nat)) (own : Option (Expr × Expr)) : MetaM Unit := do
        let g ← givenCount S (← mkAppM ``HandlerContract.StrictInput.Prefix.bounds #[S]) ms n hl (← own.mapM fun (h, _) => return (← inferType h, h))
        let ctx ← rewriting g.counts
        let facts ← match own with | some (_, h) => givenFacts n x (← inferType h) h ctx | none => pure []
        let known := match hop with
          | some (h, k) => [(0, mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``UInt8) (mkRawNatLit k) (.app (mkConst ``UInt8.instOfNat) (mkRawNatLit k)), h)]
          | none => []
        let base := (xs.extract 0 5).push (← inferType hl).getAppArgs[2]! |>.push S |>.push hl |>.push cpi
        let env : Env := { base, cpi, S, hl, x, n, ms, ix, pid, pre, known, stops, simp := ctx, procs := #[← Simp.getSimprocs], count := g.lo, countH := g.loH }
        let h ← mkAppM ``At.start #[S, cpi, hl]
        let ws ← mkAppOptM ``List.nil #[← mkAppM ``Wr #[mkNatLit n]]
        let ((T, pf), st) ← (run { t := pre, ws, room := 4096, h, facts } (prog.beta #[mkConst ``ACC_MEM_LO])).run env |>.run {}
        let t1 ← IO.monoMsNow
        trace "read done"
        let name := (← getCurrNamespace) ++ nm.getId
        let treeN := name ++ `tree
        let T ← instantiateMVars T
        -- account addresses, in the arguments of a call, are the only thing that needs `S`
        let data := if T.containsFVar S.fvarId! then xs.extract 0 7 else xs.extract 0 6
        let v ← instantiateMVars (← mkLambdaFVars data T)
        if v.hasFVar || v.hasMVar then throwError "the tree depends on the proof"
        addDecl <| .defnDecl { name := treeN, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
        let hyps := xs ++ (match hop with | some (h, _) => #[h] | none => #[]) ++ (match own with | some (l, w) => #[l, w] | none => #[])
        let sim ← mkAppM ``Sim #[S, cpi, hl, mkApp (prog.beta #[mkConst ``ACC_MEM_LO]) pre, mkAppN (mkConst treeN) data]
        let pf ← instantiateMVars (← mkLambdaFVars hyps pf)
        let ty ← instantiateMVars (← mkForallFVars hyps sim)
        let sizeOf (e : Expr) : MetaM Nat := e.numObjs
        let sz ← sizeOf pf
        trace "tree ok"
        kernel (.thmDecl { name := name ++ `reads, levelParams := [], type := ty, value := pf })
        addDecl <| .thmDecl { name := name ++ `reads, levelParams := [], type := ty, value := pf }
        trace "reads ok"
        let no ← try refusals prog n (o.map (·.getNat)) kase name; pure "" catch e =>
          let why := toString ((← e.toMessageData.toString).take 300)
          -- for `step_from`, which cannot go on without the lemma
          addDecl <| .defnDecl { name := name ++ `accepts, levelParams := [], type := mkConst ``String, value := mkStrLit why, hints := .abbrev, safety := .safe }
          pure s!"; NO refusal lemma: {why}"
        let t2 ← IO.monoMsNow
        let said := m!"{name}: {st.leaves} paths, {st.steps} steps; read {t1 - t0} ms, Lean check {t2 - t1} ms; proof {sz} nodes, tree {← sizeOf v} nodes{no}"
        if no != "" || (← IO.getEnv "ANYLEAN_VERBOSE").isSome then logInfo said
      let withCase (k : Option Expr → Option Expr → MetaM Unit) : MetaM Unit := do
        let some K := kase | k none none
        withLocalDeclD `len (← mkAppM ``Case.lenOk #[K, ← mkAppM ``List.length #[ms]]) fun l => do
          withLocalDeclD `when (← mkAppM ``Case.When #[K, x]) fun w => k (some l) (some w)
      let go (hop : Option (Expr × Nat)) : MetaM Unit := withCase fun l w => go hop (do return (← l, ← w))
      match o with
      | none => go none
      | some o =>
        let k := o.getNat
        let ty ← mkEq (← mkAppM ``byteArrayRead #[ix, mkRawNatLit 0]) (mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``UInt8) (mkRawNatLit k) (.app (mkConst ``UInt8.instOfNat) (mkRawNatLit k)))
        withLocalDeclD `hop ty fun h => go (some (h, k))

/-- `#read_cover N op k := prog`: the smallest number of accounts up to `N` with which the operation can be read, or what stops the reader. -/
elab "#read_cover " most:num &"op" o:num " := " p:term : command => do
  for n in [1:most.getNat + 1] do
    let before ← get
    modify fun s => { s with messages := {} }
    let t0 ← IO.monoMsNow
    let said ← try
        Command.elabCommand (← `(#read_handler $(mkIdent (.mkSimple s!"cover{n}")) $(quote n) op $o := $p))
        ((← get).messages.toList.filter (·.severity == .error)).mapM fun m => m.data.toString
      catch e => pure [← e.toMessageData.toString]
    if let some w := said.head? then
      set before
      if (w.splitOn "beyond the given account count").length > 1 && n < most.getNat then continue
      logInfo m!"with {n} accounts: {w}"; return
    let all ← (← get).messages.toList.mapM fun m => m.data.toString
    set before
    match all.findSome? fun w => (w.splitOn "NO refusal lemma: ")[1]? with
    | some why => logInfo m!"READ with {n} accounts, but no rejection lemma: {why}"
    | none => logInfo m!"COVERED with {n} accounts, {((← IO.monoMsNow) - t0) / 1000} s"
    return
end Ripsolve.Any.Read
