import Percolator.Verify.Ripsolve.Step
/-! For the generator only; no generated file imports this. It turns the solver's numbers into a concrete transaction, checks them
there by running the tree and the statement in Lean's kernel, and says in the program's words what differs. -/
namespace Ripsolve.Any
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto Percolator.Audit
namespace Follow
open Lean Meta Elab Term Ripsolve.Any.Read

/-! ### Saying it in the program's words -/

/-- The definitions of the statement's own file, opened. -/
def openLocal (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (pre := fun e => do
    let e := e.headBeta
    if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
    if let .const c _ := e.getAppFn then if ((← getEnv).getModuleIdxFor? c).isNone then if let some e' ← unfoldDefinition? e then return .visit e'
    return .continue)
def short (n : Name) : Name := match n with | .str (.str _ a) b => .str (.mkSimple a) b | n => n
/-- An account field in the statement: (account, offset constant). -/
def fieldOf (d o : Expr) : MetaM (Option (Nat × Name)) := do
  let o := if o.isAppOf ``UInt64.toNat then o.appArg! else o
  let (.const c _, (``ChainAcct.data, #[a])) := (o, d.getAppFnArgs) | return none
  let (``Query.Inputs.acct, #[_, _, i]) := a.getAppFnArgs | return none
  return (← lit? (← mkAppM ``Fin.val #[i])).map (·, c)
/-- The offset constants that the statement uses, per account. -/
def fields (e : Expr) : MetaM (Array (Nat × Name)) := do
  let out ← IO.mkRef #[]
  Meta.forEachExpr (← openLocal e) fun e => do
    match e.getAppFnArgs with
    | (``put, #[_, i, o, _]) => if let some i ← lit? (← mkAppM ``Fin.val #[i]) then if let .const c _ := o then out.modify (·.push (i, c))
    | (_, #[d, o]) => if let some f ← fieldOf d o then out.modify (·.push f)
    | _ => pure ()
  out.get
/-- The name of offset `k` of account `i`: a constant with that value next to the ones that the statement uses for this account. -/
def fieldName (known : Array (Nat × Name)) (i k : Nat) (kind : String) : MetaM Name := do
  let mine := (known.filter (·.1 == i)).map (·.2)
  let is (c : Name) : MetaM Bool := do
    let some (.defnInfo d) := (← getEnv).find? c | return false
    return d.type.isConstOf ``UInt64 && (← lit? (.const c [])) == some k
  let acct := s!"acct{i}"
  for c in mine do if ← is c then return .mkSimple acct ++ short c
  let spaces := mine.map Name.getPrefix
  let near := (← getEnv).constants.fold (init := #[]) fun l c _ => if spaces.contains c.getPrefix && !c.isInternal then l.push c else l
  for c in near do if ← is c then return .mkSimple acct ++ short c
  return .mkSimple s!"{acct}[{kind} at {k}]"
/-- What a term reads, by name: `(name, term)`. -/
def readName (known : Array (Nat × Name)) (e : Expr) : MetaM (Option Name) := do
  let no (i : Expr) : MetaM (Option Nat) := do lit? (← mkAppM ``Fin.val #[i])
  let of (a : Expr) : MetaM (Option Nat) := do if let (``Query.Inputs.acct, #[_, _, i]) := a.getAppFnArgs then no i else return none
  let nm (i : Option Nat) (s : String) : Option Name := i.map fun i => .str (.mkSimple s!"acct{i}") s
  match e.getAppFnArgs with
  | (``Query.Inputs.key, #[_, _, i]) => return nm (← no i) "key"
  | (``Query.Inputs.signer, #[_, _, i]) => return nm (← no i) "signer"
  | (``Query.Inputs.writable, #[_, _, i]) => return nm (← no i) "writable"
  | (``Query.Inputs.pid, _) => return `programId
  | (``Chain.slot, _) => return `clock.slot
  | (``Chain.unixTimestamp, _) => return `clock.unixTimestamp
  | (``Chain.epoch, _) => return `clock.epoch
  | (``ChainAcct.owner, #[a]) => return nm (← of a) "owner"
  | (``ChainAcct.lamports, #[a]) => return nm (← of a) "lamports"
  | (``ByteArray.size, #[d]) =>
    if let (``ChainAcct.data, #[a]) := d.getAppFnArgs then return nm (← of a) "size"
    return if d.isAppOf ``Query.Inputs.ix || d.isFVar then some `ix.size else none
  | (f, #[d, o]) =>
    if !Follow.reads.contains f then return none
    let some k ← lit? o | return none
    let kind := match f with | ``byteArrayRead => "u8" | ``byteArrayReadU32 => "u32" | ``byteArrayReadU64 => "u64" | _ => "key"
    if let (``ChainAcct.data, #[a]) := d.getAppFnArgs then
      let some i ← of a | return none
      return some (← fieldName known i k kind)
    return if d.isAppOf ``Query.Inputs.ix || d.isFVar then some (.mkSimple s!"ix[{kind} at {k}]") else none
  | _ => return none
/-- `e` printed with those names, and what it reads. -/
def words (known : Array (Nat × Name)) (e : Expr) : MetaM (String × Array (Name × Expr)) := do
  let found ← IO.mkRef (#[] : Array (Name × Expr × Expr))
  let look (e : Expr) : MetaM (Option Expr) := do
    if e.hasLooseBVars then return none
    if let some (_, v, _) := (← found.get).find? (·.2.2 == e) then return some v
    let some n ← readName known e | return none
    let v := mkFVar (← mkFreshFVarId)
    found.modify (·.push (n, v, e)); return some v
  let go (e : Expr) : MetaM Expr := Core.transform e (pre := fun e => do match ← look e with | some v => return .done v | none => return .continue)
  let e' ← go (← instantiateMVars e)
  let _ ← go (← openLocal e)
  let mut lctx ← getLCtx
  for (n, v, t) in ← found.get do lctx := lctx.mkLocalDecl v.fvarId! n (← inferType t)
  let s ← withLCtx lctx {} do withOptions (fun o => o.setBool `pp.fullNames false) do return (← ppExpr e').pretty 300
  let s := s.replace "«" "" |>.replace "»" ""
  return (" ".intercalate ((s.replace "\n" " ").splitOn " " |>.filter (· ≠ "")), (← found.get).map fun (n, _, t) => (n, t))
/-- The handler's writes as `put`s. -/
def wordsOfWrites (known : Array (Nat × Name)) (ws : List Expr) : MetaM MessageData := do
  let ls ← ws.mapM fun w => do
    let #[_, i, o, v] := w.getAppArgs | return s!"{← ppExpr w}"
    let (some i, some o) := (← lit? (← mkAppM ``Fin.val #[i]), ← num o) | return s!"{← ppExpr w}"
    if o == LAM then return s!"(in Payments) the balance of account {i} := {(← words known v.appArg!).1}"
    if let (``List.replicate, #[_, m, _]) := v.getAppFnArgs then return s!"account {i}: {(← num m).getD 0} bytes from {o} on become zero"
    return s!"{← fieldName known i o "field"} := {(← words known (if v.isAppOf ``List.cons then v.getArg! 1 else v.appArg!)).1}"
  return m!"{"\n  ".intercalate ls}"

/-! ### A concrete transaction from the solver's numbers -/

/-- The first successful path for which `k` gives something. -/
partial def firstDone (T : Expr) (facts : List (Expr × Expr)) (k : List (Expr × Expr) → MetaM (Option α)) : MetaM (Option α) := do
  match T.getAppFnArgs with
  | (``ite, #[_, C, _, A, B]) =>
    let side (C A : Expr) := withLocalDeclD `h C fun h => firstDone A (facts ++ [(C, h)]) k
    match ← side C A with
    | some r => return some r
    | none => side (mkApp (Lean.mkConst ``Not) C) B
  | (``Res.done, _) => k facts
  | _ => return none

/-- The first successful path for which `k` gives something; `k` gets it as a leaf that claims `False`. `none_`: what to do if there is none. -/
def onPath {α : Type} (tree : Name) (k : Ctx → Leaf → TermElabM (Option α)) (none_ : TermElabM α) : TermElabM α := do
  let reads ← inferType (Lean.mkConst (tree.getPrefix ++ `reads))
  let ofCase := (reads.find? (·.isConstOf ``Case.lenOk)).isSome
  forallBoundedTelescope reads (some (if ofCase then 11 else 9)) fun ys _ => do
    let xs := ys.extract 0 6
    let hop := ys[8]!
    let #[c, ms, sg, ix, pid, hl] := xs | throwError "reach"
    let some n ← lit? ((← inferType hl).getAppArgs[2]!) | throwError "account count"
    withLocalDeclD `b (← mkAppM ``AgaveTxBounds #[c, ms, sg, ix]) fun b => do
    withLocalDeclD `pos (← mkAppM ``LT.lt #[mkNatLit 0, ← mkAppM ``ByteArray.size #[ix]]) fun pos => do
    withLocalDeclD `after (Lean.mkConst ``Chain) fun after => do
      let x ← setup c ms sg ix pid hl hop after n b
      let (x, own) ← if !ofCase then pure (x, []) else do
        let W ← inferType ys[10]!
        pure ({ x with most := ← caseCount (W.getArg! 1) }, ← openedParts W ys[10]!)
      let some T ← unfoldDefinition? (mkAppN (Lean.mkConst tree) xs) | throwError "tree"
      let ns ← IO.mkRef {}
      let run ← (controlAt MetaM fun back => do
        let r ← firstDone T [(← inferType pos, pos), (← inferType hop, hop)] fun facts => do
          let .inl l ← leaf x ns (facts ++ own) (Lean.mkConst ``False) | return none
          back (k x l)
        match r with | some r => pure r | none => back none_)
      return run

partial def conj (P : Expr) : List Expr := match P.getAppFnArgs with
  | (``And, #[a, b]) => conj a ++ conj b
  | _ => [P]

/-- Lean text of the chain, the program id, the account list, the signers and the instruction. -/
structure State where
  c : String
  pid : String
  ms : String
  sg : String
  ix : String
def State.args (s : State) : String := s!"{s.c},\n    {s.pid}, {s.ms}, {s.sg},\n    {s.ix}"

/-- Numbers as the model says; keys are equal exactly where the path or the model says so. -/
def stateWith (addresses : Array (Expr × String)) (x : Ctx) (names : Names) (path : List Expr) (model : Name → Nat) : MetaM State := do
  let n := x.n
  let mut size := Array.replicate n 0
  let mut fields : Array (Array (Nat × String)) := Array.replicate n #[]
  let mut args : Array (Nat × String) := #[]
  let mut ixSize := 1
  let mut slot := 0
  let mut lamports := Array.replicate n 1
  let mut clock : Array String := #[]
  let mut writable := Array.replicate n false
  let mut signer := Array.replicate n false
  let dataOf (d : Expr) : MetaM (Option Nat) := do if let (``ChainAcct.data, #[a]) := d.getAppFnArgs then acctNo x a else return none
  for (e, _, nme, _) in names.vals do
    let v := model nme
    let e := if e.isAppOf ``UInt32.toNat || e.isAppOf ``UInt64.ofNat then e.appArg! else e
    match e.getAppFnArgs with
    | (``Chain.slot, _) => slot := v
    | (``ChainAcct.lamports, #[a]) => if let some i ← acctNo x a then lamports := lamports.set! i v
    | (``Chain.unixTimestamp, _) | (``Chain.epoch, _) => if v != 0 then clock := clock.push s!"{e.getAppFn.constName!.getString!} := {v}"
    | (``ByteArray.size, #[b]) => if b == x.ix then ixSize := max v ixSize else if let some i ← dataOf b then size := size.modify i (max v)
    | (``metaIsWritable, #[_, k]) => if let some i := x.keys.idxOf? k then writable := writable.set! i (v == 1)
    | (f, #[d, o]) =>
      if reads.contains f then if let some o ← lit? o then
        let b := match f with | ``byteArrayRead => s!"[{v}]" | ``byteArrayReadU32 => s!"u32ToLeBytes {v}" | _ => s!"u64ToLeBytes {v}"
        if d == x.ix then args := args.push (o, b) else if let some i ← dataOf d then fields := fields.modify i (·.push (o, b))
    | _ => pure ()
  -- classes of equal keys
  let mut classes : Array (Array Expr) := (x.keys.push x.pid).map (#[·])
  for P in path.flatMap conj ++ names.props.toList.filterMap fun (P, _, nme) => if model nme == 1 then some P else none do
    match P.getAppFnArgs with
    | (``Membership.mem, #[_, _, _, _, k]) => if let some i := x.keys.idxOf? k then signer := signer.set! i true
    | (``Eq, #[t, a, b]) =>
      if t.isConstOf ``Pubkey then
        let mine := classes.filter fun c => c.contains a || c.contains b
        classes := (classes.filter fun c => !(c.contains a || c.contains b)).push (mine.foldl (· ++ ·) #[a, b])
    | _ => pure ()
  let mut owner := Array.replicate n "person 200"
  let mut key := Array.replicate n ""
  let mut pid := ""
  for c in classes, j in [0:classes.size] do
    let who ← if let some a := c.findSome? fun e => (addresses.find? (·.1 == e)).map (·.2) then pure a else match c.find? (!·.hasFVar), c.findSome? x.keys.idxOf? with
      | some k, _ => pure s!"{← ppExpr k}"
      | _, some i => pure s!"person {i + 1}"
      | _, _ => pure (if c.contains x.pid then "person 100" else s!"person {201 + j}")
    for e in c do
      if e == x.pid then pid := who
      if let some i := x.keys.idxOf? e then key := key.set! i who
      match e.getAppFnArgs with
      | (``ChainAcct.owner, #[a]) => if let some i ← acctNo x a then owner := owner.set! i who
      | (``byteArrayReadPubkey, #[d, o]) => if let (some i, some o) := (← dataOf d, ← lit? o) then fields := fields.modify i (·.push (o, s!"keyBytes ({who})"))
      | _ => pure ()
  let list (l : Array (Nat × String)) := ", ".intercalate (l.map fun (o, b) => s!"({o}, {b})").toList
  let each (f : Nat → Option String) := (List.range n).filterMap f
  return {
    c := (if clock.isEmpty then "" else "{ ") ++ s!"world {slot} [\n      " ++ ",\n      ".intercalate (each fun i => some s!"\{ key := {key[i]!}, owner := {owner[i]!}, lamports := {lamports[i]!}, data := bytesOf {size[i]!} [{list fields[i]!}] }") ++ "]" ++ (if clock.isEmpty then "" else " with " ++ ", ".intercalate clock.toList ++ " }")
    pid := pid
    -- accounts after the first `n`, where a case asks for more
    ms := "[" ++ ", ".intercalate ((each fun i => some s!"⟨{key[i]!}, {writable[i]!}⟩") ++ (List.range (x.most - n)).map fun i => s!"⟨person {n + i + 1}, false⟩") ++ "]"
    sg := "[" ++ ", ".intercalate (each fun i => if signer[i]! then some key[i]! else none) ++ "]"
    ix := s!"bytesOf {ixSize} [{list args}]" }

def text (e : String) (type : Expr) : TermElabM Expr := do
  let .ok s := Parser.runParserCategory (← getEnv) `term e | throwError "text {e}"
  let r ← elabTermEnsuringType s type
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars r

/-- The state as Lean terms, in the order chain, accounts, signers, instruction, program id, number of accounts; and an expression at that state. -/
def terms (x : Ctx) (s : State) : TermElabM (Array Expr) := do
  let ms ← text s.ms (← inferType x.ms)
  let hl ← mkExpectedTypeHint (mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkNatLit x.n) (← mkAppM ``List.length #[ms]) rflTrue) (← mkAppM ``LE.le #[mkNatLit x.n, ← mkAppM ``List.length #[ms]])
  return #[← text s.c (Lean.mkConst ``Chain), ms, ← text s.sg (← inferType x.sg), ← text s.ix (Lean.mkConst ``ByteArray), ← text s.pid (Lean.mkConst ``Pubkey), hl]
def Ctx.at (x : Ctx) (real : Array Expr) (e : Expr) : Expr := e.replaceFVars #[x.c, x.ms, x.sg, x.ix, x.pid, x.hl] real

unsafe def runFoundUnsafe (e : Expr) : MetaM (Option (List UInt8 × UInt8)) := do evalExpr (Option (List UInt8 × UInt8)) (← inferType e) e
/-- Runs the search for a program address. Only to choose a state: the kernel computes it again. -/
@[implemented_by runFoundUnsafe] opaque runFound (e : Expr) : MetaM (Option (List UInt8 × UInt8))

/-- An account that must be at a program address gets the real one. Its seeds can hold other such addresses, so this is repeated. -/
def state (x : Ctx) (names : Names) (path : List Expr) (model : Name → Nat) : TermElabM State := do
  let found ← IO.mkRef (#[] : Array Expr)
  for P in path ++ names.props.toList.map (·.1) do
    P.forEach fun e => do if e.isAppOfArity ``pdaKey 2 && !e.hasLooseBVars then found.modify fun a => if a.contains e then a else a.push e
  let mut real := #[]
  let mut s ← stateWith real x names path model
  for _ in [0:4] do
    let ts ← terms x s
    let next ← (← found.get).mapM fun e => do
      let key ← match ← runFound (mkAppN (Lean.mkConst ``pda) ((e.getAppArgs).map (x.at ts))) with
        | some (bytes, _) => let k := bytesToPubkey bytes; pure s!"⟨{k.w0}, {k.w1}, {k.w2}, {k.w3}⟩"
        | none => pure "person 300"
      return (e, key)
    if next == real then break
    real := next
    s ← stateWith real x names path model
  return s

def modelOf (xs : Array (TSyntax `ident)) (vs : Array (TSyntax `num)) : Name → Nat :=
  let l := (xs.zip vs).map fun (x, v) => (x.getId, v.getNat)
  fun n => (l.find? (·.1 == n)).elim 0 (·.2)

/-! ### Why a statement is false -/

def compute (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))
def truth (P : Expr) (inst : Option Expr := none) : MetaM Bool := do
  let value (e : Expr) : MetaM Expr := do
    -- program addresses are looked up, not searched by the kernel for each condition
    let e ← Meta.transform (← instantiateMVars e) (pre := fun e => do
      if (e.isAppOfArity ``pdaKey 2 || e.isAppOfArity ``pdaBump 2) && !e.hasLooseBVars then if let some e' ← unfoldDefinition? e then return .visit e'
      if e.isAppOfArity ``pda 2 && !e.hasLooseBVars then return .done (toExpr (← runFound e))
      return .continue)
    return e
  let d ← value (← match inst with | some i => pure i | none => do synthInstance (.app (Lean.mkConst ``Decidable) (← instantiateMVars P)))
  let P ← value P
  let b ← compute (mkApp2 (Lean.mkConst ``Decidable.decide) P d)
  if b.isConstOf ``Bool.true then return true
  if b.isConstOf ``Bool.false then return false
  throwError "cannot compute{indentExpr P}"
partial def holds (P : Expr) : MetaM Bool := do
  if let .forallE _ a b _ := P then if !b.hasLooseBVars then return !(← holds a) || (← holds b)
  match P.getAppFnArgs with
  | (``And, #[a, b]) => return (← holds a) && (← holds b)
  | (``Or, #[a, b]) => return (← holds a) || (← holds b)
  | (``Not, #[a]) => return !(← holds a)
  | _ => truth P
/-- A leaf's statement with the solver's numbers. -/
def valued (l : Leaf) (model : Name → Nat) : Expr :=
  let at_ := (l.names.vals.map fun (_, v, n, t) => (v, if t.isConstOf ``Nat then mkNatLit (model n) else if t.isConstOf ``UInt64 then u64 (model n)
      else if t.isConstOf ``UInt8 then toExpr (UInt8.ofNat (model n)) else toExpr (model n == 1))) ++ l.names.props.map fun (_, v, n) => (v, toExpr (model n == 1))
  l.stmt.replace fun e => (at_.find? (·.1 == e)).map (·.2)

/-- The claim that none of the first 8 successful paths can be taken. -/
elab "reach_from " nm:ident t:term:max : term => do
  let leaves : IO.Ref (Array (Leaf × Expr)) ← IO.mkRef #[]
  onPath (← realizeGlobalConstNoOverload (mkIdent (nm.getId ++ `tree))) (fun _ l => do
    let _ ← hole leaves l
    if (← leaves.get).size < 8 then return none
    solveAll (← leaves.get) t; return some ()) do solveAll (← leaves.get) t
  return Lean.mkConst ``True.intro

/-- Prints the proof of `Can`: a state in which a successful path of the tree is taken. -/
elab "#state " nm:ident "[" xs:(ident " = " num),* "]" : command => Command.liftTermElabM do
  let model := modelOf (xs.getElems.map (⟨·.raw[0]⟩)) (xs.getElems.map (⟨·.raw[2]⟩))
  let s ← onPath (← realizeGlobalConstNoOverload (mkIdent (nm.getId ++ `tree))) (fun x l => do
    if ← holds (valued l model) then return none
    some <$> state x l.names l.path model) (throwError "the solver's numbers fit no successful path")
  logInfo m!"STATE\n  ⟨{s.args},\n    by decide, ⟨by unfold AgaveTxBounds; decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by check_enabled⟩"

/-- The conjuncts of `P`, definitions of the statement opened only to find them. -/
partial def parts (P : Expr) : MetaM (List Expr) := do
  let P := P.headBeta
  if let .letE _ _ v b _ := P then return ← parts (b.instantiate1 v)
  match P.getAppFnArgs with
  | (``And, #[a, b]) => return (← parts a) ++ (← parts b)
  | _ =>
    let mut Q := P
    repeat
      if let .letE _ _ v b _ := Q then Q := b.instantiate1 v; continue
      if Q.isAppOf ``And then return ← parts Q
      let .const c _ := Q.getAppFn | break
      if ((← getEnv).getModuleIdxFor? c).isSome then break
      let some Q' ← unfoldDefinition? Q | break
      Q := Q'.headBeta
    return [P]
/-- The part of `P` that makes it true (or false) here, with each choice between numbers replaced by the branch taken. -/
partial def focus (now : Expr → Expr) (P : Expr) (want : Bool) : MetaM Expr := do
  let ev (P : Expr) : MetaM Bool := do truth (← Flat.openAll {} (now P))
  match P.getAppFnArgs with
  | (``And, #[a, b]) => if want then return P else if ← ev a then focus now b want else focus now a want
  | (``Or, #[a, b]) => if !want then return P else if ← ev a then focus now a want else focus now b want
  | _ =>
    Meta.transform P (pre := fun e => do
      if e.hasLooseBVars then return .continue
      let (``ite, #[_, C, _, a, b]) := e.getAppFnArgs | return .continue
      return .visit (if ← ev C then a else b))

elab "why_from " nm:ident "[" xs:(ident " = " num),* "]" : term <= expected => do
    let model := modelOf (xs.getElems.map (⟨·.raw[0]⟩)) (xs.getElems.map (⟨·.raw[2]⟩))
    stepWith nm expected fun zs x T En W P leaves => do
    for (l, _) in leaves do
      if ← holds (valued l model) then continue
      let s ← state x l.names l.path model
      let real ← terms x s
      let now := x.at real
      let known := (← fields En) ++ (← fields W)
      let who (k : Expr) : MetaM String := do
        for a in x.keys, i in [0:x.n] do if ← truth (← mkEq (now k) (now a)) then return s!"the key of account {i}"
        if ← truth (← mkEq (now k) (now x.pid)) then return "this program's id"
        return "another key"
      let number (e : Expr) : MetaM String := do
        let t ← whnfR (← inferType e)
        if t.isConstOf ``Pubkey then return ← who e
        let e := now e
        if t.isConstOf ``Bool then return if ← truth (← mkEq e (Lean.mkConst ``Bool.true)) then "true" else "false"
        let r ← compute (if t.isConstOf ``Nat then e else .app (Lean.mkConst (t.constName! ++ `toNat)) e)
        return (r.rawNatLit?.map toString).getD (if r.isConstOf ``Nat.zero then "0" else "?")
      let values (l : Array (Name × Expr)) : MetaM String := do
        let mut out : Array String := #[]
        for (n, e) in l do
          let v := s!"{n.toString false} = {← number e}"
          if !out.contains v && out.size < 6 then out := out.push v
        return if out.isEmpty then "" else "\n  here: " ++ ", ".intercalate out.toList
      let sides (P : Expr) : MetaM String := do
        let P := if P.isAppOf ``Not then P.appArg! else P
        let some (a, r, b) := (match P.getAppFnArgs with
          | (``LE.le, #[_, _, a, b]) => some (a, "≤", b) | (``LT.lt, #[_, _, a, b]) => some (a, "<", b) | (``Eq, #[_, a, b]) => some (a, "=", b) | _ => none) | return ""
        if (← readName known a).isSome && (!b.hasFVar || (← readName known b).isSome) then return ""
        return s!"\n  in numbers: {← number a} {r} {← number b}"
      -- the statement, and the path of the op
      let mut broken := none
      for P in ← parts En do
        if broken.isNone then if !(← truth (← Flat.openAll {} (now P))) then broken := some P
      let mut t := T
      let mut last := none
      repeat
        let (``ite, #[_, C, i, A, B]) := t.getAppFnArgs | break
        let b ← truth (now C) (now i)
        last := some (C, b)
        t := if b then A else B
      match t.getAppFnArgs, broken with
      | (``Res.err, #[_, e]), none =>
        let some (C, b) := last | throwError "WHY the op always stops with {← ppExpr e}"
        let C ← focus now C b
        let (c, vals) ← words known C
        let sides ← sides C
        throwError "WHY the op REJECTS this state, but Enabled holds.\n  {if b then "the handler stops if" else "the handler requires"}: {c}\n  error: {← ppExpr e}{sides}{← values vals}"
      | (``Res.done, _), some P =>
        let P ← focus now P false
        let (p, vals) ← words known P
        let sides ← sides P
        throwError "WHY the op ACCEPTS this state, but Enabled is false.\n  Enabled asks: {p}{sides}{← values vals}"
      | (``Res.done, #[_, ws]), none =>
        let some all := items ws | throwError "writes"
        let mine ← all.filterM fun a => return (← num (a.getArg! 2)) != some LAM
        let some pays ← itemsOf (← openLocal P) | throwError "payments"
        let some spec ← itemsOf (← openLocal W) | throwError "writes"
        let inputs ← mkAppOptM ``inp (#[none] ++ (zs.extract 0 6).map some)
        for a in mine.reverse, b in spec do
          let #[_, i, o, v] := a.getAppArgs | throwError "write"
          let w := (← whnf b).getAppArgs[3]!
          let of (v : Expr) : Expr := if v.isAppOf ``List.cons then v.getArg! 1 else v.appArg!
          let (p, q) := (← number (of v), ← number (of w))
          if p != q then
            let some i ← lit? (← mkAppM ``Fin.val #[i]) | throwError "account"
            let (a, b) := ((← words known (of v)).2, (← words known (of w)).2)
            let once (a b : Array (Name × Expr)) := a.filter fun x => !b.any (·.1 == x.1)
            let vals := once a b ++ once b a ++ a
            let iF ← mkAppM ``Fin.ofNat #[mkNatLit x.n, mkNatLit i]
            let (left, _) ← balance (← mkAppM ``ChainAcct.lamports #[← mkAppM ``Query.Inputs.acct #[inputs, iF]]) iF i ws
            if (← number left) == "0" then
              throwError "WHY GAP not judged: Effect lists another value than the op writes at {← fieldName known i ((← num o).getD 0) "field"}, but the op closes this account, so the statement may still be true. Give the value that the op writes.\n  the op writes: {p}\n  Effect says: {q}"
            throwError "WHY the op ACCEPTS, but Effect differs at {← fieldName known i ((← num o).getD 0) "field"}.\n  the op writes: {p}\n  Effect says: {q}{← values vals}"
        for k in [0:x.n] do
          let i ← mkAppM ``Fin.ofNat #[mkNatLit x.n, mkNatLit k]
          let l ← mkAppM ``ChainAcct.lamports #[← mkAppM ``Query.Inputs.acct #[inputs, i]]
          let (has, _) ← balance l i k ws
          let says ← payments l k pays
          let (p, q) := (← number has, ← number says)
          if p != q then throwError "WHY the op ACCEPTS, but Payments leave another balance for account {k}.\n  the op leaves: {p}\n  Payments leave: {q}{← values ((← words known has).2 ++ (← words known says).2)}"
      | _, _ => pure ()
      throwError "WHY GAP the solver's counterexample does not hold on a concrete transaction, so this is not evidence against the statement.\n  it takes these as independent: {", ".intercalate (l.names.props.map fun (_, _, n) => n.toString).toList}"
    throwError "WHY GAP no path of the tree is broken by the solver's numbers"

partial def eachDone (T : Expr) (k : Expr → MetaM Unit) : MetaM Unit := do
  match T.getAppFnArgs with
  | (``ite, #[_, _, _, A, B]) => eachDone A k; eachDone B k
  | (``Res.done, #[_, ws]) => k ws
  | _ => pure ()
/-- What the handler writes on each successful path, by field name. -/
elab "#writes " nm:ident en:ident ef:ident : command => Command.liftTermElabM do
  let tree ← realizeGlobalConstNoOverload (mkIdent (nm.getId ++ `tree))
  let known := (← fields (Lean.mkConst (← realizeGlobalConstNoOverload en))) ++ (← fields (Lean.mkConst (← realizeGlobalConstNoOverload ef)))
  lambdaTelescope (← getConstInfo tree).value! fun _ T => do
    let out ← IO.mkRef (#[] : Array String)
    eachDone T fun ws => do
      let some l := items ws | return
      let s ← (← wordsOfWrites known l.reverse).toString
      if !(← out.get).contains s then out.modify (·.push s)
    logInfo m!"WHY not judged: Effect must list the fields that the handler writes, in its order:\n  {"\n or, on another path:\n  ".intercalate (← out.get).toList}"
end Follow
end Ripsolve.Any
