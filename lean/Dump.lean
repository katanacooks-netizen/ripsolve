/-
Rule dump: walks the ELABORATED term of a `VerifiedHandlerEv` (specs / read / compute / fields / event) and prints the
rule as JSON. No source text is parsed. Anything not listed here stops the dump with an error; nothing is skipped.

  lean --run lean/Dump.lean MODULE HANDLER      (LEAN_PATH=lean-lib)

Values are 64-bit. Expressions: ["num",n] ["word",i,off] ["byte",i,off] ["tag",i,off] ["size",i] ["writable",i]
["signer",i] ["ours",i] ["arg",off] ["ixLen"] ["slot"] [op,a,b] ["not",a] ["bnot",a] ["ite",c,a,b] ["key",i,k] (word k of
the key of account i) ["var",name] ["mulDiv",a,b,d] ["mulDivCeil",a,b,d] ["addFits",a,b] ["mulFits",a,b]
["mulDivFits",a,b,d] ["mulDivCeilFits",a,b,d]. "requires" is a list in program order; an entry may instead name a value: {"let","value"}.
-/
import Lean
open Lean Meta

abbrev Env := List (FVarId × Json)
def j (o : String) (xs : List Json) : Json := .arr (Json.str o :: xs).toArray
def bad {α} (what : String) (e : Expr) : MetaM α := do throwError "UNSUPPORTED {what}: {← ppExpr e}"

/-- A closed term's value as a number, by the kernel's own evaluation. -/
def num? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  let n ← match (← whnf (← inferType e)) with
    | .const ``UInt64 _ => mkAppM ``UInt64.toNat #[e]
    | .const ``UInt32 _ => mkAppM ``UInt32.toNat #[e]
    | .const ``UInt8 _ => mkAppM ``UInt8.toNat #[e]
    | .const ``Nat _ => pure e
    | t => if t.isAppOf ``Fin then mkAppM ``Fin.val #[e] else return none
  return (← withTransparency .all (whnf n)).rawNatLit? <|> (← withTransparency .all (reduceNat? n)).bind (·.rawNatLit?)
def num (e : Expr) : MetaM Json := do match ← num? e with | some n => pure (toJson n) | none => bad "constant" e

partial def ex (env : Env) (e : Expr) : MetaM Json := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  if let .fvar f := e then match env.lookup f with | some v => return v | none => bad "variable" e
  if let .letE _ _ v b _ := e then return ← ex env (b.instantiate1 v)
  if let some n ← num? e then return j "num" [toJson n]
  let u64 (t : Expr) : MetaM Unit := do
    unless (← whnf t).isConstOf ``UInt64 do bad "arithmetic width" e
  let cmp (t : Expr) : MetaM Unit := do
    let t ← whnf t
    unless [``UInt64, ``UInt32, ``UInt8, ``Bool].any t.isConstOf do bad "comparison width" e
  match e.getAppFnArgs with
  | (``Bool.true, _) | (``True, _) => return j "num" [1]
  | (``Bool.false, _) | (``False, _) => return j "num" [0]
  | (``HAdd.hAdd, #[t, _, _, _, a, b]) => u64 t; return j "+" [← ex env a, ← ex env b]
  | (``HSub.hSub, #[t, _, _, _, a, b]) => u64 t; return j "-" [← ex env a, ← ex env b]
  | (``HMul.hMul, #[t, _, _, _, a, b]) => u64 t; return j "*" [← ex env a, ← ex env b]
  | (``HDiv.hDiv, #[t, _, _, _, a, b]) => u64 t; return j "//" [← ex env a, ← ex env b]
  | (``HAnd.hAnd, #[t, _, _, _, a, b]) => u64 t; return j "&" [← ex env a, ← ex env b]
  | (``HOr.hOr, #[t, _, _, _, a, b]) => u64 t; return j "|" [← ex env a, ← ex env b]
  | (``HShiftLeft.hShiftLeft, #[t, _, _, _, a, b]) => u64 t; return j "<<" [← ex env a, ← ex env b]
  | (``HShiftRight.hShiftRight, #[t, _, _, _, a, b]) => u64 t; return j ">>" [← ex env a, ← ex env b]
  | (``Complement.complement, #[t, _, a]) => u64 t; return j "bnot" [← ex env a]
  | (``UInt8.toUInt64, #[a]) | (``UInt32.toUInt64, #[a]) => ex env a
  | (``UInt64.toUInt8, #[a]) => return j "&" [← ex env a, j "num" [255]]
  | (``BEq.beq, #[t, _, a, b]) | (``Eq, #[t, a, b]) => cmp t; return j "==" [← ex env a, ← ex env b]
  | (``bne, #[t, _, a, b]) | (``Ne, #[t, a, b]) => cmp t; return j "not" [j "==" [← ex env a, ← ex env b]]
  | (``LE.le, #[t, _, a, b]) | (``GE.ge, #[t, _, b, a]) => cmp t; return j "<=" [← ex env a, ← ex env b]
  | (``LT.lt, #[t, _, a, b]) | (``GT.gt, #[t, _, b, a]) => cmp t; return j "<" [← ex env a, ← ex env b]
  | (``and, #[a, b]) | (``And, #[a, b]) => return j "and" [← ex env a, ← ex env b]
  | (``or, #[a, b]) | (``Or, #[a, b]) => return j "or" [← ex env a, ← ex env b]
  | (``not, #[a]) | (``Not, #[a]) => return j "not" [← ex env a]
  | (``Decidable.decide, #[p, _]) => ex env p
  | (``ite, #[t, c, _, a, b]) => cmp t; return j "ite" [← ex env c, ← ex env a, ← ex env b]
  | _ =>
    -- a definition of the program itself is opened; a library name we do not know is refused
    let .const n _ := e.getAppFn | bad "expression" e
    if (`LeanSVM).isPrefixOf n || !(`Percolator).isPrefixOf n then bad "expression" e
    let some e' ← unfoldDefinition? e | bad "expression" e
    ex env e'

abbrev Reqs := Array Json
def req (from_ : String) (c : Json) (err : Expr) : MetaM Json := do return Json.mkObj [("cond", c), ("err", ← num err), ("from", from_)]

/-- Run a do-block (Query or Scalar) symbolically; `k` gets the environment, the checks so far and the result term. -/
partial def go {α : Type} (env : Env) (rs : Reqs) (e : Expr) (k : Env → Reqs → Expr → MetaM α) : MetaM α := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let leaf (n : Name) (t : Name) (v : Json) : MetaM α :=
    withLocalDeclD n (mkConst t) fun x => k ((x.fvarId!, v) :: env) rs x
  match e.getAppFnArgs with
  | (``Bind.bind, #[_, _, _, _, q, f]) => go env rs q fun env rs r => go env rs (f.beta #[r]) k
  | (``Pure.pure, #[_, _, _, r]) | (`LeanSVM.Verify.Query.pure, #[_, _, _, r]) | (`LeanSVM.Verify.Query.Scalar.pure, #[_, r]) => k env rs r
  | (`LeanSVM.Verify.Query.same, #[_, _, a, b]) =>
    let key (e : Expr) (o : Nat) : MetaM Json := do
      match (← whnf e).getAppFnArgs with
      | (`LeanSVM.Verify.Query.Key.account, #[_, i]) => return j "key" [← num i, toJson o]
      | (`LeanSVM.Verify.Query.Key.field, #[_, i, off]) => match ← num? off with
        | some n => return j "word" [← num i, toJson (n + 8 * o)] | none => bad "key" e
      | _ => bad "key" e
    let eq (o : Nat) : MetaM Json := return j "==" [← key a o, ← key b o]
    leaf `same ``Bool (j "and" [j "and" [← eq 0, ← eq 1], j "and" [← eq 2, ← eq 3]])
  | (`LeanSVM.Verify.Query.arg, #[_, _, o, _]) => leaf `a ``UInt64 (j "arg" [← num o])
  | (`LeanSVM.Verify.DslBranch.condScalar, #[t, c, a, b]) =>
    let c ← ex env c
    let unit := (← whnf t).isConstOf ``Unit || (← whnf t).isConstOf ``PUnit
    let side (e : Expr) : MetaM (Reqs × Json) := go env #[] e fun env rs r => do return (rs, ← if unit then pure .null else ex env r)
    let (ra, va) ← side a
    let (rb, vb) ← side b
    let under (neg : Bool) (r : Json) : Json := match r.getObjVal? "cond" with
      | .ok q => r.setObjVal! "cond" (j "or" [if neg then c else j "not" [c], q])
      | .error _ => r
    let rs := rs ++ ra.map (under false) ++ rb.map (under true)
    if unit then k env rs (mkConst ``Unit.unit)
    else withLocalDeclD `v (mkConst ``UInt64) fun x => k ((x.fvarId!, j "ite" [c, va, vb]) :: env) rs x
  | (`LeanSVM.Verify.Query.Scalar.add, #[a, b]) => arith env rs "addFits" "+" #[a, b] (toJson "overflow") k
  | (`LeanSVM.Verify.DslArith.checkedMul, #[a, b, er]) => arith env rs "mulFits" "*" #[a, b] (← num er) k
  | (`LeanSVM.Verify.Query.Scalar.mulDiv, #[a, b, d]) => arith env rs "mulDivFits" "mulDiv" #[a, b, d] (toJson "overflow") k
  | (`LeanSVM.Verify.DslArith.mulDivCeil, #[a, b, d]) => arith env rs "mulDivCeilFits" "mulDivCeil" #[a, b, d] (toJson "overflow") k
  | (`LeanSVM.Verify.Query.Scalar.sub, #[a, b]) =>
    let (a, b) := (← ex env a, ← ex env b)
    let r := Json.mkObj [("cond", j "<=" [b, a]), ("err", "overflow"), ("from", "compute")]
    withLocalDeclD `v (mkConst ``UInt64) fun x => k ((x.fvarId!, j "-" [a, b]) :: env) (rs.push r) x
  | (`LeanSVM.Verify.Query.check, #[_, _, b, err]) | (`LeanSVM.Verify.Query.Scalar.require, #[b, err]) =>
    let r ← req (if e.isAppOf `LeanSVM.Verify.Query.check then "read" else "compute") (← ex env b) err
    k env (rs.push r) (mkConst ``Unit.unit)
  | (`LeanSVM.Verify.Query.size, #[_, _, i]) => leaf `sz ``UInt64 (j "size" [← num i])
  | (`LeanSVM.Verify.Query.word, #[_, _, i, o]) => leaf `w ``UInt64 (j "word" [← num i, ← num o])
  | (`LeanSVM.Verify.Query.byte, #[_, _, i, o]) => leaf `b ``UInt8 (j "byte" [← num i, ← num o])
  | (`LeanSVM.Verify.Query.tag, #[_, _, i, o]) => leaf `t ``UInt32 (j "tag" [← num i, ← num o])
  | (`LeanSVM.Verify.Query.writable, #[_, _, i]) => leaf `wr ``Bool (j "writable" [← num i])
  | (`LeanSVM.Verify.Query.signer, #[_, _, i]) => leaf `sg ``Bool (j "signer" [← num i])
  | (`LeanSVM.Verify.Query.ixLen, _) => leaf `n ``UInt64 (j "ixLen" [])
  | (`LeanSVM.Verify.Query.argAt, #[_, _, o]) => leaf `a ``UInt64 (j "arg" [← num o])
  | _ =>
    if let .letE n t v b _ := e then
      if let .const t' _ ← whnf t then if (t' == ``UInt64 || t' == ``Bool) && (← num? v).isNone then
        let v ← ex env v
        let nm := s!"{n.eraseMacroScopes}_{rs.size}"
        return ← withLocalDeclD n t fun x =>
          go ((x.fvarId!, j "var" [nm]) :: env) (rs.push (Json.mkObj [("let", nm), ("value", v)])) (b.instantiate1 x) k
      return ← go env rs (b.instantiate1 v) k
    -- a `match` on a tuple that is already known
    match ← reduceMatcher? e with
    | .reduced e => go env rs e k
    | _ =>
      let .const n _ := e.getAppFn | bad "statement" e
      if (`LeanSVM).isPrefixOf n || !(`Percolator).isPrefixOf n then bad "statement" e
      let some e' ← unfoldDefinition? e | bad "statement" e
      go env rs e' k
where
  /-- Checked arithmetic: a requirement that it fits, then the value. -/
  arith (env : Env) (rs : Reqs) (fits op : String) (xs : Array Expr) (err : Json) (k : Env → Reqs → Expr → MetaM α) : MetaM α := do
    let xs ← xs.toList.mapM (ex env)
    let r := Json.mkObj [("cond", j fits xs), ("err", err), ("from", "compute")]
    withLocalDeclD `v (mkConst ``UInt64) fun x => k ((x.fvarId!, j op xs) :: env) (rs.push r) x

def list (e : Expr) : MetaM (List Expr) := do
  match (← whnf e).listLit? with
  | some (_, xs) => pure xs
  | none =>
    let rec go (e : Expr) (n : Nat) : MetaM (List Expr) := do
      match n, (← whnf e).getAppFnArgs with
      | _, (``List.nil, _) => pure []
      | n + 1, (``List.cons, #[_, a, b]) => return a :: (← go b n)
      | _, _ => bad "list" e
    go e 64

/-- Structure instance -> its fields, by name. -/
def fields (e : Expr) (s : Name) : MetaM (Name → MetaM Expr) := do
  let e ← whnf e
  let c := getStructureCtor (← getEnv) s
  let fs := getStructureFields (← getEnv) s
  let args := e.getAppArgs[c.numParams:].toArray
  unless fs.size == args.size do bad "structure" e
  return fun f => match fs.idxOf? f with | some i => pure args[i]! | none => throwError "{s}.{f} is not there"

/-- The checks of one AccountSpec, in the order `AccountSpec.check` runs them. -/
def spec (p : Expr) : MetaM (Reqs × Json) := do
  let (``Prod.mk, #[_, _, i, s]) := (← whnf p).getAppFnArgs | bad "spec" p
  let i ← num i
  let nm := match s.getAppFn with | .const n _ => n.toString | _ => "?"
  let f ← fields s `LeanSVM.Verify.VerifiedHandler.AccountSpec
  let known := [`writable, `signer, `owner, `minSize, `magic, `tag, `errWritable, `errSigner, `errOwner, `errSize, `errMagic, `errTag]
  unless (getStructureFields (← getEnv) `LeanSVM.Verify.VerifiedHandler.AccountSpec).toList == known do
    throwError "UNSUPPORTED: AccountSpec has other fields than this dump knows"
  let mut rs := #[]
  let flag (e : Expr) : MetaM Bool := do
    match (← whnf e).constName? with | some ``Bool.true => pure true | some ``Bool.false => pure false | _ => bad "flag" e
  if ← flag (← f `writable) then rs := rs.push (← req "spec" (j "writable" [i]) (← f `errWritable))
  if ← flag (← f `signer) then rs := rs.push (← req "spec" (j "signer" [i]) (← f `errSigner))
  match (← whnf (← f `owner)).getAppFnArgs with
  | (`LeanSVM.Verify.VerifiedHandler.OwnerReq.any, _) => pure ()
  | (`LeanSVM.Verify.VerifiedHandler.OwnerReq.program, _) => rs := rs.push (← req "spec" (j "ours" [i]) (← f `errOwner))
  | _ => bad "owner requirement" (← f `owner)
  let m ← num (← f `minSize)
  if m != toJson 0 then rs := rs.push (← req "spec" (j "<=" [j "num" [m], j "size" [i]]) (← f `errSize))
  for (fld, op, er) in [(`magic, "word", `errMagic), (`tag, "tag", `errTag)] do
    match (← whnf (← f fld)).getAppFnArgs with
    | (``Option.none, _) => pure ()
    | (``Option.some, #[_, p]) =>
      let (``Prod.mk, #[_, _, o, v]) := (← whnf p).getAppFnArgs | bad "tag" p
      rs := rs.push (← req "spec" (j "==" [j op [i, ← num o], j "num" [← num v]]) (← f er))
    | _ => bad "tag" (← f fld)
  return (rs, Json.mkObj [("slot", i), ("spec", nm)])

partial def writes (env : Env) (e : Expr) : MetaM (List Json) := do
  match e.consumeMData.headBeta.getAppFnArgs with
  | (`LeanSVM.Writes.nil, _) => pure []
  | (`LeanSVM.Writes.put, #[o, v, r]) => return Json.mkObj [("off", ← num o), ("value", ← ex env v)] :: (← writes env r)
  | _ => match ← reduceMatcher? e.consumeMData.headBeta with
    | .reduced e => writes env e
    | _ => bad "writes" e

def dump (h : Name) : MetaM Json := do
  let ty ← whnfR (← getConstInfo h).type
  unless ty.isAppOf `LeanSVM.Verify.DslEvent.VerifiedHandlerEv do bad "handler type" ty
  let known := [`target, `specs, `distinct, `errAlias, `read, `compute, `fields, `event]
  unless (getStructureFields (← getEnv) `LeanSVM.Verify.DslEvent.VerifiedHandlerEv).toList == known do
    throwError "UNSUPPORTED: VerifiedHandlerEv has other fields than this dump knows"
  let len ← num ty.getAppArgs[1]!
  let f ← fields (mkConst h) `LeanSVM.Verify.DslEvent.VerifiedHandlerEv
  unless (← list (← f `distinct)).isEmpty do bad "distinct accounts" (← f `distinct)
  let mut rs := #[Json.mkObj [("cond", j "<=" [j "num" [len], j "ixLen" []]), ("err", "instruction too short"), ("from", "length")]]
  let mut accts := #[]
  for s in ← list (← f `specs) do
    let (r, a) ← spec s
    rs := rs ++ r
    accts := accts.push a
  let (compute, wr, ev, target) := (← f `compute, ← f `fields, ← f `event, ← num (← f `target))
  let accounts := accts
  go [] rs (← f `read) fun env rs a => withLocalDeclD `slot (mkConst ``UInt64) fun s => do
    let env := (s.fvarId!, j "slot" []) :: env
    go env rs (compute.beta #[a, s]) fun env rs b => do
      let e ← whnf (ev.beta #[a, s, b])
      unless e.isAppOf ``Option.none do bad "event" e
      let w := wr.beta #[a, s, b]
      return Json.mkObj [("handler", h.toString), ("target", target), ("accounts", .arr accounts), ("requires", .arr rs),
        ("writes", .arr (← writes env w).toArray)]

unsafe def main (args : List String) : IO UInt32 := do
  let [m, h] := args | IO.eprintln "Dump.lean MODULE HANDLER"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{ module := m.toName }] {}
  try
    let (r, _) ← (dump h.toName).run'.toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }
    IO.println r.compress
    return 0
  catch e => IO.eprintln e.toString; return 1
