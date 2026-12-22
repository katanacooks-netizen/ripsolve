import Percolator.Verify.Ripsolve
/-! Prints a flattened statement for the `ripsolve` binary. Generated proofs do not import this. -/
namespace Ripsolve.Flat
open Lean Meta Elab Tactic
/-- The same, and say what each name stands for, at the place `n` of the file. -/
elab "tell_leaves " n:num : tactic => do
  let before ← Core.getAndEmptyMessageLog
  let done ← observing (nameAll "v" false leaf false true)
  let said ← Core.getAndEmptyMessageLog
  Core.setMessageLog before
  if let .error e := done then throw e
  for m in said.toList do logInfo m!"LEAF {n.getNat} {((← m.data.toString).drop 5).trimAscii.toString}"
/-! ### Printing -/
def j (o : String) (xs : List Json) : Json := .arr (Json.str o :: xs).toArray
def bad {α} (what : String) (e : Expr) : MetaM α := do throwError "UNSUPPORTED {what}: {← ppExpr e}"
/-- Name the facts that `only_numbers` sets aside, as the leaf `!`. A goal that is not about numbers ends here, before it is opened. -/
elab "tell_others " n:num : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless ← forallTelescope t fun _ t => numeric t do bad "goal" t
  let hs ← (← otherFacts).mapM fun h => return (← h.getUserName).eraseMacroScopes.toString
  logInfo m!"LEAF {n.getNat} ! {(toJson (", ".intercalate hs.toList)).compress}"
partial def nat (e : Expr) : MetaM Json := do
  let e := e.consumeMData
  if let some n := e.rawNatLit? <|> e.nat? then return j "num" [Json.str (toString n)]
  if let .fvar f := e then return j "var" [toJson (← f.getUserName).toString]
  let op (o : String) (a b : Expr) : MetaM Json := return j o [← nat a, ← nat b]
  match e.getAppFnArgs with
  | (``UInt64.toNat, #[a]) => match a with | .fvar f => return j "u64" [toJson (← f.getUserName).toString] | _ => bad "64-bit value" e
  | (``UInt8.toNat, #[a]) => match a with | .fvar f => return j "u8" [toJson (← f.getUserName).toString] | _ => bad "8-bit value" e
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => op "+" a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => op "-" a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => op "*" a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => op "/" a b
  | (``HMod.hMod, #[_, _, _, _, a, b]) => op "%" a b
  | (``Min.min, #[_, _, a, b]) => op "min" a b
  | (``Max.max, #[_, _, a, b]) => op "max" a b
  | _ => bad "number" e
partial def prop (e : Expr) : MetaM Json := do
  let e := e.consumeMData
  if let .forallE _ a b _ := e then if !b.hasLooseBVars then return j "=>" [← prop a, ← prop b]
  match e.getAppFnArgs with
  | (``And, #[a, b]) => return j "and" [← prop a, ← prop b]
  | (``Or, #[a, b]) => return j "or" [← prop a, ← prop b]
  | (``Not, #[a]) => return j "not" [← prop a]
  | (``Iff, #[a, b]) => return j "iff" [← prop a, ← prop b]
  | (``True, _) => return j "true" []
  | (``False, _) => return j "false" []
  | (``LE.le, #[_, _, a, b]) => return j "<=" [← nat a, ← nat b]
  | (``LT.lt, #[_, _, a, b]) => return j "<" [← nat a, ← nat b]
  | (``Eq, #[t, a, b]) =>
    if (← whnfR t).isConstOf ``Nat then return j "=" [← nat a, ← nat b]
    let bool (e : Expr) : MetaM Json := do match e.consumeMData with
      | .const ``Bool.true _ => return j "true" [] | .const ``Bool.false _ => return j "false" []
      | .fvar f => return j "bool" [toJson (← f.getUserName).toString] | _ => bad "truth value" e
    if (← whnfR t).isConstOf ``Bool then return j "iff" [← bool a, ← bool b]
    bad "equation" e
  | _ => bad "statement" e
/-- Print the facts and the goal after `flatten`. -/
elab "flat_dump " n:num : tactic => withMainContext do
  let mut fs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) || d.userName.toString.startsWith "kept_" then continue
    fs := fs.push (.arr #[toJson d.userName.toString, ← prop (← instantiateMVars d.type)])
  let g ← prop (← instantiateMVars (← (← getMainGoal).getType))
  logInfo m!"FLAT {n.getNat} {(Json.mkObj [("facts", .arr fs), ("goal", g)]).compress}"
end Ripsolve.Flat
