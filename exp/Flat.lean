import Kit
import Lean
/-! Once-only: name every shared value of a goal, innermost first, so that the goal stays as small as its DAG. -/
namespace Ripsolve
open Lean Meta Elab Tactic
/-- A term that gets a name: a choice, a 64-bit result, or a quotient. -/
def nameable (e : Expr) : MetaM Bool := do
  if e.hasLooseBVars || e.hasMVar then return false
  match e.getAppFnArgs with
  | (``ite, #[t, _, _, _, _]) => return !(← whnfR t).isProp
  | (``UInt64.ofNat, #[a]) => return a.rawNatLit?.isNone && a.nat?.isNone
  | (``HDiv.hDiv, #[t, _, _, _, _, _]) => return (← whnfR t).isConstOf ``Nat
  | _ => return false
/-- The first nameable subterm that contains no other one. -/
partial def innermost (seen : IO.Ref ExprSet) (e : Expr) : MetaM (Option Expr) := do
  if e.hasLooseBVars && !e.isApp then
    match e with
    | .lam _ _ b _ | .forallE _ _ b _ => return ← innermost seen b
    | _ => return none
  if (← seen.get).contains e then return none
  let r ← match e with
    | .app f a => match ← innermost seen f with
      | some r => pure (some r)
      | none => innermost seen a
    | .lam _ t b _ | .forallE _ t b _ => match ← innermost seen t with
      | some r => pure (some r)
      | none => innermost seen b
    | .mdata _ b => innermost seen b
    | _ => pure none
  if r.isSome then return r
  if ← nameable e then return some e
  seen.modify (·.insert e)
  return none
elab "flat" : tactic => do
  let mut i := 0
  repeat
    let g ← getMainGoal
    let some t ← g.withContext do innermost (← IO.mkRef {}) (← instantiateMVars (← g.getType)) | break
    i := i + 1
    let (_, g') ← g.withContext <| g.generalize #[{ expr := t, xName? := some (.mkSimple s!"x{i}"), hName? := some (.mkSimple s!"e{i}") }]
    replaceMainGoal [g']
/-- Keep only the named facts, and whatever they and the goal mention. -/
elab "keep" hs:(ppSpace colGt ident)* : tactic => withMainContext do
  let g ← getMainGoal
  let fs ← hs.mapM fun h => getFVarId h
  let mut need : FVarIdSet := {}
  let mut todo := fs.toList ++ (collectFVars {} (← instantiateMVars (← g.getType))).fvarIds.toList
  repeat
    let f :: r := todo | break
    todo := r
    if need.contains f then continue
    need := need.insert f
    let d ← f.getDecl
    todo := (collectFVars {} (← instantiateMVars d.type)).fvarIds.toList ++ todo
    if let some v := d.value? then todo := (collectFVars {} (← instantiateMVars v)).fvarIds.toList ++ todo
  let drop := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail || need.contains d.fvarId then a else a.push d.fvarId
  replaceMainGoal [← g.tryClearMany drop]
end Ripsolve
