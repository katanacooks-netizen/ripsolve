import Lean
import LeanSVM.Verify.Query
/-! `port_eq`: a ported handler equals its old text. It finds the definitions to unfold by itself. -/
open Lean Meta Elab Tactic
namespace PortEq
theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : LeanSVM.SolanaM α) (f : α → LeanSVM.SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by split <;> rfl
theorem bind_done_eq (m : LeanSVM.SolanaM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s; change LeanSVM.SolanaM.bind m (fun _ => LeanSVM.SolanaM.pure ()) s = m s
  unfold LeanSVM.SolanaM.bind LeanSVM.SolanaM.pure; cases m s <;> rfl

theorem require_len_zero (n e : UInt64) : LeanSVM.SolanaM.require (decide (n ≥ 0)) e = pure () := by
  have h : n ≥ 0 := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  simp only [h, decide_true]
  rfl
theorem require_len_ofNat (n e : UInt64) : LeanSVM.SolanaM.require (decide (n ≥ UInt64.ofNat 0)) e = pure () :=
  require_len_zero n e

def consts (e : Expr) : NameSet := e.foldConsts {} fun n s => s.insert n
/-- Definitions of the program itself that can be unfolded: no recursion, no plain constant. -/
def unfoldable (lib : Bool) (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | return false
  if n.isInternal then return false
  let root := n.getRoot
  if root != `Percolator then
    -- small helpers of lean-svm, only when the program's own definitions are used up
    unless lib && root == `LeanSVM && (← forallTelescopeReducing d.type fun _ t => return [``LeanSVM.SolanaM, ``LeanSVM.SvmStep, ``LeanSVM.Verify.Query, ``LeanSVM.Writes].any t.getAppFn.isConstOf) do return false
  if (← isProp d.type) || (← isInstance n) || isRecCore env n || isCasesOnRecursor env n || isNoConfusion env n || env.isProjectionFn n || (← isMatcher n) then return false
  if (d.value.find? fun e => e.isConst && (e.constName! == ``WellFounded.fix || e.constName!.getString! == "brecOn")).isSome then return false
  return d.type.isForall || !(d.type.isConst)

/-- The same term with one name for every bound variable, so that only real differences show. -/
partial def plain (e : Expr) : Expr := e.replace fun
  | .lam _ t b i => some (.lam `v (plain t) (plain b) i)
  | .forallE _ t b i => some (.forallE `v (plain t) (plain b) i)
  | .letE _ t v b n => some (.letE `v (plain t) (plain v) (plain b) n)
  | _ => none
/-- The two sides, cut to the lines around the first difference. -/
def firstDiff (g : MVarId) : MetaM MessageData := do
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | return m!"{g}"
  let a := (← ppExpr (plain l)).pretty 150 |>.splitOn "\n"; let b := (← ppExpr (plain r)).pretty 150 |>.splitOn "\n"
  let mut i := 0
  while i < a.length && i < b.length && a[i]! == b[i]! do i := i + 1
  let cut (x : List String) := "\n".intercalate ((x.drop (i - 1)).take 5)
  return m!"first difference at line {i + 1}\nported version:\n{cut a}\nold version:\n{cut b}"

def slotLemmas : Array Name := #[`LeanSVM.Verify.DslEvent.slot2_0, `LeanSVM.Verify.DslEvent.slot2_1, `LeanSVM.Verify.DslEvent.slot3_0, `LeanSVM.Verify.DslEvent.slot3_1, `LeanSVM.Verify.DslEvent.slot3_2, `LeanSVM.Verify.DslEvent.slot4_0, `LeanSVM.Verify.DslEvent.slot4_1, `LeanSVM.Verify.DslEvent.slot4_2, `LeanSVM.Verify.DslEvent.slot4_3, `LeanSVM.Verify.DslEvent.slot5_0, `LeanSVM.Verify.DslEvent.slot5_1, `LeanSVM.Verify.DslEvent.slot5_2, `LeanSVM.Verify.DslEvent.slot5_3, `LeanSVM.Verify.DslEvent.slot5_4]

def baseLemmas : Array Name := #[`LeanSVM.Verify.Query.run_bind, `LeanSVM.Verify.Query.run_pure, `LeanSVM.Verify.Query.check,
      `LeanSVM.Verify.Query.same, `LeanSVM.Verify.Query.Key.ptr, `LeanSVM.Verify.Query.size, `LeanSVM.Verify.Query.writable, `LeanSVM.Verify.Query.signer,
      `LeanSVM.Verify.Query.tag, `LeanSVM.Verify.Query.word, `LeanSVM.Verify.Query.byte, ``bind_assoc, ``pure_bind, ``ite_bind_eq, ``bind_done_eq, ``require_len_zero, ``require_len_ofNat,
      `LeanSVM.Verify.DslEvent.verifiedBody, `LeanSVM.Writes.nil, `LeanSVM.Verify.DslBranch.condWrites, `LeanSVM.Verify.DslBranch.whenWrites, `LeanSVM.Verify.DslBranch.appendWrites] ++ slotLemmas
def baseText (all : Array Name) : String := ", ".intercalate (all.map fun n => if n.getRoot == `PortEq then n.getString! else toString n).toList

elab "port_eq" : tactic => do
  let mut script : Array String := #[]
  -- a program that does not import a part of the DSL does not need its rules
  let here := baseLemmas.filter (← getEnv).contains
  let baseText := baseText here
  let say (s : Array String) : TacticM Unit := logInfo ("SCRIPT\n" ++ "\n".intercalate s.toList)
  for round in [0:12] do
    if (← getGoals).isEmpty then say script; return
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let some (_, l, r) := t.eq? | throwError "port_eq: not an equation"
    let L := consts l; let R := consts r
    -- a definition that only one side mentions has to go: first the program's own, then also the helpers of lean-svm
    let mut own : Array Name := #[]; let mut lib : Array Name := #[]
    for n in L.toList ++ R.toList do
      if L.contains n != R.contains n then
        if ← unfoldable false n then own := own.push n else if ← unfoldable true n then lib := lib.push n
    if own.isEmpty && lib.isEmpty && round > 0 then break
    let base : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← here.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
    let mut moved := false
    for names in if own.isEmpty then #[lib] else if lib.isEmpty then #[own] else #[own, own ++ lib] do
      if moved then break
      let extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
      let all := extra ++ base
      let shown := ", ".intercalate (names.map toString).toList
      if (← observing? (evalTactic (← `(tactic| simp only [$[$all],*])))).isSome then
        script := script.push s!"simp only [{if shown == "" then "" else shown ++ ", "}{baseText}]"; moved := true
      else if (← observing? (evalTactic (← `(tactic| dsimp only [$[$extra],*])))).isSome then
        script := script.push s!"dsimp only [{shown}]"; moved := true
    if !moved then break
  if (← getGoals).isEmpty then say script; return
  evalTactic (← `(tactic| first | with_reducible rfl | skip))
  if (← getGoals).isEmpty then say (script.push "with_reducible rfl")
  else
    throwError "port_eq: the two sides differ\n{← firstDiff (← getMainGoal)}"
end PortEq
