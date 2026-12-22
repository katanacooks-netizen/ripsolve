import Has
import Lean
/-! Once-only: turn a statement about 64-bit computations into named steps over natural numbers, each with one operation, and
print them for ripsolve. It knows no program. The printed names are the ones a proof script sees after `flatten`. -/
namespace Ripsolve.Flat
open Lean Meta Elab Tactic
theorem u64_eq (a b : UInt64) : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm
theorem u8_eq (a b : UInt8) : a = b ↔ a.toNat = b.toNat := UInt8.toNat_inj.symm
theorem u64_sub (a b : UInt64) : (a - b).toNat = (a.toNat + (18446744073709551616 - b.toNat)) % 18446744073709551616 := by
  rw [UInt64.toNat_sub, Nat.add_comm]
theorem u64_add (a b : UInt64) : (a + b).toNat = (a.toNat + b.toNat) % 18446744073709551616 := UInt64.toNat_add ..
theorem u64_mul (a b : UInt64) : (a * b).toNat = (a.toNat * b.toNat) % 18446744073709551616 := UInt64.toNat_mul ..
theorem u64_ofNat (n : Nat) : (UInt64.ofNat n).toNat = n % 18446744073709551616 := UInt64.toNat_ofNat' ..
theorem u64_ite (c : Prop) [Decidable c] (a b : UInt64) : (if c then a else b).toNat = if c then a.toNat else b.toNat := by split <;> rfl
theorem u8_ite (c : Prop) [Decidable c] (a b : UInt8) : (if c then a else b).toNat = if c then a.toNat else b.toNat := by split <;> rfl
theorem ite_eq (c : Prop) [Decidable c] {α : Type} (a b x : α) : ((if c then a else b) = x) ↔ (c → a = x) ∧ (¬c → b = x) := by split <;> simp [*]
theorem ite_true_iff (c : Prop) [Decidable c] (a b : Bool) : ((if c then a else b) = true) ↔ (c → a = true) ∧ (¬c → b = true) := ite_eq ..
theorem ite_false_iff (c : Prop) [Decidable c] (a b : Bool) : ((if c then a else b) = false) ↔ (c → a = false) ∧ (¬c → b = false) := ite_eq ..
theorem ite_and (c : Prop) [Decidable c] (a b : Prop) : (if c then a else b) ↔ (c → a) ∧ (¬c → b) := by split <;> simp [*]
theorem bool_def {t x : Bool} (h : t = x) : (t = true) ↔ (x = true) := by rw [h]
-- the facts about one nonlinear step that a proof may use
theorem same2 (f : Nat → Nat → Nat) {a b c d x y : Nat} (h : f a b = x) (k : f c d = y) : a = c ∧ b = d → x = y := fun ⟨p, q⟩ => by rw [← h, ← k, p, q]
theorem same2' {a b c d x y : Nat} (h : a * b = x) (k : c * d = y) : a = d ∧ b = c → x = y := fun ⟨p, q⟩ => by rw [← h, ← k, p, q, Nat.mul_comm]
theorem mul_zero_or {a b x : Nat} (h : a * b = x) : (a = 0 ∨ b = 0) → x = 0 := by rintro (r | r) <;> subst r <;> simp_all
theorem mul_le (A B : Nat) {a b x : Nat} (h : a * b = x) : a ≤ A ∧ b ≤ B → x ≤ A * B := fun ⟨p, q⟩ => h ▸ Nat.mul_le_mul p q

theorem div_zero_of {a b x : Nat} (h : a / b = x) : b = 0 → x = 0 := by rintro rfl; rw [← h, Nat.div_zero]
theorem div_le {a b x : Nat} (h : a / b = x) : x ≤ a := h ▸ Nat.div_le_self a b
-- a rounded-down share `a * b / d`
theorem share_le {a b d p x : Nat} (h : a * b = p) (k : p / d = x) : b ≤ d → x ≤ a := fun l => by
  subst h k; exact Nat.div_le_of_le_mul (Nat.mul_comm d a ▸ Nat.mul_le_mul_left a l)
theorem share_le' {a b d p x : Nat} (h : a * b = p) (k : p / d = x) : a ≤ d → x ≤ b := share_le (Nat.mul_comm b a ▸ h) k
theorem share_all {a b d p x : Nat} (h : a * b = p) (k : p / d = x) : b = d ∧ d ≠ 0 → x = a := fun ⟨l, m⟩ => by
  subst h k l; exact Nat.mul_div_cancel a (Nat.pos_of_ne_zero m)
theorem share_all' {a b d p x : Nat} (h : a * b = p) (k : p / d = x) : a = d ∧ d ≠ 0 → x = b := share_all (Nat.mul_comm b a ▸ h) k
/-- What rounding and the missing part take from `a` is at most what is missing from `d`. -/
theorem share_loss {a b d p x : Nat} (h : a * b = p) (k : p / d = x) : a ≤ d ∧ b ≤ d → a + b ≤ d + x := fun ⟨l, m⟩ => by
  subst h k
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · omega
  rcases Nat.le_total (a + b) d with q | q
  · exact Nat.le_trans q (Nat.le_add_right ..)
  have : a + b - d ≤ a * b / d := by
    rw [Nat.le_div_iff_mul_le hd]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le m
    have e : a + b - (a + u) = b - u := by omega
    rw [e]
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (show u ≤ b by omega)
    have : a = w + v := by omega
    subst this
    rw [Nat.add_sub_cancel_left]
    simp only [Nat.mul_add, Nat.mul_comm]
    omega
  omega
/-- Ends a step whose facts are linear arithmetic, choices and equalities. -/
macro "closer" : tactic => `(tactic| first | grind | grind (splitImp := true) (splits := 24) | omega)

/-- A closed 64-bit constant is its number. -/
simproc_decl closed64 (UInt64.toNat _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let some n := (← withTransparency .all (whnf e)).rawNatLit? | return .continue
  return .done { expr := mkNatLit n, proof? := none }
simproc_decl closed8 (UInt8.toNat _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  let some n := (← withTransparency .all (whnf e)).rawNatLit? | return .continue
  return .done { expr := mkNatLit n, proof? := none }
/-- `x &&& (2^k - 1)` is a remainder. -/
theorem mask (x k m : Nat) (h : 2 ^ k - 1 = m) : x &&& m = x % 2 ^ k := h ▸ Nat.and_two_pow_sub_one_eq_mod x k
simproc_decl maskMod (HAnd.hAnd (α := Nat) (β := Nat) _ _) := fun e => do
  let #[_, _, _, _, x, m] := e.getAppArgs | return .continue
  let some n := m.nat? <|> m.rawNatLit? | return .continue
  let k := (n + 1).log2
  if 2 ^ k != n + 1 then return .continue
  let p ← mkAppM ``mask #[x, mkNatLit k, m, ← mkEqRefl m]
  let r ← mkAppM ``HMod.hMod #[x, mkNatLit (2 ^ k)]
  return .visit { expr := r, proof? := some (← mkExpectedTypeHint p (← mkEq e r)) }

macro "to_props" loc:(Parser.Tactic.location)? : tactic => `(tactic|
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, Prod.mk.injEq, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, Bool.not_eq_true', Bool.not_eq_false', gt_iff_lt, ge_iff_le, implies_true, and_true, true_and, ne_eq,
    Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, ite_true, ite_false, Bool.true_eq, Bool.false_eq] $(loc)?)
macro "to_nat" loc:(Parser.Tactic.location)? : tactic => `(tactic|
  simp only [closed64, closed8, maskMod, u64_eq, u8_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, u64_add, u64_sub, u64_mul, u64_ofNat, u64_ite, u8_ite,
    UInt64.toNat_shiftRight, UInt64.toNat_and, UInt8.toNat_toUInt64, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff,
    ite_eq, ite_true_iff, ite_false_iff, ite_and, imp_and, and_assoc, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, ne_eq, not_true_eq_false, not_false_eq_true, true_and, and_true, implies_true, false_and, and_false, false_implies, true_implies, gt_iff_lt, ge_iff_le, Bool.false_eq_true, Bool.true_eq_false, Nat.zero_mul, Nat.mul_zero, Nat.zero_div, Nat.zero_add, Nat.add_zero] $(loc)?)

def isLit (e : Expr) : Bool := e.rawNatLit?.isSome || e.nat?.isSome
def values : List Name := [``UInt64, ``UInt8, ``Bool, ``Nat]
/-- A choice or a 64-bit result: named before the change to numbers. -/
def choice (e : Expr) : MetaM Bool := do
  match e.getAppFnArgs with
  | (``ite, #[t, _, _, _, _]) => return !(← whnfR t).isProp
  | (``UInt64.ofNat, #[a]) => return !isLit a
  | _ => return false
/-- One arithmetic step that is not linear: named after the change to numbers. -/
def step (e : Expr) : MetaM Bool := do
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return !isLit a && !isLit b
  | (``HDiv.hDiv, a) | (``HMod.hMod, a) | (``HAnd.hAnd, a) | (``HShiftRight.hShiftRight, a) => return a.size == 6
  | (``Min.min, a) | (``Max.max, a) => return a.size == 4
  | _ => return false
/-- The first subterm without bound variables that `p` accepts, innermost first. -/
partial def innermost (p : Expr → MetaM Bool) (seen : IO.Ref ExprSet) (e : Expr) : MetaM (Option Expr) := do
  if (← seen.get).contains e then return none
  let two (a b : Expr) : MetaM (Option Expr) := do match ← innermost p seen a with | some r => pure (some r) | none => innermost p seen b
  let r ← match e with
    | .app f a => two f a
    | .lam _ t b _ | .forallE _ t b _ => two t b
    | .mdata _ b => innermost p seen b
    | _ => pure none
  if r.isSome then return r
  if !e.hasLooseBVars && !e.hasMVar && (← p e) then return some e
  seen.modify (·.insert e)
  return none
/-- Heads this file understands; any other value is a leaf. -/
def known : List Name := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HShiftRight.hShiftRight, ``ite, ``UInt64.ofNat, ``UInt64.toNat, ``UInt8.toNat,
  ``UInt8.toUInt64, ``BEq.beq, ``bne, ``and, ``or, ``not, ``decide, ``Min.min, ``Max.max, ``OfNat.ofNat, ``Prod.fst, ``Prod.snd, ``Bool.true, ``Bool.false]
/-- The first value with an unknown head, outermost first. -/
partial def leaf (seen : IO.Ref ExprSet) (e : Expr) : MetaM (Option Expr) := do
  if (← seen.get).contains e then return none
  seen.modify (·.insert e)
  if !e.hasLooseBVars && e.hasFVar && !e.isFVar && !e.hasMVar then if let .const h _ := e.getAppFn then
    if !known.contains h then if let .const t _ ← whnfR (← inferType e) then if values.contains t then return some e
  let two (a b : Expr) : MetaM (Option Expr) := do match ← leaf seen a with | some r => pure (some r) | none => leaf seen b
  match e with
  | .app f a => two f a
  | .lam _ t b _ | .forallE _ t b _ => two t b
  | .mdata _ b => leaf seen b
  | .letE _ t v b _ => match ← two t v with | some r => pure (some r) | none => leaf seen b
  | _ => pure none
/-- Name terms of the goal (and of the hypotheses `hs`) until there are none. -/
partial def nameAll (pre : String) (eqs : Bool) (find : IO.Ref ExprSet → Expr → MetaM (Option Expr)) (useHyps : Bool) (tell : Bool := false) (i : Nat := 1) : TacticM Unit := do
  let g ← getMainGoal
  let hyps : Array FVarId ← g.withContext do
    if useHyps then return (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.fvarId
    return #[]
  let hyps ← g.withContext <| hyps.filterM fun h => do isProp (← h.getType)
  let r ← g.withContext do
    let seen ← IO.mkRef {}
    for h in hyps do
      let t ← instantiateMVars (← h.getType)
      -- a step's own equation keeps its left side
      let named := (← h.getUserName).toString.startsWith ("d" ++ pre)
      if named then continue
      if let some e ← find seen t then return some e
    find seen (← instantiateMVars (← g.getType))
  let some t := r | return
  if tell then g.withContext do logInfo m!"LEAF {pre}{i} {Json.compress (toJson (toString (← ppExpr t)))}"
  let arg : GeneralizeArg := { expr := t, xName? := some (.mkSimple s!"{pre}{i}"), hName? := if eqs then some (.mkSimple s!"d{pre}{i}") else none }
  let hyps ← g.withContext <| hyps.filterM fun h => return !(← h.getUserName).toString.startsWith ("d" ++ pre)
  let (_, _, g') ← g.withContext <| g.generalizeHyp #[arg] hyps
  replaceMainGoal [g']
  nameAll pre eqs find useHyps tell (i + 1)

/-- Constants of the program that have to be opened: not the libraries, not plain numbers, not record fields. -/
def ours (keepClosed : NameSet) (n : Name) : MetaM Bool := do
  let root := n.getRoot
  if [`LeanSVM, `Init, `Std, `Lean, `Ripsolve].contains root || keepClosed.contains n then return false
  let env ← getEnv
  if (env.getProjectionFnInfo? n).isSome || env.isConstructor n || (← isMatcher n) || (← isInstance n) then return false
  let some (.defnInfo d) := env.find? n | return false
  let some m := env.getModuleIdxFor? n | return d.type.isForall
  let m := env.header.moduleNames[m.toNat]!
  return ![`Init, `Std, `Lean, `LeanSVM].contains m.getRoot && (d.type.isForall || (← whnfR d.type).isProp)
partial def openAll (keepClosed : NameSet) (e : Expr) : MetaM Expr := do
  let cs ← e.getUsedConstants.filterM (ours keepClosed)
  if cs.isEmpty then return e
  openAll keepClosed (← Core.betaReduce (← deltaExpand e cs.contains))
def scalarTyped (n : Name) : MetaM Bool := do
  if !(← ours {} n) then return false
  forallTelescope (← getConstInfo n).type fun _ t => return t.isAppOf `LeanSVM.Verify.Query.Scalar
partial def openScalars (e : Expr) : MetaM Expr := do
  let cs ← e.getUsedConstants.filterM scalarTyped
  if cs.isEmpty then return e
  openScalars (← Core.betaReduce (← deltaExpand e cs.contains))
/-- Open the computation, then the statement. A function that the computation calls stays closed on both sides. -/
elab "open_program" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t ← openScalars t
  let used := match t.getAppFnArgs with | (``Iff, #[a, _]) => a.getUsedConstants | _ => #[]
  let t ← openAll (used.foldl .insert {}) t
  replaceMainGoal [← g.replaceTargetDefEq t]
elab "name_leaves" : tactic => nameAll "v" false leaf false
/-- The same, and say what each name stands for. -/
elab "tell_leaves" : tactic => nameAll "v" false leaf false true
elab "name_choices" : tactic => nameAll "x" true (innermost choice) false
elab "name_steps" : tactic => nameAll "s" true (innermost step) true
/-- The equations of the choices, over numbers. -/
elab "nat_choices" : tactic => do
  let hs ← withMainContext do return (← getLCtx).foldl (init := #[]) fun a d => if d.userName.toString.startsWith "dx" then a.push d.userName else a
  for h in hs do
    let i := mkIdent h
    let ty ← withMainContext do return (← whnfR (← inferType (← instantiateMVars (← (← getFVarId i).getType)).appArg!)).constName?.getD .anonymous
    if ty == ``UInt64 then evalTactic (← `(tactic| replace $i := congrArg UInt64.toNat $i))
    else if ty == ``UInt8 then evalTactic (← `(tactic| replace $i := congrArg UInt8.toNat $i))
    else if ty == ``Bool then evalTactic (← `(tactic| replace $i := bool_def $i))
    evalTactic (← `(tactic| try to_nat at $i:ident))
macro "flatten_with " l:tactic : tactic => `(tactic| (
  intros
  open_program
  try dsimp only
  ($l:tactic)
  try (apply Iff.trans (Has.eval (by has_rule) _))
  try to_props
  name_choices
  nat_choices
  try to_nat
  name_steps))
macro "flatten" : tactic => `(tactic| flatten_with name_leaves)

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
    todo := (collectFVars {} (← instantiateMVars (← f.getType))).fvarIds.toList ++ todo
  let drop := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail || need.contains d.fvarId then a else a.push d.fvarId
  replaceMainGoal [← g.tryClearMany drop]

/-! ### Printing -/
def j (o : String) (xs : List Json) : Json := .arr (Json.str o :: xs).toArray
def bad {α} (what : String) (e : Expr) : MetaM α := do throwError "UNSUPPORTED {what}: {← ppExpr e}"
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
elab "flat_dump" : tactic => withMainContext do
  let mut fs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    fs := fs.push (.arr #[toJson d.userName.toString, ← prop (← instantiateMVars d.type)])
  let g ← prop (← instantiateMVars (← (← getMainGoal).getType))
  logInfo m!"FLAT {(Json.mkObj [("facts", .arr fs), ("goal", g)]).compress}"
end Ripsolve.Flat
