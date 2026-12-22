import Lean
import LeanSVM.Verify.Query
/-! `port_eq`: a ported handler equals its old text. It finds the definitions to unfold by itself. -/
open Lean Meta Elab Tactic
namespace PortEq
-- helpers: port.py copies them into the finished file
theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : LeanSVM.SolanaM α) (f : α → LeanSVM.SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by split <;> rfl
theorem bind_done_eq (m : LeanSVM.SolanaM Unit) : (m >>= fun _ => pure ()) = m := by
  funext s; change LeanSVM.SolanaM.bind m (fun _ => LeanSVM.SolanaM.pure ()) s = m s
  unfold LeanSVM.SolanaM.bind LeanSVM.SolanaM.pure; cases m s <;> rfl

theorem ge_zero_eq (n : UInt64) : (n ≥ 0) = True := eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
theorem ge_ofNat_zero_eq (n : UInt64) : (n ≥ UInt64.ofNat 0) = True := ge_zero_eq n
theorem require_true_eq (e : UInt64) : LeanSVM.SolanaM.require true e = pure () := rfl

/-! State by state: a read is a term, so its place among the checks does not matter; a check that is known to hold is dropped. -/
section Run
open LeanSVM
variable {α β : Type} {s : SvmState} {p o e : UInt64}
theorem run_u8 {f : UInt8 → SolanaM β} : (loadU8 p o >>= f) s = f (s.readU8 (p + o)) s := rfl
theorem run_u16 {f : UInt16 → SolanaM β} : (loadU16 p o >>= f) s = f (s.readU16 (p + o)) s := rfl
theorem run_u32 {f : UInt32 → SolanaM β} : (loadU32 p o >>= f) s = f (s.readU32 (p + o)) s := rfl
theorem run_u64 {f : UInt64 → SolanaM β} : (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl
theorem run_put8 {v : UInt8} {f : Unit → SolanaM β} : (storeU8 p o v >>= f) s = f () (s.writeU8 (p + o) v) := rfl
theorem run_put16 {v : UInt16} {f : Unit → SolanaM β} : (storeU16 p o v >>= f) s = f () (s.writeU16 (p + o) v) := rfl
theorem run_put32 {v : UInt32} {f : Unit → SolanaM β} : (storeU32 p o v >>= f) s = f () (s.writeU32 (p + o) v) := rfl
theorem run_put64 {v : UInt64} {f : Unit → SolanaM β} : (storeU64 p o v >>= f) s = f () (s.writeU64 (p + o) v) := rfl
theorem run_raw8 {q : UInt64} {f : UInt8 → SolanaM β} : (rawLoadU8 q >>= f) s = f (s.readU8 q) s := rfl
theorem run_rawput8 {q : UInt64} {v : UInt8} {f : Unit → SolanaM β} : (rawStoreU8 q v >>= f) s = f () (s.writeU8 q v) := rfl
theorem run_rawlast8 {q : UInt64} {v : UInt8} : rawStoreU8 q v s = .ok () (s.writeU8 q v) := rfl
theorem run_raw16 {q : UInt64} {f : UInt16 → SolanaM β} : (rawLoadU16 q >>= f) s = f (s.readU16 q) s := rfl
theorem run_rawput16 {q : UInt64} {v : UInt16} {f : Unit → SolanaM β} : (rawStoreU16 q v >>= f) s = f () (s.writeU16 q v) := rfl
theorem run_rawlast16 {q : UInt64} {v : UInt16} : rawStoreU16 q v s = .ok () (s.writeU16 q v) := rfl
theorem run_raw32 {q : UInt64} {f : UInt32 → SolanaM β} : (rawLoadU32 q >>= f) s = f (s.readU32 q) s := rfl
theorem run_rawput32 {q : UInt64} {v : UInt32} {f : Unit → SolanaM β} : (rawStoreU32 q v >>= f) s = f () (s.writeU32 q v) := rfl
theorem run_rawlast32 {q : UInt64} {v : UInt32} : rawStoreU32 q v s = .ok () (s.writeU32 q v) := rfl
theorem run_raw64 {q : UInt64} {f : UInt64 → SolanaM β} : (rawLoadU64 q >>= f) s = f (s.readU64 q) s := rfl
theorem run_rawput64 {q : UInt64} {v : UInt64} {f : Unit → SolanaM β} : (rawStoreU64 q v >>= f) s = f () (s.writeU64 q v) := rfl
theorem run_rawlast64 {q : UInt64} {v : UInt64} : rawStoreU64 q v s = .ok () (s.writeU64 q v) := rfl
theorem run_last8 {v : UInt8} : storeU8 p o v s = .ok () (s.writeU8 (p + o) v) := rfl
theorem run_last16 {v : UInt16} : storeU16 p o v s = .ok () (s.writeU16 (p + o) v) := rfl
theorem run_last32 {v : UInt32} : storeU32 p o v s = .ok () (s.writeU32 (p + o) v) := rfl
theorem run_last64 {v : UInt64} : storeU64 p o v s = .ok () (s.writeU64 (p + o) v) := rfl
theorem run_check {c : Bool} {f : Unit → SolanaM β} : (SolanaM.require c e >>= f) s = if c = true then f () s else .err e s := by
  cases c
  all_goals rfl
theorem run_ite {c : Prop} [Decidable c] {a b : SolanaM β} : (if c then a else b) s = if c then a s else b s := by
  split
  all_goals rfl
theorem run_done {a : α} : (pure a : SolanaM α) s = .ok a s := rfl
theorem and_ite {a b : Prop} [Decidable a] [Decidable b] {x y : SvmStep β} : (if a ∧ b then x else y) = if a then if b then x else y else y := by
  by_cases h : a
  all_goals simp only [h, true_and, false_and, ite_true, ite_false]
theorem both_if {c : Prop} [Decidable c] {x y x' y' : SvmStep β} (h : c → x = x') (g : ¬ c → y = y') : (if c then x else y) = if c then x' else y' := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem left_if {c : Prop} [Decidable c] {x y z : SvmStep β} (h : c) (g : x = z) : (if c then x else y) = z := (ite_eq_left h).trans g
theorem right_if {c : Prop} [Decidable c] {x y z : SvmStep β} (h : c) (g : z = x) : z = (if c then x else y) := g.trans (ite_eq_left h).symm
theorem both_call {m : SolanaM α} {f g : α → SolanaM β} (h : ∀ a t, f a t = g a t) : (m >>= f) s = (m >>= g) s := by
  change SolanaM.bind m f s = SolanaM.bind m g s
  unfold SolanaM.bind
  cases m s
  · exact h _ _
  · rfl
end Run
-- end of helpers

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
  -- an unfolded recursion would be unfolded again without end
  if ← isRecursiveDefinition n then return false
  return d.type.isForall || !(d.type.isConst)

/-- The same term with every bound variable named by its depth, so that only real differences show. -/
partial def plain (e : Expr) (k : Nat := 0) : Expr := e.replace fun
  | .lam _ t b i => some (.lam (.mkSimple s!"x{k}") (plain t k) (plain b (k + 1)) i)
  | .forallE _ t b i => some (.forallE (.mkSimple s!"x{k}") (plain t k) (plain b (k + 1)) i)
  | .letE _ t v b n => some (.letE (.mkSimple s!"x{k}") (plain t k) (plain v k) (plain b (k + 1)) n)
  | _ => none
/-- The two sides, cut to the lines around the first difference. -/
def firstDiff (g : MVarId) : MetaM MessageData := g.withContext do
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | return m!"{g}"
  let a := (← ppExpr (plain l)).pretty 150 |>.splitOn "\n"; let b := (← ppExpr (plain r)).pretty 150 |>.splitOn "\n"
  let mut i := 0
  while i < a.length && i < b.length && a[i]! == b[i]! do i := i + 1
  let cut (x : List String) := "\n".intercalate ((x.drop (i - 1)).take 5)
  return m!"first difference at line {i + 1}\nported version:\n{cut a}\nold version:\n{cut b}"

/-- `slot3 a b c 1 = b` and the like, as far as the DSL states them. -/
def slotLemmas : Array Name := (#[(2, `slot2), (3, `slot3), (4, `slot4), (5, `slot5), (6, `slot6), (7, `slot7), (8, `slot8)].flatMap fun (n, f) => (Array.range n).map fun i =>
    `LeanSVM.Verify.DslEvent ++ f.appendAfter s!"_{i}") ++
  (#[(2, `vec2), (3, `vec3), (4, `vec4), (5, `vec5), (6, `vec6)].flatMap fun (n, f) => (Array.range n).map fun i => `LeanSVM.Verify.DslMultiWrite ++ f.appendAfter s!"_{i}")

def baseLemmas : Array Name := #[`LeanSVM.Verify.Query.run_bind, `LeanSVM.Verify.Query.run_pure, `LeanSVM.Verify.Query.check,
      `LeanSVM.Verify.Query.same, `LeanSVM.Verify.Query.Key.ptr, `LeanSVM.Verify.Query.size, `LeanSVM.Verify.Query.writable, `LeanSVM.Verify.Query.signer,
      `LeanSVM.Verify.Query.tag, `LeanSVM.Verify.Query.word, `LeanSVM.Verify.Query.byte, ``Fin.val_ofNat, ``Fin.val_zero, ``Fin.val_one, ``bind_assoc, ``pure_bind, ``ite_bind_eq, ``bind_done_eq, ``ge_zero_eq, ``ge_ofNat_zero_eq, ``decide_true, ``require_true_eq,
      `LeanSVM.Verify.DslEvent.verifiedBody, `LeanSVM.Writes.nil, `LeanSVM.Verify.DslBranch.condWrites, `LeanSVM.Verify.DslBranch.whenWrites, `LeanSVM.Verify.DslBranch.appendWrites] ++ slotLemmas
def baseText (all : Array Name) : String := ", ".intercalate (all.map fun n => if n.getRoot == `PortEq then n.getString! else toString n).toList

/-- Both sides state by state; `w` stands before the names of the helpers. -/
def byState (w : String) : String :=
  let run := "simp only [" ++ ", ".intercalate ((["u", "put", "last", "raw", "rawput", "rawlast"].flatMap (fun k => ["8", "16", "32", "64"].map ("run_" ++ k ++ ·)) ++ ["run_check", "run_ite", "run_done", "and_ite"]).map (w ++ ·) ++ ["Bool.and_eq_true", "decide_eq_true_eq"]) ++ "]"
  s!"(funext s; {run}; repeat' first | with_reducible rfl | refine {w}left_if (by assumption) ?_ | refine {w}right_if (by assumption) ?_ | refine {w}both_if (fun _ => ?_) (fun _ => ?_) | (refine {w}both_call (fun _ _ => ?_); try {run}))"

/-- What the old text means today: every definition outside Lean itself that `e` reaches, with its place in the source and what it mentions. -/
partial def writeUses (file : String) (e : Expr) : MetaM Unit := do
  let env ← getEnv
  let out ← IO.mkRef #[s!"ROOT {" ".intercalate ((consts e).toList.map toString)}"]
  let seen ← IO.mkRef ({} : NameSet)
  let rec visit (n : Name) : MetaM Unit := do
    if (← seen.get).contains n then return
    seen.modify (·.insert n)
    let some c := env.find? n | return
    let place := match env.getModuleIdxFor? n with | some i => toString env.header.moduleNames[i.toNat]! | none => "-"
    if [`Init, `Lean, `Std].contains place.toName.getRoot then return
    if ← isProp c.type then return
    let mut deps := consts c.type
    if let some v := c.value? (allowOpaque := true) then deps := (consts v).foldl (·.insert ·) deps
    if let .inductInfo i := c then for k in i.ctors do deps := deps.insert k
    let line := (← findDeclarationRanges? n).elim 0 (·.selectionRange.pos.line)
    out.modify (·.push s!"USE {n} {place} {line} {" ".intercalate (deps.toList.map toString)}")
    for d in deps.toList do visit d
  for n in (consts e).toList do visit n
  IO.FS.writeFile file ("\n".intercalate (← out.get).toList ++ "\n")

elab "port_eq" : tactic => do
  if let some file ← IO.getEnv "PORT_USES" then
    let some (_, _, r) := (← instantiateMVars (← (← getMainGoal).getType)).eq? | throwError "port_eq: not an equation"
    writeUses file r
  -- a constant or a function without state: equal by computing
  if let some (t, _, _) := (← instantiateMVars (← (← getMainGoal).getType)).eq? then
    if !(t.isAppOf ``LeanSVM.SolanaM) then
      evalTactic (← `(tactic| first | rfl | decide | fail "port_eq: not equal by computing"))
      logInfo "SCRIPT\nfirst | rfl | decide"; return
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
  if (← getGoals).isEmpty then say (script.push "with_reducible rfl"); return
  -- the same reads, checks and calls, but not in the same order
  match Parser.runParserCategory (← getEnv) `tactic (byState "PortEq.") with
  | .error e => throwError e
  | .ok t => evalTactic t
  if (← getGoals).isEmpty then say (script.push (byState ""))
  else
    throwError "port_eq: the two sides differ\n{← firstDiff (← getMainGoal)}"
end PortEq
