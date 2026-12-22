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
/-- Program `m` in state `s`. Written `m s`, Lean would put every `have` in front of `m` in at once. -/
abbrev At (m : SolanaM α) (s : SvmState) : SvmStep α := m s
theorem run_u8 {f : UInt8 → SolanaM β} : At (loadU8 p o >>= f) s = At (f (s.readU8 (p + o))) s := rfl
theorem run_u16 {f : UInt16 → SolanaM β} : At (loadU16 p o >>= f) s = At (f (s.readU16 (p + o))) s := rfl
theorem run_u32 {f : UInt32 → SolanaM β} : At (loadU32 p o >>= f) s = At (f (s.readU32 (p + o))) s := rfl
theorem run_u64 {f : UInt64 → SolanaM β} : At (loadU64 p o >>= f) s = At (f (s.readU64 (p + o))) s := rfl
theorem run_put8 {v : UInt8} {f : Unit → SolanaM β} : At (storeU8 p o v >>= f) s = At (f ()) (s.writeU8 (p + o) v) := rfl
theorem run_put16 {v : UInt16} {f : Unit → SolanaM β} : At (storeU16 p o v >>= f) s = At (f ()) (s.writeU16 (p + o) v) := rfl
theorem run_put32 {v : UInt32} {f : Unit → SolanaM β} : At (storeU32 p o v >>= f) s = At (f ()) (s.writeU32 (p + o) v) := rfl
theorem run_put64 {v : UInt64} {f : Unit → SolanaM β} : At (storeU64 p o v >>= f) s = At (f ()) (s.writeU64 (p + o) v) := rfl
theorem run_raw8 {q : UInt64} {f : UInt8 → SolanaM β} : At (rawLoadU8 q >>= f) s = At (f (s.readU8 q)) s := rfl
theorem run_rawput8 {q : UInt64} {v : UInt8} {f : Unit → SolanaM β} : At (rawStoreU8 q v >>= f) s = At (f ()) (s.writeU8 q v) := rfl
theorem run_rawlast8 {q : UInt64} {v : UInt8} : At (rawStoreU8 q v) s = .ok () (s.writeU8 q v) := rfl
theorem run_raw16 {q : UInt64} {f : UInt16 → SolanaM β} : At (rawLoadU16 q >>= f) s = At (f (s.readU16 q)) s := rfl
theorem run_rawput16 {q : UInt64} {v : UInt16} {f : Unit → SolanaM β} : At (rawStoreU16 q v >>= f) s = At (f ()) (s.writeU16 q v) := rfl
theorem run_rawlast16 {q : UInt64} {v : UInt16} : At (rawStoreU16 q v) s = .ok () (s.writeU16 q v) := rfl
theorem run_raw32 {q : UInt64} {f : UInt32 → SolanaM β} : At (rawLoadU32 q >>= f) s = At (f (s.readU32 q)) s := rfl
theorem run_rawput32 {q : UInt64} {v : UInt32} {f : Unit → SolanaM β} : At (rawStoreU32 q v >>= f) s = At (f ()) (s.writeU32 q v) := rfl
theorem run_rawlast32 {q : UInt64} {v : UInt32} : At (rawStoreU32 q v) s = .ok () (s.writeU32 q v) := rfl
theorem run_raw64 {q : UInt64} {f : UInt64 → SolanaM β} : At (rawLoadU64 q >>= f) s = At (f (s.readU64 q)) s := rfl
theorem run_rawput64 {q : UInt64} {v : UInt64} {f : Unit → SolanaM β} : At (rawStoreU64 q v >>= f) s = At (f ()) (s.writeU64 q v) := rfl
theorem run_rawlast64 {q : UInt64} {v : UInt64} : At (rawStoreU64 q v) s = .ok () (s.writeU64 q v) := rfl
theorem run_last8 {v : UInt8} : At (storeU8 p o v) s = .ok () (s.writeU8 (p + o) v) := rfl
theorem run_last16 {v : UInt16} : At (storeU16 p o v) s = .ok () (s.writeU16 (p + o) v) := rfl
theorem run_last32 {v : UInt32} : At (storeU32 p o v) s = .ok () (s.writeU32 (p + o) v) := rfl
theorem run_last64 {v : UInt64} : At (storeU64 p o v) s = .ok () (s.writeU64 (p + o) v) := rfl
theorem run_check {c : Bool} {f : Unit → SolanaM β} : At (SolanaM.require c e >>= f) s = if c = true then At (f ()) s else .err e s := by
  cases c
  all_goals rfl
theorem run_ite {c : Prop} [Decidable c] {a b : SolanaM β} : At (if c then a else b) s = if c then At a s else At b s := by
  split
  all_goals rfl
theorem run_done {a : α} : At (pure a : SolanaM α) s = .ok a s := rfl
theorem and_ite {a b : Prop} [Decidable a] [Decidable b] {x y : SvmStep β} : (if a ∧ b then x else y) = if a then if b then x else y else y := by
  by_cases h : a
  all_goals simp only [h, true_and, false_and, ite_true, ite_false]
theorem both_if {c : Prop} [Decidable c] {x y x' y' : SvmStep β} (h : c → x = x') (g : ¬ c → y = y') : (if c then x else y) = if c then x' else y' := by
  split
  · exact h ‹_›
  · exact g ‹_›
theorem left_if {c : Prop} [Decidable c] {x y z : SvmStep β} (h : c) (g : x = z) : (if c then x else y) = z := (ite_eq_left h).trans g
theorem right_if {c : Prop} [Decidable c] {x y z : SvmStep β} (h : c) (g : z = x) : z = (if c then x else y) := g.trans (ite_eq_left h).symm
theorem both_call {m : SolanaM α} {f g : α → SolanaM β} (h : ∀ a t, At (f a) t = At (g a) t) : At (m >>= f) s = At (m >>= g) s := by
  change SolanaM.bind m f s = SolanaM.bind m g s
  unfold SolanaM.bind
  cases m s
  · exact h _ _
  · rfl
theorem both_ite_call {c : Prop} [Decidable c] {a b a' b' : SolanaM α} {f g : α → SolanaM β} (h : c → At a s = At a' s) (h' : ¬ c → At b s = At b' s)
    (r : ∀ x t, At (f x) t = At (g x) t) : At ((if c then a else b) >>= f) s = At ((if c then a' else b') >>= g) s := by
  change SolanaM.bind _ f s = SolanaM.bind _ g s
  have e : (if c then a else b) s = (if c then a' else b') s := by
    split
    · exact h ‹_›
    · exact h' ‹_›
  unfold SolanaM.bind
  rw [e]
  cases (if c then a' else b') s
  · exact r _ _
  · rfl
theorem left_ite_call {c : Prop} [Decidable c] {a b : SolanaM α} {f : α → SolanaM β} {z : SvmStep β} (h : c → At (a >>= f) s = z) (h' : ¬ c → At (b >>= f) s = z) :
    At ((if c then a else b) >>= f) s = z := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem right_ite_call {c : Prop} [Decidable c] {a b : SolanaM α} {f : α → SolanaM β} {z : SvmStep β} (h : c → z = At (a >>= f) s) (h' : ¬ c → z = At (b >>= f) s) :
    z = At ((if c then a else b) >>= f) s := (left_ite_call (fun q => (h q).symm) fun q => (h' q).symm).symm
variable {z : SvmStep β}
theorem to_left {x y : SvmStep β} (e : x = y) (g : y = z) : x = z := e.trans g
theorem to_right {x y : SvmStep β} (e : x = y) (g : z = y) : z = x := g.trans e.symm
theorem run_assoc {γ : Type} {m : SolanaM γ} {f : γ → SolanaM α} {g : α → SolanaM β} : At ((m >>= f) >>= g) s = At (m >>= fun x => f x >>= g) s := by
  change SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun x => SolanaM.bind (f x) g) s
  unfold SolanaM.bind
  cases m s
  all_goals rfl
theorem run_pure {a : α} {f : α → SolanaM β} : At ((pure a : SolanaM α) >>= f) s = At (f a) s := rfl
theorem run_fail {f : α → SolanaM β} : At ((SolanaM.fail e : SolanaM α) >>= f) s = .err e s := rfl
theorem last_fail : At (SolanaM.fail e : SolanaM β) s = .err e s := rfl
theorem last_check {c : Bool} : At (SolanaM.require c e) s = if c = true then .ok () s else .err e s := by
  cases c
  all_goals rfl
theorem last_u8 : At (loadU8 p o) s = .ok (s.readU8 (p + o)) s := rfl
theorem last_u16 : At (loadU16 p o) s = .ok (s.readU16 (p + o)) s := rfl
theorem last_u32 : At (loadU32 p o) s = .ok (s.readU32 (p + o)) s := rfl
theorem last_u64 : At (loadU64 p o) s = .ok (s.readU64 (p + o)) s := rfl
theorem check_and {a b : Bool} {f : Unit → SolanaM β} : At (SolanaM.require (a && b) e >>= f) s = At (SolanaM.require a e >>= fun _ => SolanaM.require b e >>= f) s := by
  cases a
  all_goals cases b
  all_goals rfl
theorem check_prop {c : Prop} {d : Decidable c} {f : Unit → SolanaM β} : At (SolanaM.require (@decide c d) e >>= f) s = @ite _ c d (At (f ()) s) (.err e s) := by
  cases d
  all_goals rfl
theorem head_is {m m' : SolanaM α} {f : α → SolanaM β} (e : m = m') : At (m >>= f) s = At (m' >>= f) s := by rw [e]
theorem side_is {x y : SvmStep β} (e : x = y) : x = y := e
theorem state_is {m : SolanaM β} {s' : SvmState} (e : s = s') : At m s = At m s' := by rw [e]
theorem last_is {m m' : SolanaM β} (e : m = m') : At m s = At m' s := by rw [e]
theorem ite_is {c c' : Prop} {d : Decidable c} {x y : SvmStep β} (e : c = c') : @ite _ c d x y = @ite _ c' (e ▸ d) x y := by subst e; rfl
theorem if_yes {c : Prop} {d : Decidable c} {x y : SvmStep β} (h : c) : @ite _ c d x y = x := ite_eq_left h
theorem if_no {c : Prop} {d : Decidable c} {x y : SvmStep β} (h : ¬ c) : @ite _ c d x y = y := ite_eq_right h
theorem step_if {c : Prop} {d d' : Decidable c} {x y x' y' : SvmStep β} (h : c → x = x') (g : ¬ c → y = y') : @ite _ c d x y = @ite _ c d' x' y' := by
  by_cases q : c
  · rw [if_yes q, if_yes q]; exact h q
  · rw [if_no q, if_no q]; exact g q
theorem first_then {p q : Prop} (a : p) (b : p → q) : q := b a
theorem via_left {γ : Type} (k : α → SolanaM γ) {m : SolanaM α} {f : α → SolanaM γ} {z : SvmStep γ} (h : ∀ a t, At (f a) t = At (k a) t) (g : At (m >>= k) s = z) : At (m >>= f) s = z :=
  (congrArg (fun f => (m >>= f) s) (funext fun a => funext fun t => h a t)).trans g
theorem via_right {γ : Type} (k : α → SolanaM γ) {m : SolanaM α} {f : α → SolanaM γ} {z : SvmStep γ} (h : ∀ a t, At (k a) t = At (f a) t) (g : z = At (m >>= k) s) : z = At (m >>= f) s :=
  g.trans (congrArg (fun f => (m >>= f) s) (funext fun a => funext fun t => h a t))
theorem meet_ll (P : Prop) {q : Prop} (a : P) (b : P → q) : q := b a
theorem meet_bl {γ : Type} (P : (α → SolanaM γ) → Prop) {m : SolanaM α} {f : α → SolanaM γ} {z : SvmStep γ} (a : P f) (b : P f → At (m >>= f) s = z) : At (m >>= f) s = z := b a
theorem meet_lb {γ : Type} (P : (α → SolanaM γ) → Prop) {m : SolanaM α} {f : α → SolanaM γ} {z : SvmStep γ} (a : P f) (b : P f → z = At (m >>= f) s) : z = At (m >>= f) s := b a
theorem meet_bb {γ : Type} (P : (α → SolanaM γ) → (β → SolanaM γ) → Prop) {m : SolanaM α} {f : α → SolanaM γ} {n : SolanaM β} {g : β → SolanaM γ}
    (a : P f g) (b : P f g → At (m >>= f) s = At (n >>= g) s) : At (m >>= f) s = At (n >>= g) s := b a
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
      `LeanSVM.Verify.Query.tag, `LeanSVM.Verify.Query.word, `LeanSVM.Verify.Query.byte, ``Fin.val_ofNat, ``Fin.val_zero, ``Fin.val_one, ``bind_assoc, ``pure_bind, ``bind_done_eq, ``ge_zero_eq, ``ge_ofNat_zero_eq, ``decide_true, ``require_true_eq,
      `LeanSVM.Verify.DslEvent.verifiedBody, `LeanSVM.Writes.nil, `LeanSVM.Verify.DslBranch.condWrites, `LeanSVM.Verify.DslBranch.whenWrites, `LeanSVM.Verify.DslBranch.appendWrites] ++ slotLemmas
def baseText (all : Array Name) : String := ", ".intercalate (all.map fun n => if n.getRoot == `PortEq then "@" ++ n.getString! else toString n).toList

/-! ### Both versions, action by action -/

/-- The program of `At m s`. -/
def prog (e : Expr) : Expr := if e.isAppOf ``At && e.getAppNumArgs == 3 then e.getArg! 1 else e
/-- One side of the goal: a computation applied to a state. -/
inductive View where
  | bind (m : Expr)             -- `(m >>= f) s`
  | last (m : Expr)             -- `m s`
  | cond (c : Expr)             -- `if c then x else y`, both sides steps
  | done
  | wait                        -- a continuation that the other side has not reached
def view (e : Expr) : MetaM View := do
  if e.isAppOf ``At then
    let m ← whnfCore (prog e)
    if m.isAppOf ``Bind.bind && m.getAppNumArgs == 6 then return .bind (← whnfCore (m.getArg! 4)) else return .last m
  let e ← whnfCore e
  match e.getAppFnArgs with
  | (``ite, #[_, c, _, _, _]) => return .cond c
  | _ => return .done

/-- Lemmas that run one action, by its name: before other actions, and as the last one. -/
def runs : Name → Option (String × String)
  | ``LeanSVM.loadU8 => some ("run_u8", "last_u8") | ``LeanSVM.loadU16 => some ("run_u16", "last_u16")
  | ``LeanSVM.loadU32 => some ("run_u32", "last_u32") | ``LeanSVM.loadU64 => some ("run_u64", "last_u64")
  | ``LeanSVM.rawLoadU8 => some ("run_raw8", "") | ``LeanSVM.rawLoadU16 => some ("run_raw16", "")
  | ``LeanSVM.rawLoadU32 => some ("run_raw32", "") | ``LeanSVM.rawLoadU64 => some ("run_raw64", "")
  | ``LeanSVM.storeU8 => some ("run_put8", "run_last8") | ``LeanSVM.storeU16 => some ("run_put16", "run_last16")
  | ``LeanSVM.storeU32 => some ("run_put32", "run_last32") | ``LeanSVM.storeU64 => some ("run_put64", "run_last64")
  | ``LeanSVM.rawStoreU8 => some ("run_rawput8", "run_rawlast8") | ``LeanSVM.rawStoreU16 => some ("run_rawput16", "run_rawlast16")
  | ``LeanSVM.rawStoreU32 => some ("run_rawput32", "run_rawlast32") | ``LeanSVM.rawStoreU64 => some ("run_rawput64", "run_rawlast64")
  | ``LeanSVM.SolanaM.fail => some ("run_fail", "last_fail")
  | ``Pure.pure | ``LeanSVM.SolanaM.pure => some ("run_pure", "run_done")
  | ``Bind.bind => some ("run_assoc", "")
  | _ => none

/-- A tactic given as text, so that what runs here is what the finished file says; `@` stands before the names of the helpers. -/
def play (t : String) : TacticM Bool := do
  match Parser.runParserCategory (← getEnv) `tactic (t.replace "@" "PortEq.") with
  | .error e => throwError "{e}\n{t}"
  | .ok t => return (← observing? (evalTactic t)).isSome

/-- What to open in an action: the names in front, all that only this side mentions, or the function whatever the other side says. -/
inductive Open where | front | all | name
/-- The function in front; for a field of a structure also what the structure is. -/
partial def fronts (e : Expr) : MetaM (List Name) := do
  let some n := e.getAppFn.constName? | return []
  let some i ← getProjectionFnInfo? n | return [n]
  let some a := e.getAppArgs[i.numParams]? | return []
  fronts (← whnfCore a)

/-- What stands in front, for the trace. -/
partial def sketch (n : Nat) (e : Expr) : String := if n == 0 then ".." else match (prog e).getAppFn with
  | .const c _ => if c == ``Bind.bind && (prog e).getAppNumArgs == 6 then s!"({sketch (n - 1) ((prog e).getArg! 4)} >>= ..)" else c.getString!
  | .letE x t _ b _ => s!"{x.eraseMacroScopes}{if t.isForall then "()" else ""}; {sketch (n - 1) b}"
  | .mdata _ b => sketch n b
  | .fvar _ => "var" | .lam .. => "fun" | _ => "?"

/-- Is this condition known here? Up to `{ x := v, .. }.x = v`. -/
def knows (c : Expr) : MetaM Bool := do
  (← getLCtx).anyM fun d => do
    if d.isImplementationDetail then return false
    let t ← instantiateMVars d.type
    if t == c then return true
    if t.isForall || t.isLet || t.getAppFn != c.getAppFn then return false
    withReducible <| withoutModifyingState <| isDefEq t c

/-- A definition of the program that makes a record; numbers are structures too, but not of ours. -/
def isRecord (n : Name) : MetaM Bool := do
  if !(← unfoldable false n) then return false
  let env ← getEnv
  let some c := env.find? n | return false
  forallTelescope c.type fun _ t => return t.getAppFn.constName?.any fun s => isStructure env s && [`LeanSVM, `Percolator].contains s.getRoot

structure Walk where
  base : String
  lines : IO.Ref (Array String)
  left : IO.Ref Nat              -- steps that may still be made
  again : IO.Ref Nat             -- continuations that may still be compared in place, once per use
  same : IO.Ref (List (String × Nat)) -- continuations already compared, with their number of arguments
  names : IO.Ref Nat             -- names given to shared continuations
def Walk.say (w : Walk) (depth : Nat) (t : String) : TacticM Unit := w.lines.modify (·.push ("".pushn ' ' (2 * depth) ++ t.replace "@" "PortEq."))
def Walk.does (w : Walk) (depth : Nat) (t : String) : TacticM Bool := do
  if let some f ← IO.getEnv "PORT_TIMES" then (← IO.FS.Handle.mk f .append).putStr s!"{← IO.monoMsNow} "
  let t0 ← IO.monoMsNow
  let before ← saveState
  -- a step that runs out of recursion depth does not apply; Lean's own `try` lets that error through
  let ok ← tryCatchRuntimeEx (play t) fun _ => do before.restore; return false
  if let some f ← IO.getEnv "PORT_TIMES" then
    (← IO.FS.Handle.mk f .append).putStrLn s!"{(← IO.monoMsNow) - t0} ms {if ok then "" else "(no) "}{(t.replace "\n" " ").take 230}"
  if ok then w.say depth t; return true else return false

/-- A continuation takes some values and is a program; the types of the values. -/
def jump? (type : Expr) : MetaM (Option (Array Expr)) := forallTelescope type fun xs b => do
  if b.isAppOf ``LeanSVM.SolanaM then return some (← xs.mapM fun x => (inferType x : MetaM Expr)) else return none
/-- The `have x := v; ..` in front, if there is one: is it a continuation, and how many of the same sort follow each other? -/
partial def lets (e : Expr) : MetaM (Option (Bool × Nat)) := do
  let e := prog e
  let f := e.getAppFn.consumeMData
  if f.isLet then
    let some k := kind f | return none
    return some (k, count k f)
  if f.isConstOf ``Bind.bind && e.getAppNumArgs == 6 then lets (e.getArg! 4) else return none
where
  kind : Expr → Option Bool
    | .letE _ t _ _ _ => some (isJump t)
    | _ => none
  isJump : Expr → Bool
    | .forallE _ _ b _ => isJump b
    | .mdata _ b => isJump b
    | t => t.isAppOf ``LeanSVM.SolanaM
  count (k : Bool) : Expr → Nat
    | .letE _ t _ b _ => if isJump t == k then 1 + count k b else 0
    | .mdata _ b => count k b
    | _ => 0
def Walk.must (w : Walk) (depth : Nat) (t : String) : TacticM Unit := do unless ← w.does depth t do throwError "port_eq: the step fails: {t}"

mutual
/-- Lean writes what follows an `if` once, as `have jp := fun .. => ..`. Both versions of it are compared once and are one name afterwards. -/
partial def Walk.shared (w : Walk) (depth : Nat) (jumps : Bool) : TacticM Unit := do
  let mut sides : Array (Array (String × Array Expr)) := #[]
  for left in [true, false] do
    let some (_, l, r) := (← instantiateMVars (← (← getMainGoal).getType)).eq? | throwError "port_eq: not an equation"
    let some (kind, count) ← lets (if left then l else r) | sides := sides.push #[]; continue
    if kind != jumps then sides := sides.push #[]; continue
    let k ← w.names.get
    w.names.set (k + count)
    let ns := (List.range count).map fun i => s!"j{k + i}"
    -- only the ones in front, and on the side that stands left
    unless left do w.must depth "refine Eq.symm ?_"
    w.must depth s!"extract_lets +onlyGivenNames -merge {" ".intercalate ns}"
    unless left do w.must depth "refine Eq.symm ?_"
    let (value, jumps) ← (← getMainGoal).withContext do
      let mut value := #[]; let mut jumps := #[]
      for d in (← getLCtx) do
        let n := d.userName.toString
        if !ns.contains n then continue
        -- a continuation takes some values and is a program; anything else is a value
        let args ← jump? d.type
        match args with
        | some a => jumps := jumps.push (n, a)
        | none => value := value.push n
      return (value, jumps)
    for n in value do w.must depth s!"subst {n}"
    sides := sides.push jumps
  let left := sides[0]!; let right := sides[1]!
  let isBind (e : Expr) : Bool := (prog e).isAppOf ``Bind.bind && (prog e).getAppNumArgs == 6
  let goalBinds : TacticM (Bool × Bool) := do
    let some (_, l, r) := (← instantiateMVars (← (← getMainGoal).getType)).eq? | return (false, false)
    return (isBind l, isBind r)
  let mut rest : Array (String × Array Expr) := right
  let mut unpaired : Array (String × Array Expr) := #[]
  for (n, args) in left do
    let some i := (← rest.findIdxM? fun (_, args') => do if args'.size == args.size then (args'.zip args).allM fun (x, y) => isDefEq x y else return false) | if right.isEmpty then unpaired := unpaired.push (n, args) else w.must depth s!"subst {n}"
    let m := rest[i]!.1
    rest := rest.eraseIdx! i
    let (bl, br) ← goalBinds
    let at_ ← saveState; let lines ← w.lines.get; let known ← w.same.get
    let xs := " ".intercalate ((List.range args.size).map (s!"x{·}"))
    let call (j : String) (k : String) (b : Bool) := if b then s!"@At (({j} {xs} : LeanSVM.SolanaM _) >>= {k}) t" else s!"@At ({j} {xs}) t"
    let fs := (if bl then ["f"] else []) ++ (if br then ["g"] else [])
    let P := (if fs.isEmpty then "" else s!"fun {" ".intercalate fs} => ") ++ s!"∀ {xs} t, {call n "f" bl} = {call m "g" br}"
    try
      w.must depth s!"refine @meet_{if bl then "b" else "l"}{if br then "b" else "l"} ({P}) ?_ (fun same_{n} => ?_)"
      let [a, b] ← getGoals | throwError "port_eq: two goals"
      setGoals [a]
      w.say depth "·"
      w.must (depth + 1) s!"intro {" ".intercalate (List.replicate (args.size + 1) "_")}"
      w.must (depth + 1) s!"simp -zeta only [{n}, {m}]"
      w.go (depth + 1)
      setGoals [b]
      w.must depth s!"clear_value {n} {m}"
      w.same.set ((n, args.size) :: known)
    catch e =>
      if let some f ← IO.getEnv "PORT_TIMES" then (← IO.FS.Handle.mk f .append).putStrLn s!"FAILED {n} {m}: {(← e.toMessageData.toString)}"
      -- equal only together with what a branch knows, or not at all
      if (← w.again.get) == 0 then throw e
      w.again.modify (· - 1)
      at_.restore; w.lines.set lines; w.same.set known
      w.must depth s!"subst {n}"; w.must depth s!"subst {m}"
  -- one side has named what follows an `if`, the other has not: the rest there is that continuation
  for (jumps, onLeft) in [(if left.isEmpty then rest else #[], true), (if right.isEmpty then unpaired else #[], false)] do
    let some (_, l, r) := (← instantiateMVars (← (← getMainGoal).getType)).eq? | throwError "port_eq: not an equation"
    let e := prog (if onLeft then l else r)
    let mut used := ""
    let fits ← (← getMainGoal).withContext do
      if !isBind e then return none
      if !(← whnfCore (e.getArg! 4)).isAppOf ``ite then return none
      -- `Unit` and `PUnit` are one type
      jumps.reverse.findM? fun (_, args) => do if args.size == 1 then isDefEq args[0]! (e.getArg! 2) else return false
    if let some (j, _) := fits then
      let at_ ← saveState; let lines ← w.lines.get
      try
        w.must depth s!"refine @via_{if onLeft then "left" else "right"} (k := {j}) (fun _ _ => ?_) ?_"
        let [a, b] ← getGoals | throwError "port_eq: two goals"
        setGoals [a]
        w.say depth "·"
        w.must (depth + 1) s!"simp -zeta only [{j}]"
        w.go (depth + 1)
        setGoals [b]
        used := j
      catch e =>
        if (← w.again.get) == 0 then throw e
        w.again.modify (· - 1)
        at_.restore; w.lines.set lines
    for (m, _) in jumps do if m != used then w.must depth s!"subst {m}"
    if used != "" then w.must depth s!"clear_value {used}"
  if !left.isEmpty then for (m, _) in rest do w.must depth s!"subst {m}"
  w.go depth

partial def Walk.go (w : Walk) (depth : Nat) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if (← w.left.get) == 0 then throwError "port_eq: too many steps"
  w.left.modify (· - 1)
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, l, r) := t.eq? | throwError "port_eq: not an equation"
  if l == r then
    if ← w.does depth "rfl" then return
  -- `let (a, b) := x` is a `match`: reduced on its own, so that the `have`s behind it stay
  for (e, left) in [(l, true), (r, false)] do
    let m := prog e
    let inBind := m.isAppOf ``Bind.bind && m.getAppNumArgs == 6
    let m := if inBind then m.getArg! 4 else m
    if e.isAppOf ``At then if let some n := m.consumeMData.getAppFn.constName? then if ← isMatcher n then
      if ← w.does depth s!"refine @{if left then "to_left" else "to_right"} (@{if inBind then "head_is" else "last_is"} (by simp -zeta only; rfl)) ?_" then return ← w.go depth
  -- a record of the program (such as the accounts of a DSL handler) is opened as soon as it stands there: its fields are in addresses
  let (L0, R0) := (consts l, consts r)
  for (mine, yours, left) in [(L0, R0, true), (R0, L0, false)] do
    let mut records := #[]
    for n in mine.toList do if !yours.contains n then if ← isRecord n then records := records.push n
    if !records.isEmpty then
      if ← w.does depth s!"refine @{if left then "to_left" else "to_right"} (@side_is (by simp -zeta only [{", ".intercalate (records.map toString).toList}, {w.base}]; rfl)) ?_" then return ← w.go depth
  let (here, there) := (← lets l, ← lets r)
  let is (k : Bool) (x : Option (Bool × Nat)) := x.any (·.1 == k)
  -- a value is put in at once; a continuation waits until the other side has come to its own
  if is false here || is false there then return ← w.shared depth false
  if is true here && is true there then return ← w.shared depth true
  let waits := is true here || is true there
  if let some f ← IO.getEnv "PORT_TIMES" then (← IO.FS.Handle.mk f .append).putStrLn s!"AT {sketch 7 l}\n   {sketch 7 r}"
  let next (t : String) : TacticM Bool := do if ← w.does depth t then w.go depth; return true else return false
  let stuck : TacticM Unit := do do
    if let some f ← IO.getEnv "PORT_TIMES" then
      let hs ← g.withContext do (← getLCtx).foldlM (fun a d => do if d.isImplementationDetail || d.type.isForall || !(← isProp d.type) then return a else return a.push ((← ppExpr d.type).pretty 300)) #[]
      (← IO.FS.Handle.mk f .append).putStrLn s!"KNOWN\n{"\n".intercalate (hs.toList.drop (hs.size - 6))}"
    throwError "port_eq: the two sides differ\n{← firstDiff g}"
  -- each branch of a case split on its own
  let branches (t : String) : TacticM Bool := do
    unless ← w.does depth t do return false
    let gs ← getGoals
    for h in gs do
      setGoals [h]
      w.say depth "·"
      w.go (depth + 1)
    setGoals []
    return true
  g.withContext do
  let a ← if is true here then pure View.wait else view l
  let b ← if is true there then pure View.wait else view r
  let side (left : Bool) (e : String) : String := s!"refine @{if left then "to_left" else "to_right"} {e} ?_"
  -- a continuation that was compared already
  let front := match a with | .bind m | .last m => m | _ => l
  if let .fvar f := front.getAppFn then
    let n := (← f.getUserName).toString
    if let some (_, k) := (← w.same.get).find? (·.1 == n) then
      if ← next s!"refine (same_{n} {" ".intercalate (List.replicate (k + 1) "_")}).trans ?_" then return
  -- actions that need nothing from the other side
  for (v, left) in [(a, true), (b, false)] do
    match v with
    | .bind m =>
      if let some (one, _) := runs m.getAppFn.constName then if ← next (side left s!"@{one}") then return
      if m.isAppOf ``LeanSVM.SolanaM.require then
        let c ← whnfR (m.getArg! 0)
        let e := if c.isAppOf ``and || c.isAppOf ``Bool.and then "check_and" else if c.isAppOf ``Decidable.decide then "check_prop" else "run_check"
        if ← next (side left s!"@{e}") then return
    | .last m =>
      if let some (_, one) := runs m.getAppFn.constName then if one != "" then if ← next (side left s!"@{one}") then return
      if m.isAppOf ``LeanSVM.SolanaM.require then if ← next (side left "@last_check") then return
      if m.isAppOf ``ite then if ← next (side left "@run_ite") then return
    | .cond c =>
      if let some (_, x, y) := c.eq? then
        if x.isConstOf ``Bool.false && y.isConstOf ``Bool.true then if ← next (side left "(@if_no Bool.false_ne_true)") then return
        if x.isConstOf ``Bool.true && y.isConstOf ``Bool.true then if ← next (side left "(@if_yes rfl)") then return
      let known ← knows c
      if known then if ← next (side left "(@if_yes (by assumption))") then return
      let no := mkNot c
      let known ← knows no
      if known then if ← next (side left "(@if_no (by assumption))") then return
    | .done | .wait => pure ()
  -- the same action on both sides
  match a, b with
  | .bind _, .bind _ =>
    -- states that are written differently are not compared by computing: that takes forever
    let how := if l.getArg! 2 == r.getArg! 2 then "" else "with_reducible "
    if ← next (how ++ "refine @both_call (fun _ _ => ?_)") then return
  | .cond _, .cond _ => if ← branches "refine @step_if (fun _ => ?_) (fun _ => ?_)" then return
  | .wait, _ | _, .wait => pure ()
  | _, _ => if ← w.does depth "with_reducible rfl" then return
  if let (.last m, .last m') := (a, b) then if m.getAppFn.isFVar && m.getAppFn == m'.getAppFn then if ← w.does depth "rfl" then return
  -- different: open what stands there, and nothing else
  let headOf : View → Option Expr
    | .bind m | .last m => some m
    | .cond c => some c
    | .done | .wait => none
  let names (e : Option Expr) : NameSet := (e.map consts).getD {}
  let (A, B) := (names (headOf a), names (headOf b))
  let failed ← IO.mkRef (#[] : Array String)
  let open_ (how : Open) (left : Bool) (v : View) (mine yours whole : NameSet) : TacticM Bool := do
    let some e := headOf v | return false
    let way := match v with | .bind _ => "head_is" | .last _ => "last_is" | _ => "ite_is"
    let try_ (names : Array Name) : TacticM Bool := do
      let shown := ", ".intercalate ((names.map toString).toList ++ [w.base])
      let t := side left s!"(@{way} (by simp -zeta only [{shown}]; rfl))"
      -- no change is no step
      if (← failed.get).contains t then return false
      failed.modify (·.push t)
      let before := e
      let saved ← saveState
      let lines ← w.lines.get
      if ← w.does depth t then
        let t' ← instantiateMVars (← (← getMainGoal).getType)
        let some (_, l', r') := t'.eq? | return false
        if headOf (← view (if left then l' else r')) == some before then saved.restore; w.lines.set lines; return false
        w.go depth; return true
      return false
    -- the rules of the DSL alone, where there is something for them
    if !e.isAppOf ``ite || (consts e).any fun n => `LeanSVM.Verify |>.isPrefixOf n then if ← try_ #[] then return true
    match how with
    | .front =>
      let mut front := #[]
      for n in ← fronts e do if !whole.contains n then if ← unfoldable true n then front := front.push n
      if !front.isEmpty then return ← try_ front
      return false
    | .all =>
      let mut own := #[]; let mut lib := #[]
      for n in mine.toList do if !yours.contains n then
        if ← unfoldable false n then own := own.push n else if ← unfoldable true n then lib := lib.push n
      if !own.isEmpty then if ← try_ own then return true
      if !lib.isEmpty then if ← try_ (own ++ lib) then return true
      return false
    | .name => if let some n := e.getAppFn.constName? then if ← unfoldable true n then return ← try_ #[n]
               return false
  let (L, R) := (consts l, consts r)
  -- the same call with other arguments: open what only one of them mentions
  let f? (v : View) := (headOf v).bind (·.getAppFn.constName?)
  if (f? a).isSome && f? a == f? b && f? a != some ``ite then
    if ← open_ .all true a A B R then return
    if ← open_ .all false b B A L then return
  -- the action in front, if the other side never mentions it
  if ← open_ .front true a A B R then return
  if ← open_ .front false b B A L then return
  let front (v : View) : Bool := match v with | .bind m => m.isAppOf ``ite | _ => false
  if waits && (front a || front b) then return ← w.shared depth true
  -- an `if` before other actions
  if let (.bind m, .bind m') := (a, b) then if m.isAppOf ``ite && m'.isAppOf ``ite then if ← withReducible <| withoutModifyingState <| isDefEq (m.getArg! 1) (m'.getArg! 1) then
    if ← branches "refine @both_ite_call (fun _ => ?_) (fun _ => ?_) (fun _ _ => ?_)" then return
  if let .bind m := a then if m.isAppOf ``ite then if ← branches "refine @left_ite_call (fun _ => ?_) (fun _ => ?_)" then return
  if let .bind m := b then if m.isAppOf ``ite then if ← branches "refine @right_ite_call (fun _ => ?_) (fun _ => ?_)" then return
  for how in [Open.all, Open.name] do
    if ← open_ how true a A B R then return
    if ← open_ how false b B A L then return
  if waits then return ← w.shared depth true
  -- the same program: the states may be written differently
  if l.isAppOf ``At && r.isAppOf ``At then
    let (s, s') := (l.getArg! 2, r.getArg! 2)
    let (S, S') := (consts s, consts s')
    for (mine, yours, left) in [(S, S', true), (S', S, false)] do
      let mut names := #[]
      for n in mine.toList do if !yours.contains n then if ← unfoldable false n then names := names.push n
      if !names.isEmpty then
        if ← next (side left s!"(@state_is (by simp -zeta only [{", ".intercalate ((names.map toString).toList ++ [w.base])}]; rfl))") then return
  stuck

end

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

/-- The proof as plain Lean, line by line, for port.py. -/
def writeScript (lines : Array String) : TacticM Unit := do
  if let some f ← IO.getEnv "PORT_SCRIPT" then IO.FS.writeFile f ("\n".intercalate lines.toList ++ "\n")

elab "port_eq" : tactic => do
  if let some file ← IO.getEnv "PORT_USES" then
    let some (_, _, r) := (← instantiateMVars (← (← getMainGoal).getType)).eq? | throwError "port_eq: not an equation"
    writeUses file r
  -- a constant or a function without state: equal by computing
  if let some (t, _, _) := (← instantiateMVars (← (← getMainGoal).getType)).eq? then
    if !(t.isAppOf ``LeanSVM.SolanaM) then
      evalTactic (← `(tactic| first | rfl | decide | fail "port_eq: not equal by computing"))
      writeScript #["first | rfl | decide"]; return
  let here := baseLemmas.filter (← getEnv).contains
  let w : Walk := { base := baseText here, lines := ← IO.mkRef #[], left := ← IO.mkRef 3000, names := ← IO.mkRef 0, again := ← IO.mkRef 4, same := ← IO.mkRef [] }
  let _ ← w.does 0 "funext s"
  let _ ← w.does 0 "change @At _ s = @At _ s"
  w.go 0
  writeScript (← w.lines.get)
end PortEq
