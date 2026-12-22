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

/-! Stores: two runs of them leave the same memory, in any order, by whole words or by parts. This holds for every memory. -/
section Stores
open LeanSVM
/-- Byte `i` of a word. -/
def byt (v : UInt64) (i : UInt64) : UInt8 := (v >>> (8 * i)).toUInt8
/-- Bytes written at offsets from `p`, the oldest first. -/
def puts (s : SvmState) (p : UInt64) : List (UInt64 × UInt8) → SvmState
  | [] => s
  | w :: l => puts (s.writeU8 (p + w.1) w.2) p l
/-- The byte at offset `k` after `l`, if it was `d`. -/
def got (k : UInt64) (d : UInt8) : List (UInt64 × UInt8) → UInt8
  | [] => d
  | w :: l => got k (if k.toNat = w.1.toNat then w.2 else d) l
def agree (d : UInt64 → UInt8) (l l' : List (UInt64 × UInt8)) : List (UInt64 × UInt8) → Prop
  | [] => True
  | w :: ks => got w.1 (d w.1) l = got w.1 (d w.1) l' ∧ agree d l l' ks
theorem puts_mem (s : SvmState) (p k : UInt64) (l) : (puts s p l).mem (p + k) = got k (s.mem (p + k)) l := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih =>
    rw [puts, got, ih]
    congr 1
    simp only [SvmState.writeU8, beq_iff_eq, UInt64.add_right_inj, UInt64.toNat_inj]
theorem puts_away (s : SvmState) (p a : UInt64) (l : List (UInt64 × UInt8)) (h : ∀ w ∈ l, a ≠ p + w.1) : (puts s p l).mem a = s.mem a := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih =>
    rw [puts, ih _ fun x hx => h x (.tail _ hx)]
    simp only [SvmState.writeU8, beq_iff_eq, h w (.head _), ite_false]
theorem puts_rest (s : SvmState) (p : UInt64) (l) : puts s p l = { s with mem := (puts s p l).mem } := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => rw [puts, ih]; rfl
theorem agree_all {d l l'} {ks : List (UInt64 × UInt8)} (h : agree d l l' ks) : ∀ w ∈ ks, got w.1 (d w.1) l = got w.1 (d w.1) l' := by
  induction ks with
  | nil => exact fun _ h => nomatch h
  | cons w ks ih => intro x hx; cases hx with
    | head => exact h.1
    | tail _ m => exact ih h.2 x m
theorem puts_same {s s' : SvmState} {p : UInt64} {l l'} (e : s = s') (h : agree (fun k => s.mem (p + k)) l l' (l ++ l')) : puts s p l = puts s' p l' := by
  subst e
  have m : (puts s p l).mem = (puts s p l').mem := by
    funext a
    by_cases x : ∃ w ∈ l ++ l', a = p + w.1
    · obtain ⟨w, hw, rfl⟩ := x
      rw [puts_mem, puts_mem]; exact agree_all h w hw
    · have no : ∀ w ∈ l ++ l', a ≠ p + w.1 := fun w hw e => x ⟨w, hw, e⟩
      rw [puts_away _ _ _ _ fun w hw => no w (List.mem_append_left _ hw), puts_away _ _ _ _ fun w hw => no w (List.mem_append_right _ hw)]
  rw [puts_rest s p l, puts_rest s p l', m]
theorem puts_puts (s : SvmState) (p : UInt64) (l l') : puts (puts s p l) p l' = puts s p (l ++ l') := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => exact ih _
theorem put8 (s : SvmState) (p k : UInt64) (v : UInt8) : s.writeU8 (p + k) v = puts s p [(k, v)] := rfl
theorem bits8 {a b : UInt8} (h : ∀ i, i < 8 → a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b :=
  UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => h i hi)
theorem byt_bit (v : UInt64) (k : UInt64) (i : Nat) (hn : k.toNat < 8) (hi : i < 8) :
    (byt v k).toBitVec.getLsbD i = v.toBitVec.getLsbD (8 * k.toNat + i) := by
  have : (8 * k).toNat % 64 = 8 * k.toNat := by
    rw [UInt64.toNat_mul]; change 8 * k.toNat % 2 ^ 64 % 64 = _; omega
  simp [byt, hi]
  congr 2
  omega
theorem byt32_0 (v : UInt32) : v.toUInt16.toUInt8 = byt v.toUInt64 0 := bits8 fun i hi => by
  rw [byt_bit _ _ _ (by decide) hi]
  simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  change _ = (decide (0 + i < 64) && v.toBitVec.getLsbD (0 + i)); simp only [Nat.zero_add, hi, show i < 16 by omega, show i < 64 by omega, decide_true, Bool.true_and]
theorem byt32_1 (v : UInt32) : (v.toUInt16 >>> 8).toUInt8 = byt v.toUInt64 1 := bits8 fun i hi => by
  rw [byt_bit _ _ _ (by decide) hi]
  simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (BitVec.setWidth 16 v.toBitVec >>> 8).getLsbD i) = (decide (8 + i < 64) && v.toBitVec.getLsbD (8 + i))
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hi, show 8 + i < 16 by omega, show 8 + i < 64 by omega, decide_true, Bool.true_and]
theorem byt32_shift (v : UInt32) (k : UInt64) (h : k.toNat < 2) : byt (v >>> 16).toUInt64 k = byt v.toUInt64 (k + 2) := bits8 fun i hi => by
  have e : (k + 2).toNat = k.toNat + 2 := by rw [UInt64.toNat_add]; change (k.toNat + 2) % 2 ^ 64 = _; omega
  rw [byt_bit _ _ _ (by omega) hi, byt_bit _ _ _ (by omega) hi, e]
  simp only [UInt32.toBitVec_toUInt64, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
  change (_ && (v.toBitVec >>> 16).getLsbD _) = _
  simp only [BitVec.getLsbD_ushiftRight, show 8 * k.toNat + i < 64 by omega, show 8 * (k.toNat + 2) + i < 64 by omega, decide_true, Bool.true_and]
  congr 1; omega
theorem byt_low (v : UInt64) (k : UInt64) (h : k.toNat < 4) : byt v.toUInt32.toUInt64 k = byt v k := bits8 fun i hi => by
  rw [byt_bit _ _ _ (by omega) hi, byt_bit _ _ _ (by omega) hi]
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, show 8 * k.toNat + i < 32 by omega, show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]
theorem byt_high (v : UInt64) (k : UInt64) (h : k.toNat < 4) : byt (v >>> 32).toUInt32.toUInt64 k = byt v (k + 4) := bits8 fun i hi => by
  have e : (k + 4).toNat = k.toNat + 4 := by rw [UInt64.toNat_add]; change (k.toNat + 4) % 2 ^ 64 = _; omega
  rw [byt_bit _ _ _ (by omega) hi, byt_bit _ _ _ (by omega) hi, e]
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
  change (_ && (_ && (v.toBitVec >>> 32).getLsbD _)) = _
  simp only [BitVec.getLsbD_ushiftRight, show 8 * k.toNat + i < 32 by omega, show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]
  congr 1; omega
theorem put32 (s : SvmState) (p k : UInt64) (v : UInt32) : s.writeU32 (p + k) v =
    puts s p [(k, byt v.toUInt64 0), (k + 1, byt v.toUInt64 1), (k + 2, byt v.toUInt64 2), (k + 3, byt v.toUInt64 3)] := by
  simp only [SvmState.writeU32, SvmState.writeU16, puts, UInt64.add_assoc, byt32_0, byt32_1, byt32_shift _ 0 (by decide), byt32_shift _ 1 (by decide)]
  rfl
theorem put64 (s : SvmState) (p k : UInt64) (v : UInt64) : s.writeU64 (p + k) v =
    puts s p [(k, byt v 0), (k + 1, byt v 1), (k + 2, byt v 2), (k + 3, byt v 3), (k + 4, byt v 4), (k + 5, byt v 5), (k + 6, byt v 6), (k + 7, byt v 7)] := by
  simp only [SvmState.writeU64, UInt64.add_assoc, put32, puts_puts, List.cons_append, List.nil_append, byt_low v 0 (by decide), byt_low v 1 (by decide),
    byt_low v 2 (by decide), byt_low v 3 (by decide), byt_high v 0 (by decide), byt_high v 1 (by decide), byt_high v 2 (by decide), byt_high v 3 (by decide)]
  rfl
/-- The bytes of a word that was read. -/
theorem read32_bit (s : SvmState) (a : UInt64) (i : Nat) (hi : i < 32) : (s.readU32 a).toBitVec.getLsbD i =
    if i < 8 then (s.mem a).toBitVec.getLsbD i else if i < 16 then (s.mem (a + 1)).toBitVec.getLsbD (i - 8)
    else if i < 24 then (s.mem (a + 2)).toBitVec.getLsbD (i - 16) else (s.mem (a + 3)).toBitVec.getLsbD (i - 24) := by
  have z (b : UInt8) (k : Nat) (h : 8 ≤ k) : b.toBitVec.getLsbD k = false := BitVec.getLsbD_of_ge _ _ h
  simp only [SvmState.readU32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  split
  · simp [show i < 16 by omega, show i < 24 by omega, *]
  · split
    · simp [show i < 24 by omega, *, z _ i (by omega)]
    · split
      · simp [*, z _ i (by omega), z _ (i - 8) (by omega)]
      · simp [*, z _ i (by omega), z _ (i - 8) (by omega), z _ (i - 16) (by omega)]
theorem byt_read32 (s : SvmState) (a k : UInt64) (h : k.toNat < 4) : byt (s.readU32 a).toUInt64 k = s.mem (a + k) := bits8 fun i hi => by
  rw [byt_bit _ _ _ (by omega) hi, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, read32_bit _ _ _ (by omega)]
  simp only [show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]
  have c : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
  rcases c with c | c | c | c
  · obtain rfl : k = 0 := UInt64.toNat_inj.mp c
    rw [ite_eq_left (by rw [c]; omega), c, UInt64.add_zero]; congr 1; omega
  · obtain rfl : k = 1 := UInt64.toNat_inj.mp c
    rw [ite_eq_right (by rw [c]; omega), ite_eq_left (by rw [c]; omega), c]; congr 1; omega
  · obtain rfl : k = 2 := UInt64.toNat_inj.mp c
    rw [ite_eq_right (by rw [c]; omega), ite_eq_right (by rw [c]; omega), ite_eq_left (by rw [c]; omega), c]; congr 1; omega
  · obtain rfl : k = 3 := UInt64.toNat_inj.mp c
    rw [ite_eq_right (by rw [c]; omega), ite_eq_right (by rw [c]; omega), ite_eq_right (by rw [c]; omega), c]; congr 1; omega
theorem byt_or (a b k : UInt64) : byt (a ||| b) k = byt a k ||| byt b k := by rw [byt, UInt64.shiftRight_or, UInt64.toUInt8_or]; rfl
theorem byt_and (a b k : UInt64) : byt (a &&& b) k = byt a k &&& byt b k := by rw [byt, UInt64.shiftRight_and, UInt64.toUInt8_and]; rfl
theorem byt_not (a k : UInt64) (h : k.toNat < 8) : byt (~~~a) k = ~~~byt a k := bits8 fun i hi => by
  rw [byt_bit _ _ _ h hi, UInt64.toBitVec_not, UInt8.toBitVec_not, BitVec.getLsbD_not, BitVec.getLsbD_not, byt_bit _ _ _ h hi]
  simp only [show 8 * k.toNat + i < 64 by omega, hi]
theorem byt_shl (a n k : UInt64) (h : k.toNat < 8) (m : n.toNat % 8 = 0 ∧ n.toNat < 64) :
    byt (a <<< n) k = if k.toNat < n.toNat / 8 then 0 else byt a (UInt64.ofNat (k.toNat - n.toNat / 8)) := bits8 fun i hi => by
  have sh : (a <<< n).toBitVec.getLsbD (8 * k.toNat + i) = (!decide (8 * k.toNat + i < n.toNat) && a.toBitVec.getLsbD (8 * k.toNat + i - n.toNat)) := by
    rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
    have : (n.toBitVec % 64).toNat = n.toNat := by rw [BitVec.toNat_umod]; exact Nat.mod_eq_of_lt m.2
    rw [this]; simp only [show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]
  rw [byt_bit _ _ _ h hi, sh]
  split
  · simp only [show 8 * k.toNat + i < n.toNat by omega, decide_true, Bool.not_true, Bool.false_and]
    exact (BitVec.getLsbD_zero).symm
  · have e : (UInt64.ofNat (k.toNat - n.toNat / 8)).toNat = k.toNat - n.toNat / 8 := by rw [UInt64.toNat_ofNat']; omega
    rw [byt_bit _ _ _ (by omega) hi, e]
    simp only [show ¬ 8 * k.toNat + i < n.toNat by omega, decide_false, Bool.not_false, Bool.true_and]
    congr 1; omega
theorem byt_u32 (v : UInt32) (k : UInt64) (h : 4 ≤ k.toNat ∧ k.toNat < 8) : byt v.toUInt64 k = 0 := bits8 fun i hi => by
  rw [byt_bit _ _ _ h.2 hi, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]
  exact (BitVec.getLsbD_zero).symm
theorem byt_u8 (v : UInt8) (k : UInt64) (h : k.toNat < 8) : byt v.toUInt64 k = if k.toNat = 0 then v else 0 := bits8 fun i hi => by
  rw [byt_bit _ _ _ h hi, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  split
  · simp only [show 8 * k.toNat + i < 64 by omega, decide_true, Bool.true_and]; congr 1; omega
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), Bool.and_false]; exact (BitVec.getLsbD_zero).symm
theorem byt_read (s : SvmState) (a k : UInt64) (h : k.toNat < 8) : byt (s.readU64 a) k = s.mem (a + k) := by
  unfold SvmState.readU64
  rw [byt_or, byt_shl _ _ _ h (by decide)]
  change _ ||| (if k.toNat < 4 then 0 else byt _ (UInt64.ofNat (k.toNat - 4))) = _
  split
  · rename_i l; rw [byt_read32 _ _ _ l, UInt8.or_zero]
  · have e : UInt64.ofNat (k.toNat - 4) = k - 4 := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_ofNat', UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 4 ≤ _; omega))]; change _ = _ - 4; omega)
    have e' : (k - 4).toNat = k.toNat - 4 := by rw [← e, UInt64.toNat_ofNat']; omega
    rw [e, byt_u32 _ _ (by omega), byt_read32 _ _ _ (by omega), UInt8.zero_or, UInt64.add_assoc, UInt64.add_comm 4, UInt64.sub_add_cancel]
theorem byt_num (n : Nat) (k : UInt64) (h : k.toNat < 8) : byt (no_index (OfNat.ofNat n)) k = UInt8.ofNat (n % 2 ^ 64 / 2 ^ (8 * k.toNat)) := by
  apply UInt8.toNat_inj.mp
  have : (8 * k).toNat % 64 = 8 * k.toNat := by
    rw [UInt64.toNat_mul]; change 8 * k.toNat % 2 ^ 64 % 64 = _; omega
  rw [byt, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, this, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']; rfl
theorem and_ff (a : UInt8) : a &&& 255 = a := UInt8.and_neg_one
theorem and_not_ff (a : UInt8) : a &&& ~~~255 = 0 := UInt8.and_zero ..
theorem and_not_zero (a : UInt8) : a &&& ~~~0 = a := UInt8.and_neg_one

/-! Runs of stores by words: `n` counts words from `p`; a store of a part is a change of its word. -/
def word (s : SvmState) (p : UInt64) (n : Nat) : UInt64 := s.readU64 (p + UInt64.ofNat (8 * n))
def runw (s : SvmState) (p : UInt64) : List (Nat × (UInt64 → UInt64)) → SvmState
  | [] => s
  | w :: l => runw (s.writeU64 (p + UInt64.ofNat (8 * w.1)) (w.2 (word s p w.1))) p l
def gotw (n : Nat) (d : UInt64) : List (Nat × (UInt64 → UInt64)) → UInt64
  | [] => d
  | w :: l => gotw n (if n = w.1 then w.2 d else d) l
def small : List (Nat × (UInt64 → UInt64)) → Prop
  | [] => True
  | w :: l => w.1 < 2 ^ 61 ∧ small l
def agreew (d : Nat → UInt64) (l l' : List (Nat × (UInt64 → UInt64))) : List (Nat × (UInt64 → UInt64)) → Prop
  | [] => True
  | w :: ks => gotw w.1 (d w.1) l = gotw w.1 (d w.1) l' ∧ agreew d l l' ks
theorem word_eq {a b : UInt64} (h : ∀ k : UInt64, k.toNat < 8 → byt a k = byt b k) : a = b := by
  refine UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  have e : (UInt64.ofNat (i / 8)).toNat = i / 8 := by rw [UInt64.toNat_ofNat']; omega
  have := congrArg (·.toBitVec.getLsbD (i % 8)) (h (UInt64.ofNat (i / 8)) (by omega))
  rw [byt_bit _ _ _ (by omega) (by omega), byt_bit _ _ _ (by omega) (by omega), e, Nat.div_add_mod] at this
  exact this
theorem eight {P : UInt64 → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7) (k : UInt64) (hk : k.toNat < 8) : P k := by
  have c : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases c with c | c | c | c | c | c | c | c
  · exact (UInt64.toNat_inj.mp c : k = 0) ▸ h0
  · exact (UInt64.toNat_inj.mp c : k = 1) ▸ h1
  · exact (UInt64.toNat_inj.mp c : k = 2) ▸ h2
  · exact (UInt64.toNat_inj.mp c : k = 3) ▸ h3
  · exact (UInt64.toNat_inj.mp c : k = 4) ▸ h4
  · exact (UInt64.toNat_inj.mp c : k = 5) ▸ h5
  · exact (UInt64.toNat_inj.mp c : k = 6) ▸ h6
  · exact (UInt64.toNat_inj.mp c : k = 7) ▸ h7
theorem bytes_eq {a b : UInt64} (h : byt a 0 = byt b 0 ∧ byt a 1 = byt b 1 ∧ byt a 2 = byt b 2 ∧ byt a 3 = byt b 3 ∧ byt a 4 = byt b 4 ∧ byt a 5 = byt b 5 ∧
    byt a 6 = byt b 6 ∧ byt a 7 = byt b 7) : a = b := word_eq (eight h)
theorem mem_put (s : SvmState) (q k v : UInt64) : (s.writeU64 q v).mem (q + k) = if k.toNat < 8 then byt v k else s.mem (q + k) := by
  have := puts_mem s q k [(0, byt v 0), (0 + 1, byt v 1), (0 + 2, byt v 2), (0 + 3, byt v 3), (0 + 4, byt v 4), (0 + 5, byt v 5), (0 + 6, byt v 6), (0 + 7, byt v 7)]
  rw [← put64, UInt64.add_zero] at this
  rw [this]
  split
  · rename_i h; exact eight (P := fun k => got k (s.mem (q + k)) _ = byt v k) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ k h
  · rename_i h
    have n (j : UInt64) (hj : j.toNat < 8) : ¬ k.toNat = j.toNat := by omega
    simp only [got, n (0) (by decide), n (0 + 1) (by decide), n (0 + 2) (by decide), n (0 + 3) (by decide), n (0 + 4) (by decide), n (0 + 5) (by decide),
      n (0 + 6) (by decide), n (0 + 7) (by decide), ite_false]
theorem word_put (s : SvmState) (p : UInt64) (n j : Nat) (v : UInt64) (hn : n < 2 ^ 61) (hj : j < 2 ^ 61) :
    word (s.writeU64 (p + UInt64.ofNat (8 * j)) v) p n = if n = j then v else word s p n := by
  refine word_eq fun k hk => ?_
  rw [word, byt_read _ _ _ hk]
  have e : p + UInt64.ofNat (8 * n) + k = p + UInt64.ofNat (8 * j) + (UInt64.ofNat (8 * n) - UInt64.ofNat (8 * j) + k) := by
    rw [UInt64.add_assoc p (UInt64.ofNat (8 * j)), ← UInt64.add_assoc (UInt64.ofNat (8 * j)), UInt64.add_comm (UInt64.ofNat (8 * j)), UInt64.sub_add_cancel, UInt64.add_assoc]
  rw [e, mem_put, ← e]
  by_cases c : n = j
  · subst c
    rw [UInt64.sub_self, UInt64.zero_add, ite_eq_left hk, ite_eq_left rfl]
  · rw [ite_eq_right c, ite_eq_right, word, byt_read _ _ _ hk]
    rw [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega
theorem runw_word (s : SvmState) (p : UInt64) (n : Nat) (l) (hn : n < 2 ^ 61) (h : small l) : word (runw s p l) p n = gotw n (word s p n) l := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => rw [runw, gotw, ih _ h.2, word_put _ _ _ _ _ hn h.1]; congr 1; split <;> simp_all
theorem runw_rest (s : SvmState) (p : UInt64) (l) : runw s p l = { s with mem := (runw s p l).mem } := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => rw [runw, ih]; rfl
theorem gotw_none (n : Nat) (d : UInt64) (l) (h : ∀ w ∈ l, n ≠ w.1) : gotw n d l = d := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [gotw, ite_eq_right (h w (.head _)), ih fun x hx => h x (.tail _ hx)]
theorem agreew_all {d l l'} {ks : List (Nat × (UInt64 → UInt64))} (h : agreew d l l' ks) : ∀ w ∈ ks, gotw w.1 (d w.1) l = gotw w.1 (d w.1) l' := by
  induction ks with
  | nil => exact fun _ h => nomatch h
  | cons w ks ih => intro x hx; cases hx with
    | head => exact h.1
    | tail _ m => exact ih h.2 x m
/-- Two runs of stores from the same state leave the same memory, if every word that one of them writes ends the same. -/
theorem stores_same {s s' : SvmState} {p : UInt64} {l l'} (e : s = s') (m : small l) (m' : small l') (h : agreew (word s p) l l' (l ++ l')) :
    runw s p l = runw s' p l' := by
  subst e
  have all (n : Nat) (hn : n < 2 ^ 61) : word (runw s p l) p n = word (runw s p l') p n := by
    rw [runw_word _ _ _ _ hn m, runw_word _ _ _ _ hn m']
    by_cases x : ∃ w ∈ l ++ l', n = w.1
    · obtain ⟨w, hw, rfl⟩ := x; exact agreew_all h w hw
    · have no : ∀ w ∈ l ++ l', n ≠ w.1 := fun w hw e => x ⟨w, hw, e⟩
      rw [gotw_none _ _ _ fun w hw => no w (List.mem_append_left _ hw), gotw_none _ _ _ fun w hw => no w (List.mem_append_right _ hw)]
  rw [runw_rest s p l, runw_rest s p l']
  congr 1
  funext a
  have lt := (a - p).toNat_lt
  have k : (UInt64.ofNat ((a - p).toNat % 8)).toNat < 8 := by rw [UInt64.toNat_ofNat']; omega
  have := congrArg (byt · (UInt64.ofNat ((a - p).toNat % 8))) (all ((a - p).toNat / 8) (by omega))
  rw [word, word, byt_read _ _ _ k, byt_read _ _ _ k, UInt64.add_assoc, ← UInt64.ofNat_add, Nat.div_add_mod, UInt64.ofNat_toNat, UInt64.add_comm p, UInt64.sub_add_cancel] at this
  exact this
theorem runw_read (s : SvmState) (p k : UInt64) (l) (h : k.toNat % 8 = 0) (m : small l) : (runw s p l).readU64 (p + k) = gotw (k.toNat / 8) (word s p (k.toNat / 8)) l := by
  have := k.toNat_lt
  rw [← runw_word _ _ _ _ (by omega) m, word]; congr 1
  rw [show 8 * (k.toNat / 8) = k.toNat by omega, UInt64.ofNat_toNat]
theorem runw_runw (s : SvmState) (p : UInt64) (l l') : runw (runw s p l) p l' = runw s p (l ++ l') := by
  induction l generalizing s with
  | nil => rfl
  | cons w l ih => exact ih _
def set8 (i : UInt64) (v : UInt8) (w : UInt64) : UInt64 := (w &&& ~~~((255 : UInt64) <<< (8 * i))) ||| v.toUInt64 <<< (8 * i)
def set32 (i : UInt64) (v : UInt32) (w : UInt64) : UInt64 := (w &&& ~~~((0xFFFFFFFF : UInt64) <<< (8 * i))) ||| v.toUInt64 <<< (8 * i)
theorem byt_set8 (i : UInt64) (v : UInt8) (w k : UInt64) (hi : i.toNat < 8) (hk : k.toNat < 8) :
    byt (set8 i v w) k = if k.toNat = i.toNat then v else byt w k := by
  have m : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; change 8 * i.toNat % 2 ^ 64 = _; omega
  have a (h : ¬ k.toNat < i.toNat) : (UInt64.ofNat (k.toNat - i.toNat)).toNat = k.toNat - i.toNat := by rw [UInt64.toNat_ofNat']; omega
  rw [set8, byt_or, byt_and, byt_not _ _ hk, byt_shl _ _ _ hk (by omega), byt_shl _ _ _ hk (by omega), m, Nat.mul_div_cancel_left _ (by decide)]
  split
  · rw [ite_eq_right (by omega)]; exact (UInt8.or_zero ..).trans (UInt8.and_neg_one ..)
  · rename_i h
    rw [byt_u8 _ _ (by rw [a h]; omega), a h]
    split
    · rename_i c
      have c : k.toNat = i.toNat := by omega
      rw [ite_eq_left c, UInt64.toNat_inj.mp (show (UInt64.ofNat (k.toNat - i.toNat)).toNat = (0 : UInt64).toNat by rw [a h, c, Nat.sub_self]; rfl)]
      exact (congrArg (· ||| v) (UInt8.and_zero ..)).trans (UInt8.zero_or ..)
    · rename_i c
      rw [ite_eq_right (by omega), show byt 255 (UInt64.ofNat (k.toNat - i.toNat)) = 0 from by
        refine (byt_u8 255 _ (by rw [a h]; omega)).trans (ite_eq_right (by rw [a h]; exact c))]
      exact (UInt8.or_zero ..).trans (UInt8.and_neg_one ..)
theorem byt_set32 (i : UInt64) (v : UInt32) (w k : UInt64) (hi : i = 0 ∨ i = 4) (hk : k.toNat < 8) :
    byt (set32 i v w) k = if i.toNat ≤ k.toNat ∧ k.toNat < i.toNat + 4 then byt v.toUInt64 (UInt64.ofNat (k.toNat - i.toNat)) else byt w k := by
  have f (x : UInt8) : (x &&& ~~~(255 : UInt8)) = 0 := UInt8.and_zero ..
  have g (x : UInt8) : (x &&& ~~~(0 : UInt8)) = x := UInt8.and_neg_one ..
  rw [set32, byt_or, byt_and, byt_not _ _ hk]
  revert k
  rcases hi with rfl | rfl
  · refine eight ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 4 rw [byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; exact (congrArg (· ||| _) (f _)).trans (UInt8.zero_or ..)
    iterate 4 rw [byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_right (by decide), byt_u32 _ _ (by decide)]; exact (UInt8.or_zero ..).trans (g _)
  · refine eight ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 4 rw [byt_shl _ _ _ (by decide) (by decide), ite_eq_left (by decide), byt_shl _ _ _ (by decide) (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]; exact (UInt8.or_zero ..).trans (g _)
    iterate 4 rw [byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), byt_shl _ _ _ (by decide) (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; exact (congrArg (· ||| _) (f _)).trans (UInt8.zero_or ..)
/-- A state is known by its bytes, counted from any `q`. -/
theorem state_eq {s t : SvmState} {q : UInt64} (r : s = { t with mem := s.mem }) (h : ∀ k, s.mem (q + k) = t.mem (q + k)) : s = t := by
  rw [r]; congr 1; funext a
  have := h (a - q)
  rwa [UInt64.add_comm q, UInt64.sub_add_cancel] at this
theorem parts (p k : UInt64) : p + k = p + UInt64.ofNat (8 * (k.toNat / 8)) + UInt64.ofNat (k.toNat % 8) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add, Nat.div_add_mod, UInt64.ofNat_toNat]
theorem store64 (s : SvmState) (p k v : UInt64) (h : k.toNat % 8 = 0) : s.writeU64 (p + k) v = runw s p [(k.toNat / 8, fun _ => v)] := by
  rw [parts p k, h]; exact congrArg (s.writeU64 · v) (UInt64.add_zero _)
theorem store8 (s : SvmState) (p k : UInt64) (v : UInt8) : s.writeU8 (p + k) v = runw s p [(k.toNat / 8, set8 (UInt64.ofNat (k.toNat % 8)) v)] := by
  have i : (UInt64.ofNat (k.toNat % 8)).toNat < 8 := by rw [UInt64.toNat_ofNat']; omega
  rw [parts p k]
  refine state_eq (q := p + UInt64.ofNat (8 * (k.toNat / 8))) rfl fun j => ?_
  rw [runw, runw, mem_put]
  change (if _ == _ then _ else _) = _
  rw [show ∀ x y : UInt64, (if (x == y) = true then v else s.mem x) = if x = y then v else s.mem x from fun x y => by simp only [beq_iff_eq]]
  simp only [UInt64.add_right_inj]
  simp only [← UInt64.toNat_inj]
  split
  · rename_i h; rw [ite_eq_left (by omega), byt_set8 _ _ _ _ i (by omega), ite_eq_left h]
  · rename_i h
    split
    · rename_i l; rw [byt_set8 _ _ _ _ i l, ite_eq_right h, word, byt_read _ _ _ l]
    · rfl
theorem store32 (s : SvmState) (p k : UInt64) (v : UInt32) (h : k.toNat % 8 = 0 ∨ k.toNat % 8 = 4) :
    s.writeU32 (p + k) v = runw s p [(k.toNat / 8, set32 (UInt64.ofNat (k.toNat % 8)) v)] := by
  rw [parts p k]
  refine state_eq (q := p + UInt64.ofNat (8 * (k.toNat / 8))) rfl fun j => ?_
  rw [runw, runw, mem_put, put32, puts_mem]
  by_cases l : j.toNat < 8
  · rw [ite_eq_left l, word, byt_set32 _ _ _ _ (by rcases h with h | h <;> rw [h] <;> decide) l, byt_read _ _ _ l]
    revert j
    rcases h with h | h <;> rw [h] <;> exact eight ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right l]
    rcases h with h | h <;> rw [h]
    · have n (a : UInt64) (hj : a.toNat < 8) : ¬ j.toNat = a.toNat := by omega
      simp only [got, n (UInt64.ofNat 0) (by decide), n (UInt64.ofNat 0 + 1) (by decide), n (UInt64.ofNat 0 + 2) (by decide), n (UInt64.ofNat 0 + 3) (by decide), ite_false]
    · have n (a : UInt64) (hj : a.toNat < 8) : ¬ j.toNat = a.toNat := by omega
      simp only [got, n (UInt64.ofNat 4) (by decide), n (UInt64.ofNat 4 + 1) (by decide), n (UInt64.ofNat 4 + 2) (by decide), n (UInt64.ofNat 4 + 3) (by decide), ite_false]
/-- Zeros in `n` words. -/
def fill (s : SvmState) (p o : UInt64) : Nat → SvmState
  | 0 => s
  | n + 1 => fill (s.writeU64 (p + o) 0) p (o + 8) n
theorem fills (n : Nat) (s : SvmState) (p o w : UInt64) (h : w.toNat = n) : CPI.zeroWords p o w s = .ok () (fill s p o n) := by
  induction n generalizing s o w with
  | zero => obtain rfl : w = 0 := UInt64.toNat_inj.mp h
            unfold CPI.zeroWords; rfl
  | succ n ih =>
    have z : ¬ (w == 0) = true := fun e => by rw [beq_iff_eq.mp e] at h; exact absurd h (Nat.succ_ne_zero n).symm
    have l : (w - 1).toNat = n := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _; omega))]; change w.toNat - 1 = n; omega
    unfold CPI.zeroWords
    rw [dite_eq_right z]
    exact ih _ _ _ l
theorem run_fill {β : Type} {s : SvmState} {p o w : UInt64} {f : Unit → SolanaM β} (n : Nat) (h : w.toNat = n) : At (CPI.zeroWords p o w >>= f) s = At (f ()) (fill s p o n) := by
  change SolanaM.bind _ f s = _
  unfold SolanaM.bind; rw [fills n _ _ _ _ h]
theorem last_fill {s : SvmState} {p o w : UInt64} (n : Nat) (h : w.toNat = n) : At (CPI.zeroWords p o w) s = .ok () (fill s p o n) := fills n _ _ _ _ h
theorem ends_in {β : Type} {a b : β} {s s' : SvmState} (e : s = s') (g : SvmStep.ok a s' = SvmStep.ok b s') : SvmStep.ok a s = SvmStep.ok b s' := by rw [e]; exact g
theorem runs_in {β : Type} {m n : SolanaM β} {s s' : SvmState} (e : s = s') (g : At m s' = At n s') : At m s = At n s' := by rw [e]; exact g
-- Runs of stores to one place after another: word by word, and byte by byte where a word is written differently.
syntax "port_words" : tactic
macro_rules | `(tactic| port_words) => `(tactic| (
  refine stores_same (by first | with_reducible rfl | port_words) (by simp only [small]; decide) (by simp only [small]; decide) ?_
  simp only [agreew, gotw, List.cons_append, List.nil_append, Nat.reduceEqDiff, reduceIte, true_and, and_true]
  repeat' apply And.intro
  all_goals first | with_reducible rfl | (refine bytes_eq ?_; simp (config := {decide := true}) only [byt_set8, byt_set32, word, byt_or, byt_and, byt_not, byt_shl, byt_u8,
    byt_u32, byt_read, byt_read32, byt_num, byt_low, byt_high, LeanSVM.SvmState.readU8, UInt64.reduceToNat, UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.reduceShiftLeft, Nat.reduceSub, Nat.reduceLT, UInt64.add_assoc, UInt64.reduceAdd,
    UInt64.reduceOfNat, UInt8.reduceOfNat, Nat.reduceMul, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, and_ff, and_not_ff, and_not_zero, UInt8.and_zero, UInt8.or_zero, UInt8.zero_or, reduceIte, true_and, and_true])))
macro "port_stores" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (config := {decide := true}) only [fill, store64, store32, store8, runw_runw, runw_read, small, gotw, List.cons_append, List.nil_append, UInt64.reduceToNat, UInt64.reduceAdd, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceEqDiff, reduceIte, UInt64.reduceOfNat, $ls,*]
  port_words))
end Stores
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
  | .ok t =>
    let before ← saveState
    try
      Term.withoutErrToSorry <| withoutRecover <| evalTactic t
      -- an unfinished `by` inside a step is only logged
      if (← Core.getMessageLog).hasErrors then throwError "unfinished\n{(← (← Core.getMessageLog).toList.mapM fun m => m.toString)}"
      return true
    catch e =>
      if let some f ← IO.getEnv "PORT_WHY" then (← IO.FS.Handle.mk f .append).putStrLn s!"{t.reprint.getD ""}\n=> {← e.toMessageData.toString}\n"
      before.restore; return false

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

/-- How many words a zero fill writes, if that is fixed. -/
def filled (m : Expr) : MetaM (Option Nat) := do
  if !m.isAppOf ``LeanSVM.CPI.zeroWords then return none
  let some w := m.getAppArgs[2]? | return none
  if w.hasFVar || w.hasMVar then return none
  let n ← withTransparency .all <| whnf (mkApp (mkConst ``UInt64.toNat) w)
  return if let some n := n.rawNatLit? then some n else n.nat?
/-- The state behind a side, and how to speak of it. -/
def stateOf (e : Expr) : Option (Expr × String) :=
  if e.isAppOfArity ``At 3 then some (e.getArg! 2, "runs_in") else if e.isAppOfArity ``LeanSVM.SvmStep.ok 3 then some (e.getArg! 2, "ends_in") else none

structure Walk where
  base : String
  lines : IO.Ref (Array String)
  left : IO.Ref Nat              -- steps that may still be made
  again : IO.Ref Nat             -- continuations that may still be compared in place, once per use
  same : IO.Ref (List (String × Nat)) -- continuations already compared, with their number of arguments
  apart : IO.Ref (List (Expr × Expr)) -- states that the rules for stores did not make equal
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
  if f.isConstOf ``Bind.bind && e.getAppNumArgs == 6 then return ← lets (e.getArg! 4)
  -- a query that starts with a value: `run (have x := v; q) i`
  if f.isConstOf `LeanSVM.Verify.Query.run then
    for a in e.getAppArgs do if a.getAppFn.consumeMData.isLet then return ← lets a
  return none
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
      if let some n ← filled m then if ← next (side left s!"(@run_fill {n} (by decide))") then return
      if m.isAppOf ``LeanSVM.SolanaM.require then
        let c ← whnfR (m.getArg! 0)
        let e := if c.isAppOf ``and || c.isAppOf ``Bool.and then "check_and" else if c.isAppOf ``Decidable.decide then "check_prop" else "run_check"
        if ← next (side left s!"@{e}") then return
    | .last m =>
      if let some (_, one) := runs m.getAppFn.constName then if one != "" then if ← next (side left s!"@{one}") then return
      if let some n ← filled m then if ← next (side left s!"(@last_fill {n} (by decide))") then return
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
  -- the same action or the end on both sides, after stores that are written differently
  if let (some (s, how), some (s', how')) := (stateOf l, stateOf r) then
    let sameHead := match a, b with
      | .bind m, .bind m' | .last m, .last m' => m.getAppFn.constName? == m'.getAppFn.constName?
      | .done, .done => true
      | _, _ => false
    if s != s' && how == how' && sameHead && !(← w.apart.get).contains (s, s') then
      let (S, S') := (consts s, consts s')
      let mut names := #[]
      for n in (S'.toList.foldl (·.insert ·) S).toList do
        let some c := (← getEnv).find? n | continue
        -- offsets, and what only one side mentions
        if n.getRoot == `Percolator && c.type.isConstOf ``UInt64 && c.hasValue then names := names.push n
        else if S.contains n != S'.contains n then if ← unfoldable false n then names := names.push n
      if ← next s!"refine @{how} (by port_stores [{", ".intercalate (names.map toString).toList}]) ?_" then return
      w.apart.modify ((s, s') :: ·)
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
  let w : Walk := { base := baseText here, lines := ← IO.mkRef #[], left := ← IO.mkRef 3000, names := ← IO.mkRef 0, again := ← IO.mkRef 4, apart := ← IO.mkRef [], same := ← IO.mkRef [] }
  let _ ← w.does 0 "funext s"
  let _ ← w.does 0 "change @At _ s = @At _ s"
  w.go 0
  writeScript (← w.lines.get)
end PortEq
