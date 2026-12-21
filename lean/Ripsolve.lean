import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.HandlerCpiWriteback

/-! Once-only library for generated proofs. Nothing here knows any program. -/
namespace Ripsolve
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent

/-- What a generated trace tracks: the bytes of one account, and the clock. -/
structure World where
  data : ByteArray
  slot : UInt64

/-- The 64-bit little-endian word at byte offset `o`. -/
abbrev World.word (s : World) (o : Nat) : UInt64 := byteArrayReadU64 s.data o
abbrev World.size (s : World) : UInt64 := UInt64.ofNat s.data.size

/-- `h` ran successfully on some transaction whose target account holds `s.data`, and the library's own model of `h`
    (the one its refinement theorems are about) turns that account's data into `t.data`. -/
def Call {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β) (s t : World) : Prop :=
  ∃ (x : Query.Inputs ι) (db : AccountDb) (fs : Contract.Words) (ev : DeclEvent),
    db (x.key h.target) = x.acct h.target ∧ (x.acct h.target).data = s.data ∧
    h.toUpdateEv.eval x s.slot = .ok (fs, ev) ∧
    t.data = ((h.model x s.slot).apply db (x.key h.target)).data ∧ t.slot = s.slot

/-- Time passes and nothing else happens. -/
def Tick (s t : World) : Prop := s.slot ≤ t.slot ∧ t.data = s.data

/-- States reachable from `init` by `step`. -/
inductive Reach {σ : Type} (init : σ → Prop) (step : σ → σ → Prop) : σ → Prop
  | start {s} : init s → Reach init step s
  | next {s t} : Reach init step s → step s t → Reach init step t

theorem Reach.inv {σ : Type} {init : σ → Prop} {step : σ → σ → Prop} {I : σ → Prop}
    (h0 : ∀ s, init s → I s) (h1 : ∀ s t, I s → step s t → I t) {s : σ} (r : Reach init step s) : I s := by
  induction r with
  | start h => exact h0 _ h
  | next _ st ih => exact h1 _ _ ih st

def put (d : ByteArray) : Contract.Words → ByteArray
  | [] => d
  | (o, v) :: r => put (patch d o.toNat (u64ToLeBytes v)) r

theorem apply_words (k : Pubkey) (fs : Contract.Words) (db : AccountDb) :
    ((Contract.words k fs).apply db k).data = put (db k).data fs := by
  induction fs generalizing db with
  | nil => rfl
  | cons f r ih => simp [Contract.words, Contract.apply, put, ih]

theorem put_size (fs : Contract.Words) (d : ByteArray) : (put d fs).size = d.size := by
  induction fs generalizing d with
  | nil => rfl
  | cons f r ih => simp [put, ih]

def look (p : Nat) : Contract.Words → UInt64 → UInt64
  | [], c => c
  | (o, v) :: r, c => look p r (if o.toNat = p then v else c)

theorem word_put {d : ByteArray} {p : Nat} (hp : p % 8 = 0 ∧ p + 8 ≤ d.size) (fs : Contract.Words)
    (h : ∀ f ∈ fs, f.1.toNat % 8 = 0 ∧ f.1.toNat + 8 ≤ d.size) :
    byteArrayReadU64 (put d fs) p = look p fs (byteArrayReadU64 d p) := by
  induction fs generalizing d with
  | nil => rfl
  | cons f r ih =>
    have h0 := h f List.mem_cons_self
    simp only [put, look]
    rw [ih (by simpa using hp) (fun g hg => by simpa using h g (List.mem_cons_of_mem _ hg))]
    congr 1
    split
    · next e => rw [← e]; exact Contract.byteArrayReadU64_patch_u64 h0.2
    · exact HandlerCpiWriteback.byteArrayReadU64_patch_disjoint hp.2 (by omega)

/-- A successful call: some transaction on which the handler's `eval` succeeds, and its writes applied to the bytes. -/
theorem Call.spec {ι α β : Type} {len : UInt64} {h : VerifiedHandlerEv ι len α β} {s t : World} (c : Call h s t) :
    ∃ (x : Query.Inputs ι) (fs : Contract.Words) (ev : DeclEvent), (x.acct h.target).data = s.data ∧
      h.toUpdateEv.eval x s.slot = .ok (fs, ev) ∧ t.data = put s.data fs ∧ t.slot = s.slot := by
  obtain ⟨x, db, fs, ev, hdb, hd, he, ht, hs⟩ := c
  refine ⟨x, fs, ev, hd, he, ?_, hs⟩
  have hm : h.model x s.slot = Contract.words (x.key h.target) fs := by
    show Query.Update.contract _ (h.toUpdateEv.evalWords x s.slot) = _
    simp [UpdateEv.evalWords, he, Query.Update.contract]
    rfl
  rw [ht, hm, apply_words, hdb, hd]

/-- `eval` succeeds exactly when the length, the account specs, the reads and the computation all do. -/
theorem eval_iff {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β) (x : Query.Inputs ι) (slot : UInt64)
    (fs : Contract.Words) (ev : DeclEvent) :
    h.toUpdateEv.eval x slot = .ok (fs, ev) ↔ len.toNat ≤ x.ix.size ∧ ∃ a, ((∀ p ∈ h.specs, p.2.Sat x p.1) ∧
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) ∧ h.read.eval x = .ok a) ∧ ∃ b, (h.compute a slot).eval = .ok b ∧
      (h.fields a slot b).words = fs ∧ h.event a slot b = ev := by
  rw [h.toUpdateEv.eval_ok_iff]
  constructor
  · rintro ⟨hi, a, hf, r⟩; exact ⟨hi, a, (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x a).mp hf, r⟩
  · rintro ⟨hi, a, hf, r⟩; exact ⟨hi, a, (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x a).mpr hf, r⟩

/-- A rejected call: `eval` is an error, and the model changes no account. -/
def Rejected {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β) (x : Query.Inputs ι) (slot : UInt64) : Prop :=
  (∃ e, h.toUpdateEv.eval x slot = .error e) ∧ ∀ db, (h.model x slot).apply db = db

theorem rejected {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β) (x : Query.Inputs ι) (slot : UInt64)
    (no : ∀ fs ev, h.toUpdateEv.eval x slot ≠ .ok (fs, ev)) : Rejected h x slot := by
  cases e : h.toUpdateEv.eval x slot with
  | ok r => exact absurd e (no r.1 r.2)
  | error c =>
    refine ⟨⟨c, e⟩, fun db => ?_⟩
    show (Query.Update.contract _ (h.toUpdateEv.evalWords x slot)).apply db = db
    simp [UpdateEv.evalWords, e, Query.Update.contract, Contract.apply]

theorem byte_word (d : ByteArray) (o j : Nat) (hj : j < 8) :
    (byteArrayRead d (o + j)).toUInt64 = (byteArrayReadU64 d o >>> (UInt64.ofNat (8 * j))) &&& 255 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have b (i : Nat) (hi : i < 64) : (255#64).getLsbD i = decide (i < 8) := by
    rw [show (255#64) = BitVec.setWidth 64 (BitVec.allOnes 8) by decide]
    by_cases h : i < 8 <;> simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, h, hi, decide_true, decide_false, Bool.and_self, Bool.and_false]
  have z (x : UInt8) (i : Nat) (hi : 8 ≤ i) : x.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ hi
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  ( simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt32.toBitVec_toUInt64,
      UInt8.toBitVec_toUInt64, UInt8.toBitVec_toUInt32, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, b i hi, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Nat.add_zero]
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceMul]
    by_cases h8 : i < 8
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [h8, z (byteArrayRead _ _) i (by omega), decide_false, Bool.and_false])

theorem tag_word (d : ByteArray) (o : Nat) : (byteArrayReadU32 d o).toUInt64 = byteArrayReadU64 d o &&& 0xFFFFFFFF := by
  rw [byteArrayReadU32_eq_u64_toUInt32]
  apply UInt64.toNat_inj.mp
  have h : ((0xFFFFFFFF : UInt64)).toNat = 2 ^ 32 - 1 := by decide
  rw [UInt64.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem byte_iff (d : ByteArray) (o j : Nat) (hj : j < 8) (n : UInt8) :
    byteArrayRead d (o + j) = n ↔ (byteArrayReadU64 d o >>> UInt64.ofNat (8 * j)) &&& 255 = n.toUInt64 := by
  rw [← byte_word d o j hj, UInt8.toUInt64_inj]

theorem tag_iff (d : ByteArray) (o : Nat) (n : UInt32) :
    byteArrayReadU32 d o = n ↔ (byteArrayReadU64 d o >>> 0) &&& 0xFFFFFFFF = n.toUInt64 := by
  rw [show byteArrayReadU64 d o >>> 0 = byteArrayReadU64 d o by simp, ← tag_word, UInt32.toUInt64_inj]

theorem shr_or (a b n : UInt64) : (a ||| b) >>> n = a >>> n ||| b >>> n := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.ushiftRight_or_distrib]
theorem shr_and (a b n : UInt64) : (a &&& b) >>> n = a >>> n &&& b >>> n := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.ushiftRight_and_distrib]
theorem or_and (a b c : UInt64) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_or]; exact Bool.and_or_distrib_right ..


/-- A transaction with one account holding `d`, every flag set, owned by the program itself. -/
def one (d : ByteArray) (ixLen : Nat) : Query.Inputs (Fin 1) :=
  { key := fun _ => ⟨1, 1, 1, 1⟩, acct := fun _ => ⟨⟨1, 1, 1, 1⟩, ⟨2, 2, 2, 2⟩, 1, d, false⟩,
    writable := fun _ => true, signer := fun _ => true, ix := ⟨(List.replicate ixLen 0).toArray⟩, pid := ⟨2, 2, 2, 2⟩ }

def ofWords (ws : List UInt64) : ByteArray := ⟨(ws.flatMap u64ToLeBytes).toArray⟩

theorem Call.exists {α β : Type} {len : UInt64} (h : VerifiedHandlerEv (Fin 1) len α β) (s : World) (n : Nat)
    (ok : (h.toUpdateEv.eval (one s.data n) s.slot).toBool = true) : ∃ t, Call h s t := by
  cases e : h.toUpdateEv.eval (one s.data n) s.slot with
  | error _ => rw [e] at ok; cases ok
  | ok r => exact ⟨⟨_, s.slot⟩, one s.data n, fun _ => (one s.data n).acct 0, r.1, r.2, rfl, rfl, e, rfl, rfl⟩

/-- Split a conjunction into its parts. -/
macro "refine_ands" : tactic => `(tactic| repeat' apply And.intro)

/-- Closes the leaves of generated proofs: masks and bytes by folding constants, order and sums by omega. -/
macro "rip" : tactic => `(tactic| first
  | assumption
  | grind
  | (simp only [shr_or, shr_and, or_and, UInt64.and_assoc] at *; grind)
  | (simp_all [shr_or, shr_and, or_and, UInt64.and_assoc]; done)
  | ((try simp only [shr_or, shr_and, or_and, UInt64.and_assoc] at *)
     (try simp_all only [])
     simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ge_iff_le, gt_iff_lt] at *
     repeat' split at *
     all_goals (simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat] at *; omega)))

end Ripsolve
