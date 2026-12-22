import Percolator.Audit.OpOutcome
import Percolator.Core.Proofs.OpOutcomeWords
import Percolator.Core.Proofs.VaultPayoutsFwd
import Percolator.Verify.AbstractSimpleSpecs

/-!
# From a handler's exact behaviour to `OpOutcome`

Written once; it names no op.
-/
namespace Percolator.Core.Proofs
open Percolator.Core.Audit LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslEvent LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ExitViewAuto Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit
open Percolator.Core.Proofs.OpOutcomeLib Percolator.Verify.TypedChainComposition

/-- The accounts are no larger than a 64-bit length can say. -/
def Sized {n : Nat} (x : Query.Inputs (Fin n)) : Prop := ∀ i, (x.acct i).data.size < 2 ^ 64

/-- What handler `h` does on ANY inputs with an op byte, however the program was entered: it
succeeds exactly when `Enabled` holds, then the target's bytes change by `Rel`, and only the words
at `offs` are written. -/
structure HandlerSpec {n : Nat} {len : UInt64} {α β : Type} (h : VerifiedHandlerEv (Fin n) len α β)
    (Enabled : Query.Inputs (Fin n) → UInt64 → Prop) (Rel : Query.Inputs (Fin n) → UInt64 → Market →
        Market → Prop) (offs : List UInt64) : Prop where
  enabled : ∀ x slot, Sized x → 0 < x.ix.size →
      (Enabled x slot ↔ ∃ fs ev, h.toUpdateEv.eval x slot = .ok (fs, ev))
  effect : ∀ x slot fs ev, Sized x → h.toUpdateEv.eval x slot = .ok (fs, ev) →
    Rel x slot (Market.readBytes (x.acct h.target).data)
        (Market.readBytes (put (x.acct h.target).data fs))
  words : ∀ x slot fs ev, Sized x → h.toUpdateEv.eval x slot = .ok (fs, ev) → ∀ f ∈ fs, f.1 ∈ offs

/-- Every account but the target stays, when no writable account has 0 lamports. -/
theorem landed_else {c : Chain} {ms : List TxAccMeta} {key k : Pubkey} {fs : Contract.Words}
    (live : Live c ms) (hk : k ≠ key) :
    landed c ms key fs k = c.accts k := by
  rw [landed]
  split <;> rename_i w
  · cases q : c.accts k with
    | none => simp [Chain.acctOrEmpty, q]
    | some b => simp [Chain.acctOrEmpty, q, live k w b q]
  · rfl

/-! ## Too few accounts -/
section Short
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {s : SvmState} {len : UInt64}

theorem count_short {n : Nat} (hn : n < 2 ^ 64) (hv : ValidSerializedInput s ACC_MEM_LO
    (txAccSpecs c ms sg) len) (short : ms.length < n)
    {α : Type} (f : Unit → SolanaM α) :
    (Input.numAccounts ACC_MEM_LO >>= fun k => SolanaM.require (k >= UInt64.ofNat n)
        Err.notEnoughAccountKeys >>= f) s =
      .err Err.notEnoughAccountKeys s := by
  have num : Input.numAccounts ACC_MEM_LO s = .ok (UInt64.ofNat ms.length) s := by
    change SvmStep.ok (s.readU64 ACC_MEM_LO) s = _
    rw [hv.numAccsEq, txAccSpecs_length]
  have no : decide (UInt64.ofNat ms.length >= UInt64.ofNat n) = false := by
    rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [bind_ok num]
  apply StrictInput.bind_error
  simp only [SolanaM.require, no]
  rfl

theorem parsePrefixStrict_reject {n : Nat} (hn : n < 2 ^ 64) (err : UInt64)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) len)
        (bad : ms.length < n ∨ StrictInput.Aliased n ms) :
    ∃ e, parsePrefixStrict n ACC_MEM_LO err s = .err e s := by
  by_cases short : ms.length < n
  · exact ⟨_, count_short hn hv short _⟩
  · exact ⟨_, parsePrefixStrict_reject_alias n err hv (bad.resolve_left short)
        (Nat.le_of_not_lt short)⟩

theorem parseStrict2_reject (err : UInt64)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) len)
        (bad : ms.length < 2 ∨ StrictInput.Aliased 2 ms) :
    ∃ e, Input.parseStrict2 ACC_MEM_LO err s = .err e s := by
  by_cases short : ms.length < 2
  · exact ⟨_, StrictInput.bind_error (count_short (n := 2) (by decide) hv short _)⟩
  · exact ⟨_, StrictInput.pair hv (bad.resolve_left short) (Nat.le_of_not_lt short) err⟩
end Short

/-! ## From the handler to transactions -/

/-- **One handler-level spec, plus how `dispatch` reaches the handler, gives `OpOutcome`.** -/
theorem OpOutcome.of_handler {n : Nat} [NeZero n] {len : UInt64} {α β : Type}
    {h : VerifiedHandlerEv (Fin n) len α β} {op : UInt8}
    {Enabled : Query.Inputs (Fin n) → UInt64 → Prop} {Rel : Query.Inputs (Fin n) → UInt64 → Market →
        Market → Prop} {offs : List UInt64}
    (spec : HandlerSpec h Enabled Rel offs) (safe : h.toUpdateEv.Safe)
        (bound : h.toUpdateEv.Bounded)
    (t0 : h.target = 0) (size : ∀ x slot, Enabled x slot → 0 < (x.acct 0).data.size)
    (runs : ∀ {c ms sg ix pid} (S : StrictInput.Prefix n c ms sg ix pid) (hl : n ≤ ms.length),
        route op ACC_MEM_LO S.slots.sPre =
      h.toUpdateEv.run Core.Kernels.getClockSlot (Query.slotCursor S.slots (prefixIndex n hl))
          S.slots.sPre)
    (rejects : ∀ {c ms sg s ln}, ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) ln →
      ms.length < n ∨ StrictInput.Aliased n ms → ∃ e, route op ACC_MEM_LO s = .err e s) :
    OpOutcome op (fun _ => .distinct) Enabled (fun x c after =>
        MarketEffect (Rel x c.slot) x c after)
      ⟨fun x => [x.key 0], fun x k => if k = x.key 0 then offs else []⟩ := by
  constructor
  · intro c pid ms sg ix S pos tag x after
    have P := S.toStrict
    have hl := S.lenLe
    have clk := ((fwd_clock_of Core.Kernels.getClockSlot) P.slots.sPre (P.room (by decide))
      (show STACK_MEM_HI.toNat % 8 = 0 by decide)).1
    have v := h.toUpdateEv.verifySlots safe bound P.slots (prefixIndex n hl) (fun j =>
        P.full _ j.isLt) STACK_MEM_HI c.slot clk
      ((Percolator.Core.Proofs.dispatch_route_mem S.bounds rfl pos).trans
          ((congrArg (route · ACC_MEM_LO P.slots.sPre) tag).trans (runs P hl)))
    have o := OpOutcomeLib.outcome safe (Contract.refines (prog := Core.dispatch) (ix :=
        ix) v.valid)
    have hx : Query.inputs c ms sg ix pid (prefixIndex n hl) = x := rfl
    rw [hx] at o
    have sz : Sized x := fun _ => Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (S.bounds.2.1 _ (List.getElem_mem _))
    have hk : ms[(prefixIndex n hl h.target).val].key = x.key 0 :=
      congrArg (fun i => ms[(prefixIndex n hl i).val].key) t0
    have t0' : h.toUpdateEv.target = 0 := t0
    rcases o with ⟨ok, fs, ev, e, land⟩ | ⟨no, none, same⟩
    · refine ⟨iff_of_true ok ((spec.enabled x c.slot sz pos).mpr ⟨fs, ev, e⟩), fun _ live => ?_⟩
      have eff := spec.effect x c.slot fs ev sz e
      obtain ⟨wr, _, _⟩ := safe x c.slot fs ev e
      have big := size x c.slot ((spec.enabled x c.slot sz pos).mpr ⟨fs, ev, e⟩)
      rw [t0] at eff
      rw [t0'] at wr
      rw [hk] at land
      have wr' : metaIsWritable ms (x.key 0) = true := wr
      obtain ⟨a, ha⟩ : ∃ a, c.accts (x.key 0) = some a := by
        cases q : c.accts (x.key 0) with
        | some a => exact ⟨a, rfl⟩
        | none =>
          have : x.acct 0 = c.acctOrEmpty (x.key 0) := rfl
          rw [this, Chain.acctOrEmpty, q] at big
          exact absurd big (Nat.lt_irrefl 0)
      have hacct : x.acct 0 = a := acct_of ha
      rw [hacct] at eff
      have key := (land (x.key 0)).trans (landed_key ha wr' (live _ wr' a ha))
      refine ⟨⟨a, _, ha, key, put_size _ _, eff⟩, fun k hk => ?_, fun k i hi => ?_⟩
      · exact (land k).trans (landed_else live (by simpa using hk))
      · by_cases hk : k = x.key 0
        · subst hk
          rw [acct_of key, acct_of ha]
          refine byte_put_outside i fun f hf => hi _ ?_
          simp only [ite_true]
          exact spec.words x c.slot fs ev sz e f hf
        · rw [Chain.acctOrEmpty, Chain.acctOrEmpty, (land k).trans (landed_else live hk)]
    · refine ⟨iff_of_false (by simpa using no) fun en => ?_, fun ok =>
          absurd (no.symm.trans ok) (by decide)⟩
      obtain ⟨fs, ev, e⟩ := (spec.enabled x c.slot sz pos).mp en
      exact none fs ev e
  · intro c pid ms sg ix B pos tag
    have rolls : coreOk c pid ms sg ix = false → (runCore c pid ms sg ix).accts = c.accts := by
      intro no
      simp only [coreOk, runCore, executeChainTxn, Contract.succeeded] at no ⊢
      split at no <;> simp_all
    refine ⟨fun bad => ?_, rolls⟩
    have bad' : ms.length < n ∨ StrictInput.Aliased n ms := bad.imp id fun d =>
        (dupViolates_iff_aliased_distinct.mp d).2
    obtain ⟨e, he⟩ := rejects (B.valid_input pid) bad'
    have : Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e _ :=
      (Percolator.Core.Proofs.dispatch_route_mem B rfl pos).trans
          ((congrArg (route · ACC_MEM_LO _) tag).trans he)
    simp only [coreOk, this, Contract.succeeded]

end Percolator.Core.Proofs
