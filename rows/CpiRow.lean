import CpiEntry
import Instances
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CalleeLinkDepth
/-! # The two old rows for an Op 4 that another program calls -/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.ConstructiveChainAuto Percolator.Verify.TypedChainComposition LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit Ripsolve

/-- An Op 4 call by any program obeys the old `OracleRules`: `accts` are the accounts the call names, in order, and `CpiSlotsGeom` says
they lie apart in the caller's memory. The market's bytes are read in the caller's memory, before the call and after it returned.
Two different accounts always lie apart, and Core rejects a call whose market and authority are the same account. So `CpiSlotsGeom` leaves out only
a call that repeats an account after those two. -/
def OracleFundingAndSnapCpi : Prop :=
  ∀ (reg : ProgramRegistry) (depth : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) (pid : Pubkey) (call : CpiCallArgs) (s t : SvmState)
    (accts : List CpiAccountInfo) (views : List AccountView),
    let inv := call.inv s
    let ix := memBytes s.mem inv.dataPtr inv.dataLen.toNat
    CpiStep call 0 s t →
    s.cpiHandler = (fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1) →
    reg pid = some Core.dispatch → isProgInv pid s.mem inv →
    resolveCpiInfos s.mem inv = some accts → CpiSlotsGeom accts views →
    (∀ a ∈ accts, a ∈ inv.infos) →
    0 < ix.size → byteArrayRead ix 0 = IxOp.updateOracle →
    ∃ mkt auth rest, accts = mkt :: auth :: rest ∧
      OracleRules s.slot ix (Market.readBytes (memBytes s.mem mkt.dataPtr mkt.dataLen.toNat))
        (Market.readBytes (memBytes t.mem mkt.dataPtr mkt.dataLen.toNat))

/-- **Any handler-level spec, for any caller**, up to the caller's memory after the call. Written once. -/
theorem HandlerSpec.of_call {n : Nat} [NeZero n] {len : UInt64} {α β : Type} {h : VerifiedHandlerEv (Fin n) len α β} {op : UInt8}
    {Enabled : Query.Inputs (Fin n) → UInt64 → Prop} {Rel : Query.Inputs (Fin n) → UInt64 → Market → Market → Prop} {offs : List UInt64}
    (spec : HandlerSpec h Enabled Rel offs) (safe : h.toUpdateEv.Safe) (bound : h.toUpdateEv.Bounded) (t0 : h.target = 0)
    (runs : ∀ {c ms sg ix pid} (S : StrictInput.Prefix n c ms sg ix pid) (hl : n ≤ ms.length) {st : SvmState}, st.mem = S.slots.sPre.mem →
      route op ACC_MEM_LO st = h.toUpdateEv.run Core.Kernels.getClockSlot (Query.slotCursor S.slots (prefixIndex n hl)) st)
    (rejects : ∀ {c ms sg s ln}, ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) ln →
      ms.length < n ∨ StrictInput.Aliased n ms → ∃ e, route op ACC_MEM_LO s = .err e s)
    {reg : ProgramRegistry} {depth : Nat} {fb : VerifyCpiFullHandler} {stack : List Pubkey} {linked : List (List UInt8)} {pid : Pubkey}
    {call : CpiCallArgs} {s t : SvmState} {accts : List CpiAccountInfo} {views : List AccountView}
    (step : CpiStep call 0 s t) (handler : s.cpiHandler = (fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1))
    (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid s.mem (call.inv s))
    (res : resolveCpiInfos s.mem (call.inv s) = some accts) (geom : CpiSlotsGeom accts views) (passed : ∀ a ∈ accts, a ∈ (call.inv s).infos)
    (pos : 0 < (calleeViewIx s.mem (call.inv s)).size) (tag : byteArrayRead (calleeViewIx s.mem (call.inv s)) 0 = op) :
    ∃ hl : n ≤ (calleeViewMetas s.mem (call.inv s)).length, ∃ h0 : 0 < accts.length,
      let x := Query.inputs (calleeViewChain s.mem (call.inv s)) (calleeViewMetas s.mem (call.inv s)) (calleeViewSigners s.mem (call.inv s))
        (calleeViewIx s.mem (call.inv s)) pid (prefixIndex n hl)
      Enabled x s.slot ∧ (x.acct 0).data = infoData s.mem accts[0] ∧
      (memReadU64 s.mem accts[0].lamportsPtr ≠ 0 → CpiHeader.Live t (views[0]'(geom.lenEq ▸ h0)) pid accts[0].dataLen.toNat) ∧
      (cpiCallerPrivileges (call.inv s).callerSlotPrivileges s.mem accts[0]).2 = true ∧
      Rel x s.slot (Market.readBytes (infoData s.mem accts[0])) (Market.readBytes (infoData t.mem accts[0])) := by
  have signed := signedCall_of_run step
  have ok := signed.success
  rw [handler] at ok
  have key : memReadPubkey s.mem (call.inv s).progKeyPtr = pid := isProgInv_eq_of_both ⟨rfl, rfl, rfl, rfl⟩ hProg
  obtain ⟨_, cs, cs', marshal, run, prop, -⟩ :=
    depthCpiFullHandler_callee_ok reg depth fb stack linked s.mem _ (call.inv s) Core.dispatch (key.symm ▸ hReg) ok
  rw [key] at marshal
  obtain ⟨hl, h0, en, wr, own, data, live, rel⟩ := spec.of_cpi safe bound t0 runs rejects marshal run res geom pos tag
  have slot := ownedSlot signed res geom h0 (passed _ (List.getElem_mem h0)) wr ((memEq32_iff_memReadPubkey ..).mpr (own.trans key.symm))
  refine ⟨hl, h0, en, data, fun lam => CpiHeader.writeback signed prop res (keys_nodup res geom) geom h0 (passed _ (List.getElem_mem h0)) wr
    (.inl ((memEq32_iff_memReadPubkey ..).mpr (own.trans key.symm))) (live lam), ?_, ?_⟩
  · unfold cpiMetaAllowsWrite at wr
    split at wr
    · cases wr
    · rename_i no; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at no; exact no.1.1
  have same : infoData t.mem accts[0] = infoData (commitCpiCalleeWritable s.mem (call.inv s) cs') accts[0] := by
    refine byteArray_ext_of_read_eq (by rw [memBytes_size, memBytes_size]) fun i hi => ?_
    rw [memBytes_size] at hi
    have lt := accts[0].dataLen.toNat_lt
    change byteArrayRead (readByteArray { SvmState.empty with mem := t.mem } _ _) i = byteArrayRead (readByteArray { SvmState.empty with mem := commitCpiCalleeWritable s.mem (call.inv s) cs' } _ _) i
    rw [byteArrayRead_readByteArray _ _ _ _ hi, byteArrayRead_readByteArray _ _ _ _ hi, ← prop]
    exact slot.byte (UInt64.ofNat i) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hi)
  rw [same]
  exact rel

/-- **Both old rows, entered through CPI.** -/
theorem oracleFundingAndSnapCpi : OracleFundingAndSnapCpi := by
  intro reg depth fb stack linked pid call s t accts views inv ix step handler hReg hProg res geom passed pos tag
  obtain ⟨hl, h0, ⟨_, _, _, _, ⟨r1, r2, r3, r4, r5, r6, r7⟩, _⟩, data, _, _, k, e⟩ :=
    updateOracle_spec.of_call Percolator.Verify.AbstractSimpleSpecs.updateOracle_safe Percolator.Verify.AbstractSimpleSpecs.updateOracle_bounded rfl
      updateOracle_runs updateOracle_rejects step handler hReg hProg res geom passed pos tag
  rw [data] at r1 r4 r5 r6 r7
  have two : 2 ≤ accts.length := by simpa [calleeViewMetas, cpiResolved, show resolveCpiInfos s.mem (call.inv s) = some accts from res] using hl
  match accts, two with
  | mkt :: auth :: rest, _ =>
    replace e : Market.readBytes (memBytes t.mem mkt.dataPtr mkt.dataLen.toNat) = _ := e
    exact ⟨mkt, auth, rest, rfl, r1, r2, r3, congrArg Market.markPrice e, congrArg Market.lastOracleSlot e, r4, r5, r6, r7, k, by rw [e]; rfl⟩
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.oracleFundingAndSnapCpi
