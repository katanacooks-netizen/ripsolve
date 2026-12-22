import CpiRow
/-! # The Op 4 call that both oracle adapters make -/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit Ripsolve

/-- The accounts and keys of the call: two accounts apart in account memory, with different keys, and Core as the program. -/
structure CallSetup (s : SvmState) (mkt auth prog : AccountView) (pid : Pubkey) : Prop where
  room : 280 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  mem : inAccMem mkt 88 ∧ inAccMem auth 88 ∧ inAccMem prog 88
  mktFit : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat < 2 ^ 64
  authFit : auth.toNat + 88 + (s.readU64 (auth + ABI.accDataLenOffset)).toNat < 2 ^ 64
  apart : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ≤ auth.toNat ∨
    auth.toNat + 88 + (s.readU64 (auth + ABI.accDataLenOffset)).toNat ≤ mkt.toNat
  keys : accKey s mkt ≠ accKey s auth
  program : accKey s prog = pid
  funded : s.readU64 (mkt + ABI.accLamportsOffset) ≠ 0

/-- The data of an account at `a`, as the state has it. -/
abbrev viewData (s : SvmState) (a : AccountView) (n : Nat) : ByteArray := memBytes s.mem a.dataPtr n

/-- The caller privilege the runtime reads from an info is the one its account view has. -/
theorem caller_writable {s v : SvmState} {mkt : AccountView} {p : Ptr} (priv : v.callerSlotPrivileges = s.callerSlotPrivileges)
    (kept : v.mem (mkt + ABI.accIsWritableOffset) = s.mem (mkt + ABI.accIsWritableOffset))
    (h : (cpiCallerPrivileges v.callerSlotPrivileges v.mem (expectedCpiInfo s p mkt)).2 = true) :
    SplTokenSpecs.accCallerWritable s mkt = true := by
  have ptr : mkt + ABI.accLamportsOffset - 70 = mkt + ABI.accIsWritableOffset := by
    show mkt + 72 - 70 = mkt + 2
    bv_decide
  unfold cpiCallerPrivileges at h
  unfold SplTokenSpecs.accCallerWritable
  simp only [expectedCpiInfo, priv, ptr, kept] at h
  repeat' split at h
  all_goals simp_all

theorem adapter_call {s u : SvmState} {mkt auth prog : AccountView} {pid : Pubkey} {newP fundE6 : UInt64} {fundSign : UInt8} {seedsFn : Ptr → SolanaM Ptr}
    {reg : ProgramRegistry} {depth : Nat} {fb : VerifyCpiFullHandler} {stack : List Pubkey} {linked : List (List UInt8)}
    (setup : CallSetup s mkt auth prog pid)
    (handler : s.cpiHandler = (fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1)) (hReg : reg pid = some Core.dispatch)
    (seeds : ∀ x y g, CpiScratchFrame (s.stackSp - 280) s.stackSp s x → seedsFn ((s.stackSp - 280) + 208) x = .ok g y →
      CpiScratchFrame (s.stackSp - 280) s.stackSp s y ∧ memEqOutside y.mem x.mem (inSpanNat ((s.stackSp - 280) + 208) 72))
    (run : (do
      let buf ← stackAlloc 280
      let metas := buf + 40
      let infos := buf + 72
      let data := buf + 184
      let sbuf := buf + 208
      storeU8 data 0 IxOp.updateOracle
      storeU64 data 1 newP
      storeU8 data 9 fundSign
      storeU64 data 10 fundE6
      CPI.writeMeta metas mkt 1 0
      CPI.writeMeta (metas + 16) auth 0 1
      CPI.writeAccountInfo infos mkt
      CPI.writeAccountInfo (infos + 56) auth
      CPI.writeInstruction buf (AccountView.keyPtr prog) metas 2 data 18
      let signersArr ← seedsFn sbuf
      let rc ← sysInvokeSignedC buf infos 2 signersArr 1
      SolanaM.require (rc == 0) rc) s = .ok () u) :
    let len := (s.readU64 (mkt + ABI.accDataLenOffset)).toNat
    (∃ ix, OracleRules s.slot ix (Market.readBytes (viewData s mkt len)) (Market.readBytes (viewData u mkt len))) ∧
    CpiHeader.Live u mkt pid len ∧ SplTokenSpecs.accCallerWritable s mkt = true := by
  intro len
  obtain ⟨⟨lo, hi⟩, ⟨mM, mA, mP⟩, fM, fA, apart, keys, program, funded⟩ := setup
  let buf := s.stackSp - 280
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have bn : buf.toNat = s.stackSp.toNat - 280 := UInt64.toNat_sub_of_le s.stackSp 280 (UInt64.le_iff_toNat_le.mpr lo)
  have at_ (k : UInt64) (h : k.toNat ≤ 280) : (buf + k).toNat = buf.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have a40 := at_ 40 (by decide); have a72 := at_ 72 (by decide); have a184 := at_ 184 (by decide); have a208 := at_ 208 (by decide)
  obtain ⟨b, s0, h0, run⟩ := SymExec.step_bind run
  obtain ⟨rfl, rfl⟩ : b = buf ∧ s0 = SymExec.withStackSp s buf := by unfold stackAlloc rawStackAlloc at h0; cases h0; exact ⟨rfl, rfl⟩
  obtain ⟨_, s1, h1, run⟩ := SymExec.step_bind run
  obtain ⟨_, s2, h2, run⟩ := SymExec.step_bind run
  obtain ⟨_, s3, h3, run⟩ := SymExec.step_bind run
  obtain ⟨_, s4, h4, run⟩ := SymExec.step_bind run
  obtain ⟨_, m1, k1, run⟩ := SymExec.step_bind run
  obtain ⟨_, m2, k2, run⟩ := SymExec.step_bind run
  obtain ⟨_, i1, j1, run⟩ := SymExec.step_bind run
  obtain ⟨_, i2, j2, run⟩ := SymExec.step_bind run
  obtain ⟨_, w, hw, run⟩ := SymExec.step_bind run
  obtain ⟨groups, v, hs, run⟩ := SymExec.step_bind run
  let entries : List MetaEntry := [(mkt, 1, 0), (auth, 0, 1)]
  let views : List AccountView := [mkt, auth]
  let L : CpiBufLayout := ⟨buf, buf + 40, buf + 72, entries, views, groups, 1⟩
  have hM : writeMetasList (buf + 40) entries s4 = .ok () m2 := (bind_ok_iff ..).mpr ⟨_, _, k1, (bind_ok_iff ..).mpr ⟨_, _, k2, rfl⟩⟩
  have hI : writeInfosList (buf + 72) views m2 = .ok () i2 := (bind_ok_iff ..).mpr ⟨_, _, j1, (bind_ok_iff ..).mpr ⟨_, _, j2, rfl⟩⟩
  have windows : ∀ a ∈ views, AccWindow a := by
    intro a ha
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .of_inAccMem mM
    · exact .of_inAccMem mA
  -- the frame, step by step
  have f0 : CpiScratchFrame buf s.stackSp s (SymExec.withStackSp s buf) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have d (k : UInt64) (h : k.toNat ≤ 18) : (buf + 184 + k).toNat = buf.toNat + 184 + k.toNat := by
    rw [u64_add_toNat_noWrap (by rw [a184, show (184 : UInt64).toNat = 184 from rfl]; omega), a184]; rfl
  have d0 := d 0 (by decide); have d1 := d 1 (by decide); have d9 := d 9 (by decide); have d10 := d 10 (by decide)
  simp only [UInt64.reduceToNat] at a40 a72 a184 a208 d0 d1 d9 d10
  have f1 := f0.step_storeU8 (by omega) h1
  have f2 := f1.step_storeU64 (by omega) h2
  have f3 := f2.step_storeU8 (by omega) h3
  have f4 := f3.step_storeU64 (by omega) h4
  have f5 := f4.step_writeMetasList (by simp only [entries, List.length_cons, List.length_nil]; omega) hM
  have f6 := f5.step_writeInfosList (by simp only [views, List.length_cons, List.length_nil]; omega) hi windows hI
  have f7 := f6.step_writeInstruction (by omega) hw
  obtain ⟨f8, sv⟩ : CpiScratchFrame buf s.stackSp s v ∧ memEqOutside v.mem w.mem (inSpanNat (buf + 208) 72) := seeds w v groups f7 hs
  have oM := (writeMetasList_ok_spec entries (buf + 40) s4 m2 (by simp only [entries, List.length_cons, List.length_nil]; omega) hM).2.2.2.2.2.2
  have oI := (writeInfosList_accMem_spec (s₀ := s) (by simp only [views, List.length_cons, List.length_nil]; omega) windows (f5.agreeAccMem hi) hI).2.2.2.2.2.2.2
  have oW := (writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hw).2.2.2.2.2.2.2.2.2
  have rM := ((MetasReady.of_write (by simp only [entries, List.length_cons, List.length_nil]; omega) hM).preserve oI (by
    intro x hx; simp only [inSpanNat, entries, views, List.length_cons, List.length_nil] at hx ⊢; omega)).preserve oW (by
    intro x hx; simp only [inSpanNat, entries, List.length_cons, List.length_nil] at hx ⊢; omega) |>.preserve sv (by
    intro x hx; simp only [inSpanNat, entries, List.length_cons, List.length_nil] at hx ⊢; omega)
  have rI := ((InfosReady.of_write (s₀ := s) (by simp only [views, List.length_cons, List.length_nil]; omega) windows (f5.agreeAccMem hi) hI).preserve oW (by
    intro x hx; simp only [inSpanNat, views, List.length_cons, List.length_nil] at hx ⊢; omega)).preserve sv (by
    intro x hx; simp only [inSpanNat, views, List.length_cons, List.length_nil] at hx ⊢; omega)
  have rX := (IxHdrReady.of_write (by omega) hw).preserve sv (by intro x hx; simp only [inSpanNat] at hx ⊢; omega)
  have wire : CpiInvokeSpec s v L.call prog ⟨buf + 184, 18⟩ entries views := CpiInvokeSpec.of_slices (L := L) f8 rM rI rX
  -- the op byte
  have tag : v.mem (buf + 184) = IxOp.updateOracle := by
    have t1 : s1.mem (buf + 184) = IxOp.updateOracle := by cases h1; simp [SvmState.writeU8]
    have t2 := WritesWithin.storeU64 _ _ _ (by omega) _ _ _ h2 (buf + 184) (by simp only [inSpan, UInt64.reduceToNat]; omega)
    have t3 := WritesWithin.storeU8 _ _ _ _ _ _ h3 (buf + 184) (by simp only [inSpan, UInt64.reduceToNat]; omega)
    have t4 := WritesWithin.storeU64 _ _ _ (by omega) _ _ _ h4 (buf + 184) (by simp only [inSpan, UInt64.reduceToNat]; omega)
    rw [sv _ (by simp only [inSpanNat]; omega), oW _ (by simp only [inSpanNat]; omega),
      oI _ (by simp only [inSpanNat, views, List.length_cons, List.length_nil]; omega),
      oM _ (by simp only [inSpanNat, entries, List.length_cons, List.length_nil]; omega), t4, t3, t2, t1]
  -- the accounts
  have ord := CpiSlotEffect.ordered wire hi (by intro a ha; simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption)
    rfl (by simpa [views] using keys)
  have step : CpiStep L.call 0 v u := cpi_require_rc0_elim (err := id) run
  have dM := dataPtr_toNat_of_lt (a := mkt) (by omega)
  have dA := dataPtr_toNat_of_lt (a := auth) (by omega)
  have geom : CpiSlotsGeom (expectedCpiInfosList s (buf + 72) views) views := by
    refine CpiSlotsGeom.of_expected (by simp only [views, List.length_cons, List.length_nil]; omega) ?_ ?_ ?_
    · intro a ha; simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption
    · intro a ha; simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega
    · intro i j hi' hj ne
      match i, j, hi', hj with
      | 0, 0, _, _ => exact absurd rfl ne
      | 0, 1, _, _ => exact apart
      | 1, 0, _, _ => exact apart.symm
      | 1, 1, _, _ => exact absurd rfl ne
  have same (n : Nat) (a : AccountView) (h : STACK_MEM_HI.toNat ≤ a.dataPtr.toNat) (fit : a.dataPtr.toNat + n ≤ 2 ^ 64) : viewData v a n = viewData s a n := by
    refine byteArray_ext_of_read_eq (by rw [memBytes_size, memBytes_size]) fun i hi => ?_
    rw [memBytes_size] at hi
    change byteArrayRead (readByteArray { SvmState.empty with mem := v.mem } _ _) i = byteArrayRead (readByteArray { SvmState.empty with mem := s.mem } _ _) i
    rw [byteArrayRead_readByteArray _ _ _ _ hi, byteArrayRead_readByteArray _ _ _ _ hi]
    exact f8.agreeAccMem ‹_› _ (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
  have data : (L.call.inv v).dataPtr = buf + 184 := wire.dataPtr
  have dlen : (L.call.inv v).dataLen = 18 := wire.dataLen
  have size : (calleeViewIx v.mem (L.call.inv v)).size = 18 := by rw [calleeViewIx, memBytes_size, dlen]; rfl
  have isCore : isProgInv pid v.mem (L.call.inv v) :=
    (isProgInv_iff_readPubkey pid v _).mpr ((wire.programKey_inAccMem mP hi).trans program)
  have op : byteArrayRead (calleeViewIx v.mem (L.call.inv v)) 0 = IxOp.updateOracle := by
    rw [calleeViewIx, dlen, data]
    change byteArrayRead (readByteArray { SvmState.empty with mem := v.mem } _ _) 0 = _
    rw [byteArrayRead_readByteArray _ _ _ _ (by decide)]
    simpa using tag
  have pos : 0 < (calleeViewIx v.mem (L.call.inv v)).size := by rw [size]; decide
  have hand := f8.handler.trans handler
  have passed : ∀ a ∈ expectedCpiInfosList s (buf + 72) views, a ∈ (L.call.inv v).infos := fun a ha => wire.infos ▸ ha
  obtain ⟨_, _, _, _, live, wr, _⟩ := updateOracle_spec.of_call Percolator.Verify.AbstractSimpleSpecs.updateOracle_safe
    Percolator.Verify.AbstractSimpleSpecs.updateOracle_bounded rfl updateOracle_runs updateOracle_rejects step hand hReg isCore ord.1 geom passed pos op
  obtain ⟨_, _, _, list, rules⟩ := oracleFundingAndSnapCpi reg depth fb stack linked pid L.call v u _ _ step hand hReg isCore ord.1 geom passed pos op
  cases list
  have low : STACK_MEM_HI.toNat ≤ mkt.toNat := mM.1
  refine ⟨⟨memBytes v.mem (L.call.inv v).dataPtr (L.call.inv v).dataLen.toNat, ?_⟩, live fun z => funded ?_, caller_writable f8.privileges (f8.agreeAccMem hi _ ?_) wr⟩
  · rw [f8.slot] at rules
    exact (same len mkt (by omega) (by omega)) ▸ rules
  · have a40 := u64_add_toNat_noWrap (a := mkt) (b := ABI.accLamportsOffset) (by have : ABI.accLamportsOffset.toNat = 72 := rfl
                                                                                 omega)
    refine Eq.trans (Eq.symm (readU64_eq_of_memEqRange (s1 := v) (s2 := s) ?_ fun x hx => f8.agreeAccMem hi x ?_)) z
    all_goals have : ABI.accLamportsOffset.toNat = 72 := rfl
    · omega
    · obtain ⟨h1, _⟩ := hx; omega
  · have : ABI.accIsWritableOffset.toNat = 2 := rfl
    rw [u64_add_toNat_noWrap (by omega)]; omega
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.adapter_call
