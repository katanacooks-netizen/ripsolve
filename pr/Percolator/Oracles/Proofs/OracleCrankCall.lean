import Percolator.Core.Proofs.OpOutcomeCpi
import Percolator.Oracles.Proofs.OraclesCpiBound
import Percolator.Oracles.Proofs.OracleAdapterCommon

/-!
# The Op 4 call that both oracle adapters make, and what a crank keeps around it
-/
namespace Percolator.Oracles.Proofs
open Percolator.Core.Audit Percolator.Core.Proofs LeanSVM LeanSVM.Verify
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiSlotEffect
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit
open Percolator.Core.Proofs.OpOutcomeLib LeanSVM.Verify.SymExec

/-- The accounts and keys of the call: two accounts apart in account memory, with different keys,
and Core as the program. -/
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
theorem caller_writable {s v : SvmState} {mkt : AccountView} {p : Ptr}
    (priv : v.callerSlotPrivileges = s.callerSlotPrivileges)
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

theorem adapter_call {s u : SvmState} {mkt auth prog : AccountView} {pid : Pubkey}
    {newP fundE6 : UInt64} {fundSign : UInt8} {seedsFn : Ptr → SolanaM Ptr}
    {reg : ProgramRegistry} {depth : Nat} {fb : VerifyCpiFullHandler} {stack : List Pubkey}
        {linked : List (List UInt8)}
    (setup : CallSetup s mkt auth prog pid)
    (handler : s.cpiHandler =
        (fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1)) (hReg : reg pid =
        some Core.dispatch)
    (seeds : ∀ x y g, CpiScratchFrame (s.stackSp - 280) s.stackSp s x →
        seedsFn ((s.stackSp - 280) + 208) x = .ok g y →
      CpiScratchFrame (s.stackSp - 280) s.stackSp s y ∧
          memEqOutside y.mem x.mem (inSpanNat ((s.stackSp - 280) + 208) 72))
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
    (∃ ix, OracleRules s.slot ix (Market.readBytes (viewData s mkt len))
        (Market.readBytes (viewData u mkt len))) ∧
    CpiHeader.Live u mkt pid len ∧ SplTokenSpecs.accCallerWritable s mkt = true := by
  intro len
  obtain ⟨⟨lo, hi⟩, ⟨mM, mA, mP⟩, fM, fA, apart, keys, program, funded⟩ := setup
  let buf := s.stackSp - 280
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have bn : buf.toNat = s.stackSp.toNat - 280 := UInt64.toNat_sub_of_le s.stackSp 280
      (UInt64.le_iff_toNat_le.mpr lo)
  have at_ (k : UInt64) (h : k.toNat ≤ 280) : (buf + k).toNat = buf.toNat + k.toNat :=
      u64_add_toNat_noWrap (by omega)
  have a40 := at_ 40 (by decide); have a72 := at_ 72 (by decide); have a184 := at_ 184 (by decide);
      have a208 := at_ 208 (by decide)
  obtain ⟨b, s0, h0, run⟩ := SymExec.step_bind run
  obtain ⟨rfl, rfl⟩ : b = buf ∧ s0 =
      SymExec.withStackSp s
      buf := by unfold stackAlloc rawStackAlloc at h0; cases h0; exact ⟨rfl, rfl⟩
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
  have hM : writeMetasList (buf + 40) entries s4 = .ok () m2 := (bind_ok_iff ..).mpr ⟨_, _, k1,
      (bind_ok_iff ..).mpr ⟨_, _, k2, rfl⟩⟩
  have hI : writeInfosList (buf + 72) views m2 = .ok () i2 := (bind_ok_iff ..).mpr ⟨_, _, j1,
      (bind_ok_iff ..).mpr ⟨_, _, j2, rfl⟩⟩
  have windows : ∀ a ∈ views, AccWindow a := by
    intro a ha
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .of_inAccMem mM
    · exact .of_inAccMem mA
  -- the frame, step by step
  have f0 : CpiScratchFrame buf s.stackSp s (SymExec.withStackSp s buf) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have d (k : UInt64) (h : k.toNat ≤ 18) : (buf + 184 + k).toNat = buf.toNat + 184 + k.toNat := by
    rw [u64_add_toNat_noWrap (by rw [a184, show (184 : UInt64).toNat = 184 from rfl]; omega), a184]
    rfl
  have d0 := d 0 (by decide); have d1 := d 1 (by decide); have d9 := d 9 (by decide); have d10 :=
      d 10 (by decide)
  simp only [UInt64.reduceToNat] at a40 a72 a184 a208 d0 d1 d9 d10
  have f1 := f0.step_storeU8 (by omega) h1
  have f2 := f1.step_storeU64 (by omega) h2
  have f3 := f2.step_storeU8 (by omega) h3
  have f4 := f3.step_storeU64 (by omega) h4
  have f5 := f4.step_writeMetasList
      (by simp only [entries, List.length_cons, List.length_nil]; omega) hM
  have f6 := f5.step_writeInfosList (by simp only [views, List.length_cons, List.length_nil]; omega)
      hi windows hI
  have f7 := f6.step_writeInstruction (by omega) hw
  obtain ⟨f8, sv⟩ : CpiScratchFrame buf s.stackSp s v ∧
      memEqOutside v.mem w.mem (inSpanNat (buf + 208) 72) := seeds w v groups f7 hs
  have oM := (writeMetasList_ok_spec entries (buf + 40) s4 m2
      (by simp only [entries, List.length_cons, List.length_nil]; omega) hM).2.2.2.2.2.2
  have oI := (writeInfosList_accMem_spec (s₀ :=
      s) (by simp only [views, List.length_cons, List.length_nil]; omega) windows
      (f5.agreeAccMem hi) hI).2.2.2.2.2.2.2
  have oW := (writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hw).2.2.2.2.2.2.2.2.2
  have rM := ((MetasReady.of_write
      (by simp only [entries, List.length_cons, List.length_nil]; omega) hM).preserve oI (by
    intro x hx
    simp only [inSpanNat, entries, views, List.length_cons, List.length_nil] at hx ⊢
    omega)).preserve oW (by
    intro x hx
    simp only [inSpanNat, entries, List.length_cons, List.length_nil] at hx ⊢
    omega) |>.preserve sv (by
    intro x hx; simp only [inSpanNat, entries, List.length_cons, List.length_nil] at hx ⊢; omega)
  have rI := ((InfosReady.of_write (s₀ :=
      s) (by simp only [views, List.length_cons, List.length_nil]; omega) windows
      (f5.agreeAccMem hi) hI).preserve oW (by
    intro x hx
    simp only [inSpanNat, views, List.length_cons, List.length_nil] at hx ⊢; omega)).preserve sv (by
    intro x hx; simp only [inSpanNat, views, List.length_cons, List.length_nil] at hx ⊢; omega)
  have rX := (IxHdrReady.of_write (by omega) hw).preserve sv
      (by intro x hx; simp only [inSpanNat] at hx ⊢; omega)
  have wire : CpiInvokeSpec s v L.call prog ⟨buf + 184, 18⟩ entries views :=
      CpiInvokeSpec.of_slices (L := L) f8 rM rI rX
  -- the op byte
  have tag : v.mem (buf + 184) = IxOp.updateOracle := by
    have t1 : s1.mem (buf + 184) = IxOp.updateOracle := by cases h1; simp [SvmState.writeU8]
    have t2 := WritesWithin.storeU64 _ _ _ (by omega) _ _ _ h2 (buf + 184)
        (by simp only [inSpan, UInt64.reduceToNat]; omega)
    have t3 := WritesWithin.storeU8 _ _ _ _ _ _ h3 (buf + 184)
        (by simp only [inSpan, UInt64.reduceToNat]; omega)
    have t4 := WritesWithin.storeU64 _ _ _ (by omega) _ _ _ h4 (buf + 184)
        (by simp only [inSpan, UInt64.reduceToNat]; omega)
    rw [sv _ (by simp only [inSpanNat]; omega), oW _ (by simp only [inSpanNat]; omega),
      oI _ (by simp only [inSpanNat, views, List.length_cons, List.length_nil]; omega),
      oM _ (by simp only [inSpanNat, entries, List.length_cons, List.length_nil]; omega), t4, t3,
          t2, t1]
  -- the accounts
  have ord := CpiSlotEffect.ordered wire hi
      (by
      intro a ha
      simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption)
    rfl (by simpa [views] using keys)
  have step : CpiStep L.call 0 v u := cpi_require_rc0_elim (err := id) run
  have dM := dataPtr_toNat_of_lt (a := mkt) (by omega)
  have dA := dataPtr_toNat_of_lt (a := auth) (by omega)
  have geom : CpiSlotsGeom (expectedCpiInfosList s (buf + 72) views) views := by
    refine CpiSlotsGeom.of_expected (by simp only [views, List.length_cons, List.length_nil]; omega)
        ?_ ?_ ?_
    · intro a ha
      simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption
    · intro a ha
      simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> omega
    · intro i j hi' hj ne
      match i, j, hi', hj with
      | 0, 0, _, _ => exact absurd rfl ne
      | 0, 1, _, _ => exact apart
      | 1, 0, _, _ => exact apart.symm
      | 1, 1, _, _ => exact absurd rfl ne
  have same (n : Nat) (a : AccountView) (h : STACK_MEM_HI.toNat ≤ a.dataPtr.toNat)
      (fit : a.dataPtr.toNat + n ≤ 2 ^ 64) : viewData v a n = viewData s a n := by
    refine byteArray_ext_of_read_eq (by rw [memBytes_size, memBytes_size]) fun i hi => ?_
    rw [memBytes_size] at hi
    change byteArrayRead (readByteArray { SvmState.empty with mem := v.mem } _ _) i =
        byteArrayRead (readByteArray { SvmState.empty with mem := s.mem } _ _) i
    rw [byteArrayRead_readByteArray _ _ _ _ hi, byteArrayRead_readByteArray _ _ _ _ hi]
    exact f8.agreeAccMem ‹_› _ (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega)
  have data : (L.call.inv v).dataPtr = buf + 184 := wire.dataPtr
  have dlen : (L.call.inv v).dataLen = 18 := wire.dataLen
  have size : (calleeViewIx v.mem (L.call.inv v)).size =
      18 := by rw [calleeViewIx, memBytes_size, dlen]; rfl
  have isCore : isProgInv pid v.mem (L.call.inv v) :=
    (isProgInv_iff_readPubkey pid v _).mpr ((wire.programKey_inAccMem mP hi).trans program)
  have op : byteArrayRead (calleeViewIx v.mem (L.call.inv v)) 0 = IxOp.updateOracle := by
    rw [calleeViewIx, dlen, data]
    change byteArrayRead (readByteArray { SvmState.empty with mem := v.mem } _ _) 0 = _
    rw [byteArrayRead_readByteArray _ _ _ _ (by decide)]
    simpa using tag
  have pos : 0 < (calleeViewIx v.mem (L.call.inv v)).size := by rw [size]; decide
  have hand := f8.handler.trans handler
  have passed : ∀ a ∈ expectedCpiInfosList s (buf + 72) views, a ∈ (L.call.inv v).infos :=
      fun a ha => wire.infos ▸ ha
  obtain ⟨_, _, _, _, live, wr, _⟩ :=
      updateOracle_spec.of_call Percolator.Verify.AbstractSimpleSpecs.updateOracle_safe
    Percolator.Verify.AbstractSimpleSpecs.updateOracle_bounded rfl updateOracle_runs
        updateOracle_rejects step hand hReg isCore ord.1 geom passed pos op
  obtain ⟨_, _, _, list, rules⟩ := oracleFundingAndSnapCpi v u _ _
      ⟨reg, depth, fb, stack, linked, pid, _, L.call, step, hand, hReg, isCore, ord.1, geom, passed,
        rfl⟩ pos op
  cases list
  have low : STACK_MEM_HI.toNat ≤ mkt.toNat := mM.1
  refine ⟨⟨memBytes v.mem (L.call.inv v).dataPtr (L.call.inv v).dataLen.toNat, ?_⟩, live fun z =>
      funded ?_, caller_writable f8.privileges (f8.agreeAccMem hi _ ?_) wr⟩
  · rw [f8.slot] at rules
    exact (same len mkt (by omega) (by omega)) ▸ rules
  · have a40 := u64_add_toNat_noWrap (a := mkt) (b := ABI.accLamportsOffset)
        (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    refine Eq.trans (Eq.symm (readU64_eq_of_memEqRange (s1 := v) (s2 := s) ?_ fun x hx =>
        f8.agreeAccMem hi x ?_)) z
    all_goals have : ABI.accLamportsOffset.toNat = 72 := rfl
    · omega
    · obtain ⟨h1, _⟩ := hx; omega
  · have : ABI.accIsWritableOffset.toNat = 2 := rfl
    rw [u64_add_toNat_noWrap (by omega)]; omega

/-- On success the state after `m` is `R`-related to the state before. -/
def Keeps (R : SvmState → SvmState → Prop) {α : Type} (m : SolanaM α) : Prop := ∀ s r t, m s =
    .ok r t → R s t

/-- On success `m` ran the call `C` once, and kept `R` before and after it. -/
def Reaches (R C : SvmState → SvmState → Prop) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, m s = .ok r t → ∃ a b, R s a ∧ C a b ∧ R b t

/-- Host fields that no step of an adapter changes. -/
structure HostEq (s t : SvmState) : Prop where
  handler : t.cpiHandler = s.cpiHandler
  slot : t.slot = s.slot
  privileges : t.callerSlotPrivileges = s.callerSlotPrivileges

/-- Host fields, stack pointer and all account memory outside the window `[lo, lo + n)`. -/
structure Around (lo : Ptr) (n : Nat) (s t : SvmState) : Prop extends HostEq s t where
  sp : t.stackSp = s.stackSp
  mem : ∀ x : Ptr, ¬ inSpanNat lo n x → t.mem x = s.mem x

theorem HostEq.refl (s : SvmState) : HostEq s s := ⟨rfl, rfl, rfl⟩
theorem HostEq.trans {a b c : SvmState} (h : HostEq a b) (k : HostEq b c) : HostEq a c :=
  ⟨k.handler.trans h.handler, k.slot.trans h.slot, k.privileges.trans h.privileges⟩
theorem Around.refl {lo n} (s : SvmState) : Around lo n s s := ⟨.refl s, rfl, fun _ _ => rfl⟩
theorem Around.trans {lo n} {a b c : SvmState} (h : Around lo n a b) (k : Around lo n b c) : Around
    lo n a c :=
  ⟨h.toHostEq.trans k.toHostEq, k.sp.trans h.sp, fun x o => (k.mem x o).trans (h.mem x o)⟩

/-- A relation that a sequence of steps can carry. -/
structure Carries (R : SvmState → SvmState → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c

theorem hostEq_carries : Carries HostEq := ⟨.refl, .trans⟩
theorem around_carries {lo n} : Carries (Around lo n) := ⟨.refl, .trans⟩

variable {R C : SvmState → SvmState → Prop} {α β : Type}

theorem Keeps.same (c : Carries R) {m : SolanaM α} (h : StateEq m) : Keeps R m := fun s _ _ run =>
    by
  unfold StateEq at h; exact h _ _ _ run ▸ c.refl s
theorem Keeps.pure (c : Carries R) (a : α) : Keeps R (Pure.pure a : SolanaM α) := .same c (.pure a)
theorem Keeps.fail (e : UInt64) : Keeps R (SolanaM.fail e : SolanaM α) :=
    fun _ _ _ run => by cases run
theorem Keeps.bind (c : Carries R) {m : SolanaM α} {k : α → SolanaM β} (hm : Keeps R m) (hk : ∀ a,
    Keeps R (k a)) : Keeps R (m >>= k) :=
  fun _ _ _ run => let ⟨a, _, h1, h2⟩ := step_bind run; c.trans (hm _ _ _ h1) (hk a _ _ _ h2)
theorem Keeps.ite {p : Prop} [Decidable p] {t f : SolanaM α} (ht : Keeps R t) (hf : Keeps R f) :
    Keeps R (if p then t else f) := by
  split <;> assumption

theorem Reaches.before (c : Carries R) {m : SolanaM α} {k : α → SolanaM β} (hm : Keeps R m)
    (hk : ∀ a, Reaches R C (k a)) : Reaches R C (m >>= k) :=
  fun _ _ _ run => let ⟨a, _, h1, h2⟩ := step_bind run
  let ⟨x, y, p, q, r⟩ := hk a _ _ _ h2; ⟨x, y, c.trans (hm _ _ _ h1) p, q, r⟩
theorem Reaches.after (c : Carries R) {m : SolanaM α} {k : α → SolanaM β} (hm : Reaches R C m)
    (hk : ∀ a, Keeps R (k a)) : Reaches R C (m >>= k) :=
  fun _ _ _ run => let ⟨a, _, h1, h2⟩ := step_bind run
  let ⟨x, y, p, q, r⟩ := hm _ _ _ h1; ⟨x, y, p, q, c.trans r (hk a _ _ _ h2)⟩
theorem Reaches.ite {p : Prop} [Decidable p] {t f : SolanaM α} (ht : Reaches R C t)
    (hf : Reaches R C f) : Reaches R C (if p then t else f) := by
  split <;> assumption
theorem Reaches.call (c : Carries R) {m : SolanaM α} (h : ∀ s r t, m s = .ok r t → C s t) : Reaches
    R C m :=
  fun s r t run => ⟨s, t, c.refl s, h s r t run, c.refl t⟩

theorem Keeps.storeU64 {lo : Ptr} {n : Nat} (d o v : UInt64) (fit : lo.toNat ≤ (d + o).toNat ∧
    (d + o).toNat + 8 ≤ lo.toNat + n)
    (cap : lo.toNat + n ≤ 2 ^ 64) : Keeps (Around lo n) (storeU64 d o v) := fun s r t run => by
  have w := WritesWithin.storeU64 d o v (by omega) s r t run
  cases run
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, fun x hx =>
      w x (by simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢; omega)⟩
theorem Keeps.storeU8 {lo : Ptr} {n : Nat} (d o : UInt64) (v : UInt8)
    (fit : lo.toNat ≤ (d + o).toNat ∧ (d + o).toNat + 1 ≤ lo.toNat + n) :
    Keeps (Around lo n) (storeU8 d o v) := fun s r t run => by
  have w := WritesWithin.storeU8 d o v s r t run
  cases run
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, fun x hx =>
      w x (by simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢; omega)⟩

theorem StateEq_cursor (v : AccountView) : StateEq (AccountView.nextCursor v) := by
  unfold StateEq; exact fun s a u h => ((nextCursor_ok_iff v a s u).mp h).1
theorem StateEq_raw8 (p : Ptr) : StateEq
    (rawLoadU8 p) := by unfold StateEq; intro _ _ _ h; cases h; rfl
theorem StateEq_canWrite (v : AccountView) : StateEq
    (AccountView.isWritable v) := by unfold StateEq; intro _ _ _ h; cases h; rfl
theorem StateEq_mulDivCeil (a b d : UInt64) : StateEq (LeanSVM.Math.mulDiv64Ceil a b d) := by
  unfold StateEq; intro s r t h
  rw [DslArith.mulDiv64Ceil_eval] at h
  split at h <;> cases h
  rfl
theorem StateEq_skip (p : Ptr) (k : UInt64) : StateEq (Input.skipAccounts p k) := by
  induction n : k.toNat generalizing p k with
  | zero =>
    obtain rfl : k = 0 := UInt64.toNat_inj.mp n
    unfold Input.skipAccounts; simp only [↓reduceDIte]; exact .pure _
  | succ m ih =>
    have ne : k ≠ 0 := fun h => by subst h; simp at n
    unfold Input.skipAccounts; simp only [ne, ↓reduceDIte]
    have one : (1 : UInt64).toNat = 1 := rfl
    exact .bind (StateEq_cursor p) fun q =>
        ih q (k - 1) (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega)

/-- The clock read changes the stack pointer and stack bytes only. -/
theorem Keeps.clock : Keeps HostEq OracleAdapter.getClockSlotAndTs := by
  unfold OracleAdapter.getClockSlotAndTs
  refine .bind hostEq_carries
      (fun _ _ _ h => by unfold stackAlloc rawStackAlloc at h; cases h; exact ⟨rfl, rfl, rfl⟩)
      fun _ =>
    .bind hostEq_carries (fun s r t h => ?_) fun _ =>
        .bind hostEq_carries (.same hostEq_carries (.require _ _)) fun _ =>
    .bind hostEq_carries (.same hostEq_carries (.loadU64 _ _)) fun _ =>
        .bind hostEq_carries (.same hostEq_carries (.loadU64 _ _)) fun _ => .pure hostEq_carries _
  unfold sysGetClock at h
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨rfl, rfl, rfl⟩

end Percolator.Oracles.Proofs
