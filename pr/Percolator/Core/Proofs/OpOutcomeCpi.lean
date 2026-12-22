import Percolator.Core.Proofs.OpOutcomeInstances
import Percolator.Verify.PromiseWindDown
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.CpiHeader
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CalleeLinkDepth

/-!
# A handler entered through CPI, and the Op 4 funding rules for any caller
-/
namespace Percolator.Core.Proofs
open Percolator.Core.Audit LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslEvent LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiCommitAuto
open LeanSVM.Verify.HandlerContract.Contract Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Audit Percolator.Core.Proofs.OpOutcomeLib Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiSlotEffect
open LeanSVM.Verify.CpiInvokeAuto

/-- `UpdateEv.verifySlots` from any state with the transaction's memory. It names no program: a
candidate to move to lean-svm. -/
theorem validates_state {ι α β : Type} {len : UInt64} {u : UpdateEv ι len α β} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (safe : u.Safe) (bound : u.Bounded) (b : TxSlotBundle c ms sg ix
        pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ j, b.nonDup (index j) = true) {st w : SvmState}
        (hMem : st.mem = b.sPre.mem)
    {slot : UInt64} {clock : SolanaM UInt64} {prog : SolanaM Unit} (time : TxExecState (fun _ =>
        False) clock st slot w)
    (route : prog st = u.run clock (slotCursor b index) st) :
    (u.model (inputs c ms sg ix pid index) slot).Validates (fun _ _ => False) ⟨pid, ms,
        sg⟩ c (prog st) := by
  have run := u.performs bound (p := slotCursor b index) (x := inputs c ms sg ix pid index)
      b.ixSlice_len_toNat
    (decodeSlots b index full (Update.memStackOr_of_mem_eq hMem)) time.run
  rw [← route] at run
  have view {t : SvmState} {W : Ptr → Prop} (h : MemStackOr st t W) : MemStackOr b.sPre t W :=
      fun x hx => (h x hx).trans (congrFun hMem x)
  dsimp only [UpdateEv.model, UpdateEv.evalWords]
  cases eq : u.eval (inputs c ms sg ix pid index) slot with
  | error e =>
    rw [eq] at run
    obtain ⟨t, err⟩ := run
    rw [err]
    exact .err (by simp [Query.Update.contract, Contract.Enabled])
  | ok pair =>
    obtain ⟨fs, ev⟩ := pair
    rw [eq] at run
    obtain ⟨wr, own, fit⟩ := safe _ slot fs ev eq
    have words := run_words (b := b) (i := index u.target) (fields := fun _ => fs) (finish :=
        fun _ => ev.emit) (full _) fit time (ev.fwd_emit _)
    have done := CheckedDispatch.bind_ok (f := fun _ => wordStores (b.dataPtr (index u.target)) fs
        ev.emit) time.run
    rw [show prog st = _ from run.trans (done.symm.trans words.run)]
    exact .ok (Contract.words_enabled wr own fit) (encode_words (s := ⟨pid, ms, sg⟩) (b :=
        b) (full _) fit (view time.mem) (view words.mem) rfl)

/-! ## The account list of a CPI -/
section
variable {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation} {accts : List CpiAccountInfo}
    {views : List AccountView}

/-- A key resolves to one record. -/
theorem resolves_once {α : Type} (key : α → Pubkey) (pool : List α) : ∀ ks res,
    resolveKeys key pool ks = some res →
    ∀ a ∈ res, resolveKey key pool (key a) = some a
  | [], _, h, _, ha => by cases h; cases ha
  | k :: ks, res, h, a, ha => by
    unfold resolveKeys at h
    split at h <;> cases h
    rename_i x rest hk hr
    rcases List.mem_cons.mp ha with rfl | hm
    · exact (cpi_find_some_mem_and_key key pool k _ hk).2 ▸ hk
    · exact resolves_once key pool ks _ hr a hm

/-- Accounts laid out apart in the caller's memory have different keys. -/
theorem keys_nodup (res : resolveCpiInfos mem inv = some accts) (geom : CpiSlotsGeom accts views) :
    (accts.map (cpiInfoKey mem)).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj lt e
  simp only [List.length_map, List.getElem_map] at hi hj e
  have a := resolves_once _ _ _ _ res _ (List.getElem_mem hi)
  have b := resolves_once _ _ _ _ res _ (List.getElem_mem hj)
  have same := Option.some.inj (a.symm.trans (e ▸ b))
  have := (geom.disjoint i j hi hj (Nat.ne_of_lt lt)).2
  rw [same] at this
  omega

/-- The bytes of an account in memory. -/
abbrev infoData (mem : UInt64 → UInt8) (a : CpiAccountInfo) : ByteArray :=
    memBytes mem a.dataPtr a.dataLen.toNat

theorem view_acct {i : Nat} (hi : i < accts.length) (res : resolveCpiInfos mem inv = some accts)
    (nd : (accts.map (cpiInfoKey mem)).Nodup) :
    ((calleeViewChain mem inv).acctOrEmpty (cpiInfoKey mem accts[i])).data = infoData mem accts[i] ∧
    ((calleeViewChain mem inv).acctOrEmpty (cpiInfoKey mem accts[i])).owner =
        memReadPubkey mem accts[i].ownerPtr ∧
    ((calleeViewChain mem inv).acctOrEmpty (cpiInfoKey mem accts[i])).lamports =
        memReadU64 mem accts[i].lamportsPtr := by
  have f : accts.find? (fun x => cpiInfoKey mem x == cpiInfoKey mem accts[i]) = some accts[i] := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨beq_self_eq_true _, i, hi, rfl, fun j lt => ?_⟩
    have := List.pairwise_iff_getElem.mp nd j i (by simp; omega) (by simpa) lt
    simpa using this
  simp only [Chain.acctOrEmpty, calleeViewChain, cpiResolved, res, Option.getD_some, f,
      Option.map_some, and_self]

theorem by_key (nd : (accts.map (cpiInfoKey mem)).Nodup) {a : CpiAccountInfo} (ha : a ∈ accts)
    {i : Nat} (hi : i < accts.length)
    (e : cpiInfoKey mem a = cpiInfoKey mem accts[i]) : a = accts[i] := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have : j = i := (nd.getElem_inj (hi := by simpa) (hj := by simpa)).mp (by simpa using e)
  subst this; rfl

/-- **One handler-level spec, for a program entered through CPI.** The call succeeded: the callee
state `cs` was built from the caller's memory and `dispatch` ran on it. Then `Enabled` holds on the
accounts of the call, and the target's bytes in the memory handed back to the caller changed by
`Rel`. -/
theorem HandlerSpec.of_cpi {n : Nat} [NeZero n] {len : UInt64} {α β : Type}
    {h : VerifiedHandlerEv (Fin n) len α β} {op : UInt8}
    {Enabled : Query.Inputs (Fin n) → UInt64 → Prop} {Rel : Query.Inputs (Fin n) → UInt64 → Market →
        Market → Prop} {offs : List UInt64}
    (spec : HandlerSpec h Enabled Rel offs) (safe : h.toUpdateEv.Safe)
        (bound : h.toUpdateEv.Bounded) (t0 : h.target = 0)
    (runs : ∀ {c ms sg ix pid} (S : StrictInput.Prefix n c ms sg ix pid) (hl : n ≤ ms.length)
        {st : SvmState}, st.mem = S.slots.sPre.mem →
      route op ACC_MEM_LO st = h.toUpdateEv.run Core.Kernels.getClockSlot
          (Query.slotCursor S.slots (prefixIndex n hl)) st)
    (rejects : ∀ {c ms sg s ln}, ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) ln →
      ms.length < n ∨ StrictInput.Aliased n ms → ∃ e, route op ACC_MEM_LO s = .err e s)
    {inner : VerifyCpiHandler} {linked : List (List UInt8)} {ret : (UInt64 → UInt8) →
        CpiInvocation → Option (List UInt8 × List UInt8)} {cs t : SvmState}
    (marshal : marshalCpiCalleeStateWith pid mem inv inner linked ret =
        some cs) (run : Core.dispatch ACC_MEM_LO cs = .ok () t)
    (res : resolveCpiInfos mem inv = some accts) (geom : CpiSlotsGeom accts views)
    (pos : 0 < (calleeViewIx mem inv).size) (tag : byteArrayRead (calleeViewIx mem inv) 0 = op) :
    ∃ hl : n ≤ (calleeViewMetas mem inv).length, ∃ h0 : 0 < accts.length,
      let x := Query.inputs (calleeViewChain mem inv) (calleeViewMetas mem inv)
          (calleeViewSigners mem inv) (calleeViewIx mem inv) pid (prefixIndex n hl)
      Enabled x inv.slot ∧ cpiMetaAllowsWrite mem inv accts[0] = true ∧
          memReadPubkey mem accts[0].ownerPtr = pid ∧
      (x.acct 0).data = infoData mem accts[0] ∧
      (memReadU64 mem accts[0].lamportsPtr ≠ 0 →
          CpiHeader.Live t (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0) pid
          accts[0].dataLen.toNat) ∧
      Rel x inv.slot (Market.readBytes (infoData mem accts[0]))
          (Market.readBytes (infoData (commitCpiCalleeWritable mem inv t) accts[0])) := by
  obtain ⟨B, same⟩ := marshalCpiCalleeStateWith_view marshal
  have hMem : cs.mem = (HandlerContract.canonical B pid).sPre.mem := (congrArg SvmState.mem same :)
  have hSp : cs.stackSp = STACK_MEM_HI := (congrArg SvmState.stackSp same :)
  have hSlot : cs.slot = inv.slot := (congrArg SvmState.slot same :)
  have r := (Percolator.Core.Proofs.dispatch_route_mem B hMem pos).symm.trans run
  rw [tag] at r
  have good : ¬ ((calleeViewMetas mem inv).length < n ∨ StrictInput.Aliased n
      (calleeViewMetas mem inv)) := fun bad => by
    obtain ⟨e, he⟩ :=
        rejects (Verify.validSerializedInput_of_mem_eq hMem (HandlerContract.canonical B
        pid).validInput) bad
    cases he.symm.trans r
  have hl : n ≤ (calleeViewMetas mem inv).length := Nat.le_of_not_lt fun h => good (.inl h)
  have S : StrictInput.Prefix n (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) pid :=
    ⟨B, Classical.byContradiction fun h => good (.inr h)⟩
  have len : (calleeViewMetas mem inv).length =
      accts.length := by simp [calleeViewMetas, cpiResolved, res]
  have h0 : 0 < accts.length := len ▸ Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne n)) hl
  have nd := keys_nodup res geom
  refine ⟨hl, h0, ?_⟩
  intro x
  have clk := ((fwd_clock_of Core.Kernels.getClockSlot) cs
      (by simp [MathSpecs.StackRoom, hSp]; decide) (by rw [hSp]; decide)).1
  rw [hSlot] at clk
  have v := validates_state safe bound S.slots (prefixIndex n hl) (fun j => S.full _ j.isLt) hMem
      clk (prog := route op ACC_MEM_LO) (runs S hl hMem)
  rw [r] at v
  cases v with | ok en enc => ?_
  obtain ⟨fs, ev, e⟩ := (Percolator.Verify.WindDown.updateEv_enabled safe (prefixIndex n hl)
      inv.slot).mp en
  have sz : Sized x := fun _ => Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (B.2.1 _ (List.getElem_mem _))
  refine ⟨(spec.enabled x inv.slot sz pos).mpr ⟨fs, ev, e⟩, ?_⟩
  have eff := spec.effect x inv.slot fs ev sz e
  obtain ⟨wr, own, _⟩ := safe x inv.slot fs ev e
  rw [t0] at eff
  rw [show h.toUpdateEv.target = 0 from t0] at wr own
  have key : x.key 0 =
      cpiInfoKey mem
      accts[0] := by simp [x, Query.inputs, prefixIndex, calleeViewMetas, cpiResolved, res]
  have data : (x.acct 0).data = infoData mem accts[0] :=
      (congrArg (fun k => ((calleeViewChain mem inv).acctOrEmpty k).data) key).trans
      (view_acct h0 res nd).1
  have own0 : memReadPubkey mem accts[0].ownerPtr = pid := (view_acct h0 res nd).2.1.symm.trans
      ((congrArg (fun k => ((calleeViewChain mem inv).acctOrEmpty k).owner) key).symm.trans own)
  have wr : metaIsWritable (calleeViewMetas mem inv) (x.key 0) = true := wr
  have wr0 : cpiMetaAllowsWrite mem inv accts[0] = true := by
    rw [key] at wr
    obtain ⟨m, hm, q⟩ := List.any_eq_true.mp wr
    simp only [calleeViewMetas, cpiResolved, res, Option.getD_some, List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    simp only [Bool.and_eq_true, beq_iff_eq] at q
    exact by_key nd ha h0 q.1 ▸ q.2
  refine ⟨wr0, own0, data, ?_⟩
  have start (specs : List SerializedAccSpec) : accPtr ACC_MEM_LO specs 0 =
      ACC_MEM_LO + 8 := by cases specs <;> simp [accPtr, accOffsetNat]
  have e0 := enc 0 (len ▸ h0) (by exact wr)
      (by have := S.slots.hNonDup (prefixIndex n hl 0) (S.full _ (0 : Fin n).isLt); exact this)
  have e1 := e0.trans (show _ = { x.acct 0 with data := put (x.acct 0).data fs } by
    have m : (h.model x inv.slot).apply (calleeViewChain mem inv).acctOrEmpty =
        (Contract.words (x.key h.target) fs).apply (calleeViewChain mem inv).acctOrEmpty := by
      change (Query.Update.contract _ (h.toUpdateEv.evalWords x inv.slot)).apply _ = _
      rw [show h.toUpdateEv.evalWords x inv.slot = .ok fs by
        rw [UpdateEv.evalWords, show h.toUpdateEv.eval x inv.slot = .ok (fs, ev) from e]]
      rfl
    change (h.model x inv.slot).apply (calleeViewChain mem inv).acctOrEmpty (x.key 0) = _
    rw [m, t0, apply_words_db, ite_eq_left rfl]; rfl)
  have d0 : _ = put (x.acct 0).data fs := congrArg ChainAcct.data e1
  have size0 :=
      (congrArg ByteArray.size d0).trans ((put_size _ _).trans ((congrArg ByteArray.size data).trans
      (memBytes_size ..)))
  dsimp only [readChainAcctFromSlot] at size0
  rw [readByteArray_size] at size0
  refine ⟨fun lam => ?_, ?_⟩
  · rw [show accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0 =
        accPtr ACC_MEM_LO (txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv)
        (calleeViewSigners mem inv)) 0 from
      (start _).trans (start _).symm]
    refine ⟨fun z => lam ?_, (congrArg ChainAcct.owner e1).trans own, size0⟩
    exact ((view_acct h0 res nd).2.2.symm.trans (congrArg (fun k =>
        ((calleeViewChain mem inv).acctOrEmpty k).lamports) key).symm).trans
        ((congrArg ChainAcct.lamports e1).symm.trans z)
  dsimp only [readChainAcctFromSlot] at d0
  rw [data] at d0 eff
  suffices infoData (commitCpiCalleeWritable mem inv t) accts[0] =
      put (infoData mem accts[0]) fs by rw [this]; exact eff
  have back := (commitCpiCalleeWritable_slot_readback (cs' := t) res nd geom h0 wr0).2.2.2.2
  rw [start] at back d0
  refine byteArray_ext_of_read_eq (by rw [memBytes_size, put_size, memBytes_size]) fun i hi => ?_
  rw [memBytes_size] at hi
  have size := (congrArg ByteArray.size d0).trans ((put_size _ _).trans (memBytes_size ..))
  rw [readByteArray_size] at size
  change byteArrayRead
      (readByteArray { SvmState.empty with mem := commitCpiCalleeWritable mem inv t } _ _) i = _
  rw [← d0, byteArrayRead_readByteArray _ _ _ _ hi, byteArrayRead_readByteArray _ _ _ _ (size ▸ hi)]
  exact back i hi
end

/-- **Any handler-level spec, for any caller**, up to the caller's memory after the call. Written
once. -/
theorem HandlerSpec.of_call {n : Nat} [NeZero n] {len : UInt64} {α β : Type}
    {h : VerifiedHandlerEv (Fin n) len α β} {op : UInt8}
    {Enabled : Query.Inputs (Fin n) → UInt64 → Prop} {Rel : Query.Inputs (Fin n) → UInt64 → Market →
        Market → Prop} {offs : List UInt64}
    (spec : HandlerSpec h Enabled Rel offs) (safe : h.toUpdateEv.Safe)
        (bound : h.toUpdateEv.Bounded) (t0 : h.target = 0)
    (runs : ∀ {c ms sg ix pid} (S : StrictInput.Prefix n c ms sg ix pid) (hl : n ≤ ms.length)
        {st : SvmState}, st.mem = S.slots.sPre.mem →
      route op ACC_MEM_LO st = h.toUpdateEv.run Core.Kernels.getClockSlot
          (Query.slotCursor S.slots (prefixIndex n hl)) st)
    (rejects : ∀ {c ms sg s ln}, ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) ln →
      ms.length < n ∨ StrictInput.Aliased n ms → ∃ e, route op ACC_MEM_LO s = .err e s)
    {reg : ProgramRegistry} {depth : Nat} {fb : VerifyCpiFullHandler} {stack : List Pubkey}
        {linked : List (List UInt8)} {pid : Pubkey}
    {call : CpiCallArgs} {s t : SvmState} {accts : List CpiAccountInfo} {views : List AccountView}
    (step : CpiStep call 0 s t) (handler : s.cpiHandler =
        (fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1))
    (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid s.mem (call.inv s))
    (res : resolveCpiInfos s.mem (call.inv s) = some accts) (geom : CpiSlotsGeom accts views)
        (passed : ∀ a ∈ accts, a ∈ (call.inv s).infos)
    (pos : 0 < (calleeViewIx s.mem (call.inv s)).size)
        (tag : byteArrayRead (calleeViewIx s.mem (call.inv s)) 0 = op) :
    ∃ hl : n ≤ (calleeViewMetas s.mem (call.inv s)).length, ∃ h0 : 0 < accts.length,
      let x := Query.inputs (calleeViewChain s.mem (call.inv s))
          (calleeViewMetas s.mem (call.inv s)) (calleeViewSigners s.mem (call.inv s))
        (calleeViewIx s.mem (call.inv s)) pid (prefixIndex n hl)
      Enabled x s.slot ∧ (x.acct 0).data = infoData s.mem accts[0] ∧
      (memReadU64 s.mem accts[0].lamportsPtr ≠ 0 → CpiHeader.Live t (views[0]'(geom.lenEq ▸ h0)) pid
          accts[0].dataLen.toNat) ∧
      (cpiCallerPrivileges (call.inv s).callerSlotPrivileges s.mem accts[0]).2 = true ∧
      Rel x s.slot (Market.readBytes (infoData s.mem accts[0]))
          (Market.readBytes (infoData t.mem accts[0])) := by
  have signed := signedCall_of_run step
  have ok := signed.success
  rw [handler] at ok
  have key : memReadPubkey s.mem (call.inv s).progKeyPtr = pid := isProgInv_eq_of_both ⟨rfl, rfl,
      rfl, rfl⟩ hProg
  obtain ⟨_, cs, cs', marshal, run, prop, -⟩ :=
    depthCpiFullHandler_callee_ok reg depth fb stack linked s.mem _ (call.inv s) Core.dispatch
        (key.symm ▸ hReg) ok
  rw [key] at marshal
  obtain ⟨hl, h0, en, wr, own, data, live, rel⟩ := spec.of_cpi safe bound t0 runs rejects marshal
      run res geom pos tag
  have slot := ownedSlot signed res geom h0 (passed _ (List.getElem_mem h0)) wr
      ((memEq32_iff_memReadPubkey ..).mpr (own.trans key.symm))
  refine ⟨hl, h0, en, data, fun lam => CpiHeader.writeback signed prop res (keys_nodup res geom)
      geom h0 (passed _ (List.getElem_mem h0)) wr
    (.inl ((memEq32_iff_memReadPubkey ..).mpr (own.trans key.symm))) (live lam), ?_, ?_⟩
  · unfold cpiMetaAllowsWrite at wr
    split at wr
    · cases wr
    · rename_i no
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at no; exact no.1.1
  have same : infoData t.mem accts[0] = infoData (commitCpiCalleeWritable s.mem (call.inv s) cs')
      accts[0] := by
    refine byteArray_ext_of_read_eq (by rw [memBytes_size, memBytes_size]) fun i hi => ?_
    rw [memBytes_size] at hi
    have lt := accts[0].dataLen.toNat_lt
    change byteArrayRead (readByteArray { SvmState.empty with mem := t.mem } _ _) i =
        byteArrayRead
        (readByteArray { SvmState.empty with mem := commitCpiCalleeWritable s.mem (call.inv s) cs' }
        _ _) i
    rw [byteArrayRead_readByteArray _ _ _ _ hi, byteArrayRead_readByteArray _ _ _ _ hi, ← prop]
    exact slot.byte (UInt64.ofNat i)
        (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hi)
  rw [same]
  exact rel

/-- **Both old rows, entered through CPI.** -/
theorem oracleFundingAndSnapCpi : OracleFundingAndSnapCpi := by
  intro reg depth fb stack linked pid call s t accts views inv ix step handler hReg hProg res geom
      passed pos tag
  obtain ⟨hl, h0, ⟨_, _, _, _, ⟨r1, r2, r3, r4, r5, r6, r7⟩, _⟩, data, _, _, k, e⟩ :=
    updateOracle_spec.of_call Percolator.Verify.AbstractSimpleSpecs.updateOracle_safe
        Percolator.Verify.AbstractSimpleSpecs.updateOracle_bounded rfl
      updateOracle_runs updateOracle_rejects step handler hReg hProg res geom passed pos tag
  rw [data] at r1 r4 r5 r6 r7
  have two : 2 ≤
      accts.length :=
      by simpa [calleeViewMetas, cpiResolved, show resolveCpiInfos s.mem (call.inv s) =
      some accts from res] using hl
  match accts, two with
  | mkt :: auth :: rest, _ =>
    replace e : Market.readBytes (memBytes t.mem mkt.dataPtr mkt.dataLen.toNat) = _ := e
    exact ⟨mkt, auth, rest, rfl, r1, r2, r3, congrArg Market.markPrice e,
        congrArg Market.lastOracleSlot e, r4, r5, r6, r7, k, by rw [e]; rfl⟩

end Percolator.Core.Proofs
