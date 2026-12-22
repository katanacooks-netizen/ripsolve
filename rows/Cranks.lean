import CrankKit
import LeanSVM.Verify.AccountHeaderTactic
import Percolator.Oracles.Proofs.OracleAdapterCrankPost
import Percolator.Oracles.Proofs.EwmaOracleCrank
/-! # A successful crank of either oracle adapter obeys the Op 4 rules -/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.SymExec LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.AccountHeaderTactic LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.Core.Impl Percolator.Audit Percolator.Oracles.Proofs Percolator.Oracles.Audit

/-- The host's CPI handler when the callee programs of `reg` run linked. -/
abbrev linkedHandler (reg : ProgramRegistry) (depth : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey) (linked : List (List UInt8)) : VerifyCpiHandler :=
  fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1

/-- **A successful crank changes its market only as the Op 4 rules allow.** `dispatch` is the oracle program; `marketOf` and `coreOf` read the bound
market and Core's program id from its config account. The rules are asked when the program at that id is Core and the market account holds lamports
(an account without lamports is not stored). -/
def CrankObeysOracleRules (dispatch : Ptr → SolanaM Unit) (marketOf coreOf : ByteArray → Pubkey) : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (reg : ProgramRegistry) (depth : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey) (linked : List (List UInt8)) (post : SvmState),
    AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 1 →
    dispatch ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := linkedHandler reg depth fb stack linked } = .ok () post →
    ∃ config mkt rest, ms = config :: mkt :: rest ∧
      let cfg := (c.acctOrEmpty config.key).data
      let old := c.acctOrEmpty mkt.key
      mkt.key = marketOf cfg ∧
      (reg (coreOf cfg) = some Core.dispatch → old.lamports ≠ 0 →
        ∃ i, OracleRules c.slot i (Market.readBytes old.data) (Market.readBytes ((commitTx c ms sg post).acctOrEmpty mkt.key).data))

/-- What the adapter's one call gives, from any state that has the call's accounts in place. -/
def CallGives (H : VerifyCpiHandler) (mkt auth prog : AccountView) (pid : Pubkey) (s u : SvmState) : Prop :=
  CallSetup s mkt auth prog pid → s.cpiHandler = H →
    let len := (s.readU64 (mkt + ABI.accDataLenOffset)).toNat
    (∃ ix, OracleRules s.slot ix (Market.readBytes (viewData s mkt len)) (Market.readBytes (viewData u mkt len))) ∧
    CpiHeader.Live u mkt pid len ∧ SplTokenSpecs.accCallerWritable s mkt = true

/-- A step that writes only inside `[lo + 208, lo + 280)` of the call's frame, and no host field. -/
def SeedStep (lo : Ptr) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, m s = .ok r t → (∀ s₀ hi, hi.toNat = lo.toNat + 280 → CpiScratchFrame lo hi s₀ s → CpiScratchFrame lo hi s₀ t) ∧
    memEqOutside t.mem s.mem (inSpanNat (lo + 208) 72)

theorem SeedStep.bind {lo : Ptr} {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : SeedStep lo m) (hk : ∀ a, SeedStep lo (k a)) : SeedStep lo (m >>= k) :=
  fun _ _ _ run => let ⟨a, _, h1, h2⟩ := step_bind run
    ⟨fun s₀ hi e f => (hk a _ _ _ h2).1 s₀ hi e ((hm _ _ _ h1).1 s₀ hi e f), fun x o => ((hk a _ _ _ h2).2 x o).trans ((hm _ _ _ h1).2 x o)⟩
theorem SeedStep.pure {lo : Ptr} {α : Type} (a : α) : SeedStep lo (Pure.pure a : SolanaM α) := fun _ _ _ run => by
  cases run; exact ⟨fun _ _ _ f => f, fun _ _ => rfl⟩

theorem seeds_kept {s x y : SvmState} {g : Ptr} {m : SolanaM Ptr} (room : 280 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : CpiScratchFrame (s.stackSp - 280) s.stackSp s x) (run : m x = .ok g y)
    (h : (s.stackSp - 280).toNat + 280 ≤ 2 ^ 63 → SeedStep (s.stackSp - 280) m) :
    CpiScratchFrame (s.stackSp - 280) s.stackSp s y ∧ memEqOutside y.mem x.mem (inSpanNat ((s.stackSp - 280) + 208) 72) := by
  have e : (s.stackSp - 280).toNat = s.stackSp.toNat - 280 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr room.1)
  have cap : STACK_MEM_HI.toNat ≤ 2 ^ 63 := by decide
  have k := h (by omega) _ _ _ run
  exact ⟨k.1 _ _ (by omega) f, k.2⟩

theorem SeedStep.of_store {lo base off : Ptr} {k : Nat} (fit : lo.toNat + 280 ≤ 2 ^ 63) (at' : ∃ d : UInt64, base + off = lo + d ∧ 208 ≤ d.toNat ∧ d.toNat + k ≤ 280) :
    lo.toNat + 208 ≤ (base + off).toNat ∧ (base + off).toNat + k ≤ lo.toNat + 280 ∧ (lo + 208).toNat = lo.toNat + 208 := by
  obtain ⟨d, e, h, h'⟩ := at'
  have a := u64_add_toNat_noWrap (a := lo) (b := 208) (by have : (208 : UInt64).toNat = 208 := rfl
                                                          omega)
  have : (208 : UInt64).toNat = 208 := rfl
  rw [e, u64_add_toNat_noWrap (by omega)]; omega

theorem SeedStep.st8 {lo base off : Ptr} {v : UInt8} (fit : lo.toNat + 280 ≤ 2 ^ 63) (at' : ∃ d : UInt64, base + off = lo + d ∧ 208 ≤ d.toNat ∧ d.toNat + 1 ≤ 280) :
    SeedStep lo (storeU8 base off v) := fun s r t run => by
  obtain ⟨h1, h2, h3⟩ := of_store fit at'
  exact ⟨fun _ hi e f => f.step_storeU8 (by omega) run, fun x o => WritesWithin.storeU8 base off v s r t run x (by simp only [inSpanNat, inSpan, UInt64.reduceToNat] at o ⊢; omega)⟩
theorem SeedStep.st32 {lo base off : Ptr} {v : UInt32} (fit : lo.toNat + 280 ≤ 2 ^ 63) (at' : ∃ d : UInt64, base + off = lo + d ∧ 208 ≤ d.toNat ∧ d.toNat + 4 ≤ 280) :
    SeedStep lo (storeU32 base off v) := fun s r t run => by
  obtain ⟨h1, h2, h3⟩ := of_store fit at'
  exact ⟨fun _ hi e f => f.step_storeU32 (by omega) run, fun x o => WritesWithin.storeU32 base off v (by omega) s r t run x (by simp only [inSpanNat, inSpan, UInt64.reduceToNat] at o ⊢; omega)⟩
theorem SeedStep.st64 {lo base off v : Ptr} (fit : lo.toNat + 280 ≤ 2 ^ 63) (at' : ∃ d : UInt64, base + off = lo + d ∧ 208 ≤ d.toNat ∧ d.toNat + 8 ≤ 280) :
    SeedStep lo (storeU64 base off v) := fun s r t run => by
  obtain ⟨h1, h2, h3⟩ := of_store fit at'
  exact ⟨fun _ hi e f => f.step_storeU64 (by omega) run, fun x o => WritesWithin.storeU64 base off v (by omega) s r t run x (by simp only [inSpanNat, inSpan, UInt64.reduceToNat] at o ⊢; omega)⟩

macro "seed_steps" : tactic => `(tactic| (
  intro fit
  repeat (first
    | exact SeedStep.pure _
    | (refine SeedStep.bind ?_ fun _ => ?_; rotate_left))
  all_goals
    first | refine SeedStep.st8 fit ?_ | refine SeedStep.st32 fit ?_ | refine SeedStep.st64 fit ?_
    simp only [UInt64.add_assoc]
    exact ⟨_, rfl, by decide, by decide⟩))

theorem bind_assoc' {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext st
  cases h : m st <;> simp [Bind.bind, SolanaM.bind, h]

/-- From the call to the ledger, for a program whose own writes stay in the data of its first account. -/
theorem crank_commit {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {H : VerifyCpiHandler}
    (b : TxSlotBundle c ms sg ix pid 5) (nd : ∀ i, b.nonDup i = true) {n : Nat} (cap : n ≤ 10240) {s0 a u post : SvmState}
    (host : HostEq { b.sPre with cpiHandler := H } s0) (sp : s0.stackSp = STACK_MEM_HI - 40)
    (mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s0.mem x = b.sPre.mem x)
    (before : Around (b.dataPtr 0) n s0 a) (after : Around (b.dataPtr 0) n u post)
    (call : CallGives H (b.slotPtr 1) (b.slotPtr 3) (b.slotPtr 4) (b.key 4) a u) (funded : (b.acct 1).lamports ≠ 0)
    (owner : (b.acct 1).owner = b.key 4) :
    ∃ i, OracleRules c.slot i (Market.readBytes (c.acctOrEmpty (b.key 1)).data) (Market.readBytes ((commitTx c ms sg post).acctOrEmpty (b.key 1)).data) := by
  have i0 := b.slot_info (nd 0)
  have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have d0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by have := i0.2.1; simp only [Fin.val_zero] at this; omega)
  have far (j : Fin 5) (hj : j ≠ 0) (x : Ptr) (hx : (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size) :
      ¬ inSpanNat (b.dataPtr 0) n x := by
    have := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB (i := (0 : Fin 5).val) (j := j.val) (Nat.lt_of_lt_of_le (0 : Fin 5).isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
      (fun h => hj (Fin.ext h).symm) (b.hNonDup 0 (nd 0)) (b.hNonDup j (nd j))
    change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + _ ≤ (b.slotPtr j.val).toNat ∨ (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + _ ≤ (b.slotPtr 0).toNat at this
    unfold inSpanNat; omega
  have pre (j : Fin 5) (hj : j ≠ 0) (x : Ptr) (hx : (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size) :
      a.mem x = b.sPre.mem x := (before.mem x (far j hj x hx)).trans (mem x (Nat.le_trans (b.slot_info (nd j)).1 hx.1))
  have hdr (j : Fin 5) (hj : j ≠ 0) : AccountHeaderTactic.HdrEq b.sPre a (b.slotPtr j.val) :=
    .of_memEqRange (by have := (b.slot_info (nd j)).2.1; omega) fun x hx => (pre j hj x (by
      simp only [inSpan, UInt64.reduceToNat] at hx; omega)).symm
  have facts (j : Fin 5) := slot_hdr_facts b (nd j)
  have small (j : Fin 5) : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := (b.slot_info (nd j)).2.1; omega)]
  have len (j : Fin 5) (hj : j ≠ 0) : (a.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size :=
    (congrArg UInt64.toNat ((hdr j hj).dataLen_eq.symm.trans (facts j).2.2.2.2.1)).trans (small j)
  have ne (i j : Fin 5) (h : i ≠ j) := b.key_ne h (nd i) (nd j)
  have key (j : Fin 5) (hj : j ≠ 0) : accKey a (b.slotPtr j.val) = b.key j := (hdr j hj).key_eq.symm.trans (facts j).2.1
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have acc (j : Fin 5) : inAccMem (b.slotPtr j.val) 88 := by
    have := b.slot_info (nd j); exact ⟨by omega, by change _ + 88 ≤ _; omega⟩
  have setup : CallSetup a (b.slotPtr 1) (b.slotPtr 3) (b.slotPtr 4) (b.key 4) := by
    refine ⟨by rw [before.sp, sp]; decide, ⟨acc 1, acc 3, acc 4⟩, ?_, ?_, ?_, ?_, key 4 (by decide), ?_⟩
    · have := b.slot_info (nd 1); have l := len 1 (by decide); change (a.readU64 (b.slotPtr 1 + _)).toNat = _ at l; simp only [Fin.val_one] at this; omega
    · have := b.slot_info (nd 3); have l := len 3 (by decide); change (a.readU64 (b.slotPtr 3 + _)).toNat = _ at l
      have := this.2.1; change (b.slotPtr 3).toNat + _ + _ + _ < _ at this; omega
    · have l := len 1 (by decide); have l' := len 3 (by decide)
      have := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB (i := (1 : Fin 5).val) (j := (3 : Fin 5).val) (Nat.lt_of_lt_of_le (1 : Fin 5).isLt b.hLen) (Nat.lt_of_lt_of_le (3 : Fin 5).isLt b.hLen)
        (by decide) (b.hNonDup 1 (nd 1)) (b.hNonDup 3 (nd 3))
      change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + _ ≤ (b.slotPtr 3).toNat ∨ (b.slotPtr 3).toNat + 88 + (b.acct 3).data.size + _ ≤ (b.slotPtr 1).toNat at this
      change (a.readU64 (b.slotPtr 1 + _)).toNat = _ at l
      change (a.readU64 (b.slotPtr 3 + _)).toNat = _ at l'
      omega
    · exact fun h => ne 1 3 (by decide) ((key 1 (by decide)).symm.trans (h.trans (key 3 (by decide))))
    · exact fun z => funded ((facts 1).2.2.2.1.symm.trans ((hdr 1 (by decide)).lamports_eq.trans z))
  obtain ⟨⟨i, rules⟩, live, wr⟩ := call setup (before.handler.trans host.handler)
  have l1 : (a.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat = (b.acct 1).data.size := len 1 (by decide)
  have hdr' : AccountHeaderTactic.HdrEq u post (b.slotPtr 1) :=
    .of_memEqRange (by have := (b.slot_info (nd 1)).2.1; simp only [Fin.val_one] at this; omega) fun x hx => (after.mem x (far 1 (by decide) x (by
      simp only [inSpan, UInt64.reduceToNat, Fin.val_one] at hx ⊢; omega))).symm
  rw [l1] at rules live
  have back := readback_of_fields (b := b) (i := 1) (sPost := post) ⟨nd 1, ?_⟩ (fun z => live.funded (hdr'.lamports_eq.trans z))
    (hdr'.owner_eq.symm.trans (live.owned.trans owner.symm)) ((congrArg UInt64.toNat hdr'.dataLen_eq.symm).trans live.length)
  · refine ⟨i, ?_⟩
    have slot : a.slot = c.slot := before.slot.trans host.slot
    have d1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by have := (b.slot_info (nd 1)).2.1; simp only [Fin.val_one] at this; omega)
    have room := (b.slot_info (nd 1)).2.1
    simp only [Fin.val_one] at room
    have old : viewData a (b.slotPtr 1) (b.acct 1).data.size = (c.acctOrEmpty (b.key 1)).data := by
      refine byteArray_ext_of_read_eq (memBytes_size ..) fun k hk => ?_
      rw [memBytes_size] at hk
      change byteArrayRead (readByteArray { SvmState.empty with mem := a.mem } _ _) k = _
      rw [byteArrayRead_readByteArray _ _ _ _ hk]
      exact (pre 1 (by decide) _ (by
        change _ ≤ (b.dataPtr 1 + UInt64.ofNat k).toNat ∧ (b.dataPtr 1 + UInt64.ofNat k).toNat < _
        rw [u64_add_ofNat_toNat_noWrap (by omega), d1]; simp only [Fin.val_one]; omega)).trans ((b.slot_info (nd 1)).2.2.2.2.2.2.2.2.2 k hk)
    have new : viewData u (b.slotPtr 1) (b.acct 1).data.size = ((commitTx c ms sg post).acctOrEmpty (b.key 1)).data := by
      rw [back.data_eq]
      refine byteArray_ext_of_read_eq (by rw [memBytes_size, readByteArray_size]) fun k hk => ?_
      rw [memBytes_size] at hk
      change byteArrayRead (readByteArray { SvmState.empty with mem := u.mem } _ _) k = _
      rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
      exact (after.mem _ (far 1 (by decide) _ (by
        change _ ≤ (b.dataPtr 1 + UInt64.ofNat k).toNat ∧ (b.dataPtr 1 + UInt64.ofNat k).toNat < _
        rw [u64_add_ofNat_toNat_noWrap (by omega), d1]; simp only [Fin.val_one]; omega))).symm
    rw [slot, old, new] at rules
    exact rules
  · exact (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB (before.privileges.trans host.privileges) (Nat.lt_of_lt_of_le (1 : Fin 5).isLt b.hLen)
      (b.hNonDup 1 (nd 1))).mp wr

/-! ### The two calls -/

theorem adapter_gives {reg : ProgramRegistry} {depth fb stack linked} {adp mkt auth prog : AccountView} {newP fundE6 : UInt64} {sign : UInt8} {pid : Pubkey}
    (hReg : reg pid = some Core.dispatch) {s u : SvmState} (run : OracleAdapter.invokeOracleUpdate adp mkt auth prog newP sign fundE6 s = .ok () u) :
    CallGives (linkedHandler reg depth fb stack linked) mkt auth prog pid s u := by
  intro setup handler
  unfold OracleAdapter.invokeOracleUpdate at run
  refine adapter_call (seedsFn := fun sbuf => loadU8 (AccountView.dataPtr adp) OracleAdapter.AdpOff.pdaBump >>= fun bump => OracleAdapter.writeOracPdaSeeds sbuf (AccountView.keyPtr adp) bump)
    setup handler hReg (fun x y g f h => ?_) (by simpa only [bind_assoc'] using run)
  obtain ⟨bump, z, h0, h⟩ := step_bind h
  cases h0
  exact seeds_kept setup.room f h (by unfold OracleAdapter.writeOracPdaSeeds; seed_steps)

theorem ewma_gives {reg : ProgramRegistry} {depth fb stack linked} {cfg mkt auth prog : AccountView} {newP : UInt64} {bump : UInt8} {pid : Pubkey}
    (hReg : reg pid = some Core.dispatch) {s u : SvmState} (run : EwmaOracle.cpiUpdateOracle cfg mkt auth prog newP bump s = .ok () u) :
    CallGives (linkedHandler reg depth fb stack linked) mkt auth prog pid s u := by
  intro setup handler
  unfold EwmaOracle.cpiUpdateOracle at run
  exact adapter_call (seedsFn := fun sbuf => EwmaOracle.writeEwoPdaSeeds sbuf (AccountView.keyPtr cfg) bump)
    setup handler hReg (fun x y g f h => seeds_kept setup.room f h (by unfold EwmaOracle.writeEwoPdaSeeds; seed_steps)) (by simpa only [bind_assoc'] using run)

/-! ### Around the call -/

/-- One step of "this program leaves the state alone". -/
syntax "state_step" : tactic
macro_rules | `(tactic| state_step) => `(tactic| (first
  | intro _
  | with_reducible apply StateEq.pure | with_reducible apply StateEq.fail | with_reducible apply StateEq.require | with_reducible apply StateEq.loadU8 | with_reducible apply StateEq.loadU16 | with_reducible apply StateEq.loadU32 | with_reducible apply StateEq.loadU64
  | with_reducible apply StateEq.dataLen | with_reducible apply StateEq.pubkeyEq | with_reducible apply StateEq.mulDiv64 | with_reducible apply StateEq_mulDivCeil | with_reducible apply StateEq_cursor | with_reducible apply StateEq_raw8 | with_reducible apply StateEq_canWrite
  | with_reducible apply parseOracleFeed_state_eq
  | with_reducible apply StateEq.bind | with_reducible apply StateEq.ite | split))
macro "state_eq" : tactic => `(tactic| repeat' state_step)

theorem prepareHybridBase_state (adp mkt feed prog : AccountView) (l sl : UInt64) (ft : UInt8) (v : Bool) :
    StateEq (OracleAdapter.prepareHybridBase adp mkt feed prog l sl ft v) := by
  unfold OracleAdapter.prepareHybridBase OracleAdapter.basePublicationId OracleAdapter.requireHybridFallback
  dsimp only
  state_eq

theorem computeCrankStep_state (a b c d e f g : UInt64) (h : Bool) : StateEq (OracleAdapter.computeCrankStep a b c d e f g h) := by
  unfold OracleAdapter.computeCrankStep
  dsimp only
  state_eq

theorem Reaches.fail {R C : SvmState → SvmState → Prop} {α : Type} (e : UInt64) : Reaches R C (SolanaM.fail e : SolanaM α) := fun _ _ _ run => by cases run

theorem Keeps.own64 {lo : Ptr} {n : Nat} {o v : UInt64} (cap : lo.toNat + n ≤ 2 ^ 64) (h : o.toNat + 8 ≤ n) : Keeps (Around lo n) (LeanSVM.storeU64 lo o v) := by
  have e := u64_add_toNat_noWrap (a := lo) (b := o) (by omega)
  exact .storeU64 _ _ _ (by omega) cap
theorem Keeps.own8 {lo : Ptr} {n : Nat} {o : UInt64} {v : UInt8} (cap : lo.toNat + n ≤ 2 ^ 64) (h : o.toNat + 1 ≤ n) : Keeps (Around lo n) (LeanSVM.storeU8 lo o v) := by
  have e := u64_add_toNat_noWrap (a := lo) (b := o) (by omega)
  exact .storeU8 _ _ _ (by omega)

/-- Walk to the one call `gives` speaks about; `cap` bounds the program's own data window. -/
syntax "around_call " term ", " term : tactic
macro_rules | `(tactic| around_call $gives, $cap) => `(tactic| repeat' (first
  | with_reducible exact Keeps.own64 $cap (by decide) | with_reducible exact Keeps.own8 $cap (by decide)
  | with_reducible exact Reaches.fail _ | with_reducible exact Keeps.fail _ | with_reducible exact Keeps.pure around_carries _
  | with_reducible exact Reaches.call around_carries fun _ _ _ run => $gives run
  | with_reducible refine Reaches.after around_carries (Reaches.call around_carries fun _ _ _ run => $gives run) fun _ => ?_
  | focus
      with_reducible refine Keeps.same around_carries ?_
      repeat' (first | with_reducible exact prepareHybridBase_state .. | with_reducible exact computeCrankStep_state .. | state_step)
      done
  | with_reducible refine Reaches.before around_carries ?_ fun _ => ?_ | with_reducible refine Keeps.bind around_carries ?_ fun _ => ?_
  | with_reducible apply Reaches.ite | with_reducible apply Keeps.ite | split))

set_option maxHeartbeats 4000000 in
theorem adapter_around {reg : ProgramRegistry} {depth fb stack linked} {pid : Pubkey} (hReg : reg pid = some Core.dispatch) {adp mkt feed auth prog : AccountView}
    (cap : (AccountView.dataPtr adp).toNat + 328 ≤ 2 ^ 64) {n l sl ts ma mc al pe rp bc : UInt64} {ft fl : UInt8} {ok : Bool} :
    Reaches (Around (AccountView.dataPtr adp) 328) (CallGives (linkedHandler reg depth fb stack linked) mkt auth prog pid)
      (crankCorePost (n, adp, mkt, feed, auth, prog, l, sl, ts, ma, mc, ft, fl, al, pe, rp, bc, ok)) := by
  unfold crankCorePost OracleAdapter.commitBasePublication
  dsimp only
  around_call (adapter_gives hReg), cap

set_option maxHeartbeats 4000000 in
theorem ewma_around {reg : ProgramRegistry} {depth fb stack linked} {pid : Pubkey} (hReg : reg pid = some Core.dispatch) {cfg mkt feed auth prog : AccountView}
    (cap : (AccountView.dataPtr cfg).toNat + 376 ≤ 2 ^ 64) {st : UInt8} {s t : SvmState} {r : Unit} (run : ewoCrankPost (cfg, mkt, feed, auth, prog, st) s = .ok r t) :
    ∃ clk s0 a b, OracleAdapter.getClockSlotAndTs s = .ok clk s0 ∧ Around (AccountView.dataPtr cfg) 376 s0 a ∧
      CallGives (linkedHandler reg depth fb stack linked) mkt auth prog pid a b ∧ Around (AccountView.dataPtr cfg) 376 b t := by
  unfold ewoCrankPost at run
  obtain ⟨clk, s0, h, run⟩ := step_bind run
  refine ⟨clk, s0, (?_ : ∃ a b, _)⟩
  suffices ∃ a b, Around (AccountView.dataPtr cfg) 376 s0 a ∧ CallGives (linkedHandler reg depth fb stack linked) mkt auth prog pid a b ∧ Around (AccountView.dataPtr cfg) 376 b t from
    let ⟨a, b, x⟩ := this; ⟨a, b, h, x⟩
  revert run
  apply (show Reaches _ _ _ from ?_) s0 r t
  dsimp only
  around_call (ewma_gives hReg), cap

/-- The five accounts of a crank, none a duplicate. -/
def fiveSlots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (pid : Pubkey) (hB : AgaveTxBounds c ms sg ix) (h : 5 ≤ ms.length)
    (nd : ∀ i : Fin 5, ((txAccSpecs c ms sg)[i.val]'(by rw [txAccSpecs_length]; omega)).isDup = false) : TxSlotBundle c ms sg ix pid 5 :=
  { hB := hB, hLen := h, hNonDup := fun i _ => nd i }

theorem crankCorePre_host (input : Ptr) : Keeps HostEq (crankCorePre input) := by
  unfold crankCorePre Input.parseIxOnly Input.numAccounts
  dsimp only
  repeat' (first
    | with_reducible exact Keeps.clock
    | focus
        with_reducible refine Keeps.same hostEq_carries ?_
        repeat' (first | with_reducible exact StateEq_skip _ _ | with_reducible exact StateEq.rawLoadU64 _ | state_step)
        done
    | with_reducible refine Keeps.bind hostEq_carries ?_ fun _ => ?_
    | with_reducible apply Keeps.ite | split)

set_option maxHeartbeats 1000000 in
theorem adapterCrank_obeys : CrankObeysOracleRules OracleAdapter.dispatch (fun d => (readAdapter d).market) (fun d => (readAdapter d).percProg) := by
  intro c pid ms sg ix reg depth fb stack linked post hB pos op run
  obtain ⟨adp, mkt, feed, pda, core, rest, _, hms, _, _, _, _, hm, _, _, own, _⟩ := adapterCrankGuardAndClamp_proved c pid ms sg ix _ post hB pos op run
  subst hms
  refine ⟨adp, mkt, _, rfl, hm, fun hReg funded => ?_⟩
  rw [dispatch_with_eq_op hB pos, op] at run
  replace run : OracleAdapter.handleCrank _ _ = _ := run
  rw [handleCrank_eq_pre_bind_post] at run
  obtain ⟨r, s0, h1, h2⟩ := step_bind run
  obtain ⟨_, _, _, _, _, _, ts, p, cf, ok, e, ⟨n0, n1, n2, n3, n4⟩, sp, _, mem, hr, _, _, _, hcore, _⟩ := crankCorePre_ok_facts hB h1
  cases e
  subst hr
  let b := fiveSlots pid hB (by simp) (fun | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4)
  have i0 := b.slot_info (i := 0) rfl
  have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have room := i0.2.1
  have d0 := dataPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 5).val) (by omega)
  obtain ⟨a, u, before, call, after⟩ := adapter_around (reg := reg) (depth := depth) (fb := fb) (stack := stack) (linked := linked) (pid := core.key)
    (hcore ▸ hReg) (adp := b.slotPtr 0) (by change (AccountView.dataPtr (b.slotPtr (0 : Fin 5).val)).toNat + 328 ≤ _; omega) _ _ _ h2
  exact crank_commit b (fun _ => rfl) (by decide) (crankCorePre_host _ _ _ _ h1) sp mem before after call funded own

set_option maxHeartbeats 1000000 in
theorem ewmaCrank_obeys : CrankObeysOracleRules EwmaOracle.dispatch (fun d => (readEwma d).market) (fun d => (readEwma d).percProg) := by
  intro c pid ms sg ix reg depth fb stack linked post hB pos op run
  rw [ewo_dispatch_with_eq_op hB pos, op] at run
  replace run : EwmaOracle.handleCrank _ _ = _ := run
  rw [ewo_handleCrank_eq_pre_bind_post] at run
  obtain ⟨r, s0, h1, h2⟩ := step_bind run
  obtain ⟨cfg, mkt, feed, pda, core, rest, hms, hu, hr, n0, n1, n2, n3, n4, _, _, _, _, _, hcore, hm, own, _⟩ := ewoCrankPre_ok_facts hB h1
  subst hms hu hr
  refine ⟨cfg, mkt, _, rfl, hm, fun hReg funded => ?_⟩
  let b := fiveSlots pid hB (by simp) (fun | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4)
  have i0 := b.slot_info (i := 0) rfl
  have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have room := i0.2.1
  have d0 := dataPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 5).val) (by omega)
  obtain ⟨⟨sl, ts⟩, s1, a, u, clk, before, call, after⟩ := ewma_around (reg := reg) (depth := depth) (fb := fb) (stack := stack) (linked := linked) (pid := core.key)
    (hcore ▸ hReg) (cfg := b.slotPtr 0) (by change (AccountView.dataPtr (b.slotPtr (0 : Fin 5).val)).toNat + 376 ≤ _; omega) h2
  exact crank_commit b (fun _ => rfl) (by decide) (Keeps.clock _ _ _ clk) (getClockSlotAndTs_stackSp_of_serializeTx clk)
    (getClockSlotAndTs_ok_of_serializeTx clk).2.2 before after call funded own
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.adapterCrank_obeys
#print axioms Percolator.Core.Audit.ewmaCrank_obeys
