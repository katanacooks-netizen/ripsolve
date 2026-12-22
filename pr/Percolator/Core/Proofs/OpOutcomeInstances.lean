import Percolator.Core.Proofs.OpOutcomeKit
import Percolator.Core.Proofs.OpOutcomeOracleCompute
import Percolator.Verify.PromiseWindDown

/-!
# `OpOutcome` of Op 4 and Op 14, and the Op 4 funding rules

With a transaction that exercises the rounding.
-/
namespace Percolator.Core.Proofs
open Percolator.Core.Audit LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslEvent LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit
open Percolator.Core.Proofs.OpOutcomeLib Percolator.Verify.TypedChainComposition
open LeanSVM.Verify.DslTrailAndMatcher

/-! ## The account checks of the two specs in use -/
theorem market_sat {n : Nat} (x : Query.Inputs (Fin n)) (i : Fin n) : AccountSpec.Sat x i
    marketSpec ↔
    x.writable i = true ∧ (x.acct i).owner = x.pid ∧
        Market.size ≤ UInt64.ofNat (x.acct i).data.size ∧
      (Market.readBytes (x.acct i).data).magic = MAGIC_MARKET :=
  ⟨fun s => ⟨s.writable rfl, s.owner, s.minSize (show (0 : UInt64) < 464 by decide), s.tag _ _ rfl⟩,
   fun ⟨w, o, m, t⟩ => ⟨fun _ => w, fun h => (by cases h), o, fun _ => m, fun _ _ h => (by cases h),
       fun _ _ h => by cases h; exact t⟩⟩
theorem signer_sat {n : Nat} (x : Query.Inputs (Fin n)) (i : Fin n) : AccountSpec.Sat x i
    signerSpec ↔ x.signer i = true :=
  ⟨fun s => s.signer rfl, fun h => ⟨fun h => (by cases h), fun _ => h, trivial, fun h =>
      absurd h (show ¬ (0 : UInt64) < 0 by decide), fun _ _ h => (by cases h), fun _ _ h =>
      (by cases h)⟩⟩

theorem size_is {n : Nat} (h : n < 2 ^ 64) (m : UInt64) : UInt64.ofNat n = m ↔ n = m.toNat := by
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
theorem query_pure' {ι α : Type} {l : Nat} {a b : α} {x : Inputs ι} :
    (Query.pure a : Query ι l α).eval x = .ok b ↔ a = b := query_pure
theorem low_byte (d : ByteArray) (o : Nat) : (byteArrayReadU64 d o &&& 255).toUInt8 =
    byteArrayRead d o := by
  have := byte_word d o 0 (by decide)
  simp only [Nat.add_zero, Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl,
      UInt64.shiftRight_zero] at this
  rw [← this]; simp

/-! ## Op 4 -/
/-- Results that fit exist. -/
theorem KUpdate_exists {slot : UInt64} {ix : ByteArray} {pre : Market} (f : OracleFits slot ix pre)
    :
    ∃ kL kS, KUpdate pre (netMove ix pre).1 (netMove ix pre).2 kL kS := by
  obtain ⟨_, _, f⟩ := f
  have small {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat =
      a := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have kl := pre.kLong.toNat_lt
  have ks := pre.kShort.toNat_lt
  by_cases d : (netMove ix pre).2 = 0
  · exact ⟨pre.kLong, pre.kShort, fun _ => ⟨rfl, rfl⟩, fun h => absurd d h, fun h => absurd d h⟩
  obtain ⟨_, f⟩ := f d
  cases b : (netMove ix pre).1 <;> simp only [b, Bool.false_eq_true, ite_false, ite_true] at f
  · exact ⟨.ofNat _, .ofNat _, fun h => absurd h d, fun _ h => (by cases h), fun _ _ =>
        ⟨small f.1, small (by omega), f.2⟩⟩
  · exact ⟨.ofNat _, .ofNat _, fun h => absurd h d, fun _ _ => ⟨small f.1, small (by omega), f.2⟩,
        fun _ h => (by cases h)⟩

/-- Op 4's handler on any inputs. -/
theorem updateOracle_eval (x : Query.Inputs (Fin 2)) (slot : UInt64) (sz : Sized x)
    (fs : Contract.Words) (ev : DeclEvent) :
    updateOracleHandler.toUpdateEv.eval x slot = .ok (fs, ev) ↔
      let pre := Market.readBytes (x.acct 0).data
      (ActiveMarket x ∧ x.signer 1 = true ∧ pre.oracleAuth = x.key 1 ∧ 18 ≤ x.ix.size ∧
          OracleRulesHold slot x.ix pre ∧ OracleFits slot x.ix pre) ∧
      ∃ kL kS prem, KUpdate pre (netMove x.ix pre).1 (netMove x.ix pre).2 kL kS ∧
        prem = oraclePremiumPure (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 &&
            pre.rawBasisShort == 0)
          pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma ∧
        fs = [(Market.lastOracleSlotOff, slot), (Market.markPriceOff, ixPrice x.ix),
            (Market.premiumEwmaOff, prem),
          (Market.kShortOff, kS), (Market.kLongOff, kL)] ∧ ev = none := by
  rw [eval_iff]
  simp only [updateOracleHandler, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, market_sat, signer_sat]
  svm_query_ok [Scalar.eval_ok_require, query_pure']
  simp only [size_is (sz 0), low_byte, ActiveMarket]
  constructor
  · rintro ⟨len, a, ⟨⟨⟨w, o, _, m⟩, sg⟩, _, size, st, auth, rfl⟩, ⟨kL, kS, prem⟩, run, rfl, rfl⟩
    obtain ⟨r, f, k, p⟩ := (oracleCompute_iff (Market.readBytes (x.acct 0).data) slot x.ix kL kS
        prem).mp run
    exact ⟨⟨⟨w, o, size, m, st⟩, sg, of_decide_eq_true auth, len, r, f⟩, kL, kS, prem, k, p, rfl,
        rfl⟩
  · rintro ⟨⟨⟨w, o, size, m, st⟩, sg, auth, len, r, f⟩, kL, kS, prem, k, p, rfl, rfl⟩
    refine ⟨len, _, ⟨⟨⟨w, o, ?_, m⟩, sg⟩, fun _ h => h.elim, size, st, decide_eq_true auth, rfl⟩,
      (kL, kS, prem), (oracleCompute_iff (Market.readBytes (x.acct 0).data) slot x.ix kL kS
          prem).mpr ⟨r, f, k, p⟩, rfl, rfl⟩
    rw [size]; decide

/-- The five words, read back by name. -/
theorem oracle_put {d : ByteArray} (sz : d.size = 464) (slot price prem kS kL : UInt64) :
    Market.readBytes (put d [(Market.lastOracleSlotOff, slot), (Market.markPriceOff, price),
        (Market.premiumEwmaOff, prem),
      (Market.kShortOff, kS), (Market.kLongOff, kL)]) =
    { Market.readBytes
        d with kLong := kL, kShort := kS, markPrice := price, lastOracleSlot := slot, premiumEwma :=
        prem } := by
  have h : 464 ≤ d.size := Nat.le_of_eq sz.symm
  simp only [Market.readBytes, Market.mk.injEq]
  record_put 464, h

theorem updateOracle_spec : HandlerSpec updateOracleHandler (fun x slot =>
      let pre := Market.readBytes (x.acct 0).data
      ActiveMarket x ∧ x.signer 1 = true ∧ pre.oracleAuth = x.key 1 ∧ 18 ≤ x.ix.size ∧
          OracleRulesHold slot x.ix pre ∧ OracleFits slot x.ix pre)
    (fun x slot => OracleEffect slot x.ix)
    [Market.kLongOff, Market.kShortOff, Market.premiumEwmaOff, Market.markPriceOff,
        Market.lastOracleSlotOff] where
  enabled x slot sz _ := by
    simp only [updateOracle_eval x slot sz]
    constructor
    · intro e
      obtain ⟨kL, kS, k⟩ := KUpdate_exists e.2.2.2.2.2
      exact ⟨_, _, e, kL, kS, _, k, rfl, rfl, rfl⟩
    · exact fun ⟨_, _, e, _⟩ => e
  effect x slot fs ev sz e := by
    obtain ⟨en, kL, kS, prem, k, rfl, rfl, _⟩ := (updateOracle_eval x slot sz fs ev).mp e
    rw [show updateOracleHandler.target = 0 from rfl, oracle_put en.1.2.2.1]
    exact ⟨k, rfl⟩
  words x slot fs ev sz e := by
    obtain ⟨en, kL, kS, prem, k, rfl, rfl, _⟩ := (updateOracle_eval x slot sz fs ev).mp e
    simp

/-- `dispatch` runs that handler, on the accounts as listed, from any state with the transaction's
memory. -/
theorem updateOracle_runs {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey}
    (S : StrictInput.Prefix 2 c ms sg ix pid) (hl : 2 ≤ ms.length) {st : SvmState} (hMem : st.mem =
        S.slots.sPre.mem) :
    route IxOp.updateOracle ACC_MEM_LO st =
      updateOracleHandler.toUpdateEv.run Core.Kernels.getClockSlot
          (Query.slotCursor S.slots (prefixIndex 2 hl)) st := by
  have nd (j : Fin ms.length) (h : j.val < 2) : AccountView.requireNonDup (S.slots.slotPtr j)
      PErr.aliasedAccounts st = .ok () st :=
    (AccountView.requireNonDup_ok_iff ..).mpr
        ⟨(congrFun hMem _).trans (S.slots.slot_info (S.full j h)).2.2.1, rfl⟩
  have u : Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts st =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr)
          st := by
    have p := (Verify.validSerializedInput_of_mem_eq hMem S.slots.validInput).parse2_valid
        ((txAccSpecs_length c ms sg).symm ▸ hl)
    exact (bind_ok p).trans ((bind_ok (nd ⟨0, by omega⟩ (Nat.zero_lt_two))).trans
        ((bind_ok (nd ⟨1, by omega⟩ (Nat.one_lt_two))).trans rfl))
  have cur : (⟨slot2 (S.slots.slotPtr 0) (S.slots.slotPtr 1),
      (Query.slotCursor S.slots (prefixIndex 2 hl)).ix, S.slots.progIdPtr⟩ : Query.Cursor (Fin 2)) =
      Query.slotCursor S.slots (prefixIndex 2 hl) := by
    refine congrArg (Query.Cursor.mk · _ _) (funext fun i => ?_)
    match i with
    | 0 => rfl
    | 1 => rfl
  exact (bind_ok u).trans (congrArg (updateOracleHandler.toUpdateEv.run Core.Kernels.getClockSlot
      · st) cur)

theorem updateOracle_rejects {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {s : SvmState}
    {ln : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) ln)
        (bad : ms.length < 2 ∨ StrictInput.Aliased 2 ms) :
    ∃ e, route IxOp.updateOracle ACC_MEM_LO s = .err e s :=
  (parseStrict2_reject PErr.aliasedAccounts hv bad).imp fun _ h => StrictInput.bind_error h

/-- **Op 4, exactly.** -/
theorem updateOracleOutcome : UpdateOracleOutcome :=
  OpOutcome.of_handler updateOracle_spec Percolator.Verify.AbstractSimpleSpecs.updateOracle_safe
      Percolator.Verify.AbstractSimpleSpecs.updateOracle_bounded rfl
    (fun _ _ e => by rw [e.1.2.2.1]; decide) (fun S hl => updateOracle_runs S hl rfl)
        updateOracle_rejects

/-! ## Op 14 -/
/-- Word 0 with the status byte replaced, read back by name. -/
theorem windDown_put {d : ByteArray} (sz : d.size = 464) :
    Market.readBytes
        (put d [(Market.magicOff,
        (byteArrayReadU64 d 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
      (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8)))]) =
          { Market.readBytes d with status := STATUS_WINDDOWN } := by
  have h : 464 ≤ d.size := Nat.le_of_eq sz.symm
  rw [show ∀ w : UInt64, (w &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
      (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8)) =
    (w &&& 18446742978492891135) ||| 4294967296 from fun _ => rfl]
  simp only [Market.readBytes, Market.mk.injEq]
  expand_names
  simp only [UInt64.reduceToNat]
  named_fields 464, h

theorem startWindDown_spec : HandlerSpec startWindDownHandler (fun x slot =>
      let pre := Market.readBytes (x.acct 0).data
      ActiveMarket x ∧ pre.lastOracleSlot.toNat + pre.maxStaleness.toNat < slot.toNat)
    (fun _ _ pre post => post = { pre with status := STATUS_WINDDOWN }) [0] where
  enabled x slot sz tag := by
    simp only [Verify.WindDown.allowed, size_is (sz 0), ActiveMarket]
    constructor
    · exact fun ⟨⟨w, o, s, m, a⟩, stale⟩ => ⟨_, _, tag, w, o, s, m, a, stale, rfl, rfl⟩
    · exact fun ⟨_, _, _, w, o, s, m, a, stale, _⟩ => ⟨⟨w, o, s, m, a⟩, stale⟩
  effect x slot fs ev sz e := by
    obtain ⟨_, _, _, s, _, _, _, rfl, _⟩ := (Verify.WindDown.allowed x slot fs ev).mp e
    exact windDown_put ((size_is (sz 0) _).mp s)
  words x slot fs ev sz e := by
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := (Verify.WindDown.allowed x slot fs ev).mp e
    simp [Market.magicOff]

theorem startWindDown_runs {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey}
    (S : StrictInput.Prefix 1 c ms sg ix pid) (hl : 1 ≤ ms.length) : route IxOp.startWindDown
        ACC_MEM_LO S.slots.sPre =
      startWindDownHandler.toUpdateEv.run Core.Kernels.getClockSlot
          (Query.slotCursor S.slots (prefixIndex 1 hl)) S.slots.sPre :=
  (congrFun (verifiedBody_eq _ _ : SimpleOps.handleStartWindDown ACC_MEM_LO =
      startWindDownHandler.entry Core.Kernels.getClockSlot PErr.aliasedAccounts ACC_MEM_LO) _).trans
    (bind_ok (parsePrefixStrict_valid_mem 1 PErr.aliasedAccounts S.slots hl (fun j =>
        S.full _ j.isLt) rfl))

/-- **Op 14, exactly.** The second use of `OpOutcome.of_handler`. -/
theorem startWindDownOutcome : StartWindDownOutcome :=
  OpOutcome.of_handler startWindDown_spec Verify.WindDown.layout Verify.WindDown.bounded rfl
    (fun _ _ e => by rw [e.1.2.2.1]; decide) startWindDown_runs
    fun hv bad => (parsePrefixStrict_reject (by decide) PErr.aliasedAccounts hv bad).imp fun _ h =>
      (congrFun (verifiedBody_eq _ _ : SimpleOps.handleStartWindDown ACC_MEM_LO =
          startWindDownHandler.entry Core.Kernels.getClockSlot PErr.aliasedAccounts ACC_MEM_LO)
          _).trans
        (StrictInput.bind_error h)

/-- A transaction that succeeds has a good account list. Written once. -/
theorem OpOutcome.good {n : Nat} {op : UInt8} {roles : Fin n →
    DupRole} {Enabled : Query.Inputs (Fin n) → UInt64 → Prop}
    {Eff : Query.Inputs (Fin n) → Chain → Chain → Prop} {fp : FieldFootprint n}
        (o : OpOutcome op roles Enabled Eff fp) (wf : DupRole.WellFormed roles)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
        (B : AgaveTxBounds c ms sg ix)
    (pos : 0 < ix.size) (tag : byteArrayRead ix 0 = op) (ok : coreOk c pid ms sg ix =
        true) : PrefixWithDup n roles c ms sg ix pid := by
  have no := fun h => Bool.false_ne_true (((o.2 c pid ms sg ix B pos tag).1 h).symm.trans ok)
  have len : n ≤ ms.length := Nat.le_of_not_lt fun h => no (.inl h)
  exact ⟨B, len, (rolesAccept_or_dupViolates wf len).resolve_right fun h => no (.inr h)⟩

/-- **Both old rows.** -/
theorem oracleFundingAndSnap : OracleFundingAndSnap := by
  intro c pid ms sg ix B live pos tag ok
  have S := OpOutcome.good updateOracleOutcome (fun _ => trivial) B pos tag ok
  obtain ⟨en, eff⟩ := updateOracleOutcome.1 c pid ms sg ix S pos tag
  obtain ⟨⟨pre, post, hp, ha, _, k, e⟩, _⟩ := eff ok live
  obtain ⟨_, _, _, _, ⟨r1, r2, r3, r4, r5, r6, r7⟩, _⟩ := en.mp ok
  rw [show (Query.inputs c ms sg ix pid (resolvedSlotIdx _ ms S.lenLe)).acct 0 =
      pre from (acct_of hp : c.acctOrEmpty _ = pre)] at r1 r4 r5 r6 r7
  match ms, S.lenLe with
  | mkt :: auth :: rest, _ =>
    exact ⟨mkt, auth, rest, pre, _, rfl, hp, ha, r1, r2, r3, congrArg Market.markPrice e,
        congrArg Market.lastOracleSlot e,
      r4, r5, r6, r7, k, by rw [e]⟩

/-! ## A concrete transaction Both sides hold positions. The price goes from $100 to $101 and
funding is 1000 (E6), so the move is 1 001 000 in favour of longs. Each side's raw basis is larger
than its open interest, and neither division is exact. -/
namespace OracleWitness
def core : Pubkey := ⟨1, 2, 3, 4⟩
def market : Pubkey := ⟨5, 6, 7, 8⟩
def authority : Pubkey := ⟨9, 10, 11, 12⟩
def data : ByteArray := ofWords <| (List.range 58).map fun i => match 8 * i with
  | 0 => MAGIC_MARKET.toUInt64 | 48 => 9 | 56 => 10 | 64 => 11 | 72 => 12
  -- mark price $100, last update, staleness limit, 2% per update
  | 80 => 100000000 | 88 => 1000 | 112 => 500 | 160 => 200
  -- open interest 10 and 10, raw basis 30 and 60
  | 208 => 10000000 | 216 => 10000000 | 224 => 30000000 | 232 => 60000000
  -- funding at most 1% per 8 h
  | 256 => K_ZERO | 264 => K_ZERO | 344 => (100 : UInt64) <<< 32 | 352 => PREM_ZERO | _ => 0
def marketAcct : ChainAcct := ⟨market, core, 1000000, data, false⟩
def authorityAcct : ChainAcct := ⟨authority, Pubkey.zero, 1000000, ByteArray.empty, false⟩
def chain : Chain where
  accts k := if k = market then some marketAcct else if k = authority then some authorityAcct else
      none
  slot := 1100
  keysConsistent k a h := by
    split at h
    · cases h; exact Eq.symm ‹_›
    · split at h
      · cases h; exact Eq.symm ‹_›
      · cases h
def metas : List TxAccMeta := [⟨market, true⟩, ⟨authority, false⟩]
/-- Op 4, price 101 000 000, sign 1, funding 1000. -/
def ix : ByteArray := ⟨(4 :: u64ToLeBytes 101000000 ++ 1 :: u64ToLeBytes 1000).toArray⟩

theorem setup : PrefixWithDup 2 (fun _ => .distinct) chain metas [authority] ix core :=
  ⟨by unfold AgaveTxBounds; decide +kernel, by decide, by unfold RolesAccept; decide +kernel⟩
theorem live : Live chain metas := by
  intro k _ a h
  simp only [chain] at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · cases h

/-- It succeeds. Longs get 3 336 666 666, the exact 3 336 666 666.67 rounded down. Shorts pay 1 668
333 334, the exact 1 668 333 333.33 rounded up. -/
theorem outcome : coreOk chain core metas [authority] ix = true ∧ ∃ post,
    (runCore chain core metas [authority] ix).accts market = some post ∧
    (Market.readBytes post.data).kLong.toNat = K_ZERO.toNat + 3336666666 ∧
    (Market.readBytes post.data).kShort.toNat = K_ZERO.toNat - 1668333334 ∧
    (Market.readBytes post.data).markPrice = 101000000 := by
  obtain ⟨en, eff⟩ := updateOracleOutcome.1 chain core metas [authority] ix setup (by decide)
      (by decide)
  have ok := en.mpr (by
    simp only [ActiveMarket, OracleRulesHold, OracleFits, noPositions]
    exact ⟨⟨by
        decide +kernel,
            by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by
            decide +kernel, by decide +kernel, by decide +kernel,
      ⟨by
          decide +kernel,
              by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
              decide +kernel,
                  by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  obtain ⟨⟨pre, post, hp, ha, _, k, e⟩, _⟩ := eff ok live
  cases (hp.symm.trans (show chain.accts market = some marketAcct from rfl))
  obtain ⟨kl, ks, _⟩ := k.2.1 (by decide +kernel) (by decide +kernel)
  exact ⟨ok, _, ha, kl.trans (by decide +kernel), ks.trans (by decide +kernel),
      congrArg Market.markPrice e⟩
end OracleWitness

end Percolator.Core.Proofs
