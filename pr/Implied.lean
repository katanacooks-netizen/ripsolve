import Percolator.Core.Proofs.OpOutcomeInstances
/-! Which existing promises follow from the exact outcomes. A check, not part of the PR. -/
namespace Percolator.Core.Proofs
open Percolator.Core.Audit LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit Percolator.Core.Proofs.OpOutcomeLib

example (o : UpdateOracleOutcome) : UpdateOracleRejectsUnauthorizedOrSameSlot := by
  intro c pid mkt auth rest sg ix ms m0 S pos op bad
  have P := PrefixWithDup.ofLocal (roles := fun _ : Fin 2 => .distinct) (fun _ => trivial) S (by simp [ms])
  have en := (o.1 c pid ms sg ix P pos op).1
  have no : coreOk c pid ms sg ix = false := by
    rw [Bool.eq_false_iff]
    intro ok
    obtain ⟨act, sgn, key, _, r, _⟩ := en.mp ok
    rcases bad with h | h | h | h
    · exact h (of_decide_eq_true (show decide (auth.key ∈ sg) = true by first | exact sgn | simpa using sgn))
    · exact h key
    · exact UInt64.not_lt.mpr h r.later
    · exact h act.2.2.2.2
  exact ⟨no, (o.2 c pid ms sg ix S.bounds pos op).2 no⟩

example (o : StartWindDownOutcome) : StartWindDownRejectsFresh := by
  intro c pid mkt rest sg ix ms m S pos op bad
  have P := PrefixWithDup.ofLocal (roles := fun _ : Fin 1 => .distinct) (fun _ => trivial) S (by simp [ms])
  have en := (o.1 c pid ms sg ix P pos op).1
  have no : coreOk c pid ms sg ix = false := by
    rw [Bool.eq_false_iff]
    intro ok
    obtain ⟨act, stale⟩ := en.mp ok
    rcases bad with h | h
    · exact h act.2.2.2.2
    · exact absurd h (Nat.not_le.mpr stale)
  exact ⟨no, (o.2 c pid ms sg ix S.bounds pos op).2 no⟩

/-- Without its first conjunct, `RefinesEv`, which speaks about the implementation. -/
example (o : StartWindDownOutcome) : ∀ c pid mktKey ix a, let ms := windDownMetas mktKey
    LocalTxSetup c ms [] ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.startWindDown →
    c.accts mktKey = some a → a.owner = pid → a.lamports ≠ 0 → a.data.size = Market.size.toNat →
    (Market.readBytes a.data).magic = MAGIC_MARKET → (Market.readBytes a.data).status = STATUS_ACTIVE →
    ¬ mktOracleFresh (Market.readBytes a.data) c.slot →
    coreOk c pid ms [] ix = true ∧
    (∃ a', (runCore c pid ms [] ix).accts mktKey = some a' ∧
      Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN }) ∧
    (∀ k, k ≠ mktKey → (runCore c pid ms [] ix).accts k = c.accts k) := by
  intro c pid key ix a ms S pos op ha own lam size magic act stale
  have P := PrefixWithDup.ofLocal (roles := fun _ : Fin 1 => .distinct) (fun _ => trivial) S (by simp [ms, windDownMetas])
  obtain ⟨en, eff⟩ := o.1 c pid ms [] ix P pos op
  have writable : metaIsWritable ms key = true := by simp [ms, windDownMetas, metaIsWritable]
  have ok := en.mpr (by
    dsimp only [ActiveMarket]
    rw [show ((Query.inputs c ms [] ix pid (resolvedSlotIdx (fun _ : Fin 1 => .distinct) ms P.lenLe)).acct 0) = a from acct_of ha]
    exact ⟨⟨(writable : metaIsWritable ms key = true), own, size, magic, act⟩, Nat.not_le.mp stale⟩)
  have live : Live c ms := by
    intro k w b hb
    have : key = k := by simpa [ms, windDownMetas, metaIsWritable] using w
    subst this; cases ha.symm.trans hb; exact lam
  obtain ⟨⟨pre, post, hp, h', _, rel⟩, fr, _⟩ := eff ok live
  cases ha.symm.trans hp
  exact ⟨ok, ⟨_, h', rel⟩, fun k hk => fr k (fun h => hk (List.mem_singleton.mp h))⟩

/-- `UpdateOracleAuthAndBudget` without its first conjunct, `RefinesEv`. -/
example (o : UpdateOracleOutcome) :
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.updateOracle → coreOk c pid ms sg ix = true →
    ∃ mkt oracleAuth rest m0 m', ms = mkt :: oracleAuth :: rest ∧ c.accts mkt.key = some m0 ∧
      let b0 := Market.readBytes m0.data
      let b1 := Market.readBytes m'.data
      let newPrice := byteArrayReadU64 ix 1
      b0.oracleAuth = oracleAuth.key ∧ oracleAuth.key ∈ sg ∧ b0.status = STATUS_ACTIVE ∧
      b0.lastOracleSlot < c.slot ∧ 0 < newPrice ∧ newPrice ≤ MAX_PRICE ∧ oracleUpdateBudget b0 c.slot ix ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧ b1.markPrice = newPrice ∧ b1.lastOracleSlot = c.slot ∧
      ((b0.oiLong = 0 ∧ b0.oiShort = 0 ∧ b0.rawBasisLong = 0 ∧ b0.rawBasisShort = 0) → b1.premiumEwma = PREM_ZERO) ∧
      b1.magic = b0.magic ∧ b1.status = b0.status ∧ b1.dex = b0.dex ∧
      b1.oracleAuth = b0.oracleAuth ∧ b1.maxStaleness = b0.maxStaleness ∧
      b1.imBps = b0.imBps ∧ b1.mmBps = b0.mmBps ∧ b1.liqFeeBps = b0.liqFeeBps ∧
      b1.tradeFeeBps = b0.tradeFeeBps ∧ b1.maxMoveBps = b0.maxMoveBps ∧
      b1.maxOi = b0.maxOi ∧ b1.oiLong = b0.oiLong ∧ b1.oiShort = b0.oiShort ∧
      b1.rawBasisLong = b0.rawBasisLong ∧ b1.rawBasisShort = b0.rawBasisShort ∧
      b1.insurance = b0.insurance ∧ b1.buffer = b0.buffer ∧
      b1.realizedPool = b0.realizedPool ∧ b1.activeLegs = b0.activeLegs ∧ b1.fundingCfg = b0.fundingCfg ∧
      (∀ k, k ≠ mkt.key → (c.accts k = none → metaIsWritable ms k = false) →
        (runCore c pid ms sg ix).accts k = c.accts k) := by
  intro c pid ms sg ix S live pos op ok
  have P := OpOutcome.good o (fun _ => trivial) S.bounds pos op ok
  obtain ⟨en, eff⟩ := o.1 c pid ms sg ix P pos op
  obtain ⟨⟨m0, d, hp, h', _, e⟩, fr, _⟩ := eff ok live
  obtain ⟨act, sgn, key, _, r, _⟩ := en.mp ok
  rw [show (Query.inputs c ms sg ix pid (resolvedSlotIdx _ ms P.lenLe)).acct 0 = m0 from
    (acct_of hp : c.acctOrEmpty _ = m0)] at key r
  have st := act.2.2.2.2
  rw [show (Query.inputs c ms sg ix pid (resolvedSlotIdx _ ms P.lenLe)).acct 0 = m0 from
    (acct_of hp : c.acctOrEmpty _ = m0)] at st
  have e := e.fields
  match ms, P.lenLe with
  | mkt :: auth :: rest, _ =>
    refine ⟨mkt, auth, rest, m0, _, rfl, hp, key, ?_, st, r.later, r.price.1, r.price.2, ?_, h', ?_⟩
    · exact of_decide_eq_true (show decide (auth.key ∈ sg) = true by first | exact sgn | simpa using sgn)
    · have half (b : UInt64) : b >>> 1 = b / 2 := by
        rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have dist := priceDiff_eq ix (Market.readBytes m0.data)
      by_cases z : noPositions (Market.readBytes m0.data)
      · exact .inl ⟨z, r.empty z⟩
      · refine .inr ⟨z, ?_, ?_⟩
        · have : (priceMove ix (Market.readBytes m0.data)).natAbs + (ixFunding ix).toNat ≤ moveCap c.slot (Market.readBytes m0.data) := r.cap z
          rw [← dist] at this
          refine Nat.le_trans (Nat.le_of_eq rfl) (Nat.le_trans this (Nat.le_of_eq ?_))
          simp only [moveCap, half, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt]
        · by_cases q : (Market.readBytes m0.data).fundingCfg = 0
          · exact .inl ⟨q, r.off q⟩
          · exact .inr ⟨q, r.sign, r.fundingCap⟩
    · dsimp only
      rw [show Market.readBytes d = _ from e]
      refine ⟨rfl, rfl, fun z => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk _ => fr k (fun h => hk (List.mem_singleton.mp h))⟩
      show oraclePremiumPure (decide (noPositions _)) _ _ _ = _
      rw [decide_eq_true (show noPositions _ from z)]
      rfl
end Percolator.Core.Proofs
