import Instances
/-! # The two old rows, from the Op 4 instance, and a transaction that exercises the rounding -/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit Ripsolve

/-- A transaction that succeeds has a good account list. Written once. -/
theorem OpOutcome.good {n : Nat} {op : UInt8} {roles : Fin n → DupRole} {Enabled : Query.Inputs (Fin n) → UInt64 → Prop}
    {Eff : Query.Inputs (Fin n) → Chain → Chain → Prop} {fp : FieldFootprint n} (o : OpOutcome op roles Enabled Eff fp) (wf : DupRole.WellFormed roles)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (B : AgaveTxBounds c ms sg ix)
    (pos : 0 < ix.size) (tag : byteArrayRead ix 0 = op) (ok : coreOk c pid ms sg ix = true) : PrefixWithDup n roles c ms sg ix pid := by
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
  rw [show (Query.inputs c ms sg ix pid (resolvedSlotIdx _ ms S.lenLe)).acct 0 = pre from (acct_of hp : c.acctOrEmpty _ = pre)] at r1 r4 r5 r6 r7
  match ms, S.lenLe with
  | mkt :: auth :: rest, _ =>
    exact ⟨mkt, auth, rest, pre, _, rfl, hp, ha, r1, r2, r3, congrArg Market.markPrice e, congrArg Market.lastOracleSlot e,
      r4, r5, r6, r7, k, by rw [e]⟩

/-! ## A concrete transaction
Both sides hold positions. The price goes from $100 to $101 and funding is 1000 (E6), so the move is 1 001 000 in favour of longs.
Each side's raw basis is larger than its open interest, and neither division is exact. -/
namespace OracleWitness
def core : Pubkey := ⟨1, 2, 3, 4⟩
def market : Pubkey := ⟨5, 6, 7, 8⟩
def authority : Pubkey := ⟨9, 10, 11, 12⟩
def data : ByteArray := ofWords <| (List.range 58).map fun i => match 8 * i with
  | 0 => MAGIC_MARKET.toUInt64 | 48 => 9 | 56 => 10 | 64 => 11 | 72 => 12
  | 80 => 100000000 | 88 => 1000 | 112 => 500 | 160 => 200      -- mark price $100, last update, staleness limit, 2% per update
  | 208 => 10000000 | 216 => 10000000 | 224 => 30000000 | 232 => 60000000   -- open interest 10 and 10, raw basis 30 and 60
  | 256 => K_ZERO | 264 => K_ZERO | 344 => (100 : UInt64) <<< 32 | 352 => PREM_ZERO | _ => 0   -- funding at most 1% per 8 h
def marketAcct : ChainAcct := ⟨market, core, 1000000, data, false⟩
def authorityAcct : ChainAcct := ⟨authority, Pubkey.zero, 1000000, ByteArray.empty, false⟩
def chain : Chain where
  accts k := if k = market then some marketAcct else if k = authority then some authorityAcct else none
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

/-- It succeeds. Longs get 3 336 666 666, the exact 3 336 666 666.67 rounded down. Shorts pay 1 668 333 334, the exact 1 668 333 333.33 rounded up. -/
theorem outcome : coreOk chain core metas [authority] ix = true ∧ ∃ post,
    (runCore chain core metas [authority] ix).accts market = some post ∧
    (Market.readBytes post.data).kLong.toNat = K_ZERO.toNat + 3336666666 ∧
    (Market.readBytes post.data).kShort.toNat = K_ZERO.toNat - 1668333334 ∧
    (Market.readBytes post.data).markPrice = 101000000 := by
  obtain ⟨en, eff⟩ := updateOracleOutcome.1 chain core metas [authority] ix setup (by decide) (by decide)
  have ok := en.mpr (by
    simp only [ActiveMarket, OracleRulesHold, OracleFits, noPositions]
    exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩)
  obtain ⟨⟨pre, post, hp, ha, _, k, e⟩, _⟩ := eff ok live
  cases (hp.symm.trans (show chain.accts market = some marketAcct from rfl))
  obtain ⟨kl, ks, _⟩ := k.2.1 (by decide +kernel) (by decide +kernel)
  exact ⟨ok, _, ha, kl.trans (by decide +kernel), ks.trans (by decide +kernel), congrArg Market.markPrice e⟩
end OracleWitness
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.updateOracleOutcome
#print axioms Percolator.Core.Audit.startWindDownOutcome
#print axioms Percolator.Core.Audit.oracleFundingAndSnap
#print axioms Percolator.Core.Audit.OracleWitness.outcome
