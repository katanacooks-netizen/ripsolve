import OutcomeKit
import OracleCompute
import Percolator.Core.Proofs.Core
/-! # `OpOutcome` of Op 4 and Op 14, and the two old rows -/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit Ripsolve Percolator.Verify.TypedChainComposition

/-! ## The account checks of the two specs in use -/
theorem market_sat {n : Nat} (x : Query.Inputs (Fin n)) (i : Fin n) : AccountSpec.Sat x i marketSpec ↔
    x.writable i = true ∧ (x.acct i).owner = x.pid ∧ Market.size ≤ UInt64.ofNat (x.acct i).data.size ∧
      (Market.readBytes (x.acct i).data).magic = MAGIC_MARKET :=
  ⟨fun s => ⟨s.writable rfl, s.owner, s.minSize (show (0 : UInt64) < 464 by decide), s.tag _ _ rfl⟩,
   fun ⟨w, o, m, t⟩ => ⟨fun _ => w, fun h => (by cases h), o, fun _ => m, fun _ _ h => (by cases h), fun _ _ h => by cases h; exact t⟩⟩
theorem signer_sat {n : Nat} (x : Query.Inputs (Fin n)) (i : Fin n) : AccountSpec.Sat x i signerSpec ↔ x.signer i = true :=
  ⟨fun s => s.signer rfl, fun h => ⟨fun h => (by cases h), fun _ => h, trivial, fun h => absurd h (show ¬ (0 : UInt64) < 0 by decide), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩⟩

theorem size_is {n : Nat} (h : n < 2 ^ 64) (m : UInt64) : UInt64.ofNat n = m ↔ n = m.toNat := by
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
theorem query_pure' {ι α : Type} {l : Nat} {a b : α} {x : Inputs ι} : (Query.pure a : Query ι l α).eval x = .ok b ↔ a = b := query_pure
theorem low_byte (d : ByteArray) (o : Nat) : (byteArrayReadU64 d o &&& 255).toUInt8 = byteArrayRead d o := by
  have := byte_word d o 0 (by decide)
  simp only [Nat.add_zero, Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.shiftRight_zero] at this
  rw [← this]; simp

/-! ## Op 4 -/
/-- Results that fit exist. -/
theorem KUpdate_exists {slot : UInt64} {ix : ByteArray} {pre : Market} (f : OracleFits slot ix pre) :
    ∃ kL kS, KUpdate pre (netMove ix pre).1 (netMove ix pre).2 kL kS := by
  obtain ⟨_, _, f⟩ := f
  have small {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have kl := pre.kLong.toNat_lt
  have ks := pre.kShort.toNat_lt
  by_cases d : (netMove ix pre).2 = 0
  · exact ⟨pre.kLong, pre.kShort, fun _ => ⟨rfl, rfl⟩, fun h => absurd d h, fun h => absurd d h⟩
  obtain ⟨_, f⟩ := f d
  cases b : (netMove ix pre).1 <;> simp only [b, Bool.false_eq_true, ite_false, ite_true] at f
  · exact ⟨.ofNat _, .ofNat _, fun h => absurd h d, fun _ h => (by cases h), fun _ _ => ⟨small f.1, small (by omega), f.2⟩⟩
  · exact ⟨.ofNat _, .ofNat _, fun h => absurd h d, fun _ _ => ⟨small f.1, small (by omega), f.2⟩, fun _ h => (by cases h)⟩

/-- Op 4's handler on any inputs. -/
theorem updateOracle_eval (x : Query.Inputs (Fin 2)) (slot : UInt64) (sz : Sized x) (fs : Contract.Words) (ev : DeclEvent) :
    updateOracleHandler.toUpdateEv.eval x slot = .ok (fs, ev) ↔
      let pre := Market.readBytes (x.acct 0).data
      (ActiveMarket x ∧ x.signer 1 = true ∧ pre.oracleAuth = x.key 1 ∧ 18 ≤ x.ix.size ∧ OracleRulesHold slot x.ix pre ∧ OracleFits slot x.ix pre) ∧
      ∃ kL kS prem, KUpdate pre (netMove x.ix pre).1 (netMove x.ix pre).2 kL kS ∧
        prem = oraclePremiumPure (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
          pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma ∧
        fs = [(Market.lastOracleSlotOff, slot), (Market.markPriceOff, ixPrice x.ix), (Market.premiumEwmaOff, prem),
          (Market.kShortOff, kS), (Market.kLongOff, kL)] ∧ ev = none := by
  rw [eval_iff]
  simp only [updateOracleHandler, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, market_sat, signer_sat]
  svm_query_ok [Scalar.eval_ok_require, query_pure']
  simp only [size_is (sz 0), low_byte, ActiveMarket]
  constructor
  · rintro ⟨len, a, ⟨⟨⟨w, o, _, m⟩, sg⟩, _, size, st, auth, rfl⟩, ⟨kL, kS, prem⟩, run, rfl, rfl⟩
    obtain ⟨r, f, k, p⟩ := (oracleCompute_iff (Market.readBytes (x.acct 0).data) slot x.ix kL kS prem).mp run
    exact ⟨⟨⟨w, o, size, m, st⟩, sg, of_decide_eq_true auth, len, r, f⟩, kL, kS, prem, k, p, rfl, rfl⟩
  · rintro ⟨⟨⟨w, o, size, m, st⟩, sg, auth, len, r, f⟩, kL, kS, prem, k, p, rfl, rfl⟩
    refine ⟨len, _, ⟨⟨⟨w, o, ?_, m⟩, sg⟩, fun _ h => h.elim, size, st, decide_eq_true auth, rfl⟩,
      (kL, kS, prem), (oracleCompute_iff (Market.readBytes (x.acct 0).data) slot x.ix kL kS prem).mpr ⟨r, f, k, p⟩, rfl, rfl⟩
    rw [size]; decide

/-- The five words, read back by name. -/
theorem oracle_put {d : ByteArray} (sz : d.size = 464) (slot price prem kS kL : UInt64) :
    Market.readBytes (put d [(Market.lastOracleSlotOff, slot), (Market.markPriceOff, price), (Market.premiumEwmaOff, prem),
      (Market.kShortOff, kS), (Market.kLongOff, kL)]) =
    { Market.readBytes d with kLong := kL, kShort := kS, markPrice := price, lastOracleSlot := slot, premiumEwma := prem } := by
  have h : 464 ≤ d.size := Nat.le_of_eq sz.symm
  simp only [Market.readBytes, Market.mk.injEq]
  record_put 464, h

theorem updateOracle_spec : HandlerSpec updateOracleHandler (fun x slot => let pre := Market.readBytes (x.acct 0).data
      ActiveMarket x ∧ x.signer 1 = true ∧ pre.oracleAuth = x.key 1 ∧ 18 ≤ x.ix.size ∧ OracleRulesHold slot x.ix pre ∧ OracleFits slot x.ix pre)
    (fun x slot => OracleEffect slot x.ix)
    [Market.kLongOff, Market.kShortOff, Market.premiumEwmaOff, Market.markPriceOff, Market.lastOracleSlotOff] where
  enabled x slot sz := by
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
end Percolator.Core.Audit
