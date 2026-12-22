import Flat
import OpOutcome
set_option maxHeartbeats 4000000
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Ripsolve
theorem oracleCompute_iff (pre : Market) (slot : UInt64) (ix : ByteArray) (kL kS prem : UInt64) :
    (oracleCompute ((ixPrice ix, ixSign ix, ixFunding ix), (pre.lastOracleSlot, pre.markPrice, pre.maxMoveBps, pre.fundingCfg),
      (pre.oiLong, pre.oiShort, pre.rawBasisLong, pre.rawBasisShort), (pre.kLong, pre.kShort, pre.premiumEwma)) slot).eval = .ok (kL, kS, prem) ↔
    OracleRulesHold slot ix pre ∧ OracleFits slot ix pre ∧ KUpdate pre (netMove ix pre).1 (netMove ix pre).2 kL kS ∧
      prem = oraclePremiumPure (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
        pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma := by
  flatten
  have b_kL := kL.toNat_lt
  have b_kS := kS.toNat_lt
  have b_v12 := v12.toNat_lt
  have b_v13 := v13.toNat_lt
  have b_x12 := x12.toNat_lt
  have b_x14 := x14.toNat_lt
  have b_x2 := x2.toNat_lt
  have z_s7 := Ripsolve.Flat.mul_zero_or ds7
  have z_s11 := Ripsolve.Flat.mul_zero_or ds11
  have z_s15 := Ripsolve.Flat.mul_zero_or ds15
  have a_s15_s11 := Ripsolve.Flat.same2 (· * ·) ds15 ds11
  have a_s15_s12 := Ripsolve.Flat.same2 (· * ·) ds15 ds12
  have z_s16 := Ripsolve.Flat.mul_zero_or ds16
  have a_s16_s11 := Ripsolve.Flat.same2 (· * ·) ds16 ds11
  have a_s16_s12 := Ripsolve.Flat.same2 (· * ·) ds16 ds12
  have m_s23 := Ripsolve.Flat.div_le ds23
  have m_s27 := Ripsolve.Flat.div_le ds27
  have a_s27_s23 := Ripsolve.Flat.same2 (· / ·) ds27 ds23
  have a_s28_s24 := Ripsolve.Flat.same2 (· / ·) ds28 ds24
  have a_s29_s24 := Ripsolve.Flat.same2 (· / ·) ds29 ds24
  have m_s30 := Ripsolve.Flat.div_le ds30
  have a_s30_s23 := Ripsolve.Flat.same2 (· / ·) ds30 ds23
  have z_s36 := Ripsolve.Flat.mul_zero_or ds36
  have m_s36 : s32 ≤ 4294967295 ∧ x4.toNat ≤ 720000 → s36 ≤ 3092376452400000 := Ripsolve.Flat.mul_le 4294967295 720000 ds36
  have z_s38 := Ripsolve.Flat.mul_zero_or ds38
  have a_s42_s36 := Ripsolve.Flat.same2 (· * ·) ds42 ds36
  have a_s43_s38 := Ripsolve.Flat.same2 (· * ·) ds43 ds38
  have a_s46_s7 := Ripsolve.Flat.same2 (· * ·) ds46 ds7
  have l_x21 : x21.toNat = s10 := by keep ds10 dx21; closer
  have l_x26 : x26.toNat = x25.toNat := by keep dx25 dx26 ds10 ds34 dx24 z_s11 m_s23 l_x21; closer
  have l_s37 : s37 = s36 := by keep dx4 ds20 ds32 ds37 m_s36; closer
  have l_s41 : s41 = x4.toNat := by keep dx4 ds41; closer
  have l_s42 : s42 = s36 := by keep ds20 ds32 a_s42_s36 l_s41; closer
  have l_s43 : s43 = s38 := by keep a_s43_s38 l_s42 l_s37; closer
  have l_s44 : s44 = s39 := by keep ds39 ds44 l_s43; closer
  have l_s45 : s45 = x8.toNat := by keep dx8 ds45; closer
  have l_s46 : s46 = s7 := by keep a_s46_s7 l_s45; closer
  have l_s47 : s47 = s21 := by keep ds21 ds47 l_s46; closer
  have l_x34 : x34 = x33 := by keep dx32 dx33 dx34; closer
  have l_x37 : x37 = x36 := by keep dx35 dx36 dx37; closer
  have l_x38 : x38 = x17 := by keep dx17 dx35 dx36 dx38 l_x37; closer
  have l_x39 : x39 = x18 := by keep dx18 dx32 dx33 dx39 l_x34 l_x38; closer
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · keep h0; closer
    · keep h1; closer
    · keep h2; closer
    · keep h3; closer
    · keep h4; closer
    · keep h3 h7; closer
    · keep h4 h8; closer
    · keep ds6 dx7 ds31 dx3 h6 h8 h11; closer
    · keep h10; closer
    · keep dx6 dx7 ds40 dx5 l_s44 h11; closer
    · keep ds21 ds33 dx9 z_s7 l_s47 h12 h13; closer
    · keep h5; closer
    · keep ds6 ds31 dx3 ds39 z_s36 z_s38 l_s37 l_s44 h5 h9; closer
    · keep h14; closer
    · keep dx19 dx20 dx25 ds10 dx40 ds34 dx24 a_s15_s11 a_s27_s23 l_x21 l_x26 l_x39 h14 h16 h19; closer
    · keep dx22 dx23 dx28 dx29 ds10 dx41 ds35 dx27 a_s16_s12 a_s29_s24 l_x21 l_x39 h14 h18 h21; closer
    · keep dx19 dx20 dx25 ds10 dx42 ds34 dx24 a_s16_s11 a_s30_s23 l_x21 l_x26 l_x39 h14 h16 h22; closer
    · keep dx22 dx23 dx28 dx29 ds10 dx43 ds35 dx27 a_s15_s12 a_s28_s24 l_x21 l_x39 h14 h18 h20; closer
    · keep dx25 dx29 ds10 ds13 ds25 dx30 ds34 dx24 b_v12 z_s11 m_s23 l_x21 l_x26 h23; closer
    · keep dx19 dx20 dx25 dx29 ds10 ds14 ds26 dx31 ds34 dx24 b_v13 z_s16 a_s16_s11 m_s30 a_s30_s23 l_x21 l_x26 h24; closer
    · keep dx19 dx20 dx25 ds10 ds13 dx30 dx40 ds34 dx24 a_s15_s11 a_s27_s23 l_x21 l_x26 l_x39 h14 h16 h19 h23; closer
    · keep dx22 dx23 dx28 dx29 ds10 ds14 dx31 dx41 ds35 dx27 b_v13 a_s16_s12 a_s29_s24 l_x21 l_x39 h14 h18 h21 h24; closer
    · keep dx22 dx23 dx28 dx29 ds10 dx41 ds35 dx27 a_s16_s12 a_s29_s24 l_x21 l_x39 h14 h18 h21; closer
    · keep dx19 dx20 dx25 ds10 ds26 dx31 dx42 ds34 dx24 a_s16_s11 a_s30_s23 l_x21 l_x26 l_x39 h14 h16 h22 h24; closer
    · keep dx22 dx23 dx28 dx29 ds10 ds25 dx30 dx43 ds35 dx27 b_v12 a_s15_s12 a_s28_s24 l_x21 l_x39 h14 h18 h20 h23; closer
    · keep dx22 dx23 dx28 dx29 ds10 dx43 ds35 dx27 a_s15_s12 a_s28_s24 l_x21 l_x39 h14 h18 h20; closer
    · keep h25; closer
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · keep h0; closer
    · keep h1; closer
    · keep h2; closer
    · keep h3; closer
    · keep h4; closer
    · keep h11; closer
    · keep ds31 dx3 h7 h11; closer
    · keep h5; closer
    · keep h6; closer
    · keep ds6 ds31 dx3 b_x2 l_s44 h7 h12; closer
    · keep h8; closer
    · keep ds6 dx6 dx7 ds31 dx3 ds39 ds40 dx5 z_s36 z_s38 l_s37 l_s44 h7 h9 h11 h12; closer
    · keep l_s47 h10; closer
    · keep ds33 dx9 l_s47 h10; closer
    · keep h13; closer
    · keep ; closer
    · keep dx19 dx20 ds10 dx40 dx42 b_kL b_kS a_s15_s11 a_s16_s11 a_s27_s23 a_s30_s23 l_x21 l_x39 h13 h20 h23; closer
    · keep ; closer
    · keep dx22 dx23 ds10 dx43 dx41 b_v12 b_v13 a_s15_s12 a_s16_s12 a_s28_s24 a_s29_s24 l_x21 l_x39 h13 h15 h17; closer
    · keep dx19 dx20 dx25 ds10 dx40 ds34 dx24 b_v12 z_s15 a_s15_s11 m_s23 a_s27_s23 l_x21 l_x26 l_x39 h13 h14; closer
    · keep dx22 dx23 dx28 dx29 ds10 dx43 ds35 dx27 a_s15_s12 a_s28_s24 l_x21 l_x39 h13 h17; closer
    · keep dx22 dx23 dx28 dx29 ds10 dx41 ds35 dx27 a_s16_s12 a_s29_s24 l_x21 l_x39 h13 h15; closer
    · keep dx19 dx20 dx25 ds10 dx42 ds34 dx24 b_kS z_s16 a_s16_s11 m_s30 a_s30_s23 l_x21 l_x26 l_x39 h13 h19 h23; closer
    · keep dx19 dx20 dx22 dx23 dx25 dx28 dx29 ds10 ds13 ds25 dx30 dx40 dx43 ds34 dx24 ds35 dx27 b_kL z_s15 a_s15_s11 a_s15_s12 m_s27 a_s27_s23 a_s28_s24 l_x21 l_x26 l_x39 h13 h17 h18 h20 h24; closer
    · keep dx19 dx20 dx22 dx23 dx25 dx28 dx29 ds10 ds14 ds26 dx31 dx41 dx42 ds34 dx24 ds35 dx27 b_kS z_s16 a_s16_s11 a_s16_s12 a_s29_s24 m_s30 a_s30_s23 l_x21 l_x26 l_x39 h13 h15 h19 h21 h23; closer
    · keep h26; closer
end Percolator.Core.Audit
