import Flat
import Percolator.Core.Impl.AdminOpsDsl
set_option maxHeartbeats 4000000
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core.Impl Ripsolve

/-- Op 17, claim from a resolved market: the winner is paid `posPnl * num / den`, rounded down, out of the pool; it succeeds exactly when
the pool and the books cover that. -/
theorem claimCompute_iff (lb posPnl num den pool totPnl dRes dCap cap slot : UInt64) (pool' dRes' cap' dCap' totPnl' : UInt64) :
    (claimCompute ((lb, posPnl, num, den), (pool, totPnl, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', totPnl') ↔
    let pay := if den = 0 then 0 else posPnl.toNat * num.toNat / den.toNat
    (pay ≤ pool.toNat ∧ pay ≤ dRes.toNat ∧ cap.toNat + pay < 2 ^ 64 ∧ dCap.toNat + pay < 2 ^ 64 ∧ posPnl ≤ totPnl) ∧
    pool'.toNat = pool.toNat - pay ∧ dRes'.toNat = dRes.toNat - pay ∧ cap'.toNat = cap.toNat + pay ∧ dCap'.toNat = dCap.toNat + pay ∧
    totPnl'.toNat = totPnl.toNat - posPnl.toNat := by
  flatten
  have b_cap' := cap'.toNat_lt
  have b_dCap' := dCap'.toNat_lt
  have b_dRes := dRes.toNat_lt
  have b_pool := pool.toNat_lt
  have b_totPnl := totPnl.toNat_lt
  have z_s1 := Ripsolve.Flat.mul_zero_or ds1
  have z_s2 := Ripsolve.Flat.div_zero_of ds2
  have m_s2 := Ripsolve.Flat.div_le ds2
  have l_x2 : x2.toNat = s3 := by keep dx2 ds3 dx1 z_s1 z_s2 m_s2; closer
  have l_x3 : x3 = s2 := by keep dx3 z_s2; closer
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · keep dx3 ds3 z_s1 m_s2 l_x2 h1 h2; closer
    · keep dx3 ds3 z_s1 m_s2 l_x2 h1 h3; closer
    · keep ds3 z_s1 z_s2 m_s2 l_x2 l_x3 h1 h4; closer
    · keep ds3 z_s1 z_s2 m_s2 l_x2 l_x3 h1 h5; closer
    · keep h6; closer
    · keep dx3 ds3 ds4 b_pool z_s1 m_s2 l_x2 l_x3 h1 h2 h7; closer
    · keep ds3 ds5 b_dRes z_s1 z_s2 m_s2 l_x2 l_x3 h1 h3 h8; closer
    · keep ds3 ds6 z_s1 z_s2 m_s2 l_x2 l_x3 h1 h4 h9; closer
    · keep ds3 ds7 z_s1 z_s2 m_s2 l_x2 l_x3 h1 h5 h10; closer
    · keep ds8 b_totPnl h6 h11; closer
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · keep ; closer
    · keep l_x3 h2; closer
    · keep ds3 l_x2 l_x3 h0; closer
    · keep ds3 l_x2 l_x3 h1; closer
    · keep ds3 b_cap' l_x2 l_x3 h7; closer
    · keep ds3 b_dCap' l_x2 l_x3 h8; closer
    · keep h4; closer
    · keep ds3 ds4 b_pool l_x2 l_x3 h0 h5; closer
    · keep ds3 ds5 b_dRes l_x2 l_x3 h1 h6; closer
    · keep ds3 ds6 b_cap' l_x2 l_x3 h7; closer
    · keep ds3 ds7 b_dCap' l_x2 l_x3 h8; closer
    · keep ds8 b_totPnl h4 h9; closer
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.claimCompute_iff
