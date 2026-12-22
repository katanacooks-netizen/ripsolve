import Flat
set_option maxHeartbeats 4000000
namespace Percolator.Core.Audit
theorem single_winner_haircut_le {c num den : Nat} (hc : c ≤ den) (hnd : num ≤ den) :
    c - c * num / den ≤ den - num ∧
    c * num / den ≤ c ∧
    (num = den → c * num / den = c) := by
  flatten
  have s_s2 := Ripsolve.Flat.share_le ds1 ds2
  have u_s2 := Ripsolve.Flat.share_all ds1 ds2
  have w_s2 := Ripsolve.Flat.share_loss ds1 ds2
  have z_s2 := Ripsolve.Flat.div_zero_of ds2
  refine ⟨?_, ?_, ?_⟩
  · keep hc hnd w_s2; closer
  · keep hnd s_s2; closer
  · keep hc u_s2 z_s2; closer
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.single_winner_haircut_le
