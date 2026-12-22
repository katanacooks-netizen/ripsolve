import Kit
import OpOutcome
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Ripsolve
set_option pp.deepTerms true
example (newP : UInt64) (fSign : UInt8) (fE6 lastS oldP rawMax fCfg oiL oiS rL rS kL kS prem curS a b c : UInt64) : 
    (oracleCompute ((newP, fSign, fE6), (lastS, oldP, rawMax, fCfg), (oiL, oiS, rL, rS), (kL, kS, prem)) curS).eval = .ok (a, b, c) ↔ False := by
  apply (Has.eval ?h _).trans ?_
  case h =>
    delta oracleCompute; dsimp only
    refine has_bind (has_require _ _) ?_
    refine has_bind (has_require _ _) ?_
    refine has_bind (has_cond_unit (has_require _ _) ?_) ?_
    refine has_bind (has_mulDiv _ _ _) ?_
    sorry
    sorry
  sorry
end Percolator.Core.Audit
