import Kit
import OpOutcome
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Ripsolve
set_option pp.deepTerms true
example (newP : UInt64) (fSign : UInt8) (fE6 lastS oldP rawMax fCfg oiL oiS rL rS kL kS prem curS a b c : UInt64) : 
    (oracleCompute ((newP, fSign, fE6), (lastS, oldP, rawMax, fCfg), (oiL, oiS, rL, rS), (kL, kS, prem)) curS).eval = .ok (a, b, c) ↔ False := by
  apply Iff.trans (Has.eval (by delta oracleCompute; dsimp only; has_rule) _)
  generalize hdiff : (if newP ≥ oldP then newP - oldP else oldP - newP) = diff
  generalize hempty : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = empty
  generalize heff : (if (curS == lastS + 1 && decide (rawMax > 1)) = true then rawMax >>> 1 else rawMax) = effMax
  generalize hdt : (if curS - lastS < SLOTS_PER_8H * 10 then curS - lastS else SLOTS_PER_8H * 10) = dtC
  generalize hnl : (if newP > oldP then fE6 == 0 || fSign != 0 || decide (diff ≥ fE6)
      else if oldP > newP then fE6 != 0 && fSign != 0 && decide (diff < fE6) else fSign != 0) = netLong
  generalize hnd : (if newP > oldP then
        if (fE6 == 0) = true then diff else if (fSign != 0) = true then diff + fE6 else if diff ≥ fE6 then diff - fE6 else fE6 - diff
      else if oldP > newP then
        if (fE6 == 0) = true then diff else if (fSign == 0) = true then diff + fE6 else if diff ≥ fE6 then diff - fE6 else fE6 - diff
      else fE6) = netDelta
  trace_state
  sorry
end Percolator.Core.Audit
