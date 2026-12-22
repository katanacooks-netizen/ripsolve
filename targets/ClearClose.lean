import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.AdminOpsDsl
/-! After Core Op 13 closes a dead leg, the ADL index is at most 1 and the open interest has not grown. -/
namespace Percolator.Verify.ClearClose
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Impl Ripsolve
theorem clear_close_adl {lg : Bool} {lb w0 rawB oi raw act st oi' r' adl' act' w' : UInt64} (h : rawB ≤ raw) (ho : oi ≤ raw)
    (run : (clearCloseCompute ((lg, lb, w0, rawB), (oi, raw, act)) st).eval = .ok (oi', r', adl', act', w')) :
    adl' ≤ ADL_ONE ∧ oi' ≤ oi := by ripsolve
end Percolator.Verify.ClearClose
