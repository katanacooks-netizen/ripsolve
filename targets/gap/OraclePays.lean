import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.AdminOpsDsl
namespace Percolator.Verify.OraclePays
open Percolator Percolator.Core.Impl
/-- A price or funding update never raises what the market owes to all open positions together. -/
theorem update_pays_from_losers {newP fE6 lastS oldP rawMax fCfg oiL oiS rL rS kL kS prem curS kL' kS' p' : UInt64} {fSign : UInt8}
    (h : (oracleCompute ((newP, fSign, fE6), (lastS, oldP, rawMax, fCfg), (oiL, oiS, rL, rS), (kL, kS, prem)) curS).eval = .ok (kL', kS', p'))
    (hb : oiL = oiS) (hl : oiL.toNat ≤ rL.toNat) (hs : oiS.toNat ≤ rS.toNat) :
    rL.toNat * kL'.toNat + rS.toNat * kS'.toNat ≤ rL.toNat * kL.toNat + rS.toNat * kS.toNat := by ripsolve
end Percolator.Verify.OraclePays
