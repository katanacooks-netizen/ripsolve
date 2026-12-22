import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.Products
open Percolator.InsuranceModule
theorem fits {b x y s t : Nat} (hy : x ≤ y) : insWithdrawPayoutNat b x s * (s * t) ≤ b * (y * t) := by ripsolve
theorem back {cash fronted total amount mint : Nat} (hCap : fronted ≤ cash) (min : 1000 ≤ mint)
    (round : amount * total < (mint + 1) * (cash + fronted)) : 1000 * (amount * total) ≤ mint * cash * 2002 := by ripsolve
theorem chain {a b c d e f : Nat} (h : a * d ≤ c * b) (g : c * f ≤ e * d) (hd : 0 < d) : a * f ≤ e * b := by ripsolve
theorem three {a b c d e f g h : Nat} (x : a * d ≤ c * b) (y : c * f ≤ e * d) (z : e * h ≤ g * f) (hd : 0 < d) (hf : 0 < f) : a * h ≤ g * b := by ripsolve
theorem redeem {burn cash shares q w : Nat} (hq : q ≤ insWithdrawPayoutNat w cash shares) (hw : w < shares) (hs : burn + w ≤ shares) :
    insWithdrawPayoutNat burn cash shares * (shares - w) ≤ burn * (cash - q) := by ripsolve
end Percolator.Verify.Products
