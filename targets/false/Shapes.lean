import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
import Percolator.OracleAdapter
/-! One false variant of every shape in targets/Shapes.lean; each must be refused with inputs. -/
namespace Percolator.Verify.Shapes
open Percolator.InsuranceModule Percolator.OracleAdapter
/-- the seed case (no price yet) takes the spot price, which may be far away -/
theorem ewma_between {a b w : Nat} : ewmaBlendNat a b w ≤ max a (b - 1) := by ripsolve
/-- weights that do not add up to the divisor -/
theorem average {a b w d : Nat} (hd : 0 < d) : (w * a + (d - w) * b) / d ≤ max a b := by ripsolve
/-- the shares add up to more than the pool -/
theorem split_two {s t cash total : Nat} (h : s + t ≤ total + 1) :
    insWithdrawPayoutNat s cash total + insWithdrawPayoutNat t cash total ≤ cash := by ripsolve
theorem split_plain {a f g d : Nat} (h : f + g ≤ d) : a * f / d + a * g / d + 1 ≤ a := by ripsolve
/-- rounded shares do not add up to the rounded sum -/
theorem split_join {s t cash total : Nat} : insWithdrawPayoutNat (s + t) cash total ≤ insWithdrawPayoutNat s cash total + insWithdrawPayoutNat t cash total := by ripsolve
/-- one more share than the deposit bought -/
theorem round_trip {total cash fronted amount : Nat} (hT : 0 < total) (hN : 0 < cash + fronted) :
    let mint := insDepositMintNat total (cash + fronted) amount + 1
    insWithdrawPayoutNat mint (cash + fronted + amount) (total + mint) ≤ amount := by ripsolve
/-- nothing is lost to rounding -/
theorem round_trip_exact {total nav amount : Nat} (hT : 0 < total) (hN : 0 < nav) :
    amount ≤ insWithdrawPayoutNat (insDepositMintNat total nav amount) (nav + amount) (total + insDepositMintNat total nav amount) := by ripsolve
end Percolator.Verify.Shapes
