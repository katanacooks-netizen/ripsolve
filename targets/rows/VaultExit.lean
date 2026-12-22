import Percolator.Verify.Ripsolve
import Percolator.Vault.Audit.Vault
namespace Percolator.Verify.VaultAmmExitTrigger
open Percolator Percolator.Vault.Audit
/-- The liquidity part of the condition for forcing the vault out of its AMM position (Op 7), as plain numbers: the pending withdrawals
exceed its free cash, or the equity left after paying them is below five times the initial margin. Op 7 also needs a pending withdrawal: see
`ammExitLiquidityShortfall_iff`. -/
theorem vault_amm_exit_trigger_iff (pendVal freeCap totIm remEq : UInt64) :
    (pendVal > freeCap ∨ (totIm > 0 ∧ totIm > remEq / 5)) ↔
      (freeCap.toNat < pendVal.toNat ∨ remEq.toNat < 5 * totIm.toNat) := by ripsolve
/-- The same for the condition that Op 7 checks, with the amounts as plain numbers and no 64-bit wrap. -/
theorem ammExitLiquidityShortfall_iff (v : VaultView) (p : PortfolioHeader) :
    AmmExitLiquidityShortfall v p ↔
      let equity := p.capital.toNat + p.totalLockedMm.toNat
      let pending := v.totalPendingShares.toNat * equity / v.totalShares.toNat
      0 < v.totalPendingShares.toNat ∧ v.totalPendingShares.toNat ≤ v.totalShares.toNat ∧ equity < 2 ^ 64 ∧
      (p.capital.toNat < pending ∨ equity - pending < 5 * p.totalIm.toNat) := by ripsolve
end Percolator.Verify.VaultAmmExitTrigger
