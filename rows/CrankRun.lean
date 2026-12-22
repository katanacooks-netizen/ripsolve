import Cranks
import Percolator.Oracles.Abi.OracleAdapter
/-! # One adapter crank on a market with open positions, with Core run behind the CPI -/
/-! One adapter crank run by Lean's interpreter (`T=1800 rows/priv.sh rows/CrankRun.lean`, about 11 minutes under load). A test, not a proof: the kernel has not checked it.
Expected: (0, 102000000, 6671293333, 3335646667, 1100). -/
namespace Percolator.Core.Audit.CrankWitness
open LeanSVM LeanSVM.Verify LeanSVM.Svm.Decl Percolator Percolator.Oracles.Abi Percolator.Oracles.Audit

/-- Mark $100 at slot 1000, open interest 10 and 10, raw basis 30 and 60, 5% per update, funding at most 1% per 8 h. -/
def market : ChainAcct := ⟨oaMktKey, oaPercKey, 1000000, patchFieldList MktOff.size.toNat
  [ (MktOff.magic.toNat, u32ToLeBytes MAGIC_MARKET), (MktOff.status.toNat, [STATUS_ACTIVE]), (MktOff.oracleAuth.toNat, pubkeyToBytes oaOracPda)
  , (MktOff.markPrice.toNat, u64ToLeBytes 100000000), (MktOff.lastOracleSlot.toNat, u64ToLeBytes 1000)
  , (MktOff.maxMoveBps.toNat, u64ToLeBytes 500), (MktOff.maxStaleness.toNat, u64ToLeBytes 200)
  , (MktOff.oiLong.toNat, u64ToLeBytes 10000000), (MktOff.oiShort.toNat, u64ToLeBytes 10000000)
  , (MktOff.rawBasisLong.toNat, u64ToLeBytes 30000000), (MktOff.rawBasisShort.toNat, u64ToLeBytes 60000000)
  , (256, u64ToLeBytes K_ZERO), (264, u64ToLeBytes K_ZERO), (352, u64ToLeBytes PREM_ZERO)
  , (MktOff.fundingCfg.toNat, u64ToLeBytes ((100 : UInt64) <<< 32)) ], false⟩
/-- The feed says $102 at slot 1090; the crank runs at slot 1100. -/
def chain : Chain := WitnessAuto.mkChain 1100
  [ mkInitAdapterAcct OracleAdapter.FEED_CUSTOM 0 100 500 50 0 0, market, mkCustomFeedAcct 102000000 100000 1090
  , ⟨oaOracPda, Pubkey.zero, 1, ByteArray.empty, false⟩, ⟨oaPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ]
def reg : CalleeLinkDepth.ProgramRegistry := fun k => if k == oaPercKey then some Core.dispatch else none
def crank : SvmStep Unit := adapterDispatchWith chain oaPid oaCrankMetas [] crankAdapterIx (linkedHandler reg 0 (fun m _ => ((1, m), none)) [] [])
def after : Market := match crank with
  | .ok _ post => Market.readBytes ((commitTx chain oaCrankMetas [] post).acctOrEmpty oaMktKey).data
  | .err _ _ => default
end Percolator.Core.Audit.CrankWitness
open Percolator.Core.Audit.CrankWitness in
#eval match crank with
  | .ok _ post => let m := Percolator.Market.readBytes ((LeanSVM.Verify.commitTx chain Percolator.Oracles.Abi.oaCrankMetas [] post).acctOrEmpty Percolator.Oracles.Abi.oaMktKey).data
    ((0:Nat), m.markPrice, m.kLong - Percolator.K_ZERO, Percolator.K_ZERO - m.kShort, m.lastOracleSlot)
  | .err e _ => (e.toNat, 0, 0, 0, 0)
