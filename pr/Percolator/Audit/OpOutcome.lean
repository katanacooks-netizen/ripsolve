import Percolator.Audit.ExitStep
import Percolator.Core.Audit.Core
import Percolator.Core.Audit.AdminAndOracle
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Audit.EwmaOracle

/-!
# The exact outcome of a Core op

`OpOutcome` is written once. Its Op 4 and Op 14 instances, and the Op 4 funding rules for a
transaction, for any caller through CPI, and for a successful crank of either oracle adapter.
Statements only.
-/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.LinkedCpiAuto Percolator.Oracles.Audit

/-! ## 1. The generic statement -/

/-- What an op may write: the accounts, and in each account the offsets of the 8-byte words. -/
structure FieldFootprint (n : Nat) where
  keys : Query.Inputs (Fin n) → List Pubkey
  words : Query.Inputs (Fin n) → Pubkey → List UInt64

/-- The exact outcome of op `op`, which takes `n` accounts, for every transaction the runtime can
build.
1. With `n` accounts whose duplicates `roles` allows, it succeeds exactly when `Enabled` holds, and
then the chain changes by `Eff`.
2. With fewer accounts, or with another duplicate, it fails.
3. When it fails, no account changes.
4. When it succeeds, accounts and bytes outside the footprint keep their value. -/
def OpOutcome {n : Nat} (op : UInt8) (roles : Fin n → DupRole)
    (Enabled : Query.Inputs (Fin n) → UInt64 → Prop)
    (Eff : Query.Inputs (Fin n) → Chain → Chain → Prop) (fp : FieldFootprint n) : Prop :=
  (∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
    0 < ix.size → byteArrayRead ix 0 = op →
    let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
    let after := runCore c pid ms sg ix
    (coreOk c pid ms sg ix = true ↔ Enabled x c.slot) ∧
    (coreOk c pid ms sg ix = true → Live c ms →
      Eff x c after ∧
      (∀ k, k ∉ fp.keys x → after.accts k = c.accts k) ∧
      (∀ k i, (∀ o ∈ fp.words x k, i < o.toNat ∨ o.toNat + 8 ≤ i) →
        byteArrayRead (after.acctOrEmpty k).data i = byteArrayRead (c.acctOrEmpty k).data i))) ∧
  (∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
    (ms.length < n ∨ DupViolates roles ms → coreOk c pid ms sg ix = false) ∧
    (coreOk c pid ms sg ix = false → (runCore c pid ms sg ix).accts = c.accts))

/-- The market at slot 0 goes from `pre` to `post`, related by `Rel`. Its owner, lamports and size
stay. -/
def MarketEffect {n : Nat} [NeZero n] (Rel : Market → Market → Prop) (x : Query.Inputs (Fin n))
    (c after : Chain) : Prop :=
  ∃ pre post, c.accts (x.key 0) = some pre ∧
    after.accts (x.key 0) = some { pre with data := post } ∧
    post.size = pre.data.size ∧ Rel (Market.readBytes pre.data) (Market.readBytes post)

/-- The account at slot 0 is a writable market of this program, and it is active. -/
def ActiveMarket {n : Nat} [NeZero n] (x : Query.Inputs (Fin n)) : Prop :=
  let m := Market.readBytes (x.acct 0).data
  x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = Market.size.toNat ∧
  m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE

/-! ## 2. Op 4: price and funding (old `OracleRules`, split into its conditions and its effect) -/

/-- The side that gains (`true` = long) and the size of the combined price and funding move. -/
def oracleNet (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 : UInt64) :
    Bool × UInt64 :=
  if newPrice > oldPrice then
    if fundE6 == 0 then (true, diff)
    else if fundSign != 0 then (true, diff + fundE6)
    else if diff >= fundE6 then (true, diff - fundE6)
    else (false, fundE6 - diff)
  else if oldPrice > newPrice then
    if fundE6 == 0 then (false, diff)
    else if fundSign == 0 then (false, diff + fundE6)
    else if diff >= fundE6 then (false, diff - fundE6)
    else (true, fundE6 - diff)
  else (fundSign != 0, fundE6)

/-- Credit of the winning side, rounded down. -/
def gainK (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW
/-- Debit of the losing side, rounded up. -/
def lossK (oiL rL dK : Nat) : Nat := if rL = 0 then dK else (oiL * dK + rL - 1) / rL

/-- Exact `kLong` / `kShort` after a move of `netDelta` in favour of `netLong`. -/
def KUpdate (pre : Market) (netLong : Bool) (netDelta kL kS : UInt64) : Prop :=
  let dK := netDelta.toNat * K_SCALE.toNat
  (netDelta = 0 → kL = pre.kLong ∧ kS = pre.kShort) ∧
  (netDelta ≠ 0 → netLong = true →
    kL.toNat = pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    kS.toNat = pre.kShort.toNat - lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ≤ pre.kShort.toNat) ∧
  (netDelta ≠ 0 → netLong = false →
    kS.toNat = pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    kL.toNat = pre.kLong.toNat - lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ≤ pre.kLong.toNat)

section Op4
variable (slot : UInt64) (ix : ByteArray) (pre : Market)
/-- Fields of the instruction. -/
def ixPrice := byteArrayReadU64 ix 1
def ixSign := byteArrayRead ix 9
def ixFunding := byteArrayReadU64 ix 10

def priceDiff : UInt64 :=
  if ixPrice ix ≥ pre.markPrice then ixPrice ix - pre.markPrice else pre.markPrice - ixPrice ix
def noPositions : Prop :=
  pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0
def netMove := oracleNet (ixPrice ix) pre.markPrice (priceDiff ix pre) (ixSign ix) (ixFunding ix)
/-- Largest move of price plus funding in one update; half of it when the last update was in the
slot before. -/
def moveCap : Nat := pre.markPrice.toNat *
  (if slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
    else pre.maxMoveBps).toNat / BPS_DEN.toNat

/-- The conditions of old `OracleRules`. -/
def OracleRulesHold : Prop :=
  pre.lastOracleSlot < slot ∧ 0 < (ixPrice ix).toNat ∧ ixPrice ix ≤ MAX_PRICE ∧
  (noPositions pre → ixSign ix = 0 ∧ ixFunding ix = 0) ∧
  (pre.fundingCfg = 0 → ixSign ix = 0 ∧ ixFunding ix = 0) ∧
  (¬ noPositions pre → (priceDiff ix pre).toNat + (ixFunding ix).toNat ≤ moveCap slot pre ∧
    (pre.fundingCfg ≠ 0 → ixSign ix ≤ 1)) ∧
  (¬ noPositions pre ∧ pre.fundingCfg ≠ 0 →
    (ixFunding ix).toNat ≤
      oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot))

/-- The remaining reasons to fail: the open-interest limit at the new price, and results that do not
fit 64 bits. -/
def OracleFits : Prop :=
  let dK := (netMove ix pre).2.toNat * K_SCALE.toNat
  let maxOi := max pre.oiLong.toNat pre.oiShort.toNat
  (maxOi * (ixPrice ix).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat ∧
  (¬ noPositions pre → moveCap slot pre < 2 ^ 64 ∧
    (pre.fundingCfg ≠ 0 → (priceDiff ix pre).toNat < moveCap slot pre →
      oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot) < 2 ^ 64)) ∧
  ((netMove ix pre).2 ≠ 0 → dK < 2 ^ 64 ∧
    if (netMove ix pre).1 then
      pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK < 2 ^ 64 ∧
      lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ≤ pre.kShort.toNat
    else
      pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK < 2 ^ 64 ∧
      lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ≤ pre.kLong.toNat)

/-- The effect of old `OracleRules`: these five fields move by these amounts, and the rest of the
record stays. -/
def OracleEffect (post : Market) : Prop :=
  KUpdate pre (netMove ix pre).1 (netMove ix pre).2 post.kLong post.kShort ∧
  post = { pre with
    kLong := post.kLong, kShort := post.kShort, markPrice := ixPrice ix, lastOracleSlot := slot
    premiumEwma := oraclePremiumPure
      (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
      pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma }
end Op4

/-- Op 4. Accounts: the market and its oracle authority, which signs. -/
def UpdateOracleOutcome : Prop :=
  OpOutcome (n := 2) IxOp.updateOracle (fun _ => .distinct)
    (fun x slot => let pre := Market.readBytes (x.acct 0).data
      ActiveMarket x ∧ x.signer 1 = true ∧ pre.oracleAuth = x.key 1 ∧ 18 ≤ x.ix.size ∧
      OracleRulesHold slot x.ix pre ∧ OracleFits slot x.ix pre)
    (fun x c after => MarketEffect (OracleEffect c.slot x.ix) x c after)
    ⟨fun x => [x.key 0], fun x k => if k = x.key 0 then
      [Market.kLongOff, Market.kShortOff, Market.premiumEwmaOff, Market.markPriceOff,
        Market.lastOracleSlotOff] else []⟩

/-- Op 14. One account, the market; no signer. It must be stale, and only `status` changes. -/
def StartWindDownOutcome : Prop :=
  OpOutcome (n := 1) IxOp.startWindDown (fun _ => .distinct)
    (fun x slot => let pre := Market.readBytes (x.acct 0).data
      ActiveMarket x ∧ pre.lastOracleSlot.toNat + pre.maxStaleness.toNat < slot.toNat)
    (fun x c after =>
      MarketEffect (fun pre post => post = { pre with status := STATUS_WINDDOWN }) x c after)
    ⟨fun x => [x.key 0], fun x k => if k = x.key 0 then [0] else []⟩

/-! ## 3. The Op 4 funding rules: the two rows that ca1d7ab removed -/

/-- Old `OracleRules`, same formulas (`s.slot` is `slot`, reads of `s` at `ix.ptr + i` are reads of
`ix` at `i`). -/
def OracleRules (slot : UInt64) (ix : ByteArray) (pre post : Market) : Prop :=
  let price := byteArrayReadU64 ix 1
  let sign := byteArrayRead ix 9
  let funding := byteArrayReadU64 ix 10
  let diff := if price ≥ pre.markPrice then price - pre.markPrice else pre.markPrice - price
  let empty := pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0
  let net := oracleNet price pre.markPrice diff sign funding
  let premium := oraclePremiumPure
    (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
    pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma
  let fundingRateCap := pre.markPrice.toNat *
      (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 *
        min (slot - pre.lastOracleSlot).toNat 720000) /
      (POS_SCALE.toNat * SLOTS_PER_8H.toNat)
  pre.lastOracleSlot < slot ∧ 0 < price.toNat ∧ price ≤ MAX_PRICE ∧
    post.markPrice = price ∧ post.lastOracleSlot = slot ∧
    (empty → sign = 0 ∧ funding = 0) ∧ (pre.fundingCfg = 0 → sign = 0 ∧ funding = 0) ∧
    (¬ empty → diff.toNat + funding.toNat ≤ pre.markPrice.toNat *
      (if slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps).toNat / BPS_DEN.toNat ∧ (pre.fundingCfg ≠ 0 → sign ≤ 1)) ∧
    (¬ empty ∧ pre.fundingCfg ≠ 0 → funding.toNat ≤ fundingRateCap) ∧
    KUpdate pre net.1 net.2 post.kLong post.kShort ∧
    { post with
      kLong := pre.kLong, kShort := pre.kShort, markPrice := pre.markPrice
      lastOracleSlot := pre.lastOracleSlot } =
        { pre with premiumEwma := premium }

/-- Both rows: a successful Op 4 obeys `OracleRules`. No premise on the account list. -/
def OracleFundingAndSnap : Prop :=
  ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.updateOracle → coreOk c pid ms sg ix = true →
    ∃ mkt auth rest pre post, ms = mkt :: auth :: rest ∧ c.accts mkt.key = some pre ∧
      (runCore c pid ms sg ix).accts mkt.key = some post ∧
      OracleRules c.slot ix (Market.readBytes pre.data) (Market.readBytes post.data)

/-- An Op 4 call by any program obeys the old `OracleRules`: `accts` are the accounts the call
names, in order, and `CpiSlotsGeom` says they lie apart in the caller's memory. The market's bytes
are read in the caller's memory, before the call and after it returned. Two different accounts
always lie apart, and Core rejects a call whose market and authority are the same account. So
`CpiSlotsGeom` leaves out only a call that repeats an account after those two. -/
def OracleFundingAndSnapCpi : Prop :=
  ∀ (reg : ProgramRegistry) (depth : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) (pid : Pubkey) (call : CpiCallArgs) (s t : SvmState)
    (accts : List CpiAccountInfo) (views : List AccountView),
    let inv := call.inv s
    let ix := memBytes s.mem inv.dataPtr inv.dataLen.toNat
    CpiStep call 0 s t →
    s.cpiHandler = (fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1) →
    reg pid = some Core.dispatch → isProgInv pid s.mem inv →
    resolveCpiInfos s.mem inv = some accts → CpiSlotsGeom accts views →
    (∀ a ∈ accts, a ∈ inv.infos) →
    0 < ix.size → byteArrayRead ix 0 = IxOp.updateOracle →
    ∃ mkt auth rest, accts = mkt :: auth :: rest ∧
      OracleRules s.slot ix (Market.readBytes (memBytes s.mem mkt.dataPtr mkt.dataLen.toNat))
        (Market.readBytes (memBytes t.mem mkt.dataPtr mkt.dataLen.toNat))

/-- The host's CPI handler when the callee programs of `reg` run linked. -/
abbrev linkedHandler (reg : ProgramRegistry) (depth : Nat) (fb : VerifyCpiFullHandler)
    (stack : List Pubkey) (linked : List (List UInt8)) : VerifyCpiHandler :=
  fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1

/-- **A successful crank changes its market only as the Op 4 rules allow.** `dispatch` is the oracle
program; `marketOf` and `coreOf` read the bound market and Core's program id from its config
account. The rules are asked when the program at that id is Core and the market account holds
lamports (an account without lamports is not stored). -/
def CrankObeysOracleRules (dispatch : Ptr → SolanaM Unit) (marketOf coreOf : ByteArray → Pubkey) :
    Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (reg : ProgramRegistry) (depth : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) (post : SvmState),
    AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 1 →
    dispatch ACC_MEM_LO { serializeTx c ms sg ix pid with
      cpiHandler := linkedHandler reg depth fb stack linked } = .ok () post →
    ∃ config mkt rest, ms = config :: mkt :: rest ∧
      let cfg := (c.acctOrEmpty config.key).data
      let old := c.acctOrEmpty mkt.key
      mkt.key = marketOf cfg ∧
      (reg (coreOf cfg) = some Core.dispatch → old.lamports ≠ 0 →
        ∃ i, OracleRules c.slot i (Market.readBytes old.data)
          (Market.readBytes ((commitTx c ms sg post).acctOrEmpty mkt.key).data))

/-- A successful crank of the oracle adapter. -/
def AdapterCrankObeysRules : Prop :=
  CrankObeysOracleRules OracleAdapter.dispatch
    (fun d => (readAdapter d).market) (fun d => (readAdapter d).percProg)

/-- A successful crank of the EWMA oracle. -/
def EwmaCrankObeysRules : Prop :=
  CrankObeysOracleRules EwmaOracle.dispatch
    (fun d => (readEwma d).market) (fun d => (readEwma d).percProg)

end Percolator.Core.Audit
