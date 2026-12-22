import Percolator.Audit.ExitStep
import Percolator.Core.Audit.Core
import Percolator.Core.Audit.AdminAndOracle
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Oracles.Audit.EwmaOracle

/-!
# What an oracle update does to a market

An oracle update (Op 4) sets the price of a market and moves funding between longs and shorts.
This file states when an update is allowed (`OracleRulesHold`) and what it changes
(`OracleEffect`). The same rules hold for an update sent as a transaction, for one that another
program sends through CPI, and for a crank of either oracle program. The file also states the exact
outcome of `StartWindDown` (Op 14). It contains statements only.
-/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Audit LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.LinkedCpiAuto Percolator.Oracles.Audit

/-! ## 1. The exact outcome of an op -/

/-- What an op may write: the accounts, and in each account the offsets of the 8-byte words. -/
structure FieldFootprint (n : Nat) where
  keys : Query.Inputs (Fin n) → List Pubkey
  words : Query.Inputs (Fin n) → Pubkey → List UInt64

/-- The exact outcome of op `op`, which takes `n` accounts, for every transaction the runtime can
build. `x` is the op's input: its accounts, signers and instruction bytes.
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

/-! ## 2. The oracle rules

Prices and funding are in millionths of a dollar. Positions do not store profit. Each side has an
index, `kLong` and `kShort`; when a side's index moves, every position on that side gains or loses
in proportion. -/

section OracleRules
variable (slot : UInt64) (ix : ByteArray) (pre : Market)

/-- The new price in the instruction. -/
def ixPrice : UInt64 := byteArrayReadU64 ix 1
/-- Who receives funding: 0 = shorts, 1 = longs. -/
def ixSign : UInt8 := byteArrayRead ix 9
/-- The amount of funding. -/
def ixFunding : UInt64 := byteArrayReadU64 ix 10
/-- The instruction moves no funding. -/
abbrev noFunding : Prop := ixSign ix = 0 ∧ ixFunding ix = 0

/-- The market has no open positions. -/
abbrev noPositions : Prop :=
  pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0

/-- The change of the price. -/
def priceMove : Int := (ixPrice ix).toNat - pre.markPrice.toNat
/-- What longs gain from the price change and the funding together. Negative: shorts gain it. -/
def longMove : Int :=
  if ixSign ix = 0 then priceMove ix pre - (ixFunding ix).toNat
  else priceMove ix pre + (ixFunding ix).toNat

/-- The most that price and funding may move in one update: `maxMoveBps` of the old price, or half
of that when the last update was one slot ago. -/
def moveCap : Nat :=
  let bps := if slot = pre.lastOracleSlot + 1 ∧ 1 < pre.maxMoveBps then pre.maxMoveBps / 2
    else pre.maxMoveBps
  pre.markPrice.toNat * bps.toNat / BPS_DEN.toNat

/-- The rules that every accepted update obeys. -/
structure OracleRulesHold : Prop where
  /-- A market is updated at most once in a slot. -/
  later : pre.lastOracleSlot < slot
  /-- The new price is positive and not above the maximum. -/
  price : 0 < ixPrice ix ∧ ixPrice ix ≤ MAX_PRICE
  /-- Funding goes to longs or to shorts; no other direction exists. -/
  sign : ixSign ix ≤ 1
  /-- With no open positions there is no funding. -/
  empty : noPositions pre → noFunding ix
  /-- A market with funding switched off has no funding. -/
  off : pre.fundingCfg = 0 → noFunding ix
  /-- Funding is at most the market's rate times the time since the last update, counted up to 80
  hours. -/
  fundingCap : (ixFunding ix).toNat ≤
    oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot)
  /-- With open positions, the price change plus the funding is at most the cap. -/
  cap : ¬ noPositions pre → (priceMove ix pre).natAbs + (ixFunding ix).toNat ≤ moveCap slot pre

/-- What the winning side is credited for a move `dK`: the part `oi / raw` of it, at most all of it,
rounded down. -/
def gainK (oi raw : UInt64) (dK : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi then dK else oi.toNat * dK / raw.toNat
/-- What the losing side pays for a move `dK`: the part `oi / raw` of it, rounded up. -/
def lossK (oi raw : UInt64) (dK : Nat) : Nat :=
  if raw = 0 then dK else (oi.toNat * dK + raw.toNat - 1) / raw.toNat

/-- The new indexes. The side that the move favours is credited, rounded down; the other side pays,
rounded up. So rounding never favours a trader. With no move, both indexes stay. -/
def KUpdate (kLong kShort : UInt64) : Prop :=
  let dK := (longMove ix pre).natAbs * K_SCALE.toNat
  if 0 ≤ longMove ix pre then
    kLong.toNat = pre.kLong.toNat + gainK pre.oiLong pre.rawBasisLong dK ∧
    kShort.toNat + lossK pre.oiShort pre.rawBasisShort dK = pre.kShort.toNat
  else
    kShort.toNat = pre.kShort.toNat + gainK pre.oiShort pre.rawBasisShort dK ∧
    kLong.toNat + lossK pre.oiLong pre.rawBasisLong dK = pre.kLong.toNat

/-- What an accepted update changes. -/
structure OracleEffect (post : Market) : Prop where
  /-- Longs and shorts gain and pay by the price change and the funding. -/
  indexes : KUpdate ix pre post.kLong post.kShort
  /-- The new price and the slot are recorded, the premium average ages by the time that passed, and
  every other field of the market stays. -/
  fields : post = { pre with
    kLong := post.kLong, kShort := post.kShort, markPrice := ixPrice ix, lastOracleSlot := slot
    premiumEwma := oraclePremiumPure (decide (noPositions pre)) pre.fundingCfg
      (slot - pre.lastOracleSlot) pre.premiumEwma }

/-- The other reasons why an update can fail: a position limit, and numbers that do not fit. -/
structure OracleFits : Prop where
  /-- The larger side is worth at most the limit at the new price. -/
  openInterest :
    (max pre.oiLong.toNat pre.oiShort.toNat * (ixPrice ix).toNat + POS_SCALE.toNat - 1) /
      POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat
  /-- The cap on the move fits 64 bits. -/
  cap : ¬ noPositions pre → moveCap slot pre < 2 ^ 64
  /-- The cap on funding fits 64 bits, unless the price alone uses up the cap on the move. -/
  fundingCap : ¬ noPositions pre → (priceMove ix pre).natAbs < moveCap slot pre →
    oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot) < 2 ^ 64
  /-- The scaled move fits 64 bits. -/
  move : (longMove ix pre).natAbs * K_SCALE.toNat < 2 ^ 64
  /-- The new indexes exist as 64-bit numbers. So the paying side's index is large enough. -/
  indexes : ∃ kLong kShort : UInt64, KUpdate ix pre kLong kShort

/-- **The oracle rules**: the update was allowed, its numbers fit, and the market changed from `pre`
to `post` as it should. -/
def OracleRules (post : Market) : Prop :=
  OracleRulesHold slot ix pre ∧ OracleFits slot ix pre ∧ OracleEffect slot ix pre post
end OracleRules

/-! ## 3. Transactions -/

/-- **Op 4, exactly.** It takes the market and its oracle authority. It succeeds exactly when the
market is active, its own authority signed, the rules hold and the numbers fit. -/
def UpdateOracleOutcome : Prop :=
  OpOutcome (n := 2) IxOp.updateOracle (fun _ => .distinct)
    (fun x slot => let pre := Market.readBytes (x.acct 0).data
      ActiveMarket x ∧ x.signer 1 = true ∧ pre.oracleAuth = x.key 1 ∧ 18 ≤ x.ix.size ∧
      OracleRulesHold slot x.ix pre ∧ OracleFits slot x.ix pre)
    (fun x c after => MarketEffect (OracleEffect c.slot x.ix) x c after)
    ⟨fun x => [x.key 0], fun x k => if k = x.key 0 then
      [Market.kLongOff, Market.kShortOff, Market.premiumEwmaOff, Market.markPriceOff,
        Market.lastOracleSlotOff] else []⟩

/-- **Op 14, exactly.** It takes the market and no signer: anybody may start the wind-down of an
active market whose price is older than its staleness limit. Only the status changes. -/
def StartWindDownOutcome : Prop :=
  OpOutcome (n := 1) IxOp.startWindDown (fun _ => .distinct)
    (fun x slot => let pre := Market.readBytes (x.acct 0).data
      ActiveMarket x ∧ pre.lastOracleSlot.toNat + pre.maxStaleness.toNat < slot.toNat)
    (fun x c after =>
      MarketEffect (fun pre post => post = { pre with status := STATUS_WINDDOWN }) x c after)
    ⟨fun x => [x.key 0], fun x k => if k = x.key 0 then [0] else []⟩

/-- **Every oracle update that succeeds as a transaction obeys the oracle rules**, whatever accounts
it lists. `Live`: its writable accounts hold lamports. -/
def OracleFundingAndSnap : Prop :=
  ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.updateOracle → coreOk c pid ms sg ix = true →
    ∃ mkt auth rest pre post, ms = mkt :: auth :: rest ∧ c.accts mkt.key = some pre ∧
      (runCore c pid ms sg ix).accts mkt.key = some post ∧
      OracleRules c.slot ix (Market.readBytes pre.data) (Market.readBytes post.data)

/-! ## 4. Calls from other programs -/

/-- The host's CPI handler: it runs the programs that `reg` deploys, and `fb` for all others. -/
abbrev linkedHandler (reg : ProgramRegistry) (depth : Nat) (fb : VerifyCpiFullHandler)
    (stack : List Pubkey) (linked : List (List UInt8)) : VerifyCpiHandler :=
  fun m i => (depthCpiFullHandler reg (depth + 1) fb stack linked m i).1

/-- **A program calls `prog` through CPI and the call returns 0.** `s` is the caller's state before
the call and `t` after it; `accts` are the accounts of the call, in order, and `ix` its bytes. The
accounts are ones the caller passed, and they lie apart in its memory. So a call that lists an
account twice is not covered. -/
def CallSucceeds (prog : Ptr → SolanaM Unit) (s t : SvmState) (accts : List CpiAccountInfo)
    (ix : ByteArray) : Prop :=
  ∃ reg depth fb stack linked pid views, ∃ call : CpiCallArgs,
    let inv := call.inv s
    CpiStep call 0 s t ∧ s.cpiHandler = linkedHandler reg depth fb stack linked ∧
    reg pid = some prog ∧ isProgInv pid s.mem inv ∧
    resolveCpiInfos s.mem inv = some accts ∧ CpiSlotsGeom accts views ∧
    (∀ a ∈ accts, a ∈ inv.infos) ∧ ix = memBytes s.mem inv.dataPtr inv.dataLen.toNat

/-- The market in account `a`, read from the caller's memory. -/
def marketIn (s : SvmState) (a : CpiAccountInfo) : Market :=
  Market.readBytes (memBytes s.mem a.dataPtr a.dataLen.toNat)

/-- **Every oracle update that another program sends through CPI obeys the oracle rules**, if the
call succeeds. Core rejects a call whose market and authority are one account, so `CallSucceeds`
leaves out only calls that repeat an account later in the list. -/
def OracleFundingAndSnapCpi : Prop :=
  ∀ s t accts ix, CallSucceeds Core.dispatch s t accts ix →
    0 < ix.size → byteArrayRead ix 0 = IxOp.updateOracle →
    ∃ mkt auth rest, accts = mkt :: auth :: rest ∧
      OracleRules s.slot ix (marketIn s mkt) (marketIn t mkt)

/-! ## 5. The oracle programs -/

/-- **A successful crank of an oracle program changes its market only as the oracle rules allow.**
`marketOf` and `coreOf` read the market and Core's program id from the crank's config account. The
rules apply when Core is deployed at that id and the market holds lamports. This does not say that
the price is the feed's price: it says that some price and funding obey the rules, and that the
market moved by them. -/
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
        ∃ update, OracleRules c.slot update (Market.readBytes old.data)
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
