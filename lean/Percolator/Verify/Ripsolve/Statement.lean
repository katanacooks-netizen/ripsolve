import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslSubWordAndSize
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.StrictInputCore
/-!
# The words of a generated `ExitStepIff` statement

This is the only file of the tool that a reviewer of a statement needs: `put`, `put8`, `put32`, `putKey`, `zeros` and `Writes` say which bytes an operation writes, `Can`
says that some concrete transaction meets its conditions. Everything next to it only finds and checks proofs.
-/
namespace Ripsolve.Any
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto

/-- One write: account, byte offset, bytes. -/
structure Wr (n : Nat) where
  i : Fin n
  off : Nat
  bytes : List UInt8

/-- What the first `n` accounts of a transaction, its signers and its instruction hold. -/
abbrev inp {n : Nat} (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (hl : n ≤ ms.length) :
    Query.Inputs (Fin n) := Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex n hl)

/-- The writes as a `Contract` of lean-svm, which defines the accounts after the commit. The newest write comes first. -/
def con {n : Nat} (x : Query.Inputs (Fin n)) : List (Wr n) → Contract
  | [] => .require true
  | w :: ws => .seq (con x ws) (.store (x.key w.i) w.off w.bytes)

/-- One field after the transaction: 8 bytes at `off` of account `i` hold `v`. -/
def put {n : Nat} (i : Fin n) (off v : UInt64) : Wr n := ⟨i, off.toNat, u64ToLeBytes v⟩
/-- The same for fields of 1 and 4 bytes, for a public key (32 bytes), and for `len` bytes that become zero. -/
def put8 {n : Nat} (i : Fin n) (off : UInt64) (v : UInt8) : Wr n := ⟨i, off.toNat, [v]⟩
def put32 {n : Nat} (i : Fin n) (off : UInt64) (v : UInt32) : Wr n := ⟨i, off.toNat, u32ToLeBytes v⟩
def putKey {n : Nat} (i : Fin n) (off : UInt64) (k : Pubkey) : Wr n := ⟨i, off.toNat, pubkeyToBytes k⟩
def zeros {n : Nat} (i : Fin n) (off len : UInt64) : Wr n := ⟨i, off.toNat, List.replicate len.toNat 0⟩
/-- A public key that the program writes as four words. -/
def putWords {n : Nat} (i : Fin n) (off : UInt64) (k : Pubkey) : List (Wr n) :=
  [put i off k.w0, put i (off + 8) k.w1, put i (off + 16) k.w2, put i (off + 24) k.w3]
/-- The accounts after the transaction: exactly these fields are written, in this order. -/
def Writes {n : Nat} (W : Query.Inputs (Fin n) → Chain → List (Wr n)) (x : Query.Inputs (Fin n)) (s : Scope) (c : Chain) : Pubkey → Option ChainAcct :=
  (con x (W x c).reverse).commit s c

/-- A payment: `amount` lamports go from account `src` to account `dst`. -/
structure Pay (n : Nat) where
  src : Fin n
  dst : Fin n
  amount : UInt64
/-- The payments, in this order, as `Contract.transfer` of lean-svm. -/
def pays {n : Nat} (x : Query.Inputs (Fin n)) : List (Pay n) → Contract
  | [] => .require true
  | p :: ps => .seq (.transfer (x.key p.src) (x.key p.dst) p.amount) (pays x ps)
/-- The accounts after the transaction: exactly the fields `W` are written and exactly the payments `P` are made. An account left without
lamports no longer exists: that is part of `Contract.commit`. -/
def WritesPays {n : Nat} (W : Query.Inputs (Fin n) → Chain → List (Wr n)) (P : Query.Inputs (Fin n) → Chain → List (Pay n))
    (x : Query.Inputs (Fin n)) (s : Scope) (c : Chain) : Pubkey → Option ChainAcct :=
  (Contract.seq (con x (W x c).reverse) (pays x (P x c))).commit s c

/-! ### A concrete transaction -/

/-- `size` bytes with these fields at these offsets, and zero elsewhere. -/
def bytesOf (size : Nat) (fields : List (Nat × List UInt8)) : ByteArray :=
  ⟨((List.range size).map fun k => (fields.findSome? fun (o, bs) => if o ≤ k then bs[k - o]? else none).getD 0).toArray⟩
/-- Different keys for different `k`. -/
def person (k : Nat) : Pubkey := ⟨UInt64.ofNat k, 0, 0, 0⟩
def world (slot : UInt64) (l : List ChainAcct) : Chain where
  accts k := l.find? fun a => a.key == k
  slot := slot
  keysConsistent := fun k a h => by simpa using List.find?_some h
def keyBytes (k : Pubkey) : List UInt8 := u64ToLeBytes k.w0 ++ u64ToLeBytes k.w1 ++ u64ToLeBytes k.w2 ++ u64ToLeBytes k.w3

/-- There is a transaction that meets every premise of the op's `ExitStepIff` and its guard. -/
def Can {n : Nat} (op : UInt8) (En : Query.Inputs (Fin n) → Scope → Chain → Prop) : Prop :=
  ∃ c pid ms sg ix, ∃ hl : n ≤ ms.length, StrictInput.Prefix n c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = op ∧
    En (inp c ms sg ix pid hl) ⟨pid, ms, sg⟩ c

end Ripsolve.Any
