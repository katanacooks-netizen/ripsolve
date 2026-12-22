import LeanSVM.Verify.ConstructivePdaTransferAuto
import Percolator.Verify.Ripsolve.Statement

/-! Proof tool, not part of any promise. What each step of a `SolanaM` handler does to the accounts; nothing here knows any program.

`At` says what is known about the machine state during a run: the accounts hold their original bytes with the writes
`ws` applied, headers and instruction are untouched, and only the stack differs otherwise. `Sim r nf` says that the
step result `r` is described by the normal form `nf`. The reader (`Reader.lean`) applies one lemma per primitive. -/
namespace Ripsolve.Any
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.HandlerContract.StrictInput (Prefix)

/-- How a run ends. `call ws cells m`: the writes `ws` have happened, a stack buffer at some address `p` holds the words
`cells`, and `m p` is what is left, starting with a call that the reader does not enter. -/
inductive Res (n : Nat) where
  | err (e : UInt64)
  | done (ws : List (Wr n))
  | call (ws : List (Wr n)) (cells : List (Nat × UInt64)) (m : Ptr → SolanaM Unit)
  /-- some error; only used to prove that wrong account lists are refused -/
  | fails

/-- A new balance of account `i` is kept in the list of writes too, at an offset that no data has. -/
def LAM : Nat := 2 ^ 64
/-- The balance of account `i` after `ws`, if it was `l`. -/
def lam {n : Nat} (l : UInt64) (i : Fin n) : List (Wr n) → UInt64
  | [] => l
  | w :: ws => if w.i = i ∧ w.off = LAM then byteArrayReadU64 ⟨w.bytes.toArray⟩ 0 else lam l i ws

/-- Bytes of account `i` after `ws` (newest first). -/
def dat {n : Nat} (d : ByteArray) (i : Fin n) : List (Wr n) → ByteArray
  | [] => d
  | w :: ws => if w.i = i then patch (dat d i ws) w.off w.bytes else dat d i ws

@[simp] theorem dat_size {n : Nat} (d : ByteArray) (i : Fin n) (ws : List (Wr n)) : (dat d i ws).size = d.size := by
  induction ws with
  | nil => rfl
  | cons w ws ih => unfold dat; split <;> simp [ih]

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}

/-- The rights and the bounds that the runtime asks of a write. -/
def Wr.Ok (x : Query.Inputs (Fin n)) (w : Wr n) : Prop :=
  x.writable w.i = true ∧ (w.off = LAM ∨ (x.acct w.i).owner = x.pid ∧ w.off + w.bytes.length ≤ (x.acct w.i).data.size)

/-- `a` is a byte of the data or of the balance of one of the first `n` accounts. -/
def InData (S : Prefix n c ms sg ix pid) (n : Nat) (a : UInt64) : Prop :=
  ∃ j, ∃ h : j < ms.length, j < n ∧ ((dataPtr (S.slots.slotPtr j)).toNat ≤ a.toNat ∧
    a.toNat < (dataPtr (S.slots.slotPtr j)).toNat + (S.slots.acct ⟨j, h⟩).data.size ∨
    (S.slots.slotPtr j).toNat + 72 ≤ a.toNat ∧ a.toNat < (S.slots.slotPtr j).toNat + 80)

abbrev slotp (S : Prefix n c ms sg ix pid) (i : Fin n) : AccountView := S.slots.slotPtr i.val

/-- Memory from address `lo` up: the original bytes with the writes `ws` applied. -/
structure Mem (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (lo : UInt64) (ws : List (Wr n)) (t : SvmState) : Prop where
  keep : ∀ a : UInt64, lo.toNat ≤ a.toNat → ¬ InData S n a → t.mem a = S.slots.sPre.mem a
  data : ∀ (i : Fin n) (k : Nat), k < ((inp c ms sg ix pid hl).acct i).data.size →
    t.mem (dataPtr (slotp S i) + UInt64.ofNat k) = byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) k
  lam : ∀ i : Fin n, t.readU64 (slotp S i + ABI.accLamportsOffset) = lam ((inp c ms sg ix pid hl).acct i).lamports i ws

/-- Only memory, the stack pointer and the log moved: what a call to another program reads besides memory is as before. -/
def Kept (s t : SvmState) : Prop := ∃ mem sp logs, t = { s with mem := mem, stackSp := sp, logs := logs }
theorem Kept.trans {s t u : SvmState} (h : Kept s t) (k : Kept t u) : Kept s u := by
  obtain ⟨_, _, _, rfl⟩ := h; obtain ⟨_, _, _, rfl⟩ := k; exact ⟨_, _, _, rfl⟩

/-- The state during a run that started with the call handler `H`. -/
structure At (S : Prefix n c ms sg ix pid) (H : VerifyCpiHandler) (hl : n ≤ ms.length) (ws : List (Wr n)) (room : Nat) (t : SvmState) : Prop
    extends Mem S hl STACK_MEM_HI ws t where
  env : Kept (S.slots.sPreCpi H) t
  slot : t.slot = c.slot
  sp : room ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ t.stackSp.toNat % 8 = 0
  ok : ∀ w ∈ ws, w.Ok (inp c ms sg ix pid hl)

/-- The newest stack buffer: `size` bytes at `p`, holding `cells`. -/
structure Stk (t : SvmState) (p : Ptr) (size : Nat) (cells : List (Nat × UInt64)) : Prop where
  top : p.toNat + size ≤ STACK_MEM_HI.toNat
  sp : t.stackSp = p
  has : ∀ w ∈ cells, t.readU64 (p + UInt64.ofNat w.1) = w.2

/-- Free stack that is guaranteed at a call leaf, so that the callee's buffers cannot wrap around address 0. -/
abbrev callRoom : Nat := 2048

def Sim (S : Prefix n c ms sg ix pid) (H : VerifyCpiHandler) (hl : n ≤ ms.length) (r : SvmStep Unit) : Res n → Prop
  | .err e => ∃ t, r = .err e t
  | .done ws => ∃ t room, r = .ok () t ∧ At S H hl ws room t
  | .call ws cells m => ∃ t room p, r = m p t ∧ At S H hl ws room t ∧ callRoom ≤ room ∧ ∃ size, Stk t p size cells
  | .fails => ∃ e t, r = .err e t

variable {S : Prefix n c ms sg ix pid} {hl : n ≤ ms.length} {H : VerifyCpiHandler} {ws : List (Wr n)} {room : Nat} {t : SvmState}

/-- The start of a transaction, whatever the programs that it calls do. -/
theorem At.start (S : Prefix n c ms sg ix pid) (cpi : VerifyCpiHandler) (hl : n ≤ ms.length) : At S cpi hl [] 4096 (S.slots.sPreCpi cpi) :=
  ⟨⟨fun _ _ _ => rfl, fun i k hk => (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).data k hk,
    fun i => (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).lamports⟩, ⟨_, _, _, rfl⟩, rfl,
    (by decide : 4096 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat % 8 = 0),
    fun _ h => nomatch h⟩

/-! ### Addresses -/

theorem apart (S : Prefix n c ms sg ix pid) {i j : Fin ms.length} (ne : i ≠ j) (hi : S.slots.nonDup i = true) (hj : S.slots.nonDup j = true) :
    (S.slots.slotPtr i.val).toNat + 88 + (S.slots.acct i).data.size + 10240 ≤ (S.slots.slotPtr j.val).toNat ∨
    (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size + 10240 ≤ (S.slots.slotPtr i.val).toNat :=
  TxCommitFrame.slotDisjoint (b := S.slots) ne hi hj

theorem slot_nat (S : Prefix n c ms sg ix pid) {j : Nat} (h : j < ms.length) (nd : S.slots.nonDup ⟨j, h⟩ = true) :
    STACK_MEM_HI.toNat ≤ (S.slots.slotPtr j).toNat ∧
    (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, h⟩).data.size + 10240 < 2 ^ 64 ∧
    (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 := by
  have f := slotFacts S.slots h nd
  have e : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have b := f.fits
  rw [e] at b
  exact ⟨f.above, b, u64_add_toNat_noWrap (by change _ + 88 < _; omega)⟩

theorem slot_lo (S : Prefix n c ms sg ix pid) {j : Nat} (h : j < ms.length) (nd : S.slots.nonDup ⟨j, h⟩ = true) :
    ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat := (S.slots.slot_info nd).1

/-- A header byte is not a data byte, and only 8 of them are the balance. -/
theorem hdr_notData (S : Prefix n c ms sg ix pid) {j : Nat} (h : j < ms.length) (nd : S.slots.nonDup ⟨j, h⟩ = true) {a : UInt64}
    (lo : (S.slots.slotPtr j).toNat ≤ a.toNat) (hi : a.toNat < (S.slots.slotPtr j).toNat + 88)
    (out : a.toNat < (S.slots.slotPtr j).toNat + 72 ∨ (S.slots.slotPtr j).toNat + 80 ≤ a.toNat) : ¬ InData S n a := by
  rintro ⟨k, hk, kn, q⟩
  have nk := S.full ⟨k, hk⟩ kn
  obtain ⟨_, bj, dj⟩ := slot_nat S h nd
  obtain ⟨_, bk, dk⟩ := slot_nat S hk nk
  by_cases e : k = j
  · subst e; omega
  · have dis := apart S (i := ⟨k, hk⟩) (j := ⟨j, h⟩) (fun x => e (congrArg Fin.val x)) nk nd
    dsimp only at dis
    omega

/-- Everything after the accounts (instruction, program id) is not a data byte. -/
theorem after_notData (S : Prefix n c ms sg ix pid) {a : UInt64}
    (lo : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ≤ a.toNat) : ¬ InData S n a := by
  rintro ⟨k, hk, kn, q⟩
  have sk : (S.slots.slotPtr k).toNat = (accPtr ACC_MEM_LO S.slots.specs k).toNat := rfl
  have v := S.slots.validInput
  have hk' : k < S.slots.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact hk
  have nd : (S.slots.specs[k]'hk').isDup = false := S.slots.hNonDup ⟨k, hk⟩ (S.full _ kn)
  have p := v.accPtr_toNat (Nat.le_of_lt hk')
  have p' := v.accPtr_toNat (Nat.le_refl _)
  have st := accOffsetNat_add_stride_le_total hk'
  have ge := CpiCallerFrame.nonDup_stride_ge v hk' nd
  obtain ⟨_, bk, dk⟩ := slot_nat S hk (S.full _ kn)
  have len : (S.slots.specs[k]'hk').dataLen.toNat = (S.slots.acct ⟨k, hk⟩).data.size := by
    have e := (txAccSpecs_nonDup_fields c ms sg hk nd).2.2.2.2.2.2
    change (S.slots.specs[k]'hk').dataLen = UInt64.ofNat (S.slots.acct ⟨k, hk⟩).data.size at e
    rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  change (accPtr ACC_MEM_LO S.slots.specs k).toNat + 88 + _ + _ < _ at bk
  change (dataPtr (S.slots.slotPtr k)).toNat = (accPtr ACC_MEM_LO S.slots.specs k).toNat + 88 at dk
  change (accPtr ACC_MEM_LO S.slots.specs S.slots.specs.length).toNat ≤ _ at lo
  unfold totalAccsBytes at st
  omega

/-! ### Reads -/


theorem dec (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) :
    Query.Decodes 0 (inp c ms sg ix pid hl) (Query.slotCursor S.slots (VerifiedHandler.prefixIndex n hl)) S.slots.sPre :=
  Query.decodeSlots S.slots _ (fun i => S.full _ i.isLt) (MemStackOr.refl _ _) (Nat.zero_le _)

theorem slotp_nat (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) :
    STACK_MEM_HI.toNat ≤ (slotp S i).toNat ∧
    (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 < 2 ^ 64 ∧
    (dataPtr (slotp S i)).toNat = (slotp S i).toNat + 88 := slot_nat S (Nat.lt_of_lt_of_le i.isLt hl) (S.full _ i.isLt)

theorem At.hdr (h : At S H hl ws room t) (i : Fin n) (o : UInt64) (w : Nat) (fit : o.toNat + w ≤ 72 ∨ 80 ≤ o.toNat ∧ o.toNat + w ≤ 88) :
    (slotp S i + o).toNat + w ≤ 2 ^ 64 ∧ ∀ a, inSpanNat (slotp S i + o) w a → t.mem a = S.slots.sPre.mem a := by
  obtain ⟨lo, hi, _⟩ := slotp_nat S hl i
  have e : (slotp S i + o).toNat = (slotp S i).toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := ha
  exact h.keep a (by omega) (hdr_notData S (Nat.lt_of_lt_of_le i.isLt hl) (S.full _ i.isLt) (show (slotp S i).toNat ≤ _ by omega) (show _ < (slotp S i).toNat + 88 by omega) (show _ < (slotp S i).toNat + 72 ∨ (slotp S i).toNat + 80 ≤ _ by omega))

theorem rd_signer (h : At S H hl ws room t) (i : Fin n) :
    AccountView.isSigner (slotp S i) t = .ok ((inp c ms sg ix pid hl).signer i) t := by
  have d := (dec S hl).signer i
  have e := readU8_eq_of_mem_agree (h.hdr i ABI.accIsSignerOffset 1 (by decide)).2
  change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU8 _ != 0) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_writable (h : At S H hl ws room t) (i : Fin n) :
    AccountView.isWritable (slotp S i) t = .ok ((inp c ms sg ix pid hl).writable i) t := by
  have d := (dec S hl).writable i
  have e := readU8_eq_of_mem_agree (h.hdr i ABI.accIsWritableOffset 1 (by decide)).2
  change SvmStep.ok (S.slots.sPre.readU8 _ != 0) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU8 _ != 0) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_size (h : At S H hl ws room t) (i : Fin n) :
    AccountView.dataLen (slotp S i) t = .ok (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size) t := by
  have d := (dec S hl).size i
  have f := h.hdr i ABI.accDataLenOffset 8 (by decide)
  have e := readU64_eq_of_mem_agree f.1 f.2
  change SvmStep.ok (S.slots.sPre.readU64 _) _ = _ at d
  injection d with d
  change SvmStep.ok (t.readU64 _) _ = _
  rw [e]; exact congrArg (SvmStep.ok · t) d

theorem rd_nonDup (h : At S H hl ws room t) (i : Fin n) (e : UInt64) :
    AccountView.requireNonDup (slotp S i) e t = .ok () t := by
  have f := h.hdr i 0 1 (by decide)
  have m := (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).marker
  refine (AccountView.requireNonDup_ok_iff ..).mpr ⟨?_, rfl⟩
  rw [← m, ← f.2 (slotp S i) (by rw [u64_add_0]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)]

/-- An address in the data of an account, counted from the start of the account. -/
theorem in_data {p s o q : UInt64} (hp : p = s + o) (e : o = ABI.accDataOffset + q) : p = dataPtr s + q := by
  rw [hp, e, ← u64_add_assoc]; rfl
/-- The duplicate marker, read by hand. -/
theorem rd_marker (h : At S H hl ws room t) (i : Fin n) {p q : UInt64} (hp : p = slotp S i + q) (hq : q.toNat = 0) : rawLoadU8 p t = .ok ABI.nonDupMarker t := by
  obtain rfl : q = 0 := UInt64.toNat_inj.mp hq
  have f := h.hdr i 0 1 (by decide)
  have m := (S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).marker
  rw [hp, u64_add_0]
  exact congrArg (SvmStep.ok · t) ((f.2 (slotp S i) (by rw [u64_add_0]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)).trans m)

/-- Key-sized operands of `pubkeyEq` and `pubkeyCopy`. -/
theorem key_account (h : At S H hl ws room t) (i : Fin n) : readPubkey t (keyPtr (slotp S i)) = (inp c ms sg ix pid hl).key i := by
  have f := h.hdr i ABI.accKeyOffset 32 (by decide)
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key (.account i) trivial)
theorem key_owner (h : At S H hl ws room t) (i : Fin n) :
    readPubkey t (ownerPtr (slotp S i)) = ((inp c ms sg ix pid hl).acct i).owner := by
  have f := h.hdr i ABI.accOwnerOffset 32 (by decide)
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key (.owner i) trivial)

/-- The header of an account, as the runtime writes it. -/
theorem header (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) :
    let x := inp c ms sg ix pid hl
    let s := S.slots.sPre
    let p := slotp S i
    s.readU8 (p + ABI.accIsSignerOffset) = (if x.signer i then 1 else 0) ∧ s.readU8 (p + ABI.accIsWritableOffset) = (if x.writable i then 1 else 0) ∧
    s.readU8 (p + ABI.accIsExecutableOffset) = (if (x.acct i).executable then 1 else 0) ∧ readPubkey s (ownerPtr p) = (x.acct i).owner ∧
    s.readU64 (p + ABI.accLamportsOffset) = (x.acct i).lamports ∧ s.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat (x.acct i).data.size := by
  have li := Nat.lt_of_lt_of_le i.isLt hl
  have li' : i.val < S.slots.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact li
  have nd : (S.slots.specs[i.val]'li').isDup = false := S.slots.hNonDup ⟨i, li⟩ (S.full _ i.isLt)
  have f := txAccSpecs_nonDup_fields c ms sg li nd
  have v := S.slots.validInput.slotsValid i.val li'
  unfold ValidAccSlot at v
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at v
  obtain ⟨_, v1, v2, v3, _, v5, v6, v7, _⟩ := v
  obtain ⟨_, f2, f3, f4, f5, f6, f7⟩ := f
  exact ⟨v1.trans f4, v2.trans f5, v3.trans f6, v5.trans f2, v6.trans f3, v7.trans f7⟩

theorem clear {o w : Nat} (h : (Nat.ble (o + w) 72 || Nat.ble 80 o && Nat.ble (o + w) 88) = true) : o + w ≤ 72 ∨ 80 ≤ o ∧ o + w ≤ 88 := by
  simpa [Nat.ble_eq] using h
section Header
variable (h : At S H hl ws room t) (i : Fin n) {p q : UInt64} (hp : p = slotp S i + q)
include h hp
theorem hdr_8 {o : UInt64} {v : UInt8} (small : (Nat.ble (o.toNat + 1) 72 || Nat.ble 80 o.toNat && Nat.ble (o.toNat + 1) 88) = true) (e : S.slots.sPre.readU8 (slotp S i + o) = v) (hq : q.toNat = o.toNat) : rawLoadU8 p t = .ok v t := by
  obtain rfl := UInt64.toNat_inj.mp hq
  rw [hp, ← e]; exact congrArg (SvmStep.ok · t) (readU8_eq_of_mem_agree (h.hdr i _ 1 (clear small)).2)
theorem hdr_64 {o : UInt64} {v : UInt64} (small : (Nat.ble (o.toNat + 8) 72 || Nat.ble 80 o.toNat && Nat.ble (o.toNat + 8) 88) = true) (e : S.slots.sPre.readU64 (slotp S i + o) = v) (hq : q.toNat = o.toNat) : rawLoadU64 p t = .ok v t := by
  obtain rfl := UInt64.toNat_inj.mp hq
  have f := h.hdr i q 8 (clear small)
  rw [hp, ← e]; exact congrArg (SvmStep.ok · t) (readU64_eq_of_mem_agree f.1 f.2)
theorem hdr_signer (hq : q.toNat = 1) : rawLoadU8 p t = .ok (if (inp c ms sg ix pid hl).signer i then 1 else 0) t := hdr_8 h i hp (o := ABI.accIsSignerOffset) rfl (header S hl i).1 hq
theorem hdr_writable (hq : q.toNat = 2) : rawLoadU8 p t = .ok (if (inp c ms sg ix pid hl).writable i then 1 else 0) t := hdr_8 h i hp (o := ABI.accIsWritableOffset) rfl (header S hl i).2.1 hq
theorem hdr_executable (hq : q.toNat = 3) : rawLoadU8 p t = .ok (if ((inp c ms sg ix pid hl).acct i).executable then 1 else 0) t := hdr_8 h i hp (o := ABI.accIsExecutableOffset) rfl (header S hl i).2.2.1 hq
theorem hdr_owner0 (hq : q.toNat = 40) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).acct i).owner.w0 t := hdr_64 h i hp (o := 40) rfl (congrArg Pubkey.w0 (header S hl i).2.2.2.1) hq
theorem hdr_owner1 (hq : q.toNat = 48) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).acct i).owner.w1 t :=
  hdr_64 h i hp (o := 40 + 8) rfl (by rw [← u64_add_assoc]; exact congrArg Pubkey.w1 (header S hl i).2.2.2.1) hq
theorem hdr_owner2 (hq : q.toNat = 56) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).acct i).owner.w2 t :=
  hdr_64 h i hp (o := 40 + 16) rfl (by rw [← u64_add_assoc]; exact congrArg Pubkey.w2 (header S hl i).2.2.2.1) hq
theorem hdr_owner3 (hq : q.toNat = 64) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).acct i).owner.w3 t :=
  hdr_64 h i hp (o := 40 + 24) rfl (by rw [← u64_add_assoc]; exact congrArg Pubkey.w3 (header S hl i).2.2.2.1) hq
theorem hdr_lamports (hq : q.toNat = 72) {v : UInt64} (hv : lam ((inp c ms sg ix pid hl).acct i).lamports i ws = v) : rawLoadU64 p t = .ok v t := by
  obtain rfl : q = ABI.accLamportsOffset := UInt64.toNat_inj.mp hq
  rw [hp]; exact congrArg (SvmStep.ok · t) ((h.lam i).trans hv)
theorem hdr_size (hq : q.toNat = 80) : rawLoadU64 p t = .ok (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size) t := hdr_64 h i hp (o := ABI.accDataLenOffset) rfl (header S hl i).2.2.2.2.2 hq
end Header

theorem after_nat (S : Prefix n c ms sg ix pid) : STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ∧
    (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 + ix.size + 32 < 2 ^ 64 := by
  have b := S.slots.hB.2.2
  have p := S.slots.validInput.accPtr_toNat (Nat.le_refl _)
  change (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat = _ + 8 + totalAccsBytes _ at p
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size + 32 < 2 ^ 64 at b
  exact ⟨by rw [p]; exact Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (by omega), by omega⟩

abbrev ixs (S : Prefix n c ms sg ix pid) : LeanSVM.ByteSlice := TxBuilderAuto.ixSlice S.slots

theorem At.after (h : At S H hl ws room t) (o w : Nat) (fit : o + w ≤ 8 + ix.size + 32) {p : UInt64}
    (hp : p.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + o) :
    p.toNat + w ≤ 2 ^ 64 ∧ ∀ a, inSpanNat p w a → t.mem a = S.slots.sPre.mem a := by
  obtain ⟨lo, hi⟩ := after_nat S
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := ha
  exact h.keep a (by omega) (after_notData S (by omega))

theorem ixp_nat (S : Prefix n c ms sg ix pid) :
    (ixs S).ptr.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 := by
  have h := after_nat S
  exact u64_add_toNat_noWrap (b := 8) (show (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 < _ by omega)

theorem key_program (h : At S H hl ws room t) : readPubkey t S.slots.progIdPtr = pid := by
  have a := after_nat S
  have p := ixp_nat S
  have e : S.slots.progIdPtr.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + (8 + ix.size) := by
    change ((ixs S).ptr + UInt64.ofNat ix.size).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
  have f := h.after (8 + ix.size) 32 (by omega) e
  exact (readPubkey_eq_of_mem_agree f.1 f.2).trans ((dec S hl).key .program trivial)

theorem rd_ix8 (h : At S H hl ws room t) (o : UInt64) (fit : o.toNat + 1 ≤ ix.size) :
    loadU8 (ixs S).ptr o t = .ok (byteArrayRead ix o.toNat) t := by
  have a := after_nat S
  have p := ixp_nat S
  have f := h.after (8 + o.toNat) 1 (by omega) (p := (ixs S).ptr + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have d := (dec S hl).argByteAt o fit
  change SvmStep.ok (S.slots.sPre.readU8 _) _ = _ at d
  injection d with d
  exact congrArg (SvmStep.ok · t) ((readU8_eq_of_mem_agree f.2).trans d)
theorem rd_ix64 (h : At S H hl ws room t) (o : UInt64) (fit : o.toNat + 8 ≤ ix.size) :
    loadU64 (ixs S).ptr o t = .ok (byteArrayReadU64 ix o.toNat) t := by
  have a := after_nat S
  have p := ixp_nat S
  have f := h.after (8 + o.toNat) 8 (by omega) (p := (ixs S).ptr + o) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have d := (dec S hl).argAt o fit
  change SvmStep.ok (S.slots.sPre.readU64 _) _ = _ at d
  injection d with d
  exact congrArg (SvmStep.ok · t) ((readU64_eq_of_mem_agree f.1 f.2).trans d)

section Data
set_option linter.unusedSectionVars false
variable (h : At S H hl ws room t) (i : Fin n) (o : UInt64)
include h
theorem At.span : SpanValid (dataPtr (slotp S i)) (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size) ∧
    (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size).toNat = ((inp c ms sg ix pid hl).acct i).data.size := by
  have q := slotp_nat S hl i
  exact ⟨(S.facts i.val (Nat.lt_of_lt_of_le i.isLt hl) i.isLt).dataSpan, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]⟩
theorem At.bytes : ∀ k, k < (UInt64.ofNat ((inp c ms sg ix pid hl).acct i).data.size).toNat →
    byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = t.mem (dataPtr (slotp S i) + UInt64.ofNat k) :=
  fun k hk => (h.data i k ((h.span i).2 ▸ hk)).symm
theorem rd_8 (fit : o.toNat + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU8 (dataPtr (slotp S i)) o t = .ok (byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u8_of_mem (h.bytes i) ((h.span i).2.symm ▸ fit)).symm
theorem rd_32 (fit : o.toNat + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU32 (dataPtr (slotp S i)) o t = .ok (byteArrayReadU32 (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u32_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
theorem rd_64 (fit : o.toNat + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    loadU64 (dataPtr (slotp S i)) o t = .ok (byteArrayReadU64 (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat) t :=
  congrArg (SvmStep.ok · t) (rb_u64_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
theorem key_field (fit : o.toNat + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    readPubkey t (dataPtr (slotp S i) + o) = byteArrayReadPubkey (dat ((inp c ms sg ix pid hl).acct i).data i ws) o.toNat :=
  (rb_pubkey_of_mem (h.bytes i) (h.span i).1 ((h.span i).2.symm ▸ fit)).symm
end Data

theorem rd_keyEq {p q : Ptr} {a b : Pubkey} (hp : readPubkey t p = a) (hq : readPubkey t q = b) :
    pubkeyEq p q t = .ok (decide (a = b)) t := (pubkeyEq_ok_iff ..).mpr ⟨by rw [hp, hq], rfl⟩

/-! ### Stores and the clock -/

theorem memReadBytes_len (m : Ptr → UInt8) (p : Ptr) (n : Nat) : (memReadBytes m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [memReadBytes, List.length_cons, ih]
theorem memReadBytes_at (m : Ptr → UInt8) (p : Ptr) {i n : Nat} (hi : i < n) :
    (memReadBytes m p n)[i]? = some (m (p + UInt64.ofNat i)) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [memReadBytes]
    | succ i =>
      rw [memReadBytes, List.getElem?_cons_succ, ih _ (by omega), u64_add_assoc, UInt64.ofNat_add, UInt64.add_comm 1]
      rfl

theorem lam_hit {l v : UInt64} {i : Fin n} : lam l i (⟨i, LAM, u64ToLeBytes v⟩ :: ws) = v := by
  rw [lam, ite_eq_left ⟨rfl, rfl⟩]
  let z : ByteArray := ⟨(List.replicate 8 0).toArray⟩
  refine (byteArrayReadU64_eq_of_bytes (b := patch z 0 (u64ToLeBytes v)) fun x hx => ?_).trans (Contract.byteArrayReadU64_patch_u64 (by decide))
  rw [patch_byte (show 0 + x < 8 by omega)]
  match x, hx with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem lam_miss {l : UInt64} {i : Fin n} {w : Wr n} (ne : ¬ (w.i = i ∧ w.off = LAM)) : lam l i (w :: ws) = lam l i ws := by
  rw [lam, ite_eq_right ne]
/-- Where the balances are: apart from all data and from each other. -/
theorem balance_nat (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) : (slotp S i + ABI.accLamportsOffset).toNat = (slotp S i).toNat + 72 :=
  u64_add_toNat_noWrap (by have := (slotp_nat S hl i).2.1; change _ + 72 < _; omega)
theorem balance_apart (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i j : Fin n) :
    (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size ≤ (slotp S j).toNat + 72 ∨ (slotp S j).toNat + 80 ≤ (slotp S i).toNat + 88 := by
  by_cases e : i = j
  · subst e; omega
  · have dis := apart S (i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩) (j := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩) (fun x => e (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
    change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
        (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
    omega
theorem balances_apart (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) {i j : Fin n} (e : ¬ i = j) :
    (slotp S i).toNat + 88 ≤ (slotp S j).toNat ∨ (slotp S j).toNat + 88 ≤ (slotp S i).toNat := by
  have dis := apart S (i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩) (j := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩) (fun x => e (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
  change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
    (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
  omega
theorem Mem.store {lo : UInt64} (low : lo.toNat ≤ ACC_MEM_LO.toNat) (h : Mem S hl lo ws t) (i : Fin n) (o : UInt64) {bytes : List UInt8} {t' : SvmState}
    (fit : o.toNat + bytes.length ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (frame : ∀ a : UInt64, lo.toNat ≤ a.toNat → ¬ inSpanNat (dataPtr (slotp S i) + o) bytes.length a → t'.mem a = t.mem a)
    (written : memReadBytes t'.mem (dataPtr (slotp S i) + o) bytes.length = bytes)
    : Mem S hl lo (⟨i, o.toNat, bytes⟩ :: ws) t' := by
  have li := Nat.lt_of_lt_of_le i.isLt hl
  obtain ⟨loi, hii, di⟩ := slotp_nat S hl i
  have li' : ACC_MEM_LO.toNat ≤ (slotp S i).toNat := slot_lo S li (S.full _ i.isLt)
  have e : (dataPtr (slotp S i) + o).toNat = (slotp S i).toNat + 88 + o.toNat := by
    rw [u64_add_toNat_noWrap (by omega)]; omega
  refine ⟨fun a la na => ?_, fun j k hk => ?_, fun j => ?_⟩
  · refine (frame a la fun q => na ⟨i.val, li, i.isLt, .inl ?_⟩).trans (h.keep a la na)
    obtain ⟨q1, q2⟩ := q
    change (dataPtr (slotp S i)).toNat ≤ _ ∧ _ < (dataPtr (slotp S i)).toNat + ((inp c ms sg ix pid hl).acct i).data.size
    omega
  · have lj := Nat.lt_of_lt_of_le j.isLt hl
    obtain ⟨loj, hij, dj⟩ := slotp_nat S hl j
    have lj' : ACC_MEM_LO.toNat ≤ (slotp S j).toNat := slot_lo S lj (S.full _ j.isLt)
    have ea : (dataPtr (slotp S j) + UInt64.ofNat k).toNat = (slotp S j).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
    by_cases ne : i = j
    · subst ne
      rw [dat, ite_eq_left rfl]
      dsimp only
      rw [patch_byte (by simpa using hk)]
      have old := h.data i k hk
      rw [byteArrayRead, dite_eq_left (by simpa using hk)] at old
      by_cases ins : o.toNat ≤ k ∧ k < o.toNat + bytes.length
      · have w := memReadBytes_at t'.mem (dataPtr (slotp S i) + o) (i := k - o.toNat) (n := bytes.length) (by omega)
        rw [written] at w
        rw [ite_eq_left ins.1, w, Option.getD_some, u64_add_assoc]
        congr 2
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        omega
      · refine (frame _ (by omega) fun q => ins ?_).trans (old.trans ?_)
        · obtain ⟨q1, q2⟩ := q; omega
        · split
          · rw [List.getElem?_eq_none (by omega)]; rfl
          · rfl
    · rw [dat, ite_eq_right ne]
      refine (frame _ (by omega) fun q => ?_).trans (h.data j k hk)
      obtain ⟨q1, q2⟩ := q
      have dis := apart S (i := ⟨i.val, li⟩) (j := ⟨j.val, lj⟩) (fun x => ne (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
      change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
        (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
      omega
  · have far := balance_apart S hl i j
    have e72 : (slotp S j + ABI.accLamportsOffset).toNat = (slotp S j).toNat + 72 := balance_nat S hl j
    have ne : ¬ ((⟨i, o.toNat, bytes⟩ : Wr n).i = j ∧ o.toNat = LAM) := fun x => absurd x.2 (Nat.ne_of_lt o.toNat_lt)
    rw [lam_miss ne, ← h.lam j]
    refine readU64_eq_of_mem_agree (by have := (slotp_nat S hl j).2.1; omega) fun a ha => frame a ?_ fun q => ?_
    · have : _ ≤ (slotp S j).toNat := slot_lo S (Nat.lt_of_lt_of_le j.isLt hl) (S.full _ j.isLt); have := ha.1; omega
    · obtain ⟨q1, q2⟩ := q; obtain ⟨a1, a2⟩ := ha; omega
/-- A new balance. -/
theorem Mem.pay {lo : UInt64} (h : Mem S hl lo ws t) (i : Fin n) (v : UInt64) :
    Mem S hl lo (⟨i, LAM, u64ToLeBytes v⟩ :: ws) (t.writeU64 (slotp S i + ABI.accLamportsOffset) v) := by
  have li := Nat.lt_of_lt_of_le i.isLt hl
  have b := (slotp_nat S hl i).2.1
  have e := balance_nat S hl i
  have out (a : UInt64) (na : ¬ inSpanNat (slotp S i + ABI.accLamportsOffset) 8 a) := mem_writeU64_outside_span t _ a v (by omega) na
  refine ⟨fun a la na => ?_, fun j k hk => ?_, fun j => ?_⟩
  · refine (out a fun q => na ⟨i.val, li, i.isLt, .inr ?_⟩).trans (h.keep a la na)
    obtain ⟨q1, q2⟩ := q
    change (slotp S i).toNat + 72 ≤ _ ∧ _ < (slotp S i).toNat + 80
    omega
  · obtain ⟨_, bj, dj⟩ := slotp_nat S hl j
    have ea : (dataPtr (slotp S j) + UInt64.ofNat k).toNat = (slotp S j).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
    have far := balance_apart S hl j i
    rw [out _ fun q => by obtain ⟨q1, q2⟩ := q; omega, h.data j k hk]
    rw [dat]; split
    · dsimp only; rw [patch_byte (by simpa using hk), ite_eq_right (by unfold LAM; omega), byteArrayRead, dite_eq_left (by simpa using hk)]
    · rfl
  · by_cases ij : i = j
    · subst ij
      rw [lam_hit, readU64_writeU64_same']
    · have far := balances_apart S hl ij
      have ej := balance_nat S hl j
      rw [lam_miss fun x => ij x.1, ← h.lam j]
      refine readU64_eq_of_mem_agree (by have := (slotp_nat S hl j).2.1; omega) fun a ha => out a fun q => ?_
      obtain ⟨q1, q2⟩ := q; obtain ⟨a1, a2⟩ := ha; omega
theorem At.store (h : At S H hl ws room t) (i : Fin n) (o : UInt64) {bytes : List UInt8} {t' : SvmState}
    (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (fit : o.toNat + bytes.length ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (frame : ∀ a, ¬ inSpanNat (dataPtr (slotp S i) + o) bytes.length a → t'.mem a = t.mem a)
    (written : memReadBytes t'.mem (dataPtr (slotp S i) + o) bytes.length = bytes)
    (env : Kept t t') (slot : t'.slot = t.slot) (sp : t'.stackSp = t.stackSp) : At S H hl (⟨i, o.toNat, bytes⟩ :: ws) room t' :=
  ⟨h.toMem.store (by decide) i o fit (fun a _ => frame a) written, h.env.trans env, slot.trans h.slot, sp ▸ h.sp, fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨wr, .inr ⟨own, fit⟩⟩
    · exact h.ok w hw⟩

theorem span_write (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) (o : UInt64) (w : Nat)
    (fit : o.toNat + w ≤ ((inp c ms sg ix pid hl).acct i).data.size) : (dataPtr (slotp S i) + o).toNat + w ≤ 2 ^ 64 := by
  obtain ⟨_, b, d⟩ := slotp_nat S hl i
  rw [u64_add_toNat_noWrap (by omega)]; omega

/-- Of the live stack, only the `len` bytes from `a` on changed. -/
def Moved (a len : Nat) (t t' : SvmState) : Prop := t'.stackSp.toNat ≤ t.stackSp.toNat ∧
  ∀ x : UInt64, t.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → ¬ (a ≤ x.toNat ∧ x.toNat < a + len) → t'.mem x = t.mem x

/-- `m` runs without error, returns `v` and leads to a state with writes `ws'`. -/
def Eff {α : Type} (S : Prefix n c ms sg ix pid) (H : VerifyCpiHandler) (hl : n ≤ ms.length) (m : SolanaM α) (t : SvmState) (v : α)
    (ws' : List (Wr n)) (room' : Nat) : Prop := ∃ t', m t = .ok v t' ∧ At S H hl ws' room' t' ∧ Moved 0 0 t t'

/-- A store into account data leaves the stack alone. -/
theorem moved_store (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) (o : UInt64) {w : Nat} {t t' : SvmState}
    (fit : o.toNat + w ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (frame : ∀ a, ¬ inSpanNat (dataPtr (slotp S i) + o) w a → t'.mem a = t.mem a) (sp : t'.stackSp = t.stackSp) : Moved 0 0 t t' := by
  obtain ⟨lo, b, d⟩ := slotp_nat S hl i
  refine ⟨by rw [sp]; exact Nat.le_refl _, fun x _ hx _ => frame x fun q => ?_⟩
  have q := q.1
  rw [u64_add_toNat_noWrap (by omega)] at q
  omega

section Stores
variable (h : At S H hl ws room t) (i : Fin n) (o : UInt64)
  (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
include h wr own
theorem storing {α : Type} {m : SolanaM α} {v : α} {bytes : List UInt8} {t' : SvmState} (fit : o.toNat + bytes.length ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (run : m t = .ok v t') (frame : ∀ a, ¬ inSpanNat (dataPtr (slotp S i) + o) bytes.length a → t'.mem a = t.mem a)
    (written : memReadBytes t'.mem (dataPtr (slotp S i) + o) bytes.length = bytes)
    (env : Kept t t') (slot : t'.slot = t.slot) (sp : t'.stackSp = t.stackSp) : Eff S H hl m t v (⟨i, o.toNat, bytes⟩ :: ws) room :=
  ⟨t', run, h.store i o wr own fit frame written env slot sp, moved_store S hl i o fit frame sp⟩
theorem st_8 (v : UInt8) (fit : o.toNat + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S H hl (storeU8 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, [v]⟩ :: ws) room := by
  refine storing h i o wr own fit rfl (fun a na => ?_) ?_ ⟨_, _, _, rfl⟩ rfl rfl
  · have : a ≠ dataPtr (slotp S i) + o := fun e => na (e ▸ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
    simp [SvmState.writeU8, this]
  · simp [memReadBytes, SvmState.writeU8]
theorem st_32 (v : UInt32) (fit : o.toNat + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S H hl (storeU32 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, u32ToLeBytes v⟩ :: ws) room := by
  have sp := span_write S hl i o 4 fit
  refine storing h i o wr own fit rfl (fun a na => ?_) ?_ ⟨_, _, _, rfl⟩ rfl rfl
  · exact SymExec.mem_writeU32_of_not_wspan t v (fun x => na ((SymExec.WSpan.iff_inSpanNat sp).mp x))
  · exact (memReadBytes_4_eq_u32ToLeBytes ..).trans (congrArg u32ToLeBytes (readU32_writeU32_same ..))
theorem st_64 (v : UInt64) (fit : o.toNat + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S H hl (storeU64 (dataPtr (slotp S i)) o v) t () (⟨i, o.toNat, u64ToLeBytes v⟩ :: ws) room := by
  have sp := span_write S hl i o 8 fit
  refine storing h i o wr own fit rfl (fun a na => ?_) ?_ ⟨_, _, _, rfl⟩ rfl rfl
  · exact mem_writeU64_outside_span t _ a v sp na
  · exact (memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg u64ToLeBytes (readU64_writeU64_same' ..))
end Stores
/-- `setLamports`. -/
theorem raw_pay (h : At S H hl ws room t) (i : Fin n) {p q : UInt64} (hp : p = slotp S i + q) (hq : q.toNat = 72)
    (wr : (inp c ms sg ix pid hl).writable i = true) (v : UInt64) : Eff S H hl (rawStoreU64 p v) t () (⟨i, LAM, u64ToLeBytes v⟩ :: ws) room := by
  obtain rfl : q = ABI.accLamportsOffset := UInt64.toNat_inj.mp hq
  subst hp
  have b := slotp_nat S hl i
  refine ⟨_, rfl, ⟨h.toMem.pay i v, h.env.trans ⟨_, _, _, rfl⟩, h.slot, h.sp, fun w hw => ?_⟩, Nat.le_refl _, fun x _ hx _ => ?_⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨wr, .inl rfl⟩
    · exact h.ok w hw
  · refine mem_writeU64_outside_span t _ x v (by have := balance_nat S hl i; omega) fun q => ?_
    have := balance_nat S hl i; obtain ⟨q1, q2⟩ := q; omega

/-- Stack work: memory above the stack is unchanged. -/
theorem At.stack {t' : SvmState} (h : At S H hl ws room t) {room' : Nat} (mem : MemStackOr t t' (fun _ => False))
    (env : Kept t t') (slot : t'.slot = t.slot) (sp : room' ≤ t'.stackSp.toNat ∧ t'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ t'.stackSp.toNat % 8 = 0) :
    At S H hl ws room' t' := by
  have up : ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → t'.mem a = t.mem a := fun a la =>
    mem a (by unfold stackOrRegion; simp only [or_false]; omega)
  refine ⟨⟨fun a la na => (up a la).trans (h.keep a la na), fun i k hk => (up _ ?_).trans (h.data i k hk), fun i => ?_⟩, h.env.trans env, slot.trans h.slot, sp, h.ok⟩
  rotate_left
  · refine (readU64_eq_of_mem_agree (by have := (slotp_nat S hl i).2.1; have := balance_nat S hl i; omega) fun a ha => up a ?_).trans (h.lam i)
    have := (slotp_nat S hl i).1; have := balance_nat S hl i; have := ha.1; omega
  obtain ⟨lo, hi, d⟩ := slotp_nat S hl i
  rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega

/-- The clock read that every program writes out by hand; only the error code differs. -/
def clockWith (E : UInt64 → UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) (E rc)
  loadU64 buf 0

theorem bind_mono {α β : Type} {m : SolanaM α} {f g : α → SolanaM β} {s t : SvmState} {v : β}
    (k : ∀ a s, f a s = .ok v t → g a s = .ok v t) (h : (m >>= f) s = .ok v t) : (m >>= g) s = .ok v t := by
  change (match m s with | .ok a s => f a s | .err e s => .err e s) = _ at h
  change (match m s with | .ok a s => g a s | .err e s => .err e s) = _
  cases e : m s with
  | ok a s => rw [e] at h; exact k a s h
  | err => rw [e] at h; exact h

theorem clockWith_ok {E : UInt64 → UInt64} {s t : SvmState} {v : UInt64} (h : getClockSlot s = .ok v t) : clockWith E s = .ok v t :=
  bind_mono (fun _ _ => bind_mono fun rc _ h => by
    cases e : (rc == 0) with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; exact (congrArg (fun p => rawLoadU64 p _) (u64_add_0 _)).trans h) h

/-- The clock is written into a stack buffer. -/
theorem clock_run {b : UInt64} (nz : b ≠ 0) (al : b.toNat % 8 = 0) (top : b.toNat + 40 ≤ STACK_MEM_HI.toNat) :
    ∃ t', sysGetClock b t = .ok 0 t' ∧ Kept t t' ∧ t'.slot = t.slot ∧ t'.stackSp = t.stackSp ∧
      (∀ x, ¬ (b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + 40) → t'.mem x = t.mem x) ∧
      t'.readU64 b = t.slot ∧ t'.readU64 (b + 8) = t.epochStartTimestamp ∧ t'.readU64 (b + 16) = t.epoch ∧
      t'.readU64 (b + 24) = t.leaderScheduleEpoch ∧ t'.readU64 (b + 32) = t.unixTimestamp := by
  have hi : STACK_MEM_HI.toNat < 2 ^ 60 := by decide
  have lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨t', run, w⟩ := (sysGetClock_spec b t).2 nz (by omega) al
  have run' := run
  unfold sysGetClock at run'
  rw [ite_eq_right (by simpa using nz), ite_eq_right (by simp; omega)] at run'
  injection run' with _ e
  subst e
  have n (k : UInt64) (hk : k.toNat ≤ 32) : (b + k).toNat = b.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have n8 := n 8 (by decide); have n16 := n 16 (by decide); have n24 := n 24 (by decide); have n32 := n 32 (by decide)
  rw [show (8 : UInt64).toNat = 8 from rfl] at n8
  rw [show (16 : UInt64).toNat = 16 from rfl] at n16
  rw [show (24 : UInt64).toNat = 24 from rfl] at n24
  rw [show (32 : UInt64).toNat = 32 from rfl] at n32
  refine ⟨_, run, ⟨_, _, _, rfl⟩, rfl, rfl, fun x hx => ?_, w⟩
  have off {u : SvmState} {q v : UInt64} (f : q.toNat + 8 ≤ 2 ^ 64) (o : ¬ (q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8)) : (u.writeU64 q v).mem x = u.mem x :=
    mem_writeU64_outside_span u _ x v f o
  rw [off (by omega) (by omega), off (by omega) (by omega), off (by omega) (by omega), off (by omega) (by omega), off (by omega) (by omega)]

theorem ef_getClock (h : At S H hl ws room t) (r : 41 ≤ room) : Eff S H hl getClockSlot t c.slot ws (room - 40) := by
  obtain ⟨r1, r2, r3⟩ := h.sp
  have e : (t.stackSp - 40).toNat = t.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by change 40 ≤ _; omega)]; rfl
  let u : SvmState := { t with stackSp := t.stackSp - 40 }
  obtain ⟨t', run, env, slot, sp, frame, v, _⟩ := clock_run (t := u) (b := t.stackSp - 40)
    (fun z => by have := congrArg UInt64.toNat z; rw [e] at this; change _ = 0 at this; omega) (by omega) (by omega)
  have sp' : t'.stackSp.toNat = t.stackSp.toNat - 40 := (congrArg UInt64.toNat sp).trans e
  refine ⟨t', ?_, h.stack (fun a na => frame a fun q => na (.inl (by omega))) (.trans ⟨_, _, _, rfl⟩ env) slot (by omega),
    by omega, fun x lo _ _ => frame x (by omega)⟩
  refine (CheckedDispatch.bind_ok (m := sysGetClock (t.stackSp - 40)) run).trans ?_
  exact congrArg (SvmStep.ok · t') (v.trans h.slot)
theorem ef_clock (E : UInt64 → UInt64) (h : At S H hl ws room t) (r : 41 ≤ room) : Eff S H hl (clockWith E) t c.slot ws (room - 40) := by
  obtain ⟨t', r, h'⟩ := ef_getClock h r
  exact ⟨t', clockWith_ok r, h'⟩

/-- Logs touch no memory. -/
theorem ef_log64 (h : At S H hl ws room t) (a b d e f : UInt64) : Eff S H hl (log64 a b d e f) t () ws room :=
  ⟨_, rfl, ⟨⟨h.keep, h.data, h.lam⟩, h.env.trans ⟨_, _, _, rfl⟩, h.slot, h.sp, h.ok⟩, Nat.le_refl _, fun _ _ _ _ => rfl⟩

/-! ### Header words, block copies, the stack -/

section KeyWords
variable (h : At S H hl ws room t) (i : Fin n) {p q : UInt64} (hp : p = slotp S i + q)
include h hp
theorem key_w0 (hk : q.toNat = 8) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w0 t := by
  obtain rfl : q = 8 := UInt64.toNat_inj.mp hk
  subst hp; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w0 (key_account h i))
theorem key_w1 (hk : q.toNat = 16) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w1 t := by
  obtain rfl : q = 8 + 8 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w1 (key_account h i))
theorem key_w2 (hk : q.toNat = 24) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w2 t := by
  obtain rfl : q = 8 + 16 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w2 (key_account h i))
theorem key_w3 (hk : q.toNat = 32) : rawLoadU64 p t = .ok ((inp c ms sg ix pid hl).key i).w3 t := by
  obtain rfl : q = 8 + 24 := UInt64.toNat_inj.mp hk
  subst hp; rw [← u64_add_assoc]; exact congrArg (SvmStep.ok · t) (congrArg Pubkey.w3 (key_account h i))
end KeyWords

/-! Copying a key: where it may come from. `High q`: from an account, the instruction or the program id, so not from the stack.
`Away S hl i k q`: it does not overlap the 32 bytes at offset `k` in the data of account `i`. -/
def High (q : Ptr) : Prop := STACK_MEM_HI.toNat ≤ q.toNat ∧ q.toNat + 32 ≤ 2 ^ 64
def Away (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) (k : Nat) (q : Ptr) : Prop :=
  k + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size → (slotp S i).toNat + 88 + k + 32 ≤ q.toNat ∨ q.toNat + 32 ≤ (slotp S i).toNat + 88 + k

theorem high_slot (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (o : Ptr) {q : Ptr} {k' : Nat} (hk : o.toNat = k') (j : Fin n) (hp : q = slotp S j + o) (l : k' + 32 ≤ 88) : High q := by
  obtain ⟨a, b, _⟩ := slotp_nat S hl j
  have e : q.toNat = (slotp S j).toNat + k' := by rw [hp, u64_add_toNat_noWrap (by omega), hk]
  exact ⟨by omega, by omega⟩
section Sources
variable (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (o : Ptr) {q : Ptr} {k' : Nat} (hk : o.toNat = k')
include hk
theorem high_data (j : Fin n) (hp : q = dataPtr (slotp S j) + o) (l : k' + 32 ≤ ((inp c ms sg ix pid hl).acct j).data.size) : High q := by
  obtain ⟨a, b, d⟩ := slotp_nat S hl j
  have e : q.toNat = (slotp S j).toNat + 88 + k' := by rw [hp, u64_add_toNat_noWrap (by omega), hk, d]
  exact ⟨by omega, by omega⟩
theorem away_slot (i j : Fin n) (k : Nat) (hp : q = slotp S j + o) (l : k' + 32 ≤ 88) : Away S hl i k q := fun fit => by
  obtain ⟨a, b, _⟩ := slotp_nat S hl j
  have e : q.toNat = (slotp S j).toNat + k' := by rw [hp, u64_add_toNat_noWrap (by omega), hk]
  by_cases ij : i = j
  · subst ij; omega
  · have dis := apart S (i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩) (j := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩) (fun x => ij (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
    change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
      (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
    omega
theorem away_data (i j : Fin n) (k : Nat) (hp : q = dataPtr (slotp S j) + o) (l : k' + 32 ≤ ((inp c ms sg ix pid hl).acct j).data.size)
    (off : i ≠ j ∨ k + 32 ≤ k' ∨ k' + 32 ≤ k) : Away S hl i k q := fun fit => by
  obtain ⟨a, b, d⟩ := slotp_nat S hl j
  have e : q.toNat = (slotp S j).toNat + 88 + k' := by rw [hp, u64_add_toNat_noWrap (by omega), hk, d]
  by_cases ij : i = j
  · subst ij; have := off.resolve_left (fun x => x rfl); omega
  · have dis := apart S (i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩) (j := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩) (fun x => ij (Fin.ext (Fin.mk.inj x))) (S.full _ i.isLt) (S.full _ j.isLt)
    change (slotp S i).toNat + 88 + ((inp c ms sg ix pid hl).acct i).data.size + 10240 ≤ (slotp S j).toNat ∨
      (slotp S j).toNat + 88 + ((inp c ms sg ix pid hl).acct j).data.size + 10240 ≤ (slotp S i).toNat at dis
    omega
omit hk in
theorem after_all (i : Fin n) (hq : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ≤ q.toNat) (k : Nat) : Away S hl i k q := fun fit => by
  obtain ⟨a, b, d⟩ := slotp_nat S hl i
  refine .inl (Nat.le_of_not_lt fun lt => ?_)
  have e : (dataPtr (slotp S i) + UInt64.ofNat (k + 31)).toNat = (slotp S i).toNat + 88 + (k + 31) := by rw [u64_add_ofNat_toNat_noWrap (by omega), d]
  exact after_notData S (a := dataPtr (slotp S i) + UInt64.ofNat (k + 31)) (by omega)
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl, i.isLt, .inl ⟨by change (dataPtr (slotp S i)).toNat ≤ _; omega, by change _ < (dataPtr (slotp S i)).toNat + ((inp c ms sg ix pid hl).acct i).data.size; omega⟩⟩
theorem ix_at (hp : q = afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + o) (l : k' + 32 ≤ ix.size) : High q ∧ (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ≤ q.toNat := by
  obtain ⟨a, b⟩ := after_nat S
  have e : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat = _ + 8 := u64_add_toNat_noWrap (b := 8) (show (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 < _ by omega)
  have : q.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 + k' := by rw [hp, u64_add_toNat_noWrap (by omega), hk, e]
  exact ⟨⟨by omega, by omega⟩, by omega⟩
end Sources
theorem prog_at (S : Prefix n c ms sg ix pid) : High S.slots.progIdPtr ∧ (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ≤ S.slots.progIdPtr.toNat := by
  have a := after_nat S
  have p := ixp_nat S
  have e : S.slots.progIdPtr.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + (8 + ix.size) := by
    change ((ixs S).ptr + UInt64.ofNat ix.size).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- Copying a key into account data. -/
theorem raw_copy (h : At S H hl ws room t) (i : Fin n) {p q o : UInt64} {k : Nat} {v : Pubkey} (hp : p = dataPtr (slotp S i) + o) (hk : o.toNat = k)
    (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (fit : k + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size) (hv : readPubkey t q = v) (hq : q.toNat + 32 ≤ 2 ^ 64) (dis : Away S hl i k q) :
    Eff S H hl (pubkeyCopy p q) t () (⟨i, k, pubkeyToBytes v⟩ :: ws) room := by
  subst hp hk hv
  obtain ⟨loi, hii, di⟩ := slotp_nat S hl i
  have sp := span_write S hl i o 32 fit
  have e : (dataPtr (slotp S i) + o).toNat = (slotp S i).toNat + 88 + o.toNat := by rw [u64_add_toNat_noWrap (by omega)]; omega
  refine storing h i o wr own fit ((pubkeyCopy_ok_iff _ _ t _ ?_ sp hq).mpr rfl) (fun a na => ?_) ?_ ⟨_, _, _, rfl⟩ rfl rfl
  · unfold spansDisjoint
    rw [show (32 : UInt64).toNat = 32 from rfl, e]
    exact dis fit
  · exact mem_writePubkey_outside_span t _ a _ sp na
  · exact (memReadBytes_32_eq_pubkeyToBytes _ _).trans (congrArg pubkeyToBytes (readPubkey_writePubkey_same t _ _ sp))

theorem kept_zero (p r count : UInt64) {t t' : SvmState} {v : Unit} (h : CPI.zeroWords p r count t = .ok v t') : Kept t t' := by
  induction r, count using CPI.zeroWords.induct generalizing t with
  | case1 r count z => rw [CPI.zeroWords, dite_eq_left z] at h; cases h; exact ⟨_, _, _, rfl⟩
  | case2 r count z ih => rw [CPI.zeroWords, dite_eq_right z] at h; exact .trans ⟨_, _, _, rfl⟩ (ih h)

theorem raw_zero (h : At S H hl ws room t) (i : Fin n) {p q r count : UInt64} {k m : Nat} (hp : p + r = dataPtr (slotp S i) + q)
    (hk : q.toNat = k) (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
    (nw : p.toNat + r.toNat + count.toNat * 8 < 2 ^ 64) (hm : count.toNat * 8 = m)
    (fit : k + m ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S H hl (CPI.zeroWords p r count) t () (⟨i, k, List.replicate m 0⟩ :: ws) room := by
  subst hk hm
  obtain ⟨u, t', x, _⟩ := TxForward.fwd_zeroWords p r count t nw
  obtain ⟨sp, zero, same⟩ := CPI.zeroWords_exact p r count t t' nw x.run
  have e : (p + r).toNat = p.toNat + r.toNat := u64_add_toNat_noWrap (by omega)
  refine storing h i q wr own (by rw [List.length_replicate]; exact fit) x.run (fun a na => ?_) ?_ (kept_zero p r count x.run) x.slotEq sp
  · rw [List.length_replicate, ← hp] at na
    refine same a ?_
    unfold inSpanNat at na
    omega
  · rw [List.length_replicate, ← hp]
    apply List.ext_getElem?
    intro b
    by_cases hb : b < count.toNat * 8
    · rw [memReadBytes_at _ _ hb, List.getElem?_replicate, ite_eq_left hb]
      have : (p + r + UInt64.ofNat b).toNat = p.toNat + r.toNat + b := by rw [u64_add_ofNat_toNat_noWrap (by omega), e]
      rw [zero _ (by omega) (by omega)]
    · rw [List.getElem?_eq_none (by rw [memReadBytes_len]; omega), List.getElem?_eq_none (by rw [List.length_replicate]; omega)]

theorem no_wrap (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) {r w : UInt64} (l : r.toNat + w.toNat * 8 ≤ 10240) :
    (dataPtr (slotp S i)).toNat + r.toNat + w.toNat * 8 < 2 ^ 64 := by
  obtain ⟨_, b, d⟩ := slotp_nat S hl i
  omega

/-- A live stack buffer of `size` bytes at `p`. -/
def Buf (t : SvmState) (p : Ptr) (size : Nat) : Prop := t.stackSp.toNat ≤ p.toNat ∧ p.toNat + size ≤ STACK_MEM_HI.toNat ∧ p.toNat % 8 = 0 ∧ p ≠ 0
/-- What was stored in it at offset `o`. -/
def Cell (t : SvmState) (p : Ptr) (o : Nat) (bytes : List UInt8) : Prop := memReadBytes t.mem (p + UInt64.ofNat o) bytes.length = bytes

theorem Buf.keep {t' : SvmState} {p : Ptr} {size a l : Nat} (b : Buf t p size) (m : Moved a l t t') : Buf t' p size := ⟨Nat.le_trans m.1 b.1, b.2⟩
theorem Buf.nat {p : Ptr} {size o : Nat} (b : Buf t p size) (l : o ≤ size) : (p + UInt64.ofNat o).toNat = p.toNat + o ∧ p.toNat + size < 2 ^ 60 := by
  have hi : STACK_MEM_HI.toNat < 2 ^ 60 := by decide
  have := b.2.1
  exact ⟨u64_add_ofNat_toNat_noWrap (by omega), by omega⟩
theorem bytes_same {m m' : Ptr → UInt8} {p : Ptr} {n : Nat} (h : ∀ k, k < n → m' (p + UInt64.ofNat k) = m (p + UInt64.ofNat k)) : memReadBytes m' p n = memReadBytes m p n := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [memReadBytes_at _ _ hk, memReadBytes_at _ _ hk, h k hk]
  · rw [List.getElem?_eq_none (by rw [memReadBytes_len]; omega), List.getElem?_eq_none (by rw [memReadBytes_len]; omega)]
theorem Cell.keep {t' : SvmState} {p : Ptr} {size o a l : Nat} {bytes : List UInt8} (x : Cell t p o bytes) (b : Buf t p size) (m : Moved a l t t')
    (fit : o + bytes.length ≤ size) (off : p.toNat + o + bytes.length ≤ a ∨ a + l ≤ p.toNat + o ∨ l = 0) : Cell t' p o bytes := by
  refine (bytes_same fun k hk => ?_).trans x
  obtain ⟨e, w⟩ := b.nat (o := o) (by omega)
  have ek : (p + UInt64.ofNat o + UInt64.ofNat k).toNat = p.toNat + o + k := by rw [u64_add_ofNat_toNat_noWrap (by omega), e]
  have := b.1
  have := b.2.1
  exact m.2 _ (by omega) (by omega) (by omega)
/-- A store at another place of the same buffer. -/
theorem Cell.beside {t' : SvmState} {p : Ptr} {size o k l : Nat} {bytes : List UInt8} (x : Cell t p o bytes) (b : Buf t p size) (m : Moved (p.toNat + k) l t t')
    (fit : o + bytes.length ≤ size) (off : o + bytes.length ≤ k ∨ k + l ≤ o) : Cell t' p o bytes := x.keep b m fit (by omega)
/-- A store into a lower buffer, and into a higher one. -/
theorem Cell.above {t' : SvmState} {p q : Ptr} {size o k l s : Nat} {bytes : List UInt8} (x : Cell t p o bytes) (b : Buf t p size) (m : Moved (q.toNat + k) l t t')
    (fit : o + bytes.length ≤ size) (lt : q.toNat + s ≤ p.toNat) (kl : k + l ≤ s) : Cell t' p o bytes := x.keep b m fit (by omega)
theorem Cell.below {t' : SvmState} {p q : Ptr} {size o k l : Nat} {bytes : List UInt8} (x : Cell t p o bytes) (b : Buf t p size) (m : Moved (q.toNat + k) l t t')
    (fit : o + bytes.length ≤ size) (lt : p.toNat + size ≤ q.toNat) : Cell t' p o bytes := x.keep b m fit (by omega)
theorem Cell.quiet {t' : SvmState} {p : Ptr} {size o : Nat} {bytes : List UInt8} (x : Cell t p o bytes) (b : Buf t p size) (m : Moved 0 0 t t')
    (fit : o + bytes.length ≤ size) : Cell t' p o bytes := x.keep b m fit (.inr (.inr rfl))
/-- A new buffer lies below the older ones. -/
theorem newer {p q : Ptr} {s size : Nat} (e : p.toNat + s = t.stackSp.toNat) (b : Buf t q size) : p.toNat + s ≤ q.toNat := Nat.le_trans (Nat.le_of_eq e) b.1
theorem at_off {p q o : Ptr} {k : Nat} (hp : q = p + o) (hk : o.toNat = k) : q = p + UInt64.ofNat k := by rw [hp, ← hk, UInt64.ofNat_toNat]
theorem cell_64 {p q o : Ptr} {k : Nat} {v : UInt64} (x : Cell t p k (u64ToLeBytes v)) (hp : q = p + o) (hk : o.toNat = k) : rawLoadU64 q t = .ok v t := by
  rw [at_off hp hk]
  exact congrArg (SvmStep.ok · t) (u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes ..).symm.trans x))
theorem cell_32 {p q o : Ptr} {k : Nat} {v : UInt32} (x : Cell t p k (u32ToLeBytes v)) (hp : q = p + o) (hk : o.toNat = k) : rawLoadU32 q t = .ok v t := by
  rw [at_off hp hk]
  exact congrArg (SvmStep.ok · t) (u32ToLeBytes_injective ((memReadBytes_4_eq_u32ToLeBytes ..).symm.trans x))
theorem cell_8 {p q o : Ptr} {k : Nat} {v : UInt8} (x : Cell t p k [v]) (hp : q = p + o) (hk : o.toNat = k) : rawLoadU8 q t = .ok v t := by
  rw [at_off hp hk]
  exact congrArg (SvmStep.ok · t) (List.cons.inj x).1
theorem cell_key {p q o : Ptr} {k : Nat} {v : Pubkey} (x : Cell t p k (pubkeyToBytes v)) (hp : q = p + o) (hk : o.toNat = k) : readPubkey t q = v := by
  rw [at_off hp hk]
  exact pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes ..).symm.trans x)

/-- A stack buffer. -/
theorem alloc (h : At S H hl ws room t) {sz : UInt64} {s : Nat} (al : ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = s)
    (r : s + 1 ≤ room) (m8 : s % 8 = 0) :
    ∃ p t', stackAlloc sz t = .ok p t' ∧ At S H hl ws (room - s) t' ∧ Stk t' p s [] ∧ Buf t' p s ∧ Moved 0 0 t t' ∧ p.toNat + s = t.stackSp.toNat := by
  obtain ⟨r1, r2, r3⟩ := h.sp
  have e : (t.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8)).toNat = t.stackSp.toNat - s := by
    rw [u64_sub_toNat_noWrap (by omega), al]
  refine ⟨_, _, rfl, h.stack (fun a _ => rfl) ⟨_, _, _, rfl⟩ rfl (by rw [e]; omega), ⟨by rw [e]; omega, rfl, nofun⟩,
    ⟨Nat.le_refl _, by rw [e]; omega, by rw [e]; omega, fun z => by have := congrArg UInt64.toNat z; rw [e] at this; change _ = 0 at this; omega⟩,
    ⟨by change (t.stackSp - _).toNat ≤ _; rw [e]; omega, fun _ _ _ _ => rfl⟩, by rw [e]; omega⟩

/-- A word stored into the stack buffer. -/
theorem push {p q o : Ptr} {size : Nat} {cells : List (Nat × UInt64)} (b : Stk t p size cells) (v : UInt64)
    {k : Nat} (hp : q = p + o) (hk : o.toNat = k) (fit : k + 8 ≤ size)
    (free : cells.all (fun w => Nat.ble (w.1 + 8) k || Nat.ble (k + 8) w.1 && Nat.ble (w.1 + 8) size) = true) :
    Stk (t.writeU64 q v) p size ((k, v) :: cells) := by
  subst hp hk
  have top := b.top
  have hi : STACK_MEM_HI.toNat < 2 ^ 60 := by decide
  have e : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  refine ⟨top, b.sp, fun w hw => ?_⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · dsimp only; rw [show UInt64.ofNat o.toNat = o from UInt64.ofNat_toNat ..]; exact readU64_writeU64_same' ..
  · have f := List.all_eq_true.mp free w hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at f
    have ew : (p + UInt64.ofNat w.1).toNat = p.toNat + w.1 := u64_add_ofNat_toNat_noWrap (by omega)
    rw [← b.has w hw]
    exact readU64_writeU64_disjoint_span t _ _ v (by omega) (by omega) (by
      unfold spansDisjoint; rw [show (8 : UInt64).toNat = 8 from rfl]; omega)

/-! ### Reading back what was written -/

section Back
variable {d : ByteArray} {i j : Fin n} {o k w : Nat} {bs : List UInt8} {ws : List (Wr n)}
theorem dat_byte_miss (hd : k < o ∨ o + bs.length ≤ k) :
    byteArrayRead (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayRead (dat d i ws) k := by
  rw [dat]; split
  · by_cases hk : k < (dat d i ws).size
    · rw [patch_byte hk, byteArrayRead, dite_eq_left hk]
      split
      · rw [List.getElem?_eq_none (by dsimp only at *; omega)]; rfl
      · rfl
    · rw [byteArrayRead, byteArrayRead, dite_eq_right (by simpa using hk), dite_eq_right hk]
  · rfl
theorem dat_other (ne : j ≠ i) : dat d i (⟨j, o, bs⟩ :: ws) = dat d i ws := by rw [dat, ite_eq_right ne]
theorem miss_8 (hd : k + 1 ≤ o ∨ o + bs.length ≤ k) :
    byteArrayRead (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayRead (dat d i ws) k := dat_byte_miss (by omega)
theorem miss_32 (hd : k + 4 ≤ o ∨ o + bs.length ≤ k) :
    byteArrayReadU32 (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayReadU32 (dat d i ws) k :=
  byteArrayReadU32_eq_of_bytes fun x hx => dat_byte_miss (by omega)
theorem miss_64 (hd : k + 8 ≤ o ∨ o + bs.length ≤ k) :
    byteArrayReadU64 (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayReadU64 (dat d i ws) k :=
  byteArrayReadU64_eq_of_bytes fun x hx => dat_byte_miss (by omega)
theorem miss_key (hd : k + 32 ≤ o ∨ o + bs.length ≤ k) :
    byteArrayReadPubkey (dat d i (⟨j, o, bs⟩ :: ws)) k = byteArrayReadPubkey (dat d i ws) k :=
  byteArrayReadPubkey_eq_of_bytes fun x hx => dat_byte_miss (by omega)
theorem zero_64 {m : Nat} (fit : k + 8 ≤ d.size) (lo : o ≤ k) (hi : k + 8 ≤ o + m) :
    byteArrayReadU64 (dat d i (⟨i, o, List.replicate m 0⟩ :: ws)) k = 0 := by
  have z : byteArrayReadU64 (dat d i (⟨i, o, List.replicate m 0⟩ :: ws)) k = byteArrayReadU64 ByteArray.empty k :=
    byteArrayReadU64_eq_of_bytes fun x hx => by
      rw [dat, ite_eq_left rfl]; dsimp only
      rw [patch_byte (by simp; omega), ite_eq_left (by omega), List.getElem?_replicate, ite_eq_left (by omega)]
      simp [byteArrayRead]
  rw [z]; simp [byteArrayReadU64, byteArrayReadU32, byteArrayRead]
theorem hit_64 {v : UInt64} (fit : o + 8 ≤ d.size) : byteArrayReadU64 (dat d i (⟨i, o, u64ToLeBytes v⟩ :: ws)) o = v := by
  rw [dat, ite_eq_left rfl]; exact Contract.byteArrayReadU64_patch_u64 (by simpa using fit)
theorem hit_8 {v : UInt8} (fit : o + 1 ≤ d.size) : byteArrayRead (dat d i (⟨i, o, [v]⟩ :: ws)) o = v := by
  rw [dat, ite_eq_left rfl]; dsimp only; rw [patch_byte (show o < _ by rw [dat_size]; omega)]; simp
end Back

/-! ### The judgment, one lemma per control construct -/

section Rules
variable {α β : Type} {m : SolanaM α} {f : α → SolanaM Unit} {T T' : Res n} {v : α} {e : UInt64} {C : Prop} [Decidable C]
theorem val_run {f : α → SolanaM Unit} (r : m t = .ok v t) : (m >>= f) t = f v t := by
  show (match m t with | .ok a s => f a s | .err e s => .err e s) = _
  rw [r]
theorem bind_pure (k : Sim S H hl (f v t) T) : Sim S H hl (((pure v : SolanaM α) >>= f) t) T := k
theorem bind_val (r : m t = .ok v t) (k : Sim S H hl (f v t) T) : Sim S H hl ((m >>= f) t) T := by
  show Sim S H hl (match m t with | .ok a s => f a s | .err e s => .err e s) T
  rw [r]; exact k
theorem bind_eff {ws' : List (Wr n)} {room' : Nat} (r : Eff S H hl m t v ws' room')
    (k : ∀ t', At S H hl ws' room' t' → Moved 0 0 t t' → Sim S H hl (f v t') T) : Sim S H hl ((m >>= f) t) T := by
  obtain ⟨t', r, a, b⟩ := r
  show Sim S H hl (match m t with | .ok a s => f a s | .err e s => .err e s) T
  rw [r]; exact k t' a b
theorem bind_alloc {f : Ptr → SolanaM Unit} (h : At S H hl ws room t) {sz : UInt64} {s room' : Nat}
    (al : ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = s) (r : s + 1 ≤ room) (m8 : s % 8 = 0) (hr : room - s = room')
    (k : ∀ p t', At S H hl ws room' t' → Stk t' p s [] → Buf t' p s → Moved 0 0 t t' → p.toNat + s = t.stackSp.toNat → Sim S H hl (f p t') T) : Sim S H hl ((stackAlloc sz >>= f) t) T := by
  obtain ⟨p, t', e, a, b, u, m, q⟩ := alloc h al r m8
  show Sim S H hl (match stackAlloc sz t with | .ok a s => f a s | .err e s => .err e s) T
  rw [e]; exact k p t' (hr ▸ a) b u m q
theorem read_add (m : Ptr → UInt8) (p : Ptr) (a b : Nat) : memReadBytes m p (a + b) = memReadBytes m p a ++ memReadBytes m (p + UInt64.ofNat a) b := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_append, memReadBytes_len]
  split
  · rw [memReadBytes_at _ _ (by omega), memReadBytes_at _ _ ‹_›]
  · by_cases h : k < a + b
    · rw [memReadBytes_at _ _ h, memReadBytes_at _ _ (by omega), u64_add_assoc, ← UInt64.ofNat_add, show a + (k - a) = k by omega]
    · rw [List.getElem?_eq_none (by rw [memReadBytes_len]; omega), List.getElem?_eq_none (by rw [memReadBytes_len]; omega)]
theorem cell_split {p : Ptr} {k : Nat} {a b : List UInt8} (x : Cell t p k (a ++ b)) : Cell t p k a ∧ Cell t p (k + a.length) b := by
  unfold Cell at *
  rw [List.length_append, read_add] at x
  have := List.append_inj x (memReadBytes_len ..)
  rw [UInt64.ofNat_add, ← u64_add_assoc]; exact this
/-- The clock as the runtime writes it. -/
def clockBytes (c : Chain) : List UInt8 :=
  u64ToLeBytes c.slot ++ (u64ToLeBytes c.epochStartTimestamp ++ (u64ToLeBytes c.epoch ++ (u64ToLeBytes c.leaderScheduleEpoch ++ u64ToLeBytes c.unixTimestamp)))
/-- A store into a stack buffer: at most the `w` bytes at offset `k` change, and `bytes` are the first of them. The accounts do not change, nor does the rest of the stack. -/
def Puts (S : Prefix n c ms sg ix pid) (H : VerifyCpiHandler) (hl : n ≤ ms.length) (m : SolanaM α) (t : SvmState) (v : α) (ws : List (Wr n)) (room : Nat)
    (p : Ptr) (k w : Nat) (bytes : List UInt8) : Prop :=
  ∃ t', m t = .ok v t' ∧ At S H hl ws room t' ∧ Cell t' p k bytes ∧ Moved (p.toNat + k) w t t' ∧ t'.stackSp = t.stackSp
theorem bind_puts {p : Ptr} {k w : Nat} {bytes : List UInt8} (r : Puts S H hl m t v ws room p k w bytes)
    (c : ∀ t', At S H hl ws room t' → Cell t' p k bytes → Moved (p.toNat + k) w t t' → Sim S H hl (f v t') T) : Sim S H hl ((m >>= f) t) T := by
  obtain ⟨t', r, a, b, d, _⟩ := r
  show Sim S H hl (match m t with | .ok a s => f a s | .err e s => .err e s) T
  rw [r]; exact c t' a b d
/-- The same into the newest buffer, whose words are also kept as a list for a call that the reader does not enter. -/
theorem bind_push {f : Unit → SolanaM Unit} {p q o : Ptr} {size : Nat} {cells : List (Nat × UInt64)}
    (b : Stk t p size cells) (w : UInt64) {k : Nat} (hp : q = p + o) (hk : o.toNat = k) (r : Puts S H hl (rawStoreU64 q w) t () ws room p k 8 (u64ToLeBytes w)) (fit : k + 8 ≤ size)
    (free : cells.all (fun w => Nat.ble (w.1 + 8) k || Nat.ble (k + 8) w.1 && Nat.ble (w.1 + 8) size) = true)
    (c : ∀ t', At S H hl ws room t' → Cell t' p k (u64ToLeBytes w) → Moved (p.toNat + k) 8 t t' → Stk t' p size ((k, w) :: cells) → Sim S H hl (f () t') T) :
    Sim S H hl ((rawStoreU64 q w >>= f) t) T := by
  obtain ⟨t', r, a, x, m, _⟩ := r
  have b' := push b w hp hk fit free
  have e : rawStoreU64 q w t = .ok () (t.writeU64 q w) := rfl
  show Sim S H hl (match rawStoreU64 q w t with | .ok a s => f a s | .err e s => .err e s) T
  rw [e]; rw [e] at r; injection r with _ r; subst r; exact c _ a x m b'
theorem puts (h : At S H hl ws room t) {p q o : Ptr} {size k w : Nat} (b : Buf t p size) (hp : q = p + o) (hk : o.toNat = k) {bytes : List UInt8}
    (fit : k + w ≤ size) {t' : SvmState} (run : m t = .ok v t') (env : Kept t t') (slot : t'.slot = t.slot) (sp : t'.stackSp = t.stackSp)
    (frame : ∀ a, ¬ inSpanNat q w a → t'.mem a = t.mem a) (written : memReadBytes t'.mem q bytes.length = bytes) :
    Puts S H hl m t v ws room p k w bytes := by
  have e := at_off hp hk
  subst e
  obtain ⟨e, _⟩ := b.nat (o := k) (by omega)
  have := b.2.1
  refine ⟨t', run, h.stack (fun a na => frame a fun x => na (.inl ?_)) env slot (by rw [sp]; exact h.sp), written, ⟨by rw [sp]; exact Nat.le_refl _, fun x _ _ nx => frame x fun y => nx ?_⟩, sp⟩
  · have := x.2; omega
  · obtain ⟨y1, y2⟩ := y; omega
theorem fits {t : SvmState} {p q o : Ptr} {size k w : Nat} (b : Buf t p size) (hp : q = p + o) (hk : o.toNat = k) (fit : k + w ≤ size) : q.toNat + w ≤ 2 ^ 64 := by
  have e := at_off hp hk
  subst e
  obtain ⟨w, _⟩ := b.nat (o := k) (by omega)
  omega
section Puts
variable (h : At S H hl ws room t) {p q o : Ptr} {size k : Nat} (b : Buf t p size) (hp : q = p + o) (hk : o.toNat = k)
include h b hp hk
theorem puts_8 (v : UInt8) (fit : k + 1 ≤ size) : Puts S H hl (rawStoreU8 q v) t () ws room p k 1 [v] := by
  refine puts h b hp hk fit rfl ⟨_, _, _, rfl⟩ rfl rfl (fun a na => ?_) (by simp [memReadBytes, SvmState.writeU8])
  have : a ≠ q := fun e => na (e ▸ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
  simp [SvmState.writeU8, this]
theorem puts_32 (v : UInt32) (fit : k + 4 ≤ size) : Puts S H hl (rawStoreU32 q v) t () ws room p k 4 (u32ToLeBytes v) :=
  puts h b hp hk fit rfl ⟨_, _, _, rfl⟩ rfl rfl
    (fun a na => SymExec.mem_writeU32_of_not_wspan t v fun x => na ((SymExec.WSpan.iff_inSpanNat (fits b hp hk fit)).mp x))
    ((memReadBytes_4_eq_u32ToLeBytes ..).trans (congrArg u32ToLeBytes (readU32_writeU32_same ..)))
theorem puts_64 (v : UInt64) (fit : k + 8 ≤ size) : Puts S H hl (rawStoreU64 q v) t () ws room p k 8 (u64ToLeBytes v) :=
  puts h b hp hk fit rfl ⟨_, _, _, rfl⟩ rfl rfl (fun a na => mem_writeU64_outside_span t _ a v (fits b hp hk fit) na)
    ((memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg u64ToLeBytes (readU64_writeU64_same' ..)))
theorem puts_clock (fit : k + 40 ≤ size) (m8 : k % 8 = 0) : Puts S H hl (sysGetClock q) t 0 ws room p k 40 (clockBytes c) := by
  have n := (b.nat (o := k) (by omega)).1
  rw [← at_off hp hk] at n
  have := b.2.1
  have := b.2.2.1
  have nz : q ≠ 0 := fun z => b.2.2.2 (UInt64.toNat_inj.mp (by rw [z] at n; change 0 = _ at n; change _ = 0; omega))
  obtain ⟨t', run, env, slot, sp, frame, v0, v1, v2, v3, v4⟩ := clock_run (t := t) nz (by omega) (by omega)
  obtain ⟨_, _, _, e⟩ := h.env
  have word {a : Ptr} {v : UInt64} (r : t'.readU64 a = v) : memReadBytes t'.mem a 8 = u64ToLeBytes v := (memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg u64ToLeBytes r)
  refine puts h b hp hk fit run env slot sp frame ?_
  change memReadBytes t'.mem q (8 + (8 + (8 + (8 + 8)))) = _
  rw [read_add, read_add, read_add, read_add]
  simp only [u64_add_assoc]
  exact congr (congrArg _ (word (v0.trans h.slot))) (congr (congrArg _ (word (v1.trans (by rw [e]; rfl)))) (congr (congrArg _ (word (v2.trans (by rw [e]; rfl))))
    (congr (congrArg _ (word (v3.trans (by rw [e]; rfl)))) (word (v4.trans (by rw [e]; rfl))))))
theorem puts_key {r : Ptr} {v : Pubkey} (hv : readPubkey t r = v) (hr : High r) (fit : k + 32 ≤ size) : Puts S H hl (pubkeyCopy q r) t () ws room p k 32 (pubkeyToBytes v) := by
  have w := fits b hp hk fit
  subst hv
  have top := b.2.1
  have e := (b.nat (o := k) (by omega)).1
  have e' := at_off hp hk
  refine puts h b hp hk fit ((pubkeyCopy_ok_iff _ _ t _ ?_ w hr.2).mpr rfl) ⟨_, _, _, rfl⟩ rfl rfl (fun a na => mem_writePubkey_outside_span t _ a _ w na)
    ((memReadBytes_32_eq_pubkeyToBytes _ _).trans (congrArg pubkeyToBytes (readPubkey_writePubkey_same t _ _ w)))
  unfold spansDisjoint
  have := hr.1
  rw [show (32 : UInt64).toNat = 32 from rfl, e', e]; omega
end Puts
/-! ### Program addresses -/

/-- What the syscall finds for these seeds: the address and its bump. Opaque, as no proof may run the search (up to 255 hashes); `pda_eq` says what it is. -/
abbrev PdaBox := {f : List UInt8 → Pubkey → Option (List UInt8 × UInt8) // ∀ s p, f s p = tryFindPda s (pubkeyToBytes p)}
instance : Inhabited PdaBox := ⟨⟨fun s p => tryFindPda s (pubkeyToBytes p), fun _ _ => rfl⟩⟩
opaque pdaBox : PdaBox
def pda : List UInt8 → Pubkey → Option (List UInt8 × UInt8) := pdaBox.1
theorem pda_eq (seeds : List UInt8) (pid : Pubkey) : pda seeds pid = tryFindPda seeds (pubkeyToBytes pid) := pdaBox.2 seeds pid
def pdaKey (seeds : List UInt8) (pid : Pubkey) : Pubkey := bytesToPubkey ((pda seeds pid).getD ([], 0)).1
def pdaBump (seeds : List UInt8) (pid : Pubkey) : UInt8 := ((pda seeds pid).getD ([], 0)).2

theorem pda_len {seeds : List UInt8} {pid : Pubkey} {d : List UInt8} {b : UInt8} (e : pda seeds pid = some (d, b)) : d.length = 32 := by
  rw [pda_eq] at e; exact (tryFindPda_some_spec _ _ e).2.2.2.1
theorem pda_key {seeds : List UInt8} {pid : Pubkey} {d : List UInt8} {b : UInt8} (e : pda seeds pid = some (d, b)) : pubkeyToBytes (pdaKey seeds pid) = d := by
  unfold pdaKey; rw [e]; exact pubkeyToBytes_bytesToPubkey d (pda_len e)
theorem pda_bump {seeds : List UInt8} {pid : Pubkey} {d : List UInt8} {b : UInt8} (e : pda seeds pid = some (d, b)) : pdaBump seeds pid = b :=
  congrArg (fun x : Option (List UInt8 × UInt8) => (x.getD ([], 0)).2) e

/-- One seed: `bytes` lie at `a`. -/
def Seed (t : SvmState) (a : Ptr) (l : Nat) (bytes : List UInt8) : Prop := l ≤ 32 ∧ (l = 0 ∨ a.toNat ≠ 0) ∧ memReadBytes t.mem a l = bytes
theorem seed_none {a : Ptr} : Seed t a 0 [] := ⟨Nat.zero_le _, .inl rfl, rfl⟩
theorem seed_cell {p q o : Ptr} {k : Nat} {bytes : List UInt8} (x : Cell t p k bytes) (hp : q = p + o) (hk : o.toNat = k) (l : bytes.length ≤ 32) (nz : q.toNat ≠ 0) :
    Seed t q bytes.length bytes := ⟨l, .inr nz, by rw [at_off hp hk]; exact x⟩
theorem seed_key {q : Ptr} {v : Pubkey} (e : readPubkey t q = v) (nz : q.toNat ≠ 0) : Seed t q 32 (pubkeyToBytes v) :=
  ⟨Nat.le_refl _, .inr nz, (memReadBytes_32_eq_pubkeyToBytes ..).trans (congrArg _ e)⟩
theorem seed_64 {q : Ptr} {v : UInt64} (e : rawLoadU64 q t = .ok v t) (nz : q.toNat ≠ 0) : Seed t q 8 (u64ToLeBytes v) :=
  ⟨by decide, .inr nz, (memReadBytes_8_eq_u64ToLeBytes ..).trans (congrArg _ (by injection e))⟩
/-- The table of seeds, from its end. -/
theorem seeds_nil {a : Ptr} : decodeSignerSeedGroup t.mem a 0 = some [] := rfl
theorem seeds_cons {p a len : Ptr} {size k l m : Nat} {bytes rest : List UInt8} (b : Buf t p size) (x : Cell t p k (u64ToLeBytes a)) (y : Cell t p (k + 8) (u64ToLeBytes len))
    (fit : k + 16 ≤ size) (hl : len.toNat = l) (s : Seed t a l bytes) (r : decodeSignerSeedGroup t.mem (p + UInt64.ofNat (k + 16)) m = some rest) :
    decodeSignerSeedGroup t.mem (p + UInt64.ofNat k) (m + 1) = some (bytes ++ rest) := by
  have next (j : Nat) (h : j ≤ 16) : p + UInt64.ofNat k + UInt64.ofNat j = p + UInt64.ofNat (k + j) := by
    apply UInt64.toNat_inj.mp
    obtain ⟨e, w⟩ := b.nat (o := k) (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega), e, (b.nat (o := k + j) (by omega)).1, Nat.add_assoc]
  have ea : memReadU64 t.mem (p + UInt64.ofNat k) = a := u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes t.mem _).symm.trans x)
  have el : memReadU64 t.mem (p + UInt64.ofNat k + 8) = len := by
    rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, next 8 (by decide)]
    exact u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes t.mem _).symm.trans y)
  obtain ⟨s1, s2, s3⟩ := s
  rw [decodeSignerSeedGroup]
  simp only [ea, el, show p + UInt64.ofNat k + 16 = p + UInt64.ofNat (k + 16) from next 16 (Nat.le_refl _), r, hl, s3]
  have small : ¬ len > MAX_PDA_SEED_LEN := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hl]; exact Nat.not_lt.mpr s1
  have good : (len != 0 && a == 0) = false := by
    rcases s2 with z | z
    · have : len = 0 := UInt64.toNat_inj.mp (hl.trans z)
      simp [this]
    · have : a ≠ 0 := fun e => z (by rw [e]; rfl)
      simp [this]
  simp [small, good]

theorem seeds_as {a : Ptr} {m : Nat} {s s' : List UInt8} (d : decodeSignerSeedGroup t.mem a m = some s) (e : s = s') : decodeSignerSeedGroup t.mem a m = some s' := e ▸ d
theorem nz_stack {p q o : Ptr} {size k : Nat} (b : Buf t p size) (hp : q = p + o) (hk : o.toNat = k) (l : k ≤ size) : q.toNat ≠ 0 := by
  rw [at_off hp hk, (b.nat l).1]
  have : p.toNat ≠ 0 := fun e => b.2.2.2 (UInt64.toNat_inj.mp e)
  omega
theorem nz_slot (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) {q o : Ptr} {k : Nat} (hp : q = slotp S i + o) (hk : o.toNat = k) (l : k ≤ 88) : q.toNat ≠ 0 := by
  obtain ⟨a, b, _⟩ := slotp_nat S hl i
  have : 0 < STACK_MEM_HI.toNat := by decide
  rw [hp, u64_add_toNat_noWrap (by omega)]; omega
theorem nz_next (S : Prefix n c ms sg ix pid) {j : Nat} (l : j < ms.length) {q o : Ptr} {k : Nat} (hp : q = S.slots.slotPtr j + o) (hk : o.toNat = k) (small : k ≤ 40) : q.toNat ≠ 0 := by
  have v := S.slots.validInput
  have l' : j < S.slots.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact l
  have p := v.accPtr_toNat (Nat.le_of_lt l')
  have p' := v.accPtr_toNat (Nat.le_refl _)
  have m := accOffsetNat_mono (Nat.le_of_lt l') (Nat.le_refl _)
  have a := after_nat S
  have : 0 < ACC_MEM_LO.toNat := by decide
  change (S.slots.slotPtr j).toNat = _ at p
  change (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat = _ at p'
  rw [hp, u64_add_toNat_noWrap (by omega)]; omega
theorem nz_data (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i : Fin n) {q o : Ptr} {k : Nat} (w : Nat) (hp : q = dataPtr (slotp S i) + o) (hk : o.toNat = k)
    (l : k + w ≤ ((inp c ms sg ix pid hl).acct i).data.size) : q.toNat ≠ 0 := by
  obtain ⟨a, b, d⟩ := slotp_nat S hl i
  have : 0 < STACK_MEM_HI.toNat := by decide
  rw [hp, u64_add_toNat_noWrap (by omega)]; omega
theorem nz_ix (S : Prefix n c ms sg ix pid) {q o : Ptr} {k : Nat} (w : Nat) (hp : q = afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + o) (hk : o.toNat = k) (l : k + w ≤ ix.size) : q.toNat ≠ 0 := by
  obtain ⟨a, b⟩ := after_nat S
  have : 0 < STACK_MEM_HI.toNat := by decide
  have e : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat = _ + 8 := u64_add_toNat_noWrap (b := 8) (show (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 < _ by omega)
  rw [hp, u64_add_toNat_noWrap (by omega)]; omega

/-- The syscall that finds a program address, with the seeds decoded: it finds none, or it stores the address and the bump. -/
def Pda (S : Prefix n c ms sg ix pid) (H : VerifyCpiHandler) (hl : n ≤ ms.length) (m : SolanaM UInt64) (t : SvmState) (ws : List (Wr n)) (room : Nat)
    (p : Ptr) (ka kb : Nat) (seeds : List UInt8) : Prop :=
  (¬ (pda seeds pid).isSome = true → m t = .ok 1 t) ∧
  ((pda seeds pid).isSome = true → ∃ t₁ t', m t = .ok 0 t' ∧ At S H hl ws room t' ∧ Moved (p.toNat + kb) 1 t t₁ ∧ Moved (p.toNat + ka) 32 t₁ t' ∧
    Cell t' p ka (pubkeyToBytes (pdaKey seeds pid)) ∧ Cell t' p kb [pdaBump seeds pid])

theorem kept_write (s : SvmState) (a : UInt64) (bs : List UInt8) : Kept s (s.writeBytes a bs) ∧ (s.writeBytes a bs).slot = s.slot ∧ (s.writeBytes a bs).stackSp = s.stackSp := by
  induction bs generalizing s a with
  | nil => exact ⟨⟨_, _, _, rfl⟩, rfl, rfl⟩
  | cons b bs ih => obtain ⟨k, x, y⟩ := ih (s.writeU8 a b) (a + 1); exact ⟨.trans ⟨_, _, _, rfl⟩ k, x, y⟩

theorem pda_step (table cnt prog out bump : Ptr) (h : At S H hl ws room t) {p o oa ob : Ptr} {size k m ka kb : Nat} {seeds : List UInt8} (b : Buf t p size)
    (dec : decodeSignerSeedGroup t.mem (p + UInt64.ofNat k) m = some seeds) (hp : table = p + o) (hk : o.toNat = k)
    (few : (cnt.toNat == m && Nat.ble (m + 1) 16 && k % 8 == 0 && Nat.ble k size) = true) (hprog : prog = S.slots.progIdPtr + 0)
    (hoa : out = p + oa) (hka : oa.toNat = ka) (hob : bump = p + ob) (hkb : ob.toNat = kb) (fa : ka + 32 ≤ size) (fb : kb + 1 ≤ size) (off : kb + 1 ≤ ka ∨ ka + 32 ≤ kb) :
    Pda S H hl (sysTryFindProgramAddress table cnt prog out bump) t ws room p ka kb seeds := by
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at few
  obtain ⟨⟨⟨hm, h16⟩, al⟩, fk⟩ := few
  rw [u64_add_0] at hprog
  obtain ⟨et, w⟩ := b.nat (o := k) fk
  obtain ⟨ea, _⟩ := b.nat (o := ka) (by omega)
  obtain ⟨eb, _⟩ := b.nat (o := kb) (by omega)
  have pz : p.toNat ≠ 0 := fun e => b.2.2.2 (UInt64.toNat_inj.mp e)
  have nz {q : Ptr} (z : q.toNat ≠ 0) : q ≠ 0 := fun e => z (by rw [e]; rfl)
  have progNz : prog ≠ 0 := nz (by
    have a := after_nat S
    have p := ixp_nat S
    have : 0 < STACK_MEM_HI.toNat := by decide
    rw [hprog, show S.slots.progIdPtr.toNat = (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + (8 + ix.size) from by
      change ((ixs S).ptr + UInt64.ofNat ix.size).toNat = _
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega]
    omega)
  have ep : t.readBytes prog 32 = pubkeyToBytes pid := by
    rw [hprog]; exact (memReadBytes_32_eq_pubkeyToBytes ..).trans (congrArg _ (key_program h))
  have et' := at_off hp hk
  have eo := at_off hoa hka
  have ebp := at_off hob hkb
  have dec' : decodeSignerSeedGroup t.mem table cnt.toNat = some seeds := by rw [et', hm]; exact dec
  have lt : cnt < MAX_PDA_SEEDS := by rw [UInt64.lt_iff_toNat_lt, hm]; exact h16
  have tz : table ≠ 0 := nz (by rw [et', et]; omega)
  have ta : table.toNat % 8 = 0 := by rw [et', et]; have := b.2.2.1; omega
  have run : sysTryFindProgramAddress table cnt prog out bump t = applyPdaResult out bump t (pda seeds pid) := by
    have c1 : (prog == 0 || decide (cnt > MAX_PDA_SEEDS) || (cnt != 0 && (table == 0 || table.toNat % 8 != 0))) = false := by
      have : ¬ cnt > MAX_PDA_SEEDS := fun g => absurd (UInt64.lt_trans lt g) (UInt64.lt_irrefl _)
      simp [progNz, tz, ta, this]
    have c2 : (cnt == MAX_PDA_SEEDS) = false := beq_false_of_ne (UInt64.ne_of_lt lt)
    unfold sysTryFindProgramAddress
    rw [c1, dec']
    simp only [Bool.false_eq_true, ↓reduceIte, c2]
    rw [tryFindPdaDecoded, ep, ← pda_eq]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [run, Option.not_isSome_iff_eq_none.mp x]; rfl
  · obtain ⟨⟨digest, bm⟩, e⟩ := Option.isSome_iff_exists.mp x
    have len := pda_len e
    have key := pda_key e
    have bmp := pda_bump e
    have go : applyPdaResult out bump t (some (digest, bm)) = .ok 0 ((t.writeU8 bump bm).writeBytes out digest) := by
      have a1 : out ≠ 0 := nz (by rw [eo, ea]; omega)
      have a2 : bump ≠ 0 := nz (by rw [ebp, eb]; omega)
      have a3 : (decide (out.toNat ≤ bump.toNat) && decide (bump.toNat < out.toNat + 32)) = false := by
        rw [eo, ebp, ea, eb, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
      unfold applyPdaResult
      simp only [beq_false_of_ne a1, beq_false_of_ne a2, a3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have wr1 (a : UInt64) (na : a ≠ bump) : (t.writeU8 bump bm).mem a = t.mem a := ite_eq_right (by simpa using na)
    have wr2 (a : UInt64) (na : a.toNat < out.toNat ∨ out.toNat + 32 ≤ a.toNat) : ((t.writeU8 bump bm).writeBytes out digest).mem a = (t.writeU8 bump bm).mem a :=
      SvmState.writeBytes_mem_outside _ _ _ _ (by rw [len, eo, ea]; omega) (by rw [len]; exact na)
    obtain ⟨k1, k2, k3⟩ := kept_write (t.writeU8 bump bm) out digest
    have top := b.2.1
    have sp := b.1
    rw [key, bmp]
    refine ⟨t.writeU8 bump bm, (t.writeU8 bump bm).writeBytes out digest, by rw [run, e]; exact go, ?_, ⟨Nat.le_refl _, ?_⟩, ⟨by rw [k3]; exact Nat.le_refl _, ?_⟩, ?_, ?_⟩
    · refine h.stack (fun a na => ?_) (.trans ⟨_, _, _, rfl⟩ k1) k2 (by rw [k3]; exact h.sp)
      have hi : ¬ a.toNat < STACK_MEM_HI.toNat := fun x => na (.inl x)
      rw [wr2 a (by rw [eo, ea]; omega), wr1 a (fun x => hi (by rw [x, ebp, eb]; omega))]
    · intro a _ _ na
      exact wr1 a (fun x => na (by rw [x, ebp, eb]; omega))
    · intro a _ _ na
      exact wr2 a (by rw [eo, ea]; omega)
    · have w := SvmState.readBytes_writeBytes_same (t.writeU8 bump bm) out digest (by rw [len, eo, ea]; omega)
      unfold Cell
      rw [len] at w ⊢
      rw [← eo]; exact w
    · change [((t.writeU8 bump bm).writeBytes out digest).mem (p + UInt64.ofNat kb)] = [bm]
      rw [← ebp, wr2 bump (by rw [ebp, eb, eo, ea]; omega)]
      exact congrArg (· :: []) (ite_eq_left (by simp))
theorem bind_pda {m : SolanaM UInt64} {f : UInt64 → SolanaM Unit} {p : Ptr} {ka kb : Nat} {seeds : List UInt8} {T' : Res n} (r : Pda S H hl m t ws room p ka kb seeds)
    (yes : (pda seeds pid).isSome = true → ∀ t₁ t', At S H hl ws room t' → Moved (p.toNat + kb) 1 t t₁ → Moved (p.toNat + ka) 32 t₁ t' →
      Cell t' p ka (pubkeyToBytes (pdaKey seeds pid)) → Cell t' p kb [pdaBump seeds pid] → Sim S H hl (f 0 t') T)
    (no : ¬ (pda seeds pid).isSome = true → Sim S H hl (f 1 t) T') :
    Sim S H hl ((m >>= f) t) (if (pda seeds pid).isSome = true then T else T') := by
  by_cases x : (pda seeds pid).isSome = true
  · obtain ⟨t₁, t', e, a, m1, m2, c1, c2⟩ := r.2 x
    rw [ite_eq_left x, CheckedDispatch.bind_ok e]; exact yes x t₁ t' a m1 m2 c1 c2
  · rw [ite_eq_right x, CheckedDispatch.bind_ok (r.1 x)]; exact no x

/-- A step that either returns `v` or stops with `e`, in the same state. -/
theorem bind_if (r : m t = if C then .ok v t else .err e t) (k : C → Sim S H hl (f v t) T) :
    Sim S H hl ((m >>= f) t) (if C then T else .err e) := by
  show Sim S H hl (match m t with | .ok a s => f a s | .err e s => .err e s) _
  rw [r]; by_cases hc : C
  · rw [ite_eq_left hc, ite_eq_left hc]; exact k hc
  · rw [ite_eq_right hc, ite_eq_right hc]; exact ⟨t, rfl⟩
theorem require_if {b : Bool} (hb : (b = true) = C) : SolanaM.require b e t = if C then .ok () t else .err e t := by
  subst hb; cases b
  · rw [ite_eq_right Bool.false_ne_true]; rfl
  · rw [ite_eq_left rfl]; rfl
theorem require_ok {b : Bool} (hb : (b = true) = True) : SolanaM.require b e t = .ok () t := by
  simp only [eq_iff_iff, iff_true] at hb; subst hb; rfl
theorem split_if {D : Prop} [Decidable D] {a b : SolanaM Unit} (hb : D = C) (k : C → Sim S H hl (a t) T)
    (k' : ¬ C → Sim S H hl (b t) T') : Sim S H hl ((if D then a else b) t) (if C then T else T') := by
  subst hb; split
  · exact k ‹_›
  · exact k' ‹_›
theorem split_bind {D : Prop} [Decidable D] {a b : SolanaM α} (hb : D = C) (k : C → Sim S H hl ((a >>= f) t) T)
    (k' : ¬ C → Sim S H hl ((b >>= f) t) T') : Sim S H hl (((if D then a else b) >>= f) t) (if C then T else T') := by
  subst hb; split
  · exact k ‹_›
  · exact k' ‹_›
/-- A value known to be `k` is no other constant. -/
theorem other_const {γ : Type} [DecidableEq γ] {a k k' : γ} (h : a = k) (d : decide (k = k') = false) : (a = k') = False :=
  eq_false fun e => of_decide_eq_false d (h.symm.trans e)
theorem ite_pick {γ : Type} {D : Prop} [Decidable D] {a b : SolanaM γ} (hb : D = True) : (if D then a else b) = a := by simp [hb]
theorem ite_skip {γ : Type} {D : Prop} [Decidable D] {a b : SolanaM γ} (hb : D = False) : (if D then a else b) = b := by simp [hb]
theorem val_if {D : Prop} [Decidable D] {a b : SolanaM α} {u w : α} (hb : D = C) (ha : C → a t = .ok u t)
    (hb' : ¬ C → b t = .ok w t) : (if D then a else b) t = .ok (if C then u else w) t := by
  subst hb; split
  · exact ha ‹_›
  · exact hb' ‹_›
/-- A join point: both sides only choose the value that the rest `J` starts with. -/
theorem join {D : Prop} [Decidable D] {a b : SolanaM α} {J : α → SolanaM Unit} {u w : α} (hb : D = C) (ha : C → a t = .ok u t)
    (hb' : ¬ C → b t = .ok w t) (k : Sim S H hl (J (if C then u else w) t) T) :
    Sim S H hl ((if D then a >>= J else b >>= J) t) T := by
  have e : (if D then a >>= J else b >>= J) t = J (if C then u else w) t := by
    subst hb; split
    · exact val_run (ha ‹_›)
    · exact val_run (hb' ‹_›)
  rw [e]; exact k
theorem val_bind {m : SolanaM β} {f : β → SolanaM α} {u : β} (r : m t = .ok u t) (k : f u t = .ok v t) : (m >>= f) t = .ok v t := by
  show (match m t with | .ok a s => f a s | .err e s => .err e s) = _
  rw [r]; exact k
theorem assoc {m : SolanaM β} {g : β → SolanaM α} (k : Sim S H hl ((m >>= fun a => g a >>= f) t) T) :
    Sim S H hl (((m >>= g) >>= f) t) T := by
  rw [solanaM_bind_assoc]; exact k
theorem unit_right {m : SolanaM Unit} (k : Sim S H hl ((m >>= fun _ => pure ()) t) T) : Sim S H hl (m t) T := by
  rwa [show (m >>= fun _ => pure ()) = m from solanaM_bind_pure m] at k
theorem ends (h : At S H hl ws room t) : Sim S H hl ((pure () : SolanaM Unit) t) (.done ws) := ⟨t, room, rfl, h⟩
theorem fails : Sim S H hl (SolanaM.fail (α := Unit) e t) (.err e) := ⟨t, rfl⟩
theorem bind_fails : Sim S H hl ((SolanaM.fail (α := α) e >>= f) t) (.err e) := ⟨t, rfl⟩
theorem stops {m : Ptr → SolanaM Unit} {p : Ptr} {size : Nat} {cells : List (Nat × UInt64)} (h : At S H hl ws room t)
    (k : Stk t p size cells) (r : callRoom ≤ room) : Sim S H hl (m p t) (.call ws cells m) := ⟨t, room, p, rfl, h, r, size, k⟩
theorem mulDiv_if (a b d : UInt64) : Math.mulDiv64 a b d t = if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
    .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t else .err Err.arithmeticOverflow t := Math.mulDiv64_eval a b d t
end Rules

/-! ### Facts the reader draws from a passed check -/
theorem fact_len {a : Nat} {b : UInt64} (h : UInt64.ofNat a = b) : b.toNat ≤ a := h ▸ (by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _)
theorem fact_le {a : Nat} {b : UInt64} (h : b ≤ UInt64.ofNat a) : b.toNat ≤ a :=
  Nat.le_trans (UInt64.le_iff_toNat_le.mp h) (by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _)
theorem fact_lt {a : Nat} {b : UInt64} (h : b < UInt64.ofNat a) : b.toNat + 1 ≤ a :=
  Nat.le_trans (UInt64.lt_iff_toNat_lt.mp h) (by rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _)
theorem fact_or {a b : Nat} {k : Nat} {P Q : Prop} (h : P ∨ Q) (p : P → a ≤ k) (q : Q → b ≤ k) : min a b ≤ k :=
  h.elim (fun x => Nat.le_trans (Nat.min_le_left _ _) (p x)) (fun x => Nat.le_trans (Nat.min_le_right _ _) (q x))
theorem fit_of {a b k : Nat} (h : b ≤ k) (l : Nat.ble a b = true) : a ≤ k := Nat.le_trans (Nat.le_of_ble_eq_true l) h
/-- The account count check of a parser. -/
theorem count_ge (S : Prefix n c ms sg ix pid) {N : Nat} (hl : N ≤ ms.length) {k : UInt64} (l : Nat.ble k.toNat N = true) :
    (k ≤ UInt64.ofNat ms.length) = True := by
  have b := S.bounds.1
  have : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
  exact eq_true (UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact Nat.le_trans (Nat.le_of_ble_eq_true l) hl))

/-! ### From the normal form to the committed accounts -/

theorem con_at {x : Query.Inputs (Fin n)} (inj : ∀ i j, x.key i = x.key j → i = j) (db : AccountDb) (i : Fin n) :
    (con x ws).apply db (x.key i) = { db (x.key i) with data := dat (db (x.key i)).data i ws } := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [con, Contract.apply]
    by_cases e : w.i = i
    · rw [ite_eq_left (by rw [e]), ih, dat, ite_eq_left e]
    · rw [ite_eq_right (fun q => e (inj _ _ q).symm), ih, dat, ite_eq_right e]

theorem con_off {x : Query.Inputs (Fin n)} (db : AccountDb) {k : Pubkey} (no : ∀ i, k ≠ x.key i) :
    (con x ws).apply db k = db k := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [con, Contract.apply]; rw [ite_eq_right (no _), ih]

theorem key_inj (S : Prefix n c ms sg ix pid) {i j : Nat} (hi : i < ms.length) (hj : j < ms.length)
    (ni : S.slots.nonDup ⟨i, hi⟩ = true) (nj : S.slots.nonDup ⟨j, hj⟩ = true) (e : ms[i].key = ms[j].key) : i = j :=
  txAccSpecs_nonDup_unique c ms sg hi hj (S.slots.hNonDup ⟨i, hi⟩ ni) (S.slots.hNonDup ⟨j, hj⟩ nj) e
/-- The accounts that a program names have different keys. -/
theorem prefix_inj (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) (i j : Fin n)
    (e : (inp c ms sg ix pid hl).key i = (inp c ms sg ix pid hl).key j) : i = j :=
  Fin.ext (key_inj S (Nat.lt_of_lt_of_le i.isLt hl) (Nat.lt_of_lt_of_le j.isLt hl) (S.full _ i.isLt) (S.full _ j.isLt) e)

/-- What one account slot of the final memory means: its header is untouched but for the balance `l`, its bytes are `d`. -/
theorem slot_reads (S : Prefix n c ms sg ix pid) {t : SvmState} {j : Nat} (hj : j < ms.length) (nd : S.slots.nonDup ⟨j, hj⟩ = true)
    (hdr : ∀ a : UInt64, (S.slots.slotPtr j).toNat ≤ a.toNat → a.toNat < (S.slots.slotPtr j).toNat + 88 →
      (a.toNat < (S.slots.slotPtr j).toNat + 72 ∨ (S.slots.slotPtr j).toNat + 80 ≤ a.toNat) → t.mem a = S.slots.sPre.mem a)
    {l : UInt64} (lam : t.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) = l) {d : ByteArray} (sz : d.size = (S.slots.acct ⟨j, hj⟩).data.size)
    (dat : ∀ k, k < d.size → t.mem (dataPtr (S.slots.slotPtr j) + UInt64.ofNat k) = byteArrayRead d k) :
    readChainAcctFromSlot t ms[j].key (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).executable =
      { S.slots.acct ⟨j, hj⟩ with data := d, lamports := l } := by
  obtain ⟨lo, hi, _⟩ := slot_nat S hj nd
  obtain ⟨_, owner, len, _, _⟩ := S.slots.slot_hdr_info_of_unchanged nd fun a _ => rfl
  have at_ (o : UInt64) (h : o.toNat < 88) : (S.slots.slotPtr j + o).toNat = (S.slots.slotPtr j).toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  have owner := (readPubkey_eq_of_mem_agree (p := S.slots.slotPtr j + ABI.accOwnerOffset) (by have := at_ ABI.accOwnerOffset (by decide); change _ = _ + 40 at this; omega) fun a ha => by
    have := at_ ABI.accOwnerOffset (by decide); change _ = _ + 40 at this; obtain ⟨h1, h2⟩ := ha
    exact hdr a (by omega) (by omega) (by omega)).trans owner
  have len := (readU64_eq_of_mem_agree (p := S.slots.slotPtr j + ABI.accDataLenOffset) (by have := at_ ABI.accDataLenOffset (by decide); change _ = _ + 80 at this; omega) fun a ha => by
    have := at_ ABI.accDataLenOffset (by decide); change _ = _ + 80 at this; obtain ⟨h1, h2⟩ := ha
    exact hdr a (by omega) (by omega) (by omega)).trans len
  have key : (S.slots.acct ⟨j, hj⟩).key = ms[j].key := by
    change (c.acctOrEmpty ms[j].key).key = _
    unfold Chain.acctOrEmpty
    cases q : c.accts ms[j].key with
    | none => rfl
    | some a => exact c.keysConsistent _ _ q
  have b : readByteArray t (dataPtr (S.slots.slotPtr j)) (S.slots.acct ⟨j, hj⟩).data.size = d := by
    rw [← sz]
    apply byteArray_ext_of_read_eq (readByteArray_size ..)
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk]
    exact dat k hk
  unfold readChainAcctFromSlot
  rw [show readPubkey t (AccountView.ownerPtr (S.slots.slotPtr j)) = _ from owner, lam, len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [b, ← key]

/-- The accounts `db'` are `db` with the writes `ws`, balances included. -/
structure Fits (x : Query.Inputs (Fin n)) (ws : List (Wr n)) (db db' : AccountDb) : Prop where
  on : ∀ i, db' (x.key i) = { db (x.key i) with data := dat (db (x.key i)).data i ws, lamports := lam (db (x.key i)).lamports i ws }
  off : ∀ k, (∀ i, k ≠ x.key i) → db' k = db k
theorem Mem.encodes {lo : UInt64} (low : lo.toNat ≤ ACC_MEM_LO.toNat) (h : Mem S hl lo ws t) {db' : AccountDb} (f : Fits (inp c ms sg ix pid hl) ws c.acctOrEmpty db') :
    Contract.Encodes c ⟨pid, ms, sg⟩ db' t := by
  intro j hj _ _ isDup
  have nd : S.slots.nonDup ⟨j, hj⟩ = true := by
    change (!_) = true
    rw [Bool.not_eq_true']; exact isDup
  obtain ⟨_, hi, d⟩ := slot_nat S hj nd
  have lo' := slot_lo S hj nd
  have hdr := fun (a : UInt64) (h1 : (S.slots.slotPtr j).toNat ≤ a.toNat) h2 h3 => h.keep a (by omega) (hdr_notData S hj nd h1 h2 h3)
  by_cases jn : j < n
  · let i : Fin n := ⟨j, jn⟩
    have a := f.on i
    exact (slot_reads S hj nd hdr (h.lam i) (dat_size ..) fun k hk => h.data i k (by rw [dat_size] at hk; exact hk)).trans a.symm
  · have away (a : UInt64) (lo : (S.slots.slotPtr j).toNat ≤ a.toNat) (hi : a.toNat < (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size) : ¬ InData S n a := by
      rintro ⟨q, hq, qn, l⟩
      obtain ⟨_, bq, dq⟩ := slot_nat S hq (S.full _ qn)
      have dis := apart S (i := ⟨q, hq⟩) (j := ⟨j, hj⟩) (fun x => jn (Fin.mk.inj x ▸ qn)) (S.full _ qn) nd
      dsimp only at dis
      omega
    have e72 : (S.slots.slotPtr j + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j).toNat + 72 := u64_add_toNat_noWrap (by change _ + 72 < _; omega)
    have bal := (readU64_eq_of_mem_agree (p := S.slots.slotPtr j + ABI.accLamportsOffset) (by omega) fun a ha => by
      obtain ⟨h1, h2⟩ := ha; exact h.keep a (by omega) (away a (by omega) (by omega))).trans (slotFacts S.slots hj nd).lamports
    refine Eq.trans ?_ (f.off _ fun i e => jn ((key_inj S hj (Nat.lt_of_lt_of_le i.isLt hl) nd (S.full _ i.isLt) e).symm ▸ i.isLt)).symm
    refine slot_reads S hj nd hdr bal (d := (S.slots.acct ⟨j, hj⟩).data) rfl fun k hk => ?_
    have ea : (dataPtr (S.slots.slotPtr j) + UInt64.ofNat k).toNat = (S.slots.slotPtr j).toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega
    exact (h.keep _ (by omega) (away _ (by omega) (by omega))).trans ((slotFacts S.slots hj nd).data k hk)

/-- What a whole transaction does, by the normal form of its handler. -/
def TxDoes (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (hl : n ≤ ms.length)
    (prog : Ptr → SolanaM Unit) : Res n → Prop
  | .err _ => Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false ∧
      (executeChainTxn c pid prog ms sg ix).accts = c.accts
  | .done ws => Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ∧
      (∀ w ∈ ws, w.Ok (inp c ms sg ix pid hl)) ∧
      ∀ C : Contract, Fits (inp c ms sg ix pid hl) ws c.acctOrEmpty (C.apply c.acctOrEmpty) → (executeChainTxn c pid prog ms sg ix).accts = C.commit ⟨pid, ms, sg⟩ c
  | .call _ _ _ | .fails => True

theorem tx_does {prog : Ptr → SolanaM Unit} {T : Res n} (sim : Sim S H hl (prog ACC_MEM_LO (S.slots.sPreCpi defaultCpiHandler)) T) :
    TxDoes c ms sg ix pid hl prog T := by
  rw [show S.slots.sPreCpi defaultCpiHandler = serializeTx c ms sg ix pid from serializeTxWithCpi_default ..] at sim
  cases T with
  | err e =>
    obtain ⟨t, r⟩ := sim
    unfold TxDoes executeChainTxn
    dsimp only
    rw [r]; exact ⟨rfl, rfl⟩
  | done ws =>
    obtain ⟨t, room, r, h⟩ := sim
    unfold TxDoes executeChainTxn
    dsimp only
    rw [r]; exact ⟨rfl, h.ok, fun C f => Contract.commit_eq (s := ⟨pid, ms, sg⟩) (h.toMem.encodes (by decide) f)⟩
  | call | fails => trivial

/-! ### Raw forms used by the reader: any pointer expression that equals base + offset, offsets as plain numbers -/

section Raw
variable (h : At S H hl ws room t) (i : Fin n) {p q : UInt64} {k : Nat} (hp : p = dataPtr (slotp S i) + q) (hk : q.toNat = k)
include h hp hk
theorem raw_8 {v : UInt8} (fit : k + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (hv : byteArrayRead (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = v) : rawLoadU8 p t = .ok v t := by
  subst hp hk hv; exact rd_8 h i q fit
theorem raw_32 {v : UInt32} (fit : k + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (hv : byteArrayReadU32 (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = v) : rawLoadU32 p t = .ok v t := by
  subst hp hk hv; exact rd_32 h i q fit
theorem raw_64 {v : UInt64} (fit : k + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (hv : byteArrayReadU64 (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = v) : rawLoadU64 p t = .ok v t := by
  subst hp hk hv; exact rd_64 h i q fit
theorem raw_key {v : Pubkey} (fit : k + 32 ≤ ((inp c ms sg ix pid hl).acct i).data.size)
    (hv : byteArrayReadPubkey (dat ((inp c ms sg ix pid hl).acct i).data i ws) k = v) : readPubkey t p = v := by
  subst hp hk hv; exact key_field h i q fit
variable (wr : (inp c ms sg ix pid hl).writable i = true) (own : ((inp c ms sg ix pid hl).acct i).owner = pid)
include wr own
theorem raw_st8 (v : UInt8) (fit : k + 1 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S H hl (rawStoreU8 p v) t () (⟨i, k, [v]⟩ :: ws) room := by subst hp hk; exact st_8 h i q wr own v fit
theorem raw_st32 (v : UInt32) (fit : k + 4 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S H hl (rawStoreU32 p v) t () (⟨i, k, u32ToLeBytes v⟩ :: ws) room := by subst hp hk; exact st_32 h i q wr own v fit
theorem raw_st64 (v : UInt64) (fit : k + 8 ≤ ((inp c ms sg ix pid hl).acct i).data.size) :
    Eff S H hl (rawStoreU64 p v) t () (⟨i, k, u64ToLeBytes v⟩ :: ws) room := by subst hp hk; exact st_64 h i q wr own v fit
end Raw

section RawIx
variable (h : At S H hl ws room t) {p q : UInt64} {k : Nat} (hp : p = afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + q) (hk : q.toNat = k)
include h hp hk
theorem raw_ix8 {v : UInt8} (fit : k + 1 ≤ ix.size) (hv : byteArrayRead ix k = v) : rawLoadU8 p t = .ok v t := by
  subst hp hk hv; exact rd_ix8 h q fit
theorem raw_ix64 {v : UInt64} (fit : k + 8 ≤ ix.size) (hv : byteArrayReadU64 ix k = v) : rawLoadU64 p t = .ok v t := by
  subst hp hk hv; exact rd_ix64 h q fit
end RawIx

theorem off0 (p : UInt64) : p = p + 0 := (u64_add_0 p).symm

/-! Parser steps on the untouched input. -/
variable (cpi : VerifyCpiHandler)
theorem num_accounts (S : Prefix n c ms sg ix pid) : Input.numAccounts ACC_MEM_LO (S.slots.sPreCpi cpi) = .ok (UInt64.ofNat ms.length) (S.slots.sPreCpi cpi) := by
  have e := (S.slots.validInputWithCpi cpi).numAccsEq
  rw [TxSlotBundle.specs, txAccSpecs_length] at e
  exact congrArg (SvmStep.ok · _) e
theorem next_at (S : Prefix n c ms sg ix pid) {N : Nat} (hl : N ≤ ms.length) (k : Nat) (l : Nat.ble (k + 1) N = true) :
    AccountView.nextCursor (S.slots.slotPtr k) (S.slots.sPreCpi cpi) = .ok (S.slots.slotPtr (k + 1)) (S.slots.sPreCpi cpi) :=
  S.slots.nextCursor_at_cpi cpi (Nat.le_trans (Nat.le_of_ble_eq_true l) hl)
theorem skip_ok (S : Prefix n c ms sg ix pid) {k : Nat} (hk : k ≤ ms.length) :
    Input.skipAccounts (S.slots.slotPtr k) (UInt64.ofNat (ms.length - k)) (S.slots.sPreCpi cpi) =
      .ok (afterAccsPtr ACC_MEM_LO S.slots.specs) (S.slots.sPreCpi cpi) := by
  have h := (S.slots.validInputWithCpi cpi).skipAccounts_valid k (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact hk)
  unfold TxSlotBundle.specs at h; rw [txAccSpecs_length] at h; exact h
theorem skip_at (S : Prefix n c ms sg ix pid) {N : Nat} (hl : N ≤ ms.length) (k : Nat) {d : UInt64} (hd : d.toNat = k) (l : Nat.ble k N = true) :
    Input.skipAccounts (S.slots.slotPtr k) (UInt64.ofNat ms.length - d) (S.slots.sPreCpi cpi) =
      .ok (afterAccsPtr ACC_MEM_LO S.slots.specs) (S.slots.sPreCpi cpi) := by
  have b := S.bounds.1
  have : MAX_TX_ACCOUNTS < 2 ^ 64 := by decide
  have kl : k ≤ ms.length := Nat.le_trans (Nat.le_of_ble_eq_true l) hl
  have e : (UInt64.ofNat ms.length).toNat = ms.length := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have : UInt64.ofNat ms.length - d = UInt64.ofNat (ms.length - k) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap (by omega), e, hd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [this]; exact skip_ok cpi S kl
theorem skip_all (S : Prefix n c ms sg ix pid) : Input.skipAccounts (S.slots.slotPtr 0) (UInt64.ofNat ms.length) (S.slots.sPreCpi cpi) =
    .ok (afterAccsPtr ACC_MEM_LO S.slots.specs) (S.slots.sPreCpi cpi) := skip_ok cpi S (Nat.zero_le _)
theorem ix_len (S : Prefix n c ms sg ix pid) :
    rawLoadU64 (afterAccsPtr ACC_MEM_LO S.slots.specs) (S.slots.sPreCpi cpi) = .ok (UInt64.ofNat ix.size) (S.slots.sPreCpi cpi) :=
  congrArg (SvmStep.ok · _) (S.slots.validInputWithCpi cpi).ixLenEq

theorem run_eq {m m' : SolanaM Unit} {T : Res n} (e : m = m') (k : Sim S H hl (m' t) T) : Sim S H hl (m t) T := e ▸ k
theorem run_congr {γ : Type} {a b : γ} (e : a = b) (f : γ → SolanaM Unit) {T : Res n} (k : Sim S H hl (f b t) T) : Sim S H hl (f a t) T := e ▸ k
theorem require_no {b : Bool} {e : UInt64} {f : Unit → SolanaM Unit} (hb : (b = true) = False) :
    Sim S H hl ((SolanaM.require b e >>= f) t) (.err e) := by
  cases b
  · exact ⟨t, rfl⟩
  · simp at hb
theorem first_ptr (S : Prefix n c ms sg ix pid) : Input.firstAccount ACC_MEM_LO = S.slots.slotPtr 0 :=
  (by unfold TxSlotBundle.slotPtr accPtr; rw [show accOffsetNat S.slots.specs 0 = 0 by cases S.slots.specs <;> rfl]; exact (u64_add_0 _).symm)
theorem add_off {a b B o : UInt64} (h : a = B + o) : a + b = B + (o + b) := by rw [h, u64_add_assoc]

theorem keys_differ (S : Prefix n c ms sg ix pid) (hl : n ≤ ms.length) {i j : Fin n} (ne : decide (i = j) = false) :
    ((inp c ms sg ix pid hl).key i = (inp c ms sg ix pid hl).key j) = False := eq_false fun e => of_decide_eq_false ne (prefix_inj S hl i j e)
section Refusals
/-! ### Account lists that a program refuses: too short, or a repeated account among the first `n` -/

/-- Any bounded transaction can be read with no premise on its accounts. -/
theorem anyone (b : AgaveTxBounds c ms sg ix) : Prefix 0 c ms sg ix pid := ⟨b, by simp⟩

theorem fails_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {t : SvmState} {e : UInt64} (h : m t = .err e t) : (m >>= f) t = .err e t := by
  change (match m t with | .ok a s => f a s | .err e s => .err e s) = _; rw [h]

/-- Accounts without a duplicate marker have different keys. -/
theorem nodup_of_marks (b : AgaveTxBounds c ms sg ix) {k : Nat}
    (all : ∀ i, i < k → i < ms.length → (anyone (pid := pid) b).slots.sPre.mem ((anyone (pid := pid) b).slots.slotPtr i) = ABI.nonDupMarker) :
    ((ms.take k).map TxAccMeta.key).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj lt
  simp only [List.length_map, List.length_take] at hi hj
  have full (q : Nat) (h : q < k ∧ q < ms.length) :=
    nonDup_of_marker_on_validInput (anyone (pid := pid) b).slots.validInput (k := q) (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h.2) (all _ h.1 h.2)
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
  exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega) (Nat.ne_of_lt lt) (full i (by omega)) (full j (by omega))

/-- Slot `j` repeats an earlier account. -/
def Again (S : Prefix n c ms sg ix pid) (j : Nat) : Prop := S.slots.sPre.mem (S.slots.slotPtr j) ≠ ABI.nonDupMarker

/-- Of a list with a repetition, read the accounts before the first one that repeats. -/
theorem first_again (b : AgaveTxBounds c ms sg ix) : ∀ N, StrictInput.Aliased N ms → ∃ j, j < N ∧ ∃ S : Prefix j c ms sg ix pid, Again S j
  | 0, al => absurd (by simp) al
  | N + 1, al => by
    by_cases u : ((ms.take N).map TxAccMeta.key).Nodup
    · have S : Prefix N c ms sg ix pid := ⟨b, u⟩
      refine ⟨N, Nat.lt_succ_self _, S, fun m => al (nodup_of_marks (pid := pid) b fun i hi li => ?_)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact (S.facts i li h).marker
      · exact m
    · obtain ⟨j, l, h⟩ := first_again b N u; exact ⟨j, Nat.lt_succ_of_lt l, h⟩

/-- The first account repeats none. -/
theorem again_zero (S : Prefix n c ms sg ix pid) (l : 0 < ms.length) {P : Prop} (a : Again S 0) : P :=
  absurd ((Prefix.facts (⟨S.bounds, by cases ms with | nil => simp | cons m l => simp⟩ : Prefix 1 c ms sg ix pid) 0 l Nat.one_pos).marker) a

/-- The slot after the first `n` is still as the runtime wrote it. -/
theorem next_kept (h : At S H hl ws room t) (l : n < ms.length) : t.mem (S.slots.slotPtr n) = S.slots.sPre.mem (S.slots.slotPtr n) := by
  have v := S.slots.validInput
  have l' : n < S.slots.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact l
  have p := v.accPtr_toNat (Nat.le_of_lt l')
  have a := after_nat S
  have p' := v.accPtr_toNat (Nat.le_refl _)
  have m := accOffsetNat_mono (Nat.le_of_lt l') (Nat.le_refl _)
  refine h.keep _ ?_ ?_
  · change STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO S.slots.specs n).toNat
    rw [p]; exact Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (by omega)
  · rintro ⟨k, hk, kn, q'⟩
    have sk : (S.slots.slotPtr k).toNat = (accPtr ACC_MEM_LO S.slots.specs k).toNat := rfl
    have sn : (S.slots.slotPtr n).toNat = (accPtr ACC_MEM_LO S.slots.specs n).toNat := rfl
    have hk' : k < S.slots.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact hk
    have nd : (S.slots.specs[k]'hk').isDup = false := S.slots.hNonDup ⟨k, hk⟩ (S.full _ kn)
    have q := v.accPtr_toNat (Nat.le_of_lt hk')
    have st := accOffsetNat_succ hk'
    have mo := accOffsetNat_mono (accs := S.slots.specs) (i := k + 1) (j := n) kn (Nat.le_of_lt l')
    have ge := CpiCallerFrame.nonDup_stride_ge v hk' nd
    obtain ⟨_, bk, dk⟩ := slot_nat S hk (S.full _ kn)
    have len : (S.slots.specs[k]'hk').dataLen.toNat = (S.slots.acct ⟨k, hk⟩).data.size := by
      have e := (txAccSpecs_nonDup_fields c ms sg hk nd).2.2.2.2.2.2
      change (S.slots.specs[k]'hk').dataLen = UInt64.ofNat (S.slots.acct ⟨k, hk⟩).data.size at e
      rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    change (accPtr ACC_MEM_LO S.slots.specs k).toNat + 88 + _ + _ < _ at bk
    change (dataPtr (S.slots.slotPtr k)).toNat = (accPtr ACC_MEM_LO S.slots.specs k).toNat + 88 at dk
    omega
theorem again_no (h : At S H hl ws room t) (l : n < ms.length) (a : Again S n) {f : Unit → SolanaM Unit} {e : UInt64} :
    Sim S H hl ((AccountView.requireNonDup (S.slots.slotPtr n) e >>= f) t) (.err e) :=
  ⟨_, fails_bind (requireNonDup_rejects_dup_preserves_state _ _ _ (by rw [next_kept h l]; exact a))⟩
/-- The marker of a repeated account, read by hand: something else than the marker of a new one. -/
theorem again_raw (h : At S H hl ws room t) (l : n < ms.length) {p q : UInt64} (hp : p = S.slots.slotPtr n + q) (hq : q.toNat = 0) :
    rawLoadU8 p t = .ok (S.slots.sPre.mem (S.slots.slotPtr n)) t := by
  obtain rfl : q = 0 := UInt64.toNat_inj.mp hq
  rw [hp, u64_add_0]; exact congrArg (SvmStep.ok · t) (next_kept h l)
/-- An account of which nothing is known. -/
theorem nonDup_if (p : AccountView) (e : UInt64) (t : SvmState) : AccountView.requireNonDup p e t = if t.mem p = ABI.nonDupMarker then .ok () t else .err e t := by
  split
  · exact (AccountView.requireNonDup_ok_iff _ _ _ _).mpr ⟨‹_›, rfl⟩
  · exact requireNonDup_rejects_dup_preserves_state _ _ _ ‹_›

theorem count_few (b : AgaveTxBounds c ms sg ix) {N : Nat} (short : ms.length < N) {k : UInt64} (l : Nat.ble N k.toNat = true) : (k ≤ UInt64.ofNat ms.length) = False := by
  have := Nat.lt_of_le_of_lt b.1 (by decide : MAX_TX_ACCOUNTS < 2 ^ 64)
  have := Nat.le_of_ble_eq_true l
  refine eq_false fun h => ?_
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem cases_none {Q : Nat → Prop} : ∀ j, j < 0 → Q j := fun _ h => absurd h (Nat.not_lt_zero _)
theorem cases_next {Q : Nat → Prop} {k : Nat} (a : ∀ j, j < k → Q j) (b : Q k) : ∀ j, j < k + 1 → Q j := fun j h =>
  (Nat.lt_succ_iff_lt_or_eq.mp h).elim (a j) fun e => e ▸ b

/-! Every end of a run is an error, whichever: the reader then keeps only `.fails` instead of a tree. -/
theorem fails_err {r : SvmStep Unit} {e : UInt64} (s : Sim S H hl r (.err e)) : Sim S H hl r .fails := ⟨e, s⟩
theorem fails_ite {r : SvmStep Unit} {C : Prop} [Decidable C] {T T' : Res n} (s : Sim S H hl r (if C then T else T'))
    (a : Sim S H hl r T → Sim S H hl r .fails) (b : Sim S H hl r T' → Sim S H hl r .fails) : Sim S H hl r .fails := by
  split at s
  · exact a s
  · exact b s
/-- Too few accounts, or a repeated one among the first `N`: all of these end in an error. -/
theorem case_long {N : Nat} {k : Case N} (h : k.Has c pid ms sg ix) : N ≤ ms.length := h.elim fun l _ => l
theorem case_rest {N : Nat} {k : Case N} (h : k.Has c pid ms sg ix) : k.lenOk ms.length ∧ k.When (inp c ms sg ix pid (case_long h)) := h.elim fun _ r => r
theorem split_refused {N m : Nat} {D P : Prop} (b : AgaveTxBounds c ms sg ix) (a : ms.length < m → P)
    (k : ∀ j, j < N → D → ∀ S : Prefix j c ms sg ix pid, Again S j → P) :
    (ms.length < m ∨ D ∧ StrictInput.Aliased N ms) → P := fun h => h.elim a fun ⟨l, al⟩ => by
  obtain ⟨j, lt, S, d⟩ := first_again (pid := pid) b N al; exact k j lt l S d
end Refusals
end Ripsolve.Any
