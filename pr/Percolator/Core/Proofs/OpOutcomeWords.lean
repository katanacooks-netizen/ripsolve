import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.ConstructiveChainAuto
import Lean.Elab.Tactic

/-!
# Words written into an account, read back as named fields

It names no program.
-/
namespace Percolator.Core.Proofs.OpOutcomeLib
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent

def put (d : ByteArray) : Contract.Words → ByteArray
  | [] => d
  | (o, v) :: r => put (patch d o.toNat (u64ToLeBytes v)) r

theorem put_size (fs : Contract.Words) (d : ByteArray) : (put d fs).size = d.size := by
  induction fs generalizing d with
  | nil => rfl
  | cons f r ih => simp [put, ih]

def look (p : Nat) : Contract.Words → UInt64 → UInt64
  | [], c => c
  | (o, v) :: r, c => look p r (if o.toNat = p then v else c)

theorem word_put {d : ByteArray} {p : Nat} (hp : p % 8 = 0 ∧ p + 8 ≤ d.size) (fs : Contract.Words)
    (h : ∀ f ∈ fs, f.1.toNat % 8 = 0 ∧ f.1.toNat + 8 ≤ d.size) :
    byteArrayReadU64 (put d fs) p = look p fs (byteArrayReadU64 d p) := by
  induction fs generalizing d with
  | nil => rfl
  | cons f r ih =>
    have h0 := h f List.mem_cons_self
    simp only [put, look]
    rw [ih (by simpa using hp) (fun g hg => by simpa using h g (List.mem_cons_of_mem _ hg))]
    congr 1
    split
    · next e => rw [← e]; exact Contract.byteArrayReadU64_patch_u64 h0.2
    · exact HandlerCpiWriteback.byteArrayReadU64_patch_disjoint hp.2 (by omega)

/-- `eval` succeeds exactly when the length, the account specs, the reads and the computation all
do. -/
theorem eval_iff {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β)
    (x : Query.Inputs ι) (slot : UInt64)
    (fs : Contract.Words) (ev : DeclEvent) :
    h.toUpdateEv.eval x slot = .ok (fs, ev) ↔ len.toNat ≤ x.ix.size ∧ ∃ a,
        ((∀ p ∈ h.specs, p.2.Sat x p.1) ∧
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) ∧ h.read.eval x = .ok a) ∧ ∃ b,
          (h.compute a slot).eval = .ok b ∧
      (h.fields a slot b).words = fs ∧ h.event a slot b = ev := by
  rw [h.toUpdateEv.eval_ok_iff]
  constructor
  · rintro ⟨hi, a, hf, r⟩
    exact ⟨hi, a, (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x a).mp hf, r⟩
  · rintro ⟨hi, a, hf, r⟩
    exact ⟨hi, a, (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x a).mpr hf, r⟩

theorem byte_word (d : ByteArray) (o j : Nat) (hj : j < 8) :
    (byteArrayRead d (o + j)).toUInt64 = (byteArrayReadU64 d o >>> (UInt64.ofNat (8 * j))) &&&
        255 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have b (i : Nat) (hi : i < 64) : (255#64).getLsbD i = decide (i < 8) := by
    rw [show (255#64) = BitVec.setWidth 64 (BitVec.allOnes 8) by decide]
    by_cases h : i < 8 <;> simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, h, hi,
        decide_true, decide_false, Bool.and_self, Bool.and_false]
  have z (x : UInt8) (i : Nat) (hi : 8 ≤ i) : x.toBitVec.getLsbD i = false :=
      BitVec.getLsbD_of_ge _ _ hi
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  ( simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
      UInt64.toBitVec_shiftRight, UInt32.toBitVec_toUInt64,
      UInt8.toBitVec_toUInt64, UInt8.toBitVec_toUInt32, UInt32.toBitVec_or,
          UInt32.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, UInt32.toBitVec_ofNat,
          UInt64.toBitVec_ofNat',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, b i hi, BitVec.shiftLeft_eq',
          BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          Nat.add_zero]
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceMul]
    by_cases h8 : i < 8
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [h8, z (byteArrayRead _ _) i (by omega), decide_false, Bool.and_false])

theorem byte_iff (d : ByteArray) (o j : Nat) (hj : j < 8) (n : UInt8) :
    byteArrayRead d (o + j) = n ↔ (byteArrayReadU64 d o >>> UInt64.ofNat (8 * j)) &&& 255 =
        n.toUInt64 := by
  rw [← byte_word d o j hj, UInt8.toUInt64_inj]

theorem shr_or (a b n : UInt64) : (a ||| b) >>> n = a >>> n ||| b >>> n := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.ushiftRight_or_distrib]
theorem shr_and (a b n : UInt64) : (a &&& b) >>> n = a >>> n &&& b >>> n := by
  apply UInt64.toBitVec_inj.mp; simp [BitVec.ushiftRight_and_distrib]
theorem or_and (a b c : UInt64) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_or]
  exact Bool.and_or_distrib_right ..

def ofWords (ws : List UInt64) : ByteArray := ⟨(ws.flatMap u64ToLeBytes).toArray⟩

/-- Split a conjunction into its parts. -/
macro "refine_ands" : tactic => `(tactic| repeat' apply And.intro)

/-- The account under key `k` after a transaction that writes `fs` into the account under `key`. -/
def landed (c : Chain) (ms : List TxAccMeta) (key : Pubkey) (fs : Contract.Words) (k : Pubkey) :
    Option ChainAcct :=
  if metaIsWritable ms k then
    let r := if k = key then { c.acctOrEmpty k with data := put (c.acctOrEmpty k).data fs } else
        c.acctOrEmpty k
    if r.lamports == 0 then none else some r
  else c.accts k

theorem apply_words_db (key : Pubkey) (fs : Contract.Words) (db : AccountDb) (k : Pubkey) :
    (Contract.words key fs).apply db k = if k =
        key then { db k with data := put (db k).data fs } else db k := by
  induction fs generalizing db with
  | nil => split <;> rfl
  | cons f r ih =>
    simp only [Contract.words, Contract.apply, ih, put]
    split <;> rfl

/-- What a transaction did, given the refinement theorem for its handler: either `eval` succeeded
and exactly its words landed, or `eval` failed and nothing changed. -/
theorem outcome {α β : Type} {len : UInt64} {n : Nat} {h : VerifiedHandlerEv (Fin n) len α β}
    (safe : h.toUpdateEv.Safe) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
        {pid : Pubkey}
    {index : Fin n → Fin ms.length} {slot : UInt64} {ok : Bool} {res : Pubkey → Option ChainAcct}
    (r : (h.model (Query.inputs c ms sg ix pid index) slot).Outcome (fun _ _ => False) ⟨pid, ms,
        sg⟩ c ok res) :
    (ok = true ∧ ∃ fs ev, h.toUpdateEv.eval (Query.inputs c ms sg ix pid index) slot =
        .ok (fs, ev) ∧
      ∀ k, res k = landed c ms ms[(index h.target).val].key fs k) ∨
    (ok = false ∧ (∀ fs ev, h.toUpdateEv.eval (Query.inputs c ms sg ix pid index) slot ≠ .ok (fs,
        ev)) ∧
      res = c.accts) := by
  obtain ⟨en, hres⟩ := r
  cases e : h.toUpdateEv.eval (Query.inputs c ms sg ix pid index) slot with
  | error x =>
    have hm : h.model (Query.inputs c ms sg ix pid index) slot = .require false := by
      show Query.Update.contract _ (h.toUpdateEv.evalWords _ slot) = _
      simp only [UpdateEv.evalWords, e, Query.Update.contract]
    have hf : ok = false := by
      cases ok
      · rfl
      · have := en.mp rfl
        rw [hm] at this
        exact absurd this Bool.false_ne_true
    exact .inr ⟨hf, (fun _ _ h => by cases h), by rw [hres, hf]; rfl⟩
  | ok p =>
    obtain ⟨fs, ev⟩ := p
    have hm : h.model (Query.inputs c ms sg ix pid index) slot =
        Contract.words ms[(index h.target).val].key fs := by
      show Query.Update.contract _ (h.toUpdateEv.evalWords _ slot) = _
      simp only [UpdateEv.evalWords, e, Query.Update.contract]
      rfl
    obtain ⟨wr, own, fit⟩ := safe _ slot fs ev e
    have ht : ok = true := en.mpr (by rw [hm]; exact Contract.words_enabled wr own fit)
    refine .inl ⟨ht, fs, ev, rfl, fun k => ?_⟩
    rw [hres, ht, hm]
    simp only [↓reduceIte, Contract.commit, landed, apply_words_db]

/-- An account that exists and holds lamports is still there afterwards, with the words written into
it. -/
theorem landed_key {c : Chain} {ms : List TxAccMeta} {key : Pubkey} {fs : Contract.Words}
    {a : ChainAcct}
    (ha : c.accts key = some a) (hw : metaIsWritable ms key = true) (hl : a.lamports ≠ 0) :
    landed c ms key fs key = some { a with data := put a.data fs } := by
  have hc : c.acctOrEmpty key = a := by simp only [Chain.acctOrEmpty, ha]
  simp only [landed, hw, hc, ↓reduceIte, beq_iff_eq, hl]

theorem word_keep {d : ByteArray} {fs : Contract.Words} (n : Nat) {p : Nat} (hn : n ≤ d.size)
    (h : ((p % 8 == 0 && Nat.ble (p + 8) n) && (fs.map (·.1.toNat)).all fun o =>
        o % 8 == 0 && Nat.ble (o + 8) n && o != p) = true) :
    byteArrayReadU64 (put d fs) p = byteArrayReadU64 d p := by
  simp only [Nat.ble_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map,
      forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, bne_iff_ne] at h
  obtain ⟨⟨h8, hp⟩, hf⟩ := h
  rw [word_put ⟨h8, by omega⟩ fs (fun f m => ⟨(hf f m).1.1, by have := (hf f m).1.2; omega⟩)]
  clear hn
  induction fs with
  | nil => rfl
  | cons f r ih =>
    rw [look, ite_eq_right (hf f List.mem_cons_self).2]
    exact ih fun g m => hf g (List.mem_cons_of_mem _ m)

theorem pubkey_keep {d : ByteArray} {fs : Contract.Words} (n : Nat) {p : Nat} (hn : n ≤ d.size)
    (h : ((p % 8 == 0 && Nat.ble (p + 32) n) && (fs.map (·.1.toNat)).all fun o =>
      o % 8 == 0 && Nat.ble (o + 8) n && (Nat.ble (o + 8) p || Nat.ble (p + 32) o)) = true) :
    byteArrayReadPubkey (put d fs) p = byteArrayReadPubkey d p := by
  simp only [Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  obtain ⟨⟨h8, hp⟩, hf⟩ := h
  have w (i : Nat) (hi : i % 8 = 0 ∧ i + 8 ≤ 32) : byteArrayReadU64 (put d fs) (p + i) =
      byteArrayReadU64 d (p + i) := by
    refine word_keep n hn ?_
    simp only [Nat.ble_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map,
        forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, bne_iff_ne]
    exact ⟨⟨by omega, by omega⟩, fun f m => ⟨(hf f m).1, by have := (hf f m).2; omega⟩⟩
  have w0 := w 0 (by omega)
  rw [Nat.add_zero] at w0
  rw [byteArrayReadPubkey, w0, w 8 (by omega), w 16 (by omega), w 24 (by omega)]
  rfl

/-- One byte of the new data, read off the new value of its word. -/
theorem byte_put {d : ByteArray} {fs : Contract.Words} (n : Nat) {o : Nat} (hn : n ≤ d.size)
    (h : (Nat.ble (o - o % 8 + 8) n && (fs.map (·.1.toNat)).all fun q =>
        q % 8 == 0 && Nat.ble (q + 8) n) = true)
    {b : UInt8} (e : (look (o - o % 8) fs (byteArrayReadU64 d (o - o % 8)) >>> UInt64.ofNat
        (8 * (o % 8))) &&& 255 = b.toUInt64) :
    byteArrayRead (put d fs) o = b := by
  simp only [Nat.ble_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map,
      forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂] at h
  have ho : o = (o - o % 8) + o % 8 := by omega
  rw [ho, byte_iff _ _ _ (by omega), word_put ⟨by omega, by omega⟩ fs (fun f m =>
      ⟨(h.2 f m).1, by have := (h.2 f m).2; omega⟩)]
  exact e

theorem byte_at (d : ByteArray) (o : Nat) :
    (byteArrayRead d o).toUInt64 = (byteArrayReadU64 d (o - o % 8) >>> UInt64.ofNat (8 * (o % 8)))
        &&& 255 := by
  rw [← byte_word _ _ _ (by omega), show o - o % 8 + o % 8 = o by omega]

theorem u16_same {a b : ByteArray} {o : Nat} (h0 : byteArrayRead a o = byteArrayRead b o)
    (h1 : byteArrayRead a (o + 1) = byteArrayRead b (o + 1)) : byteArrayReadU16 a o =
        byteArrayReadU16 b o := by
  rw [byteArrayReadU16, h0, h1]; rfl

theorem u32_same {a b : ByteArray} {o : Nat} (h0 : byteArrayRead a o = byteArrayRead b o)
    (h1 : byteArrayRead a (o + 1) = byteArrayRead b (o + 1)) (h2 : byteArrayRead a (o + 2) =
        byteArrayRead b (o + 2))
    (h3 : byteArrayRead a (o + 3) = byteArrayRead b (o + 3)) : byteArrayReadU32 a o =
        byteArrayReadU32 b o := by
  rw [byteArrayReadU32, h0, h1, h2, h3]; rfl

/-- `byteArrayRead (put d fs) o = b`, by computing the byte of the written word. -/
macro "byte_eq" n:term ", " hn:term : tactic => `(tactic|
  (refine byte_put $n $hn rfl ?_
   simp only [byte_at, look, UInt64.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul,
       Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
     UInt64.reduceOfNat, shr_or, shr_and, or_and, UInt64.and_assoc, UInt64.reduceAnd,
         UInt64.reduceShiftRight,
     UInt64.and_zero, UInt64.or_zero, UInt64.zero_or]) <;> rfl)

/-- An equation between records read from the old and the new data: one goal per named field. -/
macro "named_fields" n:term ", " hn:term : tactic => `(tactic|
  (refine_ands
   all_goals first
     | exact word_keep $n $hn rfl
     | exact pubkey_keep $n $hn rfl
     | byte_eq $n, $hn
     | (apply u16_same <;> byte_eq $n, $hn)
     | (apply u32_same <;> byte_eq $n, $hn)))

open Lean Meta Elab Tactic in
/-- Replace the names a promise uses by what they stand for, in the goal and all hypotheses: integer
constants, `let`s, abbreviations that are propositions, and `<Record>.readBytes`. Definitional
unfolding only. -/
elab "expand_names" : tactic => do
  let int (t : Expr) := [``UInt8, ``UInt16, ``UInt32, ``UInt64].any (t.isConstOf ·)
  let pre (e : Expr) : MetaM TransformStep := do
    if let .fvar x := e then
      if let some v ← x.getValue? then return .visit v
    if e.isAppOfArity ``GetElem.getElem 8 && !(e.getArg! 6).hasFVar then
      if let .lit (.natVal i) ← whnf (e.getArg! 6) then
        let mut l ← whnf (e.getArg! 5)
        for _ in [0:i] do if l.isAppOfArity ``List.cons 3 then l ← whnf l.appArg!
        if l.isAppOfArity ``List.cons 3 then return .visit (l.getArg! 1)
    let .const c _ := e.getAppFn | return .continue
    let some (.defnInfo d) := (← getEnv).find? c | return .continue
    let last := match c with | .str _ s => s | _ => ""
    if e.isConst && int d.type then
      let v ← whnfR d.value
      return if v.isAppOfArity ``OfNat.ofNat 3 then .done v else .visit d.value
    let abbr ← if ← isReducible c then pure ((← inferType e).isProp) else pure false
    let accs := (← instantiateMVars (← inferType e)).isAppOfArity ``List 1 && (←
        inferType e).appArg!.isConstOf ``TxAccMeta
    if last == "readBytes" || abbr || accs then
      if let some v ← delta? e then return .visit v.headBeta
    return .continue
  liftMetaTactic fun g => g.withContext do
    let mut g := g
    for h in (← getLCtx) do
      if h.isImplementationDetail || h.isLet then continue
      let t ← instantiateMVars h.type
      if ← isProp t then g ← g.replaceLocalDeclDefEq h.fvarId (←
          g.withContext (Meta.transform t (pre := pre)))
    let t ← instantiateMVars (← g.getType)
    return [← g.replaceTargetDefEq (← g.withContext (Meta.transform t (pre := pre)))]

theorem acct_of {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty
    k = a := by
  simp only [Chain.acctOrEmpty, h]

theorem byte_put_outside {fs : Contract.Words} (i : Nat) : ∀ {d : ByteArray},
    (∀ f ∈ fs, i < f.1.toNat ∨ f.1.toNat + 8 ≤ i) →
    byteArrayRead (put d fs) i = byteArrayRead d i := by
  induction fs with
  | nil => intros; rfl
  | cons f r ih =>
    intro d h
    rw [put, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
    have := h f List.mem_cons_self
    have hl : (u64ToLeBytes f.2).length = 8 := rfl
    by_cases hj : i < d.size
    · rw [patch_byte hj]
      rcases this with a | b
      · rw [ite_eq_right (by omega)]; simp [byteArrayRead, hj]
      · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]; simp [byteArrayRead, hj]
    · simp [byteArrayRead, patch_size, hj]

theorem byte_keep {d : ByteArray} {fs : Contract.Words} {i : Nat}
    (h : ((fs.map (·.1.toNat)).all fun o => Nat.ble (i + 1) o || Nat.ble (o + 8) i) = true) :
    byteArrayRead (put d fs) i = byteArrayRead d i :=
  byte_put_outside i fun f hf => by
    have := List.all_eq_true.mp h _ (List.mem_map_of_mem hf)
    simpa only [Bool.or_eq_true, Nat.ble_eq, Nat.succ_le_iff] using this

/-- A written word reads back as the value last written to it. -/
theorem word_new {d : ByteArray} {fs : Contract.Words} (n : Nat) {p : Nat} {v : UInt64}
    (hn : n ≤ d.size)
    (h : ((p % 8 == 0 && Nat.ble (p + 8) n) && (fs.map (·.1.toNat)).all fun o =>
        o % 8 == 0 && Nat.ble (o + 8) n) = true)
    (e : look p fs (byteArrayReadU64 d p) = v) : byteArrayReadU64 (put d fs) p = v := by
  simp only [Nat.ble_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map,
      forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  exact (word_put ⟨h.1.1, by omega⟩ fs fun f m =>
      ⟨(h.2 f m).1, by have := (h.2 f m).2; omega⟩).trans e

/-- One field of a record: `t` leaves only facts about offsets, closed by computation. -/
macro "field_by" t:term : tactic => `(tactic|
  ((with_reducible refine $t) <;> (try simp only [List.map, UInt64.reduceToNat]) <;> exact rfl))

/-- A record read from bytes after `put`, compared field by field with the record before. `h : size
≤ d.size`. -/
macro "record_put" n:term ", " h:term : tactic => `(tactic|
  (expand_names
   simp only [UInt64.reduceToNat]
   refine_ands
   all_goals first
     | field_by word_keep $n $h ?_
     | field_by word_new $n $h ?_ ?_
     | field_by pubkey_keep $n $h ?_
     | field_by byte_keep ?_
     | field_by u16_same (byte_keep ?_) (byte_keep ?_)
     | field_by u32_same (byte_keep ?_) (byte_keep ?_) (byte_keep ?_) (byte_keep ?_)))

end Percolator.Core.Proofs.OpOutcomeLib
