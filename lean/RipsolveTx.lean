import Ripsolve
import LeanSVM.Verify.ConstructiveChainAuto
import Lean.Elab.Tactic

/-! Once-only library, second half: from a handler's own `eval` to whole transactions, and from the
eight-byte words it writes to named fields. Nothing here knows any program. -/
namespace Ripsolve
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslEvent

/-! ### Transactions -/

/-- The account under key `k` after a transaction that writes `fs` into the account under `key`. -/
def landed (c : Chain) (ms : List TxAccMeta) (key : Pubkey) (fs : Contract.Words) (k : Pubkey) : Option ChainAcct :=
  if metaIsWritable ms k then
    let r := if k = key then { c.acctOrEmpty k with data := put (c.acctOrEmpty k).data fs } else c.acctOrEmpty k
    if r.lamports == 0 then none else some r
  else c.accts k

theorem apply_words_db (key : Pubkey) (fs : Contract.Words) (db : AccountDb) (k : Pubkey) :
    (Contract.words key fs).apply db k = if k = key then { db k with data := put (db k).data fs } else db k := by
  induction fs generalizing db with
  | nil => split <;> rfl
  | cons f r ih =>
    simp only [Contract.words, Contract.apply, ih, put]
    split <;> rfl

/-- What a transaction did, given the refinement theorem for its handler: either `eval` succeeded and exactly
its words landed, or `eval` failed and nothing changed. -/
theorem outcome {α β : Type} {len : UInt64} {n : Nat} {h : VerifiedHandlerEv (Fin n) len α β}
    (safe : h.toUpdateEv.Safe) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {index : Fin n → Fin ms.length} {slot : UInt64} {ok : Bool} {res : Pubkey → Option ChainAcct}
    (r : (h.model (Query.inputs c ms sg ix pid index) slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c ok res) :
    (ok = true ∧ ∃ fs ev, h.toUpdateEv.eval (Query.inputs c ms sg ix pid index) slot = .ok (fs, ev) ∧
      ∀ k, res k = landed c ms ms[(index h.target).val].key fs k) ∨
    (ok = false ∧ (∀ fs ev, h.toUpdateEv.eval (Query.inputs c ms sg ix pid index) slot ≠ .ok (fs, ev)) ∧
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
    have hm : h.model (Query.inputs c ms sg ix pid index) slot = Contract.words ms[(index h.target).val].key fs := by
      show Query.Update.contract _ (h.toUpdateEv.evalWords _ slot) = _
      simp only [UpdateEv.evalWords, e, Query.Update.contract]
      rfl
    obtain ⟨wr, own, fit⟩ := safe _ slot fs ev e
    have ht : ok = true := en.mpr (by rw [hm]; exact Contract.words_enabled wr own fit)
    refine .inl ⟨ht, fs, ev, rfl, fun k => ?_⟩
    rw [hres, ht, hm]
    simp only [↓reduceIte, Contract.commit, landed, apply_words_db]

/-- An account that exists and holds lamports is still there afterwards, with the words written into it. -/
theorem landed_key {c : Chain} {ms : List TxAccMeta} {key : Pubkey} {fs : Contract.Words} {a : ChainAcct}
    (ha : c.accts key = some a) (hw : metaIsWritable ms key = true) (hl : a.lamports ≠ 0) :
    landed c ms key fs key = some { a with data := put a.data fs } := by
  have hc : c.acctOrEmpty key = a := by simp only [Chain.acctOrEmpty, ha]
  simp only [landed, hw, hc, ↓reduceIte, beq_iff_eq, hl]

theorem landed_other {c : Chain} {ms : List TxAccMeta} {key k : Pubkey} {fs : Contract.Words}
    (hw : metaIsWritable ms k = false) : landed c ms key fs k = c.accts k := by
  simp only [landed, hw, Bool.false_eq_true, ↓reduceIte]

/-! ### Named fields -/

theorem word_keep {d : ByteArray} {fs : Contract.Words} (n : Nat) {p : Nat} (hn : n ≤ d.size)
    (h : ((p % 8 == 0 && Nat.ble (p + 8) n) && (fs.map (·.1.toNat)).all fun o => o % 8 == 0 && Nat.ble (o + 8) n && o != p) = true) :
    byteArrayReadU64 (put d fs) p = byteArrayReadU64 d p := by
  simp only [Nat.ble_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map, forall_exists_index,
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
  simp only [Nat.ble_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
  obtain ⟨⟨h8, hp⟩, hf⟩ := h
  have w (i : Nat) (hi : i % 8 = 0 ∧ i + 8 ≤ 32) : byteArrayReadU64 (put d fs) (p + i) = byteArrayReadU64 d (p + i) := by
    refine word_keep n hn ?_
    simp only [Nat.ble_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, bne_iff_ne]
    exact ⟨⟨by omega, by omega⟩, fun f m => ⟨(hf f m).1, by have := (hf f m).2; omega⟩⟩
  have w0 := w 0 (by omega)
  rw [Nat.add_zero] at w0
  rw [byteArrayReadPubkey, w0, w 8 (by omega), w 16 (by omega), w 24 (by omega)]
  rfl

/-- One byte of the new data, read off the new value of its word. -/
theorem byte_put {d : ByteArray} {fs : Contract.Words} (n : Nat) {o : Nat} (hn : n ≤ d.size)
    (h : (Nat.ble (o - o % 8 + 8) n && (fs.map (·.1.toNat)).all fun q => q % 8 == 0 && Nat.ble (q + 8) n) = true)
    {b : UInt8} (e : (look (o - o % 8) fs (byteArrayReadU64 d (o - o % 8)) >>> UInt64.ofNat (8 * (o % 8))) &&& 255 = b.toUInt64) :
    byteArrayRead (put d fs) o = b := by
  simp only [Nat.ble_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂] at h
  have ho : o = (o - o % 8) + o % 8 := by omega
  rw [ho, byte_iff _ _ _ (by omega), word_put ⟨by omega, by omega⟩ fs (fun f m => ⟨(h.2 f m).1, by have := (h.2 f m).2; omega⟩)]
  exact e

theorem byte_at (d : ByteArray) (o : Nat) :
    (byteArrayRead d o).toUInt64 = (byteArrayReadU64 d (o - o % 8) >>> UInt64.ofNat (8 * (o % 8))) &&& 255 := by
  rw [← byte_word _ _ _ (by omega), show o - o % 8 + o % 8 = o by omega]

theorem u16_same {a b : ByteArray} {o : Nat} (h0 : byteArrayRead a o = byteArrayRead b o)
    (h1 : byteArrayRead a (o + 1) = byteArrayRead b (o + 1)) : byteArrayReadU16 a o = byteArrayReadU16 b o := by
  rw [byteArrayReadU16, h0, h1]; rfl

theorem u32_same {a b : ByteArray} {o : Nat} (h0 : byteArrayRead a o = byteArrayRead b o)
    (h1 : byteArrayRead a (o + 1) = byteArrayRead b (o + 1)) (h2 : byteArrayRead a (o + 2) = byteArrayRead b (o + 2))
    (h3 : byteArrayRead a (o + 3) = byteArrayRead b (o + 3)) : byteArrayReadU32 a o = byteArrayReadU32 b o := by
  rw [byteArrayReadU32, h0, h1, h2, h3]; rfl

/-- `byteArrayRead (put d fs) o = b`, by computing the byte of the written word. -/
macro "byte_eq" n:term ", " hn:term : tactic => `(tactic|
  (refine byte_put $n $hn rfl ?_
   simp only [byte_at, look, UInt64.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
     UInt64.reduceOfNat, shr_or, shr_and, or_and, UInt64.and_assoc, UInt64.reduceAnd, UInt64.reduceShiftRight,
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

/-! ### Reading a promise -/

open Lean Meta Elab Tactic in
/-- Replace the names a promise uses by what they stand for, in the goal and all hypotheses: integer constants,
`let`s, abbreviations that are propositions, and `<Record>.readBytes`. Definitional unfolding only. -/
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
    let accs := (← instantiateMVars (← inferType e)).isAppOfArity ``List 1 && (← inferType e).appArg!.isConstOf ``TxAccMeta
    if last == "readBytes" || abbr || accs then
      if let some v ← delta? e then return .visit v.headBeta
    return .continue
  liftMetaTactic fun g => g.withContext do
    let mut g := g
    for h in (← getLCtx) do
      if h.isImplementationDetail || h.isLet then continue
      let t ← instantiateMVars h.type
      if ← isProp t then g ← g.replaceLocalDeclDefEq h.fvarId (← g.withContext (Meta.transform t (pre := pre)))
    let t ← instantiateMVars (← g.getType)
    return [← g.replaceTargetDefEq (← g.withContext (Meta.transform t (pre := pre)))]

theorem acct_of {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp only [Chain.acctOrEmpty, h]

open Lean Meta Elab Tactic in
/-- For every hypothesis `c.accts k = some a`, use `a` for that account everywhere. -/
elab "use_accounts" : tactic => withMainContext do
  for h in (← getLCtx) do
    if let some (_, l, r) := (← instantiateMVars h.type).eq? then
      if l.isAppOf ``Chain.accts && r.isAppOf ``Option.some then
        let e ← mkAppM ``acct_of #[h.toExpr]
        evalTactic (← `(tactic| simp only [$(← Term.exprToSyntax e):term] at *))

theorem u8_eq (a b : UInt8) : a = b ↔ a.toUInt64 = b.toUInt64 := UInt8.toUInt64_inj.symm
theorem u32_eq (d : ByteArray) (o : Nat) (n : UInt32) :
    byteArrayReadU32 d o = n ↔ (byteArrayReadU64 d o >>> 0) &&& 0xFFFFFFFF = n.toUInt64 := tag_iff d o n

/-- Constant folding on offsets, shifts and masks. -/
macro "fold_offsets" : tactic => `(tactic|
  simp only [u8_eq, u32_eq, byte_at, ne_eq, UInt64.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv,
    UInt64.reduceOfNat, UInt8.toUInt64_ofNat, UInt32.toUInt64_ofNat] at *)

/-- Proves a promise about whole transactions from the two cases of `outcome`. `ok`: the call went through, `q` holds and
`r` says what landed. Otherwise `q` fails and `r` says nothing changed. -/
macro "settle" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" ok:ident q:ident r:ident n:term : tactic => `(tactic|
  first
    | exact ⟨$ok, $r⟩
    | (exfalso; clear $r; fold_offsets
       first
         | (refine $q ?_; refine_ands <;> first | assumption | (simp [metaIsWritable, *]; done) | rip)
         | (simp only [not_and_or] at *; grind)
         | (repeat obtain ⟨_, $q⟩ := $q
            rip))
    | (refine ⟨$ok, ⟨_, ($r _).trans (landed_key (by assumption) (by simp [metaIsWritable]) (by assumption)), ?_⟩,
         fun k hk => ($r k).trans (landed_other (by simp [metaIsWritable, Ne.symm hk]))⟩
       have hn : $n ≤ ByteArray.size _ := Nat.le_of_eq (Eq.symm (by assumption))
       (try dsimp only [$xs,*])
       simp only [UInt64.reduceToNat, UInt64.reduceSub, UInt64.reduceMul]
       congr 1
       named_fields $n, hn))

/-- Proves a promise about whole transactions, read with `t`, the generated transaction lemma of the operation. -/
macro "promise" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" t:ident n:term : tactic => `(tactic|
  (intros
   rcases $t (by assumption) (by exact Nat.succ_le_succ (Nat.zero_le _)) (by assumption) (by assumption) with ⟨ok, q, r⟩ | ⟨ok, q, r⟩
   all_goals
     dsimp only [$xs,*, Query.inputs, VerifiedHandler.prefixIndex, World.word, World.size] at *
     expand_names
     try dsimp only at *
     use_accounts
   all_goals settle [$xs,*, World.word, World.size] ok q r $n))

/-! ### A whole record after `put` -/

theorem byte_put_outside {fs : Contract.Words} (i : Nat) : ∀ {d : ByteArray}, (∀ f ∈ fs, i < f.1.toNat ∨ f.1.toNat + 8 ≤ i) →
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
theorem word_new {d : ByteArray} {fs : Contract.Words} (n : Nat) {p : Nat} {v : UInt64} (hn : n ≤ d.size)
    (h : ((p % 8 == 0 && Nat.ble (p + 8) n) && (fs.map (·.1.toNat)).all fun o => o % 8 == 0 && Nat.ble (o + 8) n) = true)
    (e : look p fs (byteArrayReadU64 d p) = v) : byteArrayReadU64 (put d fs) p = v := by
  simp only [Nat.ble_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  exact (word_put ⟨h.1.1, by omega⟩ fs fun f m => ⟨(h.2 f m).1, by have := (h.2 f m).2; omega⟩).trans e

/-- A record read from bytes after `put`, compared field by field with the record before. `h : size ≤ d.size`. -/
macro "record_put" n:term ", " h:term : tactic => `(tactic|
  (expand_names
   simp only [UInt64.reduceToNat]
   refine_ands
   all_goals first
     | ((with_reducible refine word_keep $n $h ?_) <;> (try simp only [List.map, UInt64.reduceToNat]) <;> exact rfl)
     | ((with_reducible refine word_new $n $h ?_ ?_) <;> (try simp only [List.map, UInt64.reduceToNat]) <;> exact rfl)
     | ((with_reducible refine pubkey_keep $n $h ?_) <;> (try simp only [List.map, UInt64.reduceToNat]) <;> exact rfl)
     | ((with_reducible refine byte_keep ?_) <;> (try simp only [List.map, UInt64.reduceToNat]) <;> exact rfl)
     | ((with_reducible refine u16_same (byte_keep ?_) (byte_keep ?_)) <;> (try simp only [List.map, UInt64.reduceToNat]) <;> exact rfl)
     | ((with_reducible refine u32_same (byte_keep ?_) (byte_keep ?_) (byte_keep ?_) (byte_keep ?_)) <;> (try simp only [List.map, UInt64.reduceToNat]) <;> exact rfl)))

end Ripsolve
