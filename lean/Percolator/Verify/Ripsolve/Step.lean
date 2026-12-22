import Percolator.Verify.Ripsolve.Leaves
import Percolator.Audit.ExitStep
/-! Proof tool, not part of any promise. `step_from NAME (by ripsolve)` proves an op's `ExitStepIff` from the tree that `#read_handler NAME`
read: at every leaf the checks passed on the way decide `Enabled` and give the values in `Effect`. -/
namespace Ripsolve.Any
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto Percolator.Audit

/-- The writes to account data, without the new balances. -/
def dataOf {n : Nat} (ws : List (Wr n)) : List (Wr n) := ws.filter fun w => Nat.blt w.off LAM
/-- The balance `l` of account `i` after the payments. -/
def paid {n : Nat} (l : UInt64) (i : Fin n) : List (Pay n) → UInt64
  | [] => l
  | p :: ps => paid (if i = p.src then l - p.amount else if i = p.dst then l + p.amount else l) i ps

/-- `T` succeeds exactly when `En`, then writes `W` and pays `P`. -/
def Rule {n : Nat} (x : Query.Inputs (Fin n)) (En : Prop) (W : List (Wr n)) (P : List (Pay n)) : Res n → Prop
  | .err _ => ¬ En
  | .done ws => En ∧ dataOf ws = W.reverse ∧ ∀ i, lam (x.acct i).lamports i ws = paid (x.acct i).lamports i P
  | .call .. | .fails => False
theorem rule_ite {n : Nat} {x : Query.Inputs (Fin n)} {En : Prop} {W : List (Wr n)} {P : List (Pay n)} {C : Prop} [Decidable C] {A B : Res n}
    (a : C → Rule x En W P A) (b : ¬ C → Rule x En W P B) : Rule x En W P (if C then A else B) := by
  split
  · exact a ‹_›
  · exact b ‹_›
theorem wr_congr {n : Nat} {i : Fin n} {o : Nat} {v w : List UInt8} {ws vs : List (Wr n)} (lt : Nat.blt o LAM = true) (h : v = w) (t : dataOf ws = vs) :
    dataOf (⟨i, o, v⟩ :: ws : List (Wr n)) = ⟨i, o, w⟩ :: vs := by rw [← h, ← t]; exact List.filter_cons_of_pos lt
theorem wr_pay {n : Nat} {i : Fin n} {b : List UInt8} {ws vs : List (Wr n)} (t : dataOf ws = vs) : dataOf (⟨i, LAM, b⟩ :: ws : List (Wr n)) = vs := by
  rw [← t]; exact List.filter_cons_of_neg (by decide : ¬ Nat.blt LAM LAM = true)
/-- Without a new balance every balance stays. -/
theorem still {n : Nat} {l : Fin n → UInt64} : ∀ {ws : List (Wr n)}, (ws.all fun w => Nat.blt w.off LAM) = true → ∀ i, lam (l i) i ws = l i
  | [], _, _ => rfl
  | w :: ws, h, i => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [lam_miss fun e => absurd h.1 (by rw [e.2]; decide)]; exact still h.2 i
theorem fin_none {n : Nat} {Q : Fin n → Prop} : ∀ j, j < 0 → ∀ h : j < n, Q ⟨j, h⟩ := fun _ h => absurd h (Nat.not_lt_zero _)
theorem fin_next {n : Nat} {Q : Fin n → Prop} {k : Nat} (a : ∀ j, j < k → ∀ h : j < n, Q ⟨j, h⟩) (b : ∀ h : k < n, Q ⟨k, h⟩) :
    ∀ j, j < k + 1 → ∀ h : j < n, Q ⟨j, h⟩ := fun j l h => (Nat.lt_succ_iff_lt_or_eq.mp l).elim (fun l => a j l h) fun e => by subst e; exact b h
theorem fin_all {n : Nat} {Q : Fin n → Prop} (a : ∀ j, j < n → ∀ h : j < n, Q ⟨j, h⟩) : ∀ i, Q i := fun i => a i.val i.isLt i.isLt

theorem dat_dataOf {n : Nat} {d : ByteArray} (s : d.size < LAM) (i : Fin n) : ∀ ws : List (Wr n), dat d i (dataOf ws) = dat d i ws
  | [] => rfl
  | w :: ws => by
    have ih := dat_dataOf s i ws
    unfold dataOf at *
    by_cases l : Nat.blt w.off LAM = true
    · rw [List.filter_cons_of_pos (p := fun w : Wr n => Nat.blt w.off LAM) l, dat, dat, ih]
    · rw [List.filter_cons_of_neg (p := fun w : Wr n => Nat.blt w.off LAM) l, ih, dat]
      split
      · have big : LAM ≤ w.off := Nat.le_of_not_lt fun h => l (Nat.ble_eq_true_of_le h)
        refine byteArray_ext_of_read_eq (by simp) fun k hk => ?_
        rw [patch_byte hk, ite_eq_right (by rw [dat_size] at hk; omega), byteArrayRead, dite_eq_left hk]
      · rfl
theorem pays_at {n : Nat} {x : Query.Inputs (Fin n)} (inj : ∀ i j, x.key i = x.key j → i = j) (i : Fin n) : ∀ (P : List (Pay n)) (db : AccountDb),
    (pays x P).apply db (x.key i) = { db (x.key i) with lamports := paid (db (x.key i)).lamports i P }
  | [], _ => rfl
  | p :: ps, db => by
    simp only [pays, Contract.apply]
    rw [pays_at inj i ps]
    simp only [paid]
    by_cases a : i = p.src
    · rw [ite_eq_left (congrArg x.key a), ite_eq_left a]
    · rw [ite_eq_right (fun e => a (inj _ _ e)), ite_eq_right a]
      by_cases b : i = p.dst
      · rw [ite_eq_left (congrArg x.key b), ite_eq_left b]
      · rw [ite_eq_right (fun e => b (inj _ _ e)), ite_eq_right b]
theorem pays_off {n : Nat} {x : Query.Inputs (Fin n)} {k : Pubkey} (no : ∀ i, k ≠ x.key i) : ∀ (P : List (Pay n)) (db : AccountDb), (pays x P).apply db k = db k
  | [], _ => rfl
  | p :: ps, db => by
    simp only [pays, Contract.apply]
    rw [pays_off no ps]
    rw [ite_eq_right (no _), ite_eq_right (no _)]
theorem fits_of {n : Nat} {x : Query.Inputs (Fin n)} (inj : ∀ i j, x.key i = x.key j → i = j) {db : AccountDb} (ac : ∀ i, x.acct i = db (x.key i))
    (small : ∀ i, (x.acct i).data.size < LAM) {ws ds : List (Wr n)} {P : List (Pay n)} (d : dataOf ws = ds)
    (l : ∀ i, lam (x.acct i).lamports i ws = paid (x.acct i).lamports i P) : Fits x ws db ((Contract.seq (con x ds) (pays x P)).apply db) := by
  subst d
  refine ⟨fun i => ?_, fun k no => ?_⟩
  · have s := small i
    have e := l i
    rw [ac i] at s e
    simp only [Contract.apply]
    rw [pays_at inj, con_at inj, dat_dataOf s, e]
  · simp only [Contract.apply]
    rw [pays_off no, con_off _ no]

theorem ran {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    {S : StrictInput.Prefix n c ms sg ix pid} {hl : n ≤ ms.length} {prog : Ptr → SolanaM Unit} {T : Res n} {En : Prop} {W : List (Wr n)} {P : List (Pay n)}
    (sim : Sim S defaultCpiHandler hl (prog ACC_MEM_LO (S.slots.sPreCpi defaultCpiHandler)) T) (h : Rule (inp c ms sg ix pid hl) En W P T) :
    (Contract.succeeded (prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = true ↔ En) ∧
    (En → (executeChainTxn c pid prog ms sg ix).accts = (Contract.seq (con (inp c ms sg ix pid hl) W.reverse) (pays (inp c ms sg ix pid hl) P)).commit ⟨pid, ms, sg⟩ c) ∧
    (¬ En → (executeChainTxn c pid prog ms sg ix).accts = c.accts) := by
  have d := tx_does sim
  cases T with
  | err e =>
    obtain ⟨t, r⟩ := sim
    change prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = _ at r
    rw [r]; exact ⟨⟨nofun, fun e => absurd e h⟩, fun e => absurd e h, fun _ => d.2⟩
  | done ws =>
    obtain ⟨t, room, r, -⟩ := sim
    change prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = _ at r
    rw [r]; exact ⟨⟨fun _ => h.1, fun _ => rfl⟩, fun _ => d.2.2 _ (fits_of (prefix_inj S hl) (fun _ => rfl)
      (fun i => by have := (slotp_nat S hl i).2.1; unfold LAM; omega) h.2.1 h.2.2), fun e => absurd h.1 e⟩
  | call | fails => exact h.elim

theorem wide_ix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (b : AgaveTxBounds c ms sg ix) : (UInt64.ofNat ix.size).toNat = ix.size := by
  have := b.2.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem wide_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (b : AgaveTxBounds c ms sg ix) {i : Nat} (h : i < ms.length) :
    (UInt64.ofNat (c.acctOrEmpty (keyAt ms i h)).data.size).toNat = (c.acctOrEmpty (keyAt ms i h)).data.size := by
  have := b.2.1 ms[i] (List.getElem_mem h)
  change (c.acctOrEmpty (keyAt ms i h)).data.size + _ < _ at this
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) this)]

/-- The generic statement for one case, from what the reader proves (`reads`, `refuses`) and the rule at every leaf. -/
theorem step_case {n : Nat} {prog : Ptr → SolanaM Unit} {op : UInt8} {k : Case n} {En : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {W : Query.Inputs (Fin n) → Chain → List (Wr n)} {P : Query.Inputs (Fin n) → Chain → List (Pay n)}
    (T : Chain → (ms : List TxAccMeta) → List Pubkey → ByteArray → Pubkey → n ≤ ms.length → Res n)
    (reads : ∀ c ms sg ix pid hl (S : StrictInput.Prefix n c ms sg ix pid) (cpi : VerifyCpiHandler), byteArrayRead ix 0 = op →
      k.lenOk ms.length → k.When (inp c ms sg ix pid hl) → Sim S cpi hl (prog ACC_MEM_LO (S.slots.sPreCpi cpi)) (T c ms sg ix pid hl))
    (refuses : ∀ c ms sg ix pid (_ : AgaveTxBounds c ms sg ix) (cpi : VerifyCpiHandler), byteArrayRead ix 0 = op →
      (ms.length < k.minLen ∨ k.Has c pid ms sg ix ∧ StrictInput.Aliased n ms) → ∃ e t, prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .err e t)
    (rule : ∀ c ms sg ix pid (hl : n ≤ ms.length), AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op → k.When (inp c ms sg ix pid hl) →
      Rule (inp c ms sg ix pid hl) (En (inp c ms sg ix pid hl) ⟨pid, ms, sg⟩ c) (W (inp c ms sg ix pid hl) c) (P (inp c ms sg ix pid hl) c) (T c ms sg ix pid hl)) :
    CaseStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) k En (WritesPays W P) := by
  have run : ∀ c pid ms sg ix, ProgramDispatch.run ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = executeChainTxn c pid prog ms sg ix := fun c pid ms sg ix => by
    simp only [ProgramDispatch.run, ProgramDispatch.exec, serializeTxWithCpi_default]; rfl
  have no : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → byteArrayRead ix 0 = op → (ms.length < k.minLen ∨ k.Has c pid ms sg ix ∧ StrictInput.Aliased n ms) →
      ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = false ∧ (ProgramDispatch.run ⟨prog, defaultCpiHandler⟩ c pid ms sg ix).accts = c.accts := by
    intro c pid ms sg ix b o h
    obtain ⟨e, t, r⟩ := refuses c ms sg ix pid b defaultCpiHandler o h
    simp only [ProgramDispatch.ok, ProgramDispatch.run, ProgramDispatch.exec, r]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, fun c pid ms sg ix b _ o h d => no _ _ _ _ _ b o (.inr ⟨h, (dupViolates_iff_aliased_distinct.mp d).2⟩), fun c pid ms sg ix b _ o s => no _ _ _ _ _ b o (.inl s)⟩
  intro c pid ms sg ix S pos o len x s when_
  have m := ran (reads c ms sg ix pid S.lenLe S.toStrict defaultCpiHandler o len when_) (rule c ms sg ix pid S.lenLe S.bounds pos o when_)
  rw [run]
  exact ⟨m.1, m.2.2, m.2.1⟩

/-- An operation with one case only: `ExitStepIff` itself. -/
theorem step_pays {n : Nat} {prog : Ptr → SolanaM Unit} {op : UInt8} {En : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {W : Query.Inputs (Fin n) → Chain → List (Wr n)} {P : Query.Inputs (Fin n) → Chain → List (Pay n)}
    (T : Chain → (ms : List TxAccMeta) → List Pubkey → ByteArray → Pubkey → n ≤ ms.length → Res n)
    (reads : ∀ c ms sg ix pid hl (S : StrictInput.Prefix n c ms sg ix pid) (cpi : VerifyCpiHandler), byteArrayRead ix 0 = op →
      Sim S cpi hl (prog ACC_MEM_LO (S.slots.sPreCpi cpi)) (T c ms sg ix pid hl))
    (refuses : ∀ c ms sg ix pid (_ : AgaveTxBounds c ms sg ix) (cpi : VerifyCpiHandler), byteArrayRead ix 0 = op →
      (ms.length < n ∨ n ≤ ms.length ∧ StrictInput.Aliased n ms) → ∃ e t, prog ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .err e t)
    (rule : ∀ c ms sg ix pid (hl : n ≤ ms.length), AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      Rule (inp c ms sg ix pid hl) (En (inp c ms sg ix pid hl) ⟨pid, ms, sg⟩ c) (W (inp c ms sg ix pid hl) c) (P (inp c ms sg ix pid hl) c) (T c ms sg ix pid hl)) :
    ExitStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) (fun _ _ _ => True) En none (WritesPays W P) := by
  have h := step_case (k := ⟨(n ≤ ·), n, fun _ => True⟩) T (fun c ms sg ix pid hl S cpi o _ _ => reads c ms sg ix pid hl S cpi o)
    (fun c ms sg ix pid b cpi o h => refuses c ms sg ix pid b cpi o (h.imp id fun ⟨⟨hl, _⟩, a⟩ => ⟨hl, a⟩)) (fun c ms sg ix pid hl b pos o _ => rule c ms sg ix pid hl b pos o)
  refine ⟨?_, fun c pid ms sg ix b pos o d => h.2.1 c pid ms sg ix b pos o ⟨d.1, d.1, trivial⟩ d, h.2.2⟩
  intro c pid ms sg ix S pos o idx x s _
  have m := h.1 c pid ms sg ix S pos o S.lenLe trivial
  simp only [SplPre, and_true]
  refine ⟨m.1, ?_, m.2.1, m.2.2⟩
  rw [Bool.eq_false_iff]; exact not_congr m.1

/-- The same without payments. -/
theorem step_of {n : Nat} {prog : Ptr → SolanaM Unit} {op : UInt8} {En : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {W : Query.Inputs (Fin n) → Chain → List (Wr n)}
    (h : ExitStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) (fun _ _ _ => True) En none (WritesPays W fun _ _ => [])) :
    ExitStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) (fun _ _ _ => True) En none (Writes W) := h

/-- The same for one case. -/
theorem case_of {n : Nat} {prog : Ptr → SolanaM Unit} {op : UInt8} {k : Case n} {En : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {W : Query.Inputs (Fin n) → Chain → List (Wr n)}
    (h : CaseStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) k En (WritesPays W fun _ _ => [])) :
    CaseStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) k En (Writes W) := h

namespace Follow
open Lean Meta Elab Term Ripsolve.Any.Read

/-- `[a, b, …]` -/
partial def items (e : Expr) : Option (List Expr) :=
  match e.getAppFnArgs with
  | (``List.nil, _) => some []
  | (``List.cons, #[_, a, l]) => (a :: ·) <$> items l
  | _ => none

/-- The same for a list in the statement, which can be put together with `++`. -/
partial def itemsOf (e : Expr) : MetaM (Option (List Expr)) := do
  match (← whnf e).getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, a, l]) => return (← itemsOf l).map (a :: ·)
  | _ => return none

def num (e : Expr) : MetaM (Option Nat) := do return (← withTransparency .all (whnf e)).rawNatLit?

partial def walkRule (R T : Expr) (facts : List (Expr × Expr)) (k : List (Expr × Expr) → Expr → Expr → MetaM Expr) : MetaM Expr := do
  match T.getAppFnArgs with
  | (``ite, #[_, C, i, A, B]) =>
    let side (C A : Expr) := withLocalDeclD `h C fun h => do mkLambdaFVars #[h] (← walkRule R A (facts ++ [(C, h)]) k)
    let #[n, x, En, W, P] := R.getAppArgs | throwError "rule"
    mkAppOptM ``rule_ite #[n, x, En, W, P, C, i, A, B, ← side C A, ← side (mkApp (Lean.mkConst ``Not) C) B]
  | _ => k facts T (.app R T)

/-- For the bytes `v` and `w` of one field: `f`, `a` and `b` with `v = f a` and `w = f b`. -/
def field (v w : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match v.getAppFnArgs, w.getAppFnArgs with
  | (``List.cons, #[t, a, l]), (``List.cons, #[_, b, l']) =>
    if l.isAppOf ``List.nil && l'.isAppOf ``List.nil then return some (← withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (← mkAppM ``List.cons #[x, l]), a, b) else return none
  | (``List.replicate, #[t, m, z]), (``List.replicate, #[_, m', z']) =>
    if (← num m) == (← num m') then return some (.app (mkApp (Lean.mkConst ``List.replicate [0]) t) m, z, z') else return none
  | (f, #[a]), (g, #[b]) => if f == g && [``u64ToLeBytes, ``u32ToLeBytes, ``pubkeyToBytes].contains f then return some (v.getAppFn, a, b) else return none
  | _, _ => return none

/-- The balance `l` of account `k` after the payments. -/
def payments (l : Expr) (k : Nat) (ps : List Expr) : MetaM Expr := do
  let mut l := l
  for p in ps do
    let #[_, s, d, a] := (← whnf p).getAppArgs | throwError "a payment must be `⟨from, to, amount⟩`:{indentExpr p}"
    if (← num (← mkAppM ``Fin.val #[s])) == some k then l ← mkAppM ``HSub.hSub #[l, a]
    else if (← num (← mkAppM ``Fin.val #[d])) == some k then l ← mkAppM ``HAdd.hAdd #[l, a]
  return l

/-- The balance before, for each account. -/
def lamOf (x : Expr) (n : Nat) : MetaM Expr := withLocalDeclD `i (mkApp (Lean.mkConst ``Fin) (mkNatLit n)) fun i => do
  mkLambdaFVars #[i] (← mkAppM ``ChainAcct.lamports #[← mkAppM ``Query.Inputs.acct #[x, i]])

/-- What the leaves need to know about the transaction. -/
def setup (c ms sg ix pid hl op after : Expr) (n : Nat) (b : Expr) : MetaM Ctx := do
  let thms ← (simpNames ++ [``UInt64.sub_self, ``u32_eq, ``ite_prop, ``dat_size]).foldlM (fun (s : SimpTheorems) n => s.addConst n) {}
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let keys ← (Array.range n).mapM fun i => do
    let lt ← mkAppM ``Nat.lt_of_lt_of_le #[mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit (i + 1)) (mkRawNatLit n) rflTrue, hl]
    let lt ← mkExpectedTypeHint lt (← mkAppM ``LT.lt #[mkNatLit i, ← mkAppM ``List.length #[ms]])
    mkAppM ``keyAt #[ms, mkNatLit i, lt]
  let wide ← ((← mkAppM ``wide_ix #[b]) :: (← keys.toList.mapM fun k => mkAppM ``wide_data #[b, k.appArg!])).toArray.mapM fun h => do
    return ((← inferType h).getArg! 1 |>.appArg!, h)
  return { c, ms, sg, ix, pid, S := op, hl, n, after, keys, simp := ctx, procs := #[← Simp.getSimprocs], seen := ← IO.mkRef {}, wide }

/-- Everything of `step_of` but the leaves, which `finish` gets with the tree, `Enabled`, `Effect` and the transaction (c ms sg ix pid hl). -/
def stepWith (nm : Ident) (expected : Expr) (finish : Array Expr → Ctx → Expr → Expr → Expr → Expr → Array (Leaf × Expr) → TermElabM Unit) : TermElabM Expr := do
    let tree ← realizeGlobalConstNoOverload (mkIdent (nm.getId ++ `tree))
    let refuses := Lean.mkConst (tree.getPrefix ++ `refuses)
    if let some (.defnInfo d) := (← getEnv).find? (tree.getPrefix ++ `accepts) then
      if let .lit (.strVal why) := d.value then throwError "no rejection lemma: {why}"
    let expected ← instantiateMVars expected
    let T0 := Lean.mkConst tree
    let one := (expected.find? (·.isConstOf ``CaseStepIff)).isNone
    let all ← `($(mkIdent (if one then ``step_pays else ``step_case)) $(mkIdent tree) $(mkIdent (tree.getPrefix ++ `reads)) $(mkIdent refuses.constName!) ?rule)
    let part ← elabTermEnsuringType (← if (expected.find? (·.isConstOf ``WritesPays)).isSome then pure all else if one then `(step_of $all) else `(case_of $all)) expected
    synthesizeSyntheticMVarsNoPostponing
    let some rule := (← getMVarsNoDelayed part)[0]? | throwError "step"
    let ruleT ← instantiateMVars (← rule.getType)
    let leaves : IO.Ref (Array (Leaf × Expr)) ← IO.mkRef #[]
    let pf ← forallTelescope ruleT fun xs G => do
      let #[c, ms, sg, ix, pid, hl, b, pos, op] := xs.extract 0 9 | throwError "rule"
      let R := G.appFn!
      let #[nE, xIn, En, W, P] := R.getAppArgs | throwError "rule"
      let some n ← lit? nE | throwError "account count"
      let some T ← unfoldDefinition? (mkAppN T0 #[c, ms, sg, ix, pid, hl]) | throwError "tree"
      let En' ← Flat.openAll {} En.headBeta
      let W' ← Flat.openAll {} W.headBeta
      let some pays ← itemsOf P.headBeta | throwError "the payments must be a plain list:{indentExpr P}"
      withLocalDeclD `after (Lean.mkConst ``Chain) fun after => do
      let x ← setup c ms sg ix pid hl op after n b
      let x ← match xs[9]? with | some w => do pure { x with most := ← caseCount ((← inferType w).getArg! 1) } | none => pure x
      let ns ← IO.mkRef {}
      let mut prem ← [pos, op].mapM fun h => return (← inferType h, h)
      if let some w := xs[9]? then prem := prem ++ (← openedParts (← inferType w) w)
      let none_ ← mkAppOptM ``List.nil #[← mkAppM ``Wr #[mkNatLit n]]
      let close (facts : List (Expr × Expr)) (g : Expr) : MetaM Expr := do
        match ← leaf x ns facts g with
        | .inr p => return p
        | .inl l => hole leaves l
      let body ← walkRule R T prem fun facts L want => do
        match L.getAppFnArgs with
        | (``Res.err, _) => mkExpectedTypeHint (← close facts (mkApp (Lean.mkConst ``Not) En')) want
        | (``Res.done, #[_, ws]) =>
          let some all := items ws | throwError "writes"
          let mine ← all.filterM fun a => return (← num (a.getArg! 2)) != some LAM
          let some spec ← itemsOf W' | throwError "the written fields must be a plain list:{indentExpr W'}"
          let order : MetaM Unit := throwError "Effect must list the fields that the handler writes, in its order"
          if mine.length != spec.length then order
          let mut eqs := []
          for (a, b) in mine.zip spec.reverse do
            let #[_, i, o, v] := a.getAppArgs | throwError "write"
            let #[_, j, q, w] := (← whnf b).getAppArgs | throwError "write"
            unless (← isDefEq i j) && (← num o) == (← num q) do order
            let w ← if w.isAppOf ``List.cons || v.isAppOf w.getAppFn.constName! then pure w else whnf w
            -- the value written, and the bytes as a function of it
            let some (f, v', w') ← field v w | throwError "Effect and the handler write a field of another width at offset {← num o} of account {i}:{indentExpr v}\nand{indentExpr w}"
            eqs := (i, o, v, w, f, v', w') :: eqs
          let goal ← eqs.foldlM (init := Lean.mkConst ``True) fun E (_, _, _, _, _, v, w) => return mkAnd (← mkEq v w) E
          -- the balances: what the program stored against what the payments leave
          let mut bals : List (Expr × Expr × Expr × Expr) := []
          for k in [0:n] do
            if pays.isEmpty && mine.length == all.length then break
            let i ← mkAppM ``Fin.ofNat #[mkNatLit n, mkNatLit k]
            let l ← mkAppM ``ChainAcct.lamports #[← mkAppM ``Query.Inputs.acct #[xIn, i]]
            let (v, hv) ← balance l i k ws
            let u ← payments l k pays
            bals := (v, u, hv, ← mkExpectedTypeHint (← mkEqRefl u) (← mkEq (← mkAppM ``paid #[l, i, P]) u)) :: bals
          let goal ← bals.foldlM (init := goal) fun E (v, u, _, _) => do if v == u then return E else return mkAnd (← mkEq v u) E
          let p ← close facts (mkAnd En' goal)
          let mut q ← mkAppM ``And.right #[p]
          let Q ← withLocalDeclD `i (mkApp (Lean.mkConst ``Fin) (mkNatLit n)) fun i => do
            let l ← mkAppM ``ChainAcct.lamports #[← mkAppM ``Query.Inputs.acct #[xIn, i]]
            mkLambdaFVars #[i] (← mkEq (← mkAppM ``lam #[l, i, ws]) (← mkAppM ``paid #[l, i, P]))
          let mut same ← mkAppOptM ``fin_none #[mkNatLit n, Q]
          for (v, u, hv, hu) in bals.reverse, k in [0:n] do
            let mut h ← mkEqRefl v
            if v != u then
              h ← mkAppM ``And.left #[q]
              q ← mkAppM ``And.right #[q]
            let e ← mkEqTrans (← mkEqTrans hv h) (← mkEqSymm hu)
            let b ← withLocalDeclD `h (← mkAppM ``LT.lt #[mkNatLit k, mkNatLit n]) fun h => do mkLambdaFVars #[h] (← mkExpectedTypeHint e (← mkAppM' Q #[← mkAppM ``Fin.mk #[mkNatLit k, h]]).headBeta)
            same ← mkAppOptM ``fin_next #[mkNatLit n, Q, mkNatLit k, same, b]
          same ← if bals.isEmpty then do
            let ty := (← inferType (← mkAppOptM ``still #[mkNatLit n, ← lamOf xIn n, ws])).bindingDomain!
            mkAppOptM ``still #[mkNatLit n, ← lamOf xIn n, ws, ← mkExpectedTypeHint (mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)) ty]
            else mkAppOptM ``fin_all #[mkNatLit n, Q, same]
          let mut hs := []
          for _ in eqs do
            hs := (← mkAppM ``And.left #[q]) :: hs
            q ← mkAppM ``And.right #[q]
          let mut l ← mkExpectedTypeHint (← mkEqRefl none_) (← mkEq (← mkAppM ``dataOf #[none_]) none_)
          let mut rest := eqs.zip hs
          for a in all.reverse do
            if (← num (a.getArg! 2)) == some LAM then
              l ← mkAppOptM ``wr_pay #[mkNatLit n, a.getArg! 1, a.getArg! 3, none, none, l]
              continue
            let ((i, o, v, w, f, _, _), h) :: r := rest | throwError "writes"
            rest := r
            l ← mkAppOptM ``wr_congr #[mkNatLit n, i, o, v, w, none, none, mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true), ← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq v w), l]
          mkExpectedTypeHint (← mkAppM ``And.intro #[← mkAppM ``And.left #[p], ← mkAppM ``And.intro #[l, same]]) want
        | _ => throwError "this tree stops at a call"
      finish xs x T En W P (← leaves.get)
      mkLambdaFVars xs (← instantiateMVars body)
    rule.assign pf
    instantiateMVars part

syntax "step_from " ident term:max : term
elab_rules : term <= expected
  | `(step_from $nm:ident $t:term) => stepWith nm expected fun _ _ _ _ _ _ leaves => solveAll leaves t

/-- `Enabled` at a concrete state, computed by the kernel. Named conditions without a decision procedure are opened first. -/
elab "check_enabled" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  let t ← Meta.transform (← instantiateMVars (← g.getType)) (pre := fun e => do
    let e := e.headBeta
    if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
    if e.isAppOf ``Case.lenOk || e.isAppOf ``Case.When then return .visit (← whnfR (mkAppN e.getAppFn (e.getAppArgs.set! 1 (← whnf (e.getArg! 1)))))
    if e.getAppFn.isConst && !e.hasLooseBVars then
      if ← isProp e then if (← synthInstance? (.app (mkConst ``Decidable) e)).isNone then if let some e' ← unfoldDefinition? e then return .visit e'
    return .continue)
  Tactic.replaceMainGoal [← g.change t]
  if (t.find? fun e => e.isConstOf ``pdaKey || e.isConstOf ``pdaBump || e.isConstOf ``pda).isSome then Tactic.evalTactic (← `(tactic| simp only [pdaKey, pdaBump, pda_eq]))
  Tactic.evalTactic (← `(tactic| decide +kernel))
/-- `Covers [⟨n, case⟩, …]`: tries every combination of account counts, and says which transactions no case names. -/
elab "cover_cases" : tactic => do
  let [c, pid, ms, sg, ix, no, enough, other] := [`c, `pid, `ms, `sg, `ix, `no, `enough, `other].map mkIdent | throwError "cover_cases"
  Tactic.evalTactic (← `(tactic| intro $c:ident $pid:ident $ms:ident $sg:ident $ix:ident; refine Classical.byContradiction fun $no => ?_))
  let ks ← Tactic.withMainContext do
    let some l := (← (← getLCtx).findFromUserName? `no |>.mapM fun d => instantiateMVars d.type) | throwError "cover_cases"
    let some l := l.find? fun e => e.isAppOfArity ``List.cons 3 | throwError "the cases must be a plain list"
    let some ks := items l | throwError "the cases must be a plain list"
    return ks
  let rec go (ks : List Expr) (left : List MessageData) : Tactic.TacticM Unit := Tactic.withMainContext do
    match ks with
    | [] =>
      let g ← Tactic.saveState
      try Tactic.evalTactic (← `(tactic| first | omega | (simp only [inp, Query.inputs, VerifiedHandler.prefixIndex] at *; simp_all; done) | (simp only [inp, Query.inputs, VerifiedHandler.prefixIndex] at *; grind)))
      catch _ => g.restore; throwError "the cases do not cover every transaction. No case names one with{indentD (MessageData.joinSep left.reverse "\nand ")}"
    | k :: ks =>
      let #[_, _, _, K] := k.getAppArgs | throwError "each case must be written ⟨n, CASE⟩"
      let n := k.getArg! 2
      let len ← Term.elabTerm (← `(($ms).length)) none
      let ok ← mkAppM ``Case.lenOk #[K, len]
      let ok ← withLocalDeclD `h ok fun h => return (← openedParts ok h).map (·.1)
      let count := match ok with | [] => mkConst ``True | p :: ps => ps.foldl mkAnd p
      let all := mkAnd (← mkAppM ``LE.le #[n, len]) count
      let [K, all, n] ← [K, all, n].mapM fun e => (Term.exprToSyntax e : Tactic.TacticM Term) | throwError "cover_cases"
      let m ← Term.exprToSyntax (← mkAppM ``LT.lt #[len, mkNatLit ((← lit? (← mkAppM ``Case.minLen #[k.getArg! 3])).getD 0)])
      Tactic.evalTactic (← `(tactic| have few : ¬ $m := fun h => $no (.inl ⟨⟨$n, $K⟩, by simp only [List.mem_cons, true_or, or_true], h⟩)))
      Tactic.evalTactic (← `(tactic| by_cases $enough:ident : $all))
      let [yes, not_] ← Tactic.getGoals | throwError "cover_cases"
      Tactic.setGoals [yes]
      Tactic.withMainContext do
        let hl ← Term.elabTerm (← `($(enough).1)) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let x ← mkAppOptM ``inp (#[none] ++ (← [`c, `ms, `sg, `ix, `pid].toArray.mapM fun a => do return some (← Term.elabTerm (mkIdent a) none)) ++ #[some (← instantiateMVars hl)])
        let W ← mkAppM ``Case.When #[k.getArg! 3, x]
        let ps ← withLocalDeclD `h W fun h => return (← openedParts W h).map (·.1)
        let P := match ps with | [] => mkConst ``True | p :: ps => ps.foldl mkAnd p
        Tactic.evalTactic (← `(tactic| have $other:ident : ¬ $(← Term.exprToSyntax P) := fun h => $no (.inr ⟨⟨$n, $K⟩, by simp only [List.mem_cons, true_or, or_true], $(enough).1, $(enough).2, h⟩)))
        Tactic.evalTactic (← `(tactic| try exact absurd trivial $other))
        unless (← Tactic.getGoals).isEmpty do go ks (m!"¬ ({P})" :: left)
      Tactic.setGoals [not_]
      go ks (m!"not {ok}, the number of accounts of the case {k.getArg! 3}" :: left)
  go ks []
end Follow

/-- So the op does succeed on some transaction. -/
theorem can_run {n : Nat} {prog : Ptr → SolanaM Unit} {op : UInt8} {En : Query.Inputs (Fin n) → Scope → Chain → Prop} {Eff}
    (h : ExitStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) (fun _ _ _ => True) En none Eff) (w : Can op En) :
    ∃ c pid ms sg ix, ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = true := by
  obtain ⟨c, pid, ms, sg, ix, hl, S, pos, o, e⟩ := w
  exact ⟨c, pid, ms, sg, ix, (h.1 c pid ms sg ix (.ofStrict S hl) pos o trivial).1.mpr ⟨e, trivial⟩⟩
theorem case_can_run {n : Nat} {prog : Ptr → SolanaM Unit} {op : UInt8} {k : Case n} {En : Query.Inputs (Fin n) → Scope → Chain → Prop} {Eff}
    (h : CaseStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) k En Eff) (w : CanCase op k En) :
    ∃ c pid ms sg ix, ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = true := by
  obtain ⟨c, pid, ms, sg, ix, hl, S, pos, o, l, w, e⟩ := w
  exact ⟨c, pid, ms, sg, ix, (h.1 c pid ms sg ix (.ofStrict S hl) pos o l w).1.mpr e⟩
end Ripsolve.Any
