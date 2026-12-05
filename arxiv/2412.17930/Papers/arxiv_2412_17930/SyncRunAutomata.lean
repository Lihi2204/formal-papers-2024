module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Runs in Paperfolding
   Sequences", arXiv:2412.17930, https://arxiv.org/abs/2412.17930, DOI:
   https://doi.org/10.1017/S0004972725100440. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17930.SyncStartAutomaton

import Mathlib.Tactic.FinCases

/-!
# Synchronized Ending-Position and Run-Length Automata

Formalizes the minimal `13`-state synchronized ending-position DFA `epDFA` and the minimal
`31`-state run-length DFAO `rlDFAO`, together with their Myhill-Nerode minimality, full tape-level
characterizations, the joint synchronized automata existence theorem, and the Walnut verification
checks `def ep`, `eval thm3`, `def rl`, and `def prop4` from Sections 2–3 of Jeffrey Shallit,
*Runs in Paperfolding Sequences* (`arXiv:2412.17930v2`,
`arxiv2.tex`):

1. **13-state ending-position DFA (`epDFA`)**: `epStep`, `epAcceptBool`, `epDFA`, `card_epState`,
   `epDFA_minimal`, `mem_accepts_epDFA`, `encodeTape3_mem_accepts_epDFA`,
   `mem_accepts_epDFA_iff_spDFA`, `exists_sp_ep_synchronized_automata`, and `walnut_thm3_check`.
2. **31-state run-length DFAO (`rlDFAO`)**: `rlStep`, `rlOutput`, `rlDFAO`, `card_rlState`,
   `rlDFAO_minimal`, `output_eval_rlDFAO`, `output_eval_rlDFAO_encodeTape2`, and
   `walnut_prop4_check`.

## Main declarations

- `epStep`, `epAcceptBool`, `epDFA`, `card_epState`, `epDFA_minimal`, `mem_accepts_epDFA`,
  `encodeTape3_mem_accepts_epDFA`, `mem_accepts_epDFA_iff_spDFA`,
  `exists_sp_ep_synchronized_automata`, `walnut_thm3_check`.
- `rlStep`, `rlOutput`, `rlDFAO`, `card_rlState`, `rlDFAO_minimal`, `output_eval_rlDFAO`,
  `output_eval_rlDFAO_encodeTape2`, `walnut_prop4_check`.

## Source correspondence

Corresponds to `arxiv2.tex`, Sections 2–3 (`arXiv:2412.17930v2`):
- 13-state `ep` and `def ep` (`arxiv2.tex:369-384`): `epDFA`, `epDFA_minimal`, `mem_accepts_epDFA`,
  `mem_accepts_epDFA_iff_spDFA`, `exists_sp_ep_synchronized_automata`.
- Ending-position Walnut check `eval thm3` (`arxiv2.tex:431-435`): `walnut_thm3_check`.
- Run-length relation `rl`, `def prop4`, and 31-state `RL` (`arxiv2.tex:448-488`): `rlDFAO`,
  `rlDFAO_minimal`, `output_eval_rlDFAO`, `output_eval_rlDFAO_encodeTape2`, `walnut_prop4_check`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

section PrivateGadgets

private def bsearchStep (get : ℕ → ℕ) (x lo hi : ℕ) : ℕ × ℕ :=
  let mid := (lo + hi) / 2
  if get mid ≤ x then (mid, hi) else (lo, mid)

private def bsearch8 (sz : ℕ) (get : ℕ → ℕ) (x : ℕ) : ℕ :=
  let (lo, hi) := bsearchStep get x 0 sz
  let (lo, hi) := bsearchStep get x lo hi
  let (lo, hi) := bsearchStep get x lo hi
  let (lo, hi) := bsearchStep get x lo hi
  let (lo, hi) := bsearchStep get x lo hi
  let (lo, hi) := bsearchStep get x lo hi
  let (lo, hi) := bsearchStep get x lo hi
  (bsearchStep get x lo hi).1

private lemma forall_lt_add {P : ℕ → Prop} {s m n : ℕ}
    (h1 : ∀ i, s ≤ i → i < s + m → P i)
    (h2 : ∀ i, s + m ≤ i → i < s + m + n → P i) :
    ∀ i, s ≤ i → i < s + (m + n) → P i := by
  intro i hlo hhi
  by_cases hmid : i < s + m
  · exact h1 i hlo hmid
  · exact h2 i (by omega) (by omega)

private lemma forall_lt_of_fin {P : ℕ → Prop} (s m : ℕ)
    (h : ∀ k : Fin m, P (s + k.val)) :
    ∀ i, s ≤ i → i < s + m → P i := by
  intro i hlo hhi
  have heq : s + (i - s) = i := by omega
  exact heq ▸ h ⟨i - s, by omega⟩

private def initCheckBool {S₁ S₂ : Type*} [DecidableEq S₁] [DecidableEq S₂]
    (s₁ : S₁) (s₂ : S₂) (sz : ℕ) (get : ℕ → ℕ) (pack : S₁ × S₂ → ℕ)
    (unpack : ℕ → S₁ × S₂) : Bool :=
  let i₀ := bsearch8 sz get (pack (s₁, s₂))
  decide (i₀ < sz) && decide (unpack (get i₀) = (s₁, s₂))

private def stepCheckBool {α S₁ S₂ : Type*} [DecidableEq S₁] [DecidableEq S₂]
    (step₁ : S₁ → α → S₁) (step₂ : S₂ → α → S₂)
    (sz : ℕ) (get : ℕ → ℕ) (pack : S₁ × S₂ → ℕ) (unpack : ℕ → S₁ × S₂)
    (i : ℕ) (a : α) : Bool :=
  let p := unpack (get i)
  let np := (step₁ p.1 a, step₂ p.2 a)
  let j := bsearch8 sz get (pack np)
  decide (j < sz) && decide (unpack (get j) = np)

private def outCheckBool {S₁ S₂ β : Type*} [DecidableEq β]
    (out₁ : S₁ → β) (out₂ : S₂ → β) (get : ℕ → ℕ)
    (unpack : ℕ → S₁ × S₂) (i : ℕ) : Bool :=
  let p := unpack (get i)
  decide (out₁ p.1 = out₂ p.2)

private lemma sim_foldl_bsearch8 {α S₁ S₂ β : Type*}
    [DecidableEq S₁] [DecidableEq S₂] [DecidableEq β]
    (step₁ : S₁ → α → S₁) (step₂ : S₂ → α → S₂)
    (s₁ : S₁) (s₂ : S₂) (out₁ : S₁ → β) (out₂ : S₂ → β)
    (sz : ℕ) (get : ℕ → ℕ) (pack : S₁ × S₂ → ℕ) (unpack : ℕ → S₁ × S₂)
    (alph : List α) (halph : ∀ a : α, a ∈ alph)
    (h0 : initCheckBool s₁ s₂ sz get pack unpack = true)
    (hstep : ∀ i, 0 ≤ i → i < 0 + sz → ∀ a ∈ alph,
      stepCheckBool step₁ step₂ sz get pack unpack i a = true)
    (hout : ∀ i, 0 ≤ i → i < 0 + sz → outCheckBool out₁ out₂ get unpack i = true)
    (w : List α) :
    out₁ (w.foldl step₁ s₁) = out₂ (w.foldl step₂ s₂) := by
  have h0' : bsearch8 sz get (pack (s₁, s₂)) < sz ∧
      unpack (get (bsearch8 sz get (pack (s₁, s₂)))) = (s₁, s₂) := by
    dsimp only [initCheckBool] at h0
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h0
    exact h0
  have hmem : ∀ (v : List α) {i : ℕ}, i < sz →
      ∃ j < sz,
        unpack (get j) =
          (v.foldl step₁ (unpack (get i)).1,
            v.foldl step₂ (unpack (get i)).2) := by
    intro v
    induction v with
    | nil => intro i hi; exact ⟨i, hi, rfl⟩
    | cons a v ih =>
      intro i hi
      have hst := hstep i (Nat.zero_le i) (by omega) a (halph a)
      dsimp only [stepCheckBool] at hst
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hst
      obtain ⟨k, hk, hkeq⟩ := ih hst.1
      rw [hst.2] at hkeq
      exact ⟨k, hk, hkeq⟩
  obtain ⟨j, hj, hjeq⟩ := hmem w h0'.1
  rw [h0'.2] at hjeq
  dsimp only at hjeq
  have h1 : w.foldl step₁ s₁ = (unpack (get j)).1 := (congrArg Prod.fst hjeq).symm
  have h2 : w.foldl step₂ s₂ = (unpack (get j)).2 := (congrArg Prod.snd hjeq).symm
  rw [h1, h2]
  have hout' := hout j (Nat.zero_le j) (by omega)
  dsimp only [outCheckBool] at hout'
  exact of_decide_eq_true hout'

private lemma dfa_eval_eq_foldl {α σ : Type*} (M : DFA α σ) (w : List α) :
    M.eval w = w.foldl M.step M.start := by
  rw [DFA.eval]; generalize M.start = s
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simpa only [DFA.evalFrom_cons, List.foldl_cons] using ih (M.step s a)

private lemma dfao_evalFrom_eq_foldl {α σ Δ : Type*} (M : TauCeti.DFAO α σ Δ) (s : σ)
    (w : List α) : M.evalFrom s w = w.foldl M.step s := by
  induction w generalizing s with
  | nil => simp [TauCeti.DFAO.evalFrom_nil]
  | cons a w ih => simpa only [TauCeti.DFAO.evalFrom_cons, List.foldl_cons] using ih (M.step s a)

private lemma dfao_eval_eq_foldl {α σ Δ : Type*} (M : TauCeti.DFAO α σ Δ) (w : List α) :
    M.eval w = w.foldl M.step M.start := by
  rw [TauCeti.DFAO.eval_eq_evalFrom]
  exact dfao_evalFrom_eq_foldl M M.start w

private lemma strictMono_of_lt_succ {N : ℕ} {f : ℕ → ℕ}
    (h : ∀ i : Fin (N - 1), f i.val < f (i.val + 1)) (i j : ℕ)
    (hij : i < j) (hjN : j < N) : f i < f j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact lt_trans (ih hlt (by omega)) (h ⟨k, by omega⟩)
    · exact h ⟨i, by omega⟩

private lemma ne_sig_of_sorted {N : ℕ} [NeZero N] (sig : Fin N → ℕ) (order rank : Array ℕ)
    (hrank_lt : ∀ q : Fin N, rank.getD q.val 0 < N)
    (hinv : ∀ q : Fin N, order.getD (rank.getD q.val 0) 0 = q.val)
    (hmono : ∀ i : Fin (N - 1),
      sig (Fin.ofNat N (order.getD i.val 0)) < sig (Fin.ofNat N (order.getD (i.val + 1) 0)))
    {q₁ q₂ : Fin N} (hne : q₁ ≠ q₂) :
    sig q₁ ≠ sig q₂ := by
  set r₁ := rank.getD q₁.val 0
  set r₂ := rank.getD q₂.val 0
  have hr₁ : r₁ < N := hrank_lt q₁
  have hr₂ : r₂ < N := hrank_lt q₂
  have hof₁ : Fin.ofNat N (order.getD r₁ 0) = q₁ := by
    apply Fin.ext
    change order.getD r₁ 0 % N = q₁.val
    rw [hinv q₁, Nat.mod_eq_of_lt q₁.isLt]
  have hof₂ : Fin.ofNat N (order.getD r₂ 0) = q₂ := by
    apply Fin.ext
    change order.getD r₂ 0 % N = q₂.val
    rw [hinv q₂, Nat.mod_eq_of_lt q₂.isLt]
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    apply hne
    apply Fin.ext
    have h1 := hinv q₁; have h2 := hinv q₂
    dsimp only [r₁, r₂] at heq
    rw [← h1, ← h2, heq]
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have h := strictMono_of_lt_succ
      (f := fun i ↦ sig (Fin.ofNat N (order.getD i 0))) hmono r₁ r₂ hlt hr₂
    rw [hof₁, hof₂] at h; exact ne_of_lt h
  · exact absurd heq hr_ne
  · have h := strictMono_of_lt_succ
      (f := fun i ↦ sig (Fin.ofNat N (order.getD i 0))) hmono r₂ r₁ hgt hr₁
    rw [hof₁, hof₂] at h; exact ne_of_gt h

private def sigOfWords {α Q : Type*} (evalFrom : Q → List α → Q) (outNat : Q → ℕ)
    (base : ℕ) (words : List (List α)) (q : Q) : ℕ :=
  words.foldl (fun acc w ↦ base * acc + outNat (evalFrom q w)) 0

private lemma exists_word_of_sigOfWords_ne {α Q : Type*} (evalFrom : Q → List α → Q)
    (outNat : Q → ℕ) (base : ℕ) (words : List (List α)) {q₁ q₂ : Q}
    (hne : sigOfWords evalFrom outNat base words q₁ ≠
      sigOfWords evalFrom outNat base words q₂) :
    ∃ w ∈ words, outNat (evalFrom q₁ w) ≠ outNat (evalFrom q₂ w) := by
  by_contra h
  apply hne
  have hall : ∀ w ∈ words, outNat (evalFrom q₁ w) = outNat (evalFrom q₂ w) :=
    fun w hw ↦ Decidable.byContradiction fun hne' ↦ h ⟨w, hw, hne'⟩
  dsimp only [sigOfWords]
  have hfold : ∀ (ws : List (List α)) (acc : ℕ),
      (∀ w ∈ ws, outNat (evalFrom q₁ w) = outNat (evalFrom q₂ w)) →
      ws.foldl (fun a w ↦ base * a + outNat (evalFrom q₁ w)) acc =
        ws.foldl (fun a w ↦ base * a + outNat (evalFrom q₂ w)) acc := by
    intro ws
    induction ws with
    | nil => intros; rfl
    | cons w ws ih =>
      intro acc hws
      simp only [List.foldl_cons, hws w List.mem_cons_self]
      exact ih _ fun u hu ↦ hws u (List.mem_cons_of_mem w hu)
  exact hfold words 0 hall

private def alph2List : List (FoldSym × Fin 2) :=
  [(.neg, 0), (.neg, 1), (.zero, 0), (.zero, 1), (.pos, 0), (.pos, 1)]

private lemma mem_alph2List (a : FoldSym × Fin 2) : a ∈ alph2List := by
  rcases a with ⟨sf, b⟩; cases sf <;> fin_cases b <;> decide

private def alph3List : List (FoldSym × Fin 2 × Fin 2) :=
  [(.neg, 0, 0), (.neg, 0, 1), (.neg, 1, 0), (.neg, 1, 1),
   (.zero, 0, 0), (.zero, 0, 1), (.zero, 1, 0), (.zero, 1, 1),
   (.pos, 0, 0), (.pos, 0, 1), (.pos, 1, 0), (.pos, 1, 1)]

private lemma mem_alph3List (a : FoldSym × Fin 2 × Fin 2) : a ∈ alph3List := by
  rcases a with ⟨sf, b1, b2⟩; cases sf <;> fin_cases b1 <;> fin_cases b2 <;> decide

private lemma ofDigits_fin2_eq_zero_iff' (bs : List (Fin 2)) :
    Nat.ofDigits 2 (bs.map Fin.val) = 0 ↔ ∀ b ∈ bs, b = 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, Nat.ofDigits_cons]
    refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxs
      · exact Fin.ext (by omega)
      · exact ih.mp (by omega) x hxs
    · simp [h b List.mem_cons_self, ih.mpr fun x hx ↦ h x (List.mem_cons_of_mem b hx)]

private lemma isFoldSymEncoding_nil_nil' : IsFoldSymEncoding [] [] :=
  ⟨isUnfoldingList_nil, 0, rfl⟩

private lemma isFoldSymEncoding_zero_cons_iff' (s : List FoldSym) :
    IsFoldSymEncoding (FoldSym.zero :: s) (unpadFoldSym (FoldSym.zero :: s)) ↔
      ∀ x ∈ s, x = .zero := by
  rw [unpadFoldSym_zero_cons, isFoldSymEncoding_def]
  simp only [isUnfoldingList_nil, List.map_nil, List.nil_append, true_and]
  refine ⟨fun ⟨k, hk⟩ x hx ↦ List.eq_of_mem_replicate (hk ▸ List.mem_cons_of_mem _ hx),
    fun hall ↦ ⟨s.length + 1, ?_⟩⟩
  rw [List.replicate_succ]
  congr 1
  exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩

private lemma isFoldSymEncoding_ne_zero_cons_iff' {a : FoldSym} (ha : a ≠ .zero)
    (s : List FoldSym) :
    IsFoldSymEncoding (a :: s) (unpadFoldSym (a :: s)) ↔
      IsFoldSymEncoding s (unpadFoldSym s) := by
  have hunp : unpadFoldSym (a :: s) = a.toInt :: unpadFoldSym s := by
    cases a <;> first | exact (ha rfl).elim | rfl
  rw [hunp, isFoldSymEncoding_def, isFoldSymEncoding_def]
  simp [FoldSym.toInt_mem_of_ne_zero ha]

private def flenStep (st : Fin 7) (sf : FoldSym) : Fin 7 :=
  match st.val, sf with
  | 0, .zero => 3 | 0, _ => 1 | 1, .zero => 4 | 1, _ => 2 | 2, .zero => 5 | 2, _ => 2
  | 3, .zero => 3 | 4, .zero => 4 | 5, .zero => 5 | _, _ => 6

private def flenClass (st : Fin 7) : Option (Fin 3) :=
  match st.val with | 0 | 3 => some 0 | 1 | 4 => some 1 | 2 | 5 => some 2 | _ => none

private lemma foldl_flenStep_six (s : List FoldSym) : s.foldl flenStep 6 = 6 := by
  induction s with | nil => rfl | cons a s ih => simpa [flenStep] using ih

private lemma foldl_flenStep_ended (c : Fin 3) (s : List FoldSym) :
    s.foldl flenStep ⟨3 + c.val, by omega⟩ =
      if ∀ x ∈ s, x = .zero then ⟨3 + c.val, by omega⟩ else 6 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases ha : a = .zero
    · subst ha
      have hst : flenStep ⟨3 + c.val, by omega⟩ .zero = ⟨3 + c.val, by omega⟩ := by
        fin_cases c <;> rfl
      simp [hst, ih]
    · have hst : flenStep ⟨3 + c.val, by omega⟩ a = 6 := by
        fin_cases c <;> cases a <;> first | exact (ha rfl).elim | rfl
      simp [hst, foldl_flenStep_six, ha]

private lemma flenClass_foldl_flenStep (c : Fin 3) (s : List FoldSym) :
    flenClass (s.foldl flenStep ⟨c.val, by omega⟩) =
      if IsFoldSymEncoding s (unpadFoldSym s) then
        some ⟨min 2 (c.val + (unpadFoldSym s).length), by omega⟩
      else none := by
  induction s generalizing c with
  | nil =>
    have hc : flenClass ⟨c.val, by omega⟩ = some ⟨min 2 (c.val + 0), by omega⟩ := by
      fin_cases c <;> rfl
    simp [isFoldSymEncoding_nil_nil', hc]
  | cons a s ih =>
    by_cases ha : a = .zero
    · subst ha
      have hst : flenStep ⟨c.val, by omega⟩ .zero = ⟨3 + c.val, by omega⟩ := by
        fin_cases c <;> rfl
      rw [List.foldl_cons, hst, foldl_flenStep_ended]
      by_cases hz : ∀ x ∈ s, x = .zero
      · have henc : IsFoldSymEncoding (.zero :: s) (unpadFoldSym (.zero :: s)) :=
          (isFoldSymEncoding_zero_cons_iff' s).mpr hz
        rw [ite_eq_left hz, ite_eq_left henc]
        simp only [unpadFoldSym_zero_cons, List.length_nil]
        fin_cases c <;> rfl
      · have hnot : ¬ IsFoldSymEncoding (.zero :: s) (unpadFoldSym (.zero :: s)) :=
          mt (isFoldSymEncoding_zero_cons_iff' s).mp hz
        rw [ite_eq_right hz, ite_eq_right hnot]
        rfl
    · let c' : Fin 3 := ⟨min 2 (c.val + 1), by omega⟩
      have hst : flenStep ⟨c.val, by omega⟩ a = ⟨c'.val, by omega⟩ := by
        fin_cases c <;> cases a <;> first | exact (ha rfl).elim | rfl
      have hunp : (unpadFoldSym (a :: s)).length = (unpadFoldSym s).length + 1 := by
        cases a <;> first | exact (ha rfl).elim | simp
      rw [List.foldl_cons, hst, ih c']
      by_cases henc : IsFoldSymEncoding s (unpadFoldSym s)
      · have henc' : IsFoldSymEncoding (a :: s) (unpadFoldSym (a :: s)) :=
          (isFoldSymEncoding_ne_zero_cons_iff' ha s).mpr henc
        rw [ite_eq_left henc, ite_eq_left henc']
        congr 1; ext; dsimp only [c']; rw [hunp]; omega
      · have hnot' : ¬ IsFoldSymEncoding (a :: s) (unpadFoldSym (a :: s)) :=
          mt (isFoldSymEncoding_ne_zero_cons_iff' ha s).mp henc
        rw [ite_eq_right henc, ite_eq_right hnot']

private def flenPosBool (q : Fin 7) : Bool :=
  match q.val with | 1 | 2 | 4 | 5 => true | _ => false

private lemma flenPosBool_foldl_flenStep_zero (s : List FoldSym) :
    flenPosBool (s.foldl flenStep 0) = true ↔
      IsFoldSymEncoding s (unpadFoldSym s) ∧ 1 ≤ (unpadFoldSym s).length := by
  have h := flenClass_foldl_flenStep 0 s
  have hpos : ∀ q : Fin 7, flenPosBool q = true ↔
      flenClass q = some 1 ∨ flenClass q = some 2 := fun q ↦ by fin_cases q <;> decide
  rw [hpos]
  change flenClass (s.foldl flenStep ⟨(0 : Fin 3).val, by omega⟩) = some 1 ∨
    flenClass (s.foldl flenStep ⟨(0 : Fin 3).val, by omega⟩) = some 2 ↔ _
  rw [h]
  split_ifs with henc
  · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_one, Fin.val_two, Fin.val_zero,
      Nat.zero_add, henc, true_and]; omega
  · simp [henc]

private def allZeroStep (acc : Bool) (b : Fin 2) : Bool := acc && (b == 0)

private lemma foldl_allZeroStep (acc : Bool) (bs : List (Fin 2)) :
    bs.foldl allZeroStep acc = true ↔ acc = true ∧ ∀ b ∈ bs, b = 0 := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, allZeroStep, Bool.and_eq_true, beq_iff_eq, List.mem_cons,
      forall_eq_or_imp]
    tauto

private lemma foldl_allZeroStep_true (bs : List (Fin 2)) :
    bs.foldl allZeroStep true = true ↔ Nat.ofDigits 2 (bs.map Fin.val) = 0 := by
  rw [foldl_allZeroStep, ofDigits_fin2_eq_zero_iff']; simp

private def subOneStep (bor : Bool) (bn : Fin 2) : Fin 2 × Bool :=
  if bor then (if bn = 0 then (1, true) else (0, false)) else (bn, false)

private def subOneRun : Bool → List (Fin 2) → List (Fin 2) × Bool
  | bor, [] => ([], bor)
  | bor, bn :: bs =>
    let p := subOneStep bor bn
    let rest := subOneRun p.2 bs
    (p.1 :: rest.1, rest.2)

private lemma length_subOneRun (bor : Bool) (bs : List (Fin 2)) :
    (subOneRun bor bs).1.length = bs.length := by
  induction bs generalizing bor with | nil => rfl | cons bn bs ih => simp [subOneRun, ih]

private lemma subOneRun_false (bs : List (Fin 2)) : subOneRun false bs = (bs, false) := by
  induction bs with | nil => rfl | cons bn bs ih => simp [subOneRun, subOneStep, ih]

private lemma subOneRun_true_snd (bs : List (Fin 2)) :
    (subOneRun true bs).2 = true ↔ Nat.ofDigits 2 (bs.map Fin.val) = 0 := by
  induction bs with
  | nil => simp [subOneRun]
  | cons bn bs ih =>
    rcases bn with ⟨_ | _ | _, hbn⟩
    · have h0 : (⟨0, hbn⟩ : Fin 2) = 0 := rfl
      rw [h0]
      simp only [subOneRun, subOneStep, ↓reduceIte, ih, List.map_cons, Fin.val_zero,
        Nat.ofDigits_cons]
      omega
    · have h1 : (⟨1, hbn⟩ : Fin 2) = 1 := rfl
      have hstep1 : subOneStep true 1 = (0, false) := rfl
      rw [h1]
      simp only [subOneRun, hstep1, subOneRun_false, List.map_cons, Fin.val_one, Nat.ofDigits_cons,
        Bool.false_eq_true, false_iff]
      omega
    · omega

private lemma subOneRun_true_ofDigits {bs : List (Fin 2)} (h : (subOneRun true bs).2 = false) :
    Nat.ofDigits 2 ((subOneRun true bs).1.map Fin.val) + 1 =
      Nat.ofDigits 2 (bs.map Fin.val) := by
  induction bs with
  | nil => simp [subOneRun] at h
  | cons bn bs ih =>
    rcases bn with ⟨_ | _ | _, hbn⟩
    · have h0 : (⟨0, hbn⟩ : Fin 2) = 0 := rfl
      rw [h0] at h ⊢
      simp only [subOneRun, subOneStep, ↓reduceIte] at h ⊢
      have hrec := ih h
      simp only [List.map_cons, Fin.val_one, Fin.val_zero, Nat.ofDigits_cons]
      omega
    · have h1 : (⟨1, hbn⟩ : Fin 2) = 1 := rfl
      have hstep1 : subOneStep true 1 = (0, false) := rfl
      rw [h1]
      simp only [subOneRun, hstep1, subOneRun_false, List.map_cons, Fin.val_zero, Fin.val_one,
        Nat.ofDigits_cons]
      omega
    · omega

private lemma subOneRun_ne_nil_of_false {bs : List (Fin 2)} (h : (subOneRun true bs).2 = false) :
    (subOneRun true bs).1 ≠ [] := by
  intro hnil
  have hlen := length_subOneRun true bs
  rw [hnil, List.length_nil] at hlen
  have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen.symm
  subst hbs; simp [subOneRun] at h

private def shift2Step (st : Fin 6) (bu bx : Fin 2) : Fin 6 :=
  match st.val, bu.val, bx.val with
  | 0, 0, 0 => 1 | 0, 1, 0 => 2 | 0, 0, 1 => 3 | 0, 1, 1 => 4
  | 1, 0, 0 => 1 | 1, 1, 0 => 2 | 2, 0, 1 => 1 | 2, 1, 1 => 2
  | 3, 0, 0 => 3 | 3, 1, 0 => 4 | 4, 0, 1 => 3 | 4, 1, 1 => 4
  | _, _, _ => 5

private lemma foldl_shift2Step_five (ps : List (Fin 2 × Fin 2)) :
    ps.foldl (fun q p ↦ shift2Step q p.1 p.2) 5 = 5 := by
  induction ps with | nil => rfl | cons p ps ih => simpa [shift2Step] using ih

private lemma foldl_shift2Step_mid (c0 tc0 prev_u : Fin 2) {us xs : List (Fin 2)}
    (hlen : us.length = xs.length) :
    (us.zip xs).foldl (fun q p ↦ shift2Step q p.1 p.2) ⟨1 + 2 * c0.val + prev_u.val, by omega⟩ =
      ⟨1 + 2 * tc0.val, by omega⟩ ↔
      c0 = tc0 ∧ Nat.ofDigits 2 (xs.map Fin.val) =
        prev_u.val + 2 * Nat.ofDigits 2 (us.map Fin.val) := by
  induction us generalizing xs prev_u with
  | nil =>
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hxs; simp only [List.zip_nil_left, List.foldl_nil, List.map_nil, Nat.ofDigits_nil,
      Nat.mul_zero, Nat.add_zero]
    fin_cases c0 <;> fin_cases tc0 <;> fin_cases prev_u <;> simp
  | cons u us ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, Nat.ofDigits_cons]
      by_cases hxp : x = prev_u
      · subst hxp
        have hst : shift2Step ⟨1 + 2 * c0.val + x.val, by omega⟩ u x =
            ⟨1 + 2 * c0.val + u.val, by omega⟩ := by
          fin_cases c0 <;> fin_cases x <;> fin_cases u <;> rfl
        rw [hst, ih u (by simpa using hlen)]
        constructor
        · rintro ⟨rfl, h⟩; exact ⟨rfl, by omega⟩
        · rintro ⟨rfl, h⟩; exact ⟨rfl, by omega⟩
      · have hst : shift2Step ⟨1 + 2 * c0.val + prev_u.val, by omega⟩ u x = 5 := by
          fin_cases c0 <;> fin_cases prev_u <;> fin_cases x <;> fin_cases u <;>
            first | exact (hxp rfl).elim | rfl
        have h5 : (5 : Fin 6) ≠ ⟨1 + 2 * tc0.val, by omega⟩ := fun h5eq ↦ by
          have hv := congrArg Fin.val h5eq; dsimp only at hv; omega
        rw [hst, foldl_shift2Step_five]
        simp only [h5, false_iff, not_and]
        intro _ hval
        apply hxp; ext
        have := x.isLt; have := prev_u.isLt; omega

private lemma foldl_shift2Step_eq_one {us xs : List (Fin 2)} (hlen : us.length = xs.length) :
    (us.zip xs).foldl (fun q p ↦ shift2Step q p.1 p.2) 0 = 1 ↔
      us ≠ [] ∧ Nat.ofDigits 2 (xs.map Fin.val) = 2 * Nat.ofDigits 2 (us.map Fin.val) := by
  cases us with
  | nil =>
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hxs; simp
  | cons u us =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hst : shift2Step 0 u x = ⟨1 + 2 * x.val + u.val, by omega⟩ := by
        fin_cases u <;> fin_cases x <;> rfl
      have h1 : (1 : Fin 6) = ⟨1 + 2 * (0 : Fin 2).val, by omega⟩ := rfl
      simp only [List.zip_cons_cons, List.foldl_cons, hst, h1,
        foldl_shift2Step_mid x 0 u (by simpa using hlen), ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, List.map_cons, Nat.ofDigits_cons]
      constructor
      · rintro ⟨rfl, h⟩; simp only [Fin.val_zero] at h ⊢; omega
      · intro h
        have hx0 : x = 0 := Fin.ext (by have := x.isLt; omega)
        exact ⟨hx0, by subst hx0; simp only [Fin.val_zero] at h; omega⟩

private lemma foldl_shift2Step_eq_three {us xs : List (Fin 2)} (hlen : us.length = xs.length) :
    (us.zip xs).foldl (fun q p ↦ shift2Step q p.1 p.2) 0 = 3 ↔
      us ≠ [] ∧ Nat.ofDigits 2 (xs.map Fin.val) = 2 * Nat.ofDigits 2 (us.map Fin.val) + 1 := by
  cases us with
  | nil =>
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hxs; simp
  | cons u us =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hst : shift2Step 0 u x = ⟨1 + 2 * x.val + u.val, by omega⟩ := by
        fin_cases u <;> fin_cases x <;> rfl
      have h3 : (3 : Fin 6) = ⟨1 + 2 * (1 : Fin 2).val, by omega⟩ := rfl
      simp only [List.zip_cons_cons, List.foldl_cons, hst, h3,
        foldl_shift2Step_mid x 1 u (by simpa using hlen), ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, List.map_cons, Nat.ofDigits_cons]
      constructor
      · rintro ⟨rfl, h⟩; simp only [Fin.val_one] at h ⊢; omega
      · intro h
        have hx1 : x = 1 := Fin.ext (by have := x.isLt; omega)
        exact ⟨hx1, by subst hx1; simp only [Fin.val_one] at h; omega⟩

private def lnk3Step (st : Fin 3) (sf : FoldSym) (b : Fin 2) : Fin 3 :=
  match st.val, sf, b.val with
  | 0, .pos, 1 | 0, .neg, 1 => 0 | 0, .zero, 0 | 1, .zero, 0 => 1 | _, _, _ => 2

private def lnk3ToOpt (st : Fin 3) : Option (Fin 2) :=
  match st.val with | 0 => some 0 | 1 => some 1 | _ => none

private lemma foldl_lnk3Step_zero {sfs : List FoldSym} {bs : List (Fin 2)}
    (hlen : sfs.length = bs.length) :
    ((sfs.zip bs).foldl (fun q p ↦ lnk3Step q p.1 p.2) 0 = 0 ∨
      (sfs.zip bs).foldl (fun q p ↦ lnk3Step q p.1 p.2) 0 = 1) ↔
      IsFoldSymEncoding sfs (unpadFoldSym sfs) ∧
        Nat.ofDigits 2 (bs.map Fin.val) = 2 ^ (unpadFoldSym sfs).length - 1 := by
  have hhom : ∀ (st : Fin 3) (w : List (FoldSym × Fin 2)),
      lnk3ToOpt (w.foldl (fun q p ↦ lnk3Step q p.1 p.2) st) =
        w.foldl lnkStep (lnk3ToOpt st) := by
    intro st w; induction w generalizing st with
    | nil => rfl
    | cons p w ih =>
      rcases p with ⟨sf, b⟩
      have h1 : lnk3ToOpt (lnk3Step st sf b) = lnkStep (lnk3ToOpt st) (sf, b) := by
        fin_cases st <;> cases sf <;> fin_cases b <;> rfl
      simpa only [List.foldl_cons, ← h1] using ih (lnk3Step st sf b)
  have hacc : ∀ q : Fin 3, (q = 0 ∨ q = 1) ↔ lnk3ToOpt q ∈ lnkDFA.accept := by
    intro q; rw [lnkDFA_def]; fin_cases q <;> simp [lnk3ToOpt]
  rw [hacc, hhom 0 (sfs.zip bs)]
  have hev : (sfs.zip bs).foldl lnkStep (lnk3ToOpt 0) = lnkDFA.eval (sfs.zip bs) :=
    (dfa_eval_eq_foldl lnkDFA (sfs.zip bs)).symm
  rw [hev, ← DFA.mem_accepts, mem_accepts_lnkDFA,
    List.map_fst_zip (by omega), List.map_snd_zip (by omega)]

private def shiftOddBit (pbm : Fin 3) : Fin 2 := if pbm = 0 then 0 else 1
private def fin2ToFin3 (b : Fin 2) : Fin 3 := ⟨b.val, by omega⟩

private def shiftOddRun : Fin 3 → List (Fin 2) → List (Fin 2) × Fin 3
  | pbm, [] => ([], pbm)
  | pbm, bm :: bms =>
    let rest := shiftOddRun (fin2ToFin3 bm) bms
    (shiftOddBit pbm :: rest.1, rest.2)

private lemma length_shiftOddRun (pbm : Fin 3) (bms : List (Fin 2)) :
    (shiftOddRun pbm bms).1.length = bms.length := by
  induction bms generalizing pbm with | nil => rfl | cons bm bms ih => simp [shiftOddRun, ih]

private lemma shiftOddRun_val (u : Fin 2) (bms : List (Fin 2)) :
    (shiftOddRun (fin2ToFin3 u) bms).2.val ≤ 1 ∧
      Nat.ofDigits 2 ((shiftOddRun (fin2ToFin3 u) bms).1.map Fin.val) +
        2 ^ bms.length * (shiftOddRun (fin2ToFin3 u) bms).2.val =
      u.val + 2 * Nat.ofDigits 2 (bms.map Fin.val) := by
  induction bms generalizing u with
  | nil => simp [shiftOddRun, fin2ToFin3]; omega
  | cons bm bms ih =>
    obtain ⟨h1, h2⟩ := ih bm
    have hb : (shiftOddBit (fin2ToFin3 u)).val = u.val := by fin_cases u <;> rfl
    simp only [shiftOddRun, List.map_cons, Nat.ofDigits_cons, hb, List.length_cons,
      Nat.pow_succ', Nat.mul_assoc]
    exact ⟨h1, by omega⟩

private lemma shiftOddRun_two_lnk3 {sfs : List FoldSym} {bms : List (Fin 2)}
    (hlen : sfs.length = bms.length) (hne : bms ≠ [])
    (henc : IsFoldSymEncoding sfs (unpadFoldSym sfs)) :
    (((sfs.zip (shiftOddRun 2 bms).1).foldl (fun q p ↦ lnk3Step q p.1 p.2) 0 = 0 ∨
      (sfs.zip (shiftOddRun 2 bms).1).foldl (fun q p ↦ lnk3Step q p.1 p.2) 0 = 1) ∧
      (shiftOddRun 2 bms).2 = 0) ↔
      2 * Nat.ofDigits 2 (bms.map Fin.val) + 1 = 2 ^ (unpadFoldSym sfs).length - 1 := by
  cases bms with
  | nil => exact (hne rfl).elim
  | cons bm0 bms' =>
    dsimp only [shiftOddRun]
    have hlen_sr :
        sfs.length = (shiftOddBit 2 :: (shiftOddRun (fin2ToFin3 bm0) bms').1).length := by
      simpa [length_shiftOddRun] using hlen
    rw [foldl_lnk3Step_zero hlen_sr]
    obtain ⟨hle1, hval⟩ := shiftOddRun_val bm0 bms'
    have hb2 : (shiftOddBit 2).val = 1 := rfl
    simp only [List.map_cons, Nat.ofDigits_cons, hb2, henc, true_and]
    by_cases hz : (shiftOddRun (fin2ToFin3 bm0) bms').2 = 0
    · rw [hz] at hval ⊢
      simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at hval
      simp only [and_true]; omega
    · simp only [hz, and_false, false_iff]
      have hv1 : (shiftOddRun (fin2ToFin3 bm0) bms').2.val = 1 := by
        have hv0 : (shiftOddRun (fin2ToFin3 bm0) bms').2.val ≠ 0 :=
          fun h0 ↦ hz (Fin.ext h0)
        omega
      rw [hv1, Nat.mul_one] at hval
      have hpow : 2 ^ (unpadFoldSym sfs).length ≤ 2 * 2 ^ bms'.length := by
        have hfle : (unpadFoldSym sfs).length ≤ bms'.length + 1 := by
          have hle := henc.length_le
          simp only [List.length_cons] at hlen
          omega
        simpa [Nat.pow_succ'] using Nat.pow_le_pow_right (by omega) hfle
      omega

end PrivateGadgets

section EpAutomaton

private structure EpProdState where
  fl : Fin 7
  bor : Bool
  zz0 : Bool
  shn : Fin 6
  shm : Fin 6
  lz : Fin 3
  pgn : Fin 12
  deriving DecidableEq

private def epProdStep (st : EpProdState) (a : FoldSym × Fin 2 × Fin 2) : EpProdState :=
  let (sf, bn, bz) := a
  let (bm, nbor) := subOneStep st.bor bn
  ⟨flenStep st.fl sf, nbor, allZeroStep st.zz0 bz, shift2Step st.shn bn bz,
    shift2Step st.shm bm bz, lnk3Step st.lz sf bz, assocFoldStep st.pgn (sf, bn)⟩

private def epProdAcc (st : EpProdState) : Bool :=
  if !(flenPosBool st.fl) then false
  else if st.bor then st.zz0
  else if (st.lz == 0 || st.lz == 1) && st.shm == 3 then true
  else if assocFoldOutput st.pgn == 1 then st.shn == 1
  else if assocFoldOutput st.pgn == -1 then st.shm == 3
  else false

private def packEp (p : EpProdState × Fin 13) : ℕ :=
  let (st, q) := p
  (((((((st.fl.val * 2 + if st.bor then 1 else 0) * 2 + if st.zz0 then 1 else 0) * 6 +
    st.shn.val) * 6 + st.shm.val) * 3 + st.lz.val) * 12 + st.pgn.val) * 13) + q.val

private def unpackEp (v : ℕ) : EpProdState × Fin 13 :=
  let q := Fin.ofNat 13 v; let v := v / 13
  let pgn := Fin.ofNat 12 v; let v := v / 12
  let lz := Fin.ofNat 3 v; let v := v / 3
  let shm := Fin.ofNat 6 v; let v := v / 6
  let shn := Fin.ofNat 6 v; let v := v / 6
  let zz0 := v % 2 == 1; let v := v / 2
  let bor := v % 2 == 1; let v := v / 2
  (⟨Fin.ofNat 7 v, bor, zz0, shn, shm, lz, pgn⟩, q)

private lemma foldl_epProdStep (fl : Fin 7) (bor zz0 : Bool) (shn shm : Fin 6) (lz : Fin 3)
    (pgn : Fin 12) (w : List (FoldSym × Fin 2 × Fin 2)) :
    let sfs := w.map Prod.fst; let bns := w.map fun p ↦ p.2.1; let bzs := w.map fun p ↦ p.2.2
    let sr := subOneRun bor bns
    w.foldl epProdStep ⟨fl, bor, zz0, shn, shm, lz, pgn⟩ =
      ⟨sfs.foldl flenStep fl, sr.2, bzs.foldl allZeroStep zz0,
        (bns.zip bzs).foldl (fun q p ↦ shift2Step q p.1 p.2) shn,
        (sr.1.zip bzs).foldl (fun q p ↦ shift2Step q p.1 p.2) shm,
        (sfs.zip bzs).foldl (fun q p ↦ lnk3Step q p.1 p.2) lz,
        (sfs.zip bns).foldl assocFoldStep pgn⟩ := by
  induction w generalizing fl bor zz0 shn shm lz pgn with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨sf, bn, bz⟩
    simpa only [List.foldl_cons, List.map_cons, subOneRun, List.zip_cons_cons, epProdStep] using
      ih (flenStep fl sf) (subOneStep bor bn).2 (allZeroStep zz0 bz) (shift2Step shn bn bz)
        (shift2Step shm (subOneStep bor bn).1 bz) (lnk3Step lz sf bz) (assocFoldStep pgn (sf, bn))

/-- Transition function of the 13-state synchronized ending-position DFA `epDFA`. -/
def epStep (q : Fin 13) (a : FoldSym × Fin 2 × Fin 2) : Fin 13 :=
  match q.val with
  | 0 => #[1, 2, 3, 4, 5, 5, 5, 5, 6, 7, 8, 9].getD (alph3Idx a) 5
  | 1 => #[1, 5, 8, 5, 10, 5, 5, 5, 1, 5, 8, 5].getD (alph3Idx a) 5
  | 2 => #[5, 2, 5, 9, 5, 5, 5, 5, 5, 2, 5, 9].getD (alph3Idx a) 5
  | 3 => #[5, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 12].getD (alph3Idx a) 5
  | 4 => #[5, 5, 12, 5, 10, 5, 5, 5, 11, 5, 5, 5].getD (alph3Idx a) 5
  | 5 => #[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5].getD (alph3Idx a) 5
  | 6 => #[6, 5, 3, 5, 10, 5, 5, 5, 6, 5, 3, 5].getD (alph3Idx a) 5
  | 7 => #[5, 7, 5, 4, 5, 5, 5, 5, 5, 7, 5, 4].getD (alph3Idx a) 5
  | 8 => #[5, 5, 5, 12, 5, 5, 5, 5, 5, 11, 5, 5].getD (alph3Idx a) 5
  | 9 => #[11, 5, 5, 5, 10, 5, 5, 5, 5, 5, 12, 5].getD (alph3Idx a) 5
  | 10 => #[5, 5, 5, 5, 10, 5, 5, 5, 5, 5, 5, 5].getD (alph3Idx a) 5
  | 11 => #[11, 5, 12, 5, 10, 5, 5, 5, 11, 5, 12, 5].getD (alph3Idx a) 5
  | 12 => #[5, 11, 5, 12, 5, 5, 5, 5, 5, 11, 5, 12].getD (alph3Idx a) 5
  | _ => 5

/-- Boolean acceptance predicate of `epDFA`. -/
def epAcceptBool (q : Fin 13) : Bool :=
  match q.val with | 1 | 4 | 6 | 9 | 10 | 11 => true | _ => false

/-- The 13-state synchronized DFA `ep` over `FoldSym × Fin 2 × Fin 2` computing ending
positions `pfRunEndAt f n` on least-significant-digit-first parallel binary tapes. -/
def epDFA : DFA (FoldSym × Fin 2 × Fin 2) (Fin 13) where
  step := epStep
  start := 0
  accept := {q | epAcceptBool q = true}

lemma epDFA_def : epDFA = ⟨epStep, 0, {q | epAcceptBool q = true}⟩ := rfl
@[simp, grind =] lemma epDFA_start : epDFA.start = 0 := rfl

/-- Exact state count `13` of `epDFA`. -/
theorem card_epState : Fintype.card (Fin 13) = 13 := by simp

private def epReachWords : Array (List (FoldSym × Fin 2 × Fin 2)) := #[
    [], [(.neg, 0, 0)], [(.neg, 0, 1)], [(.neg, 1, 0)], [(.neg, 1, 1)], [(.zero, 0, 0)],
    [(.pos, 0, 0)], [(.pos, 0, 1)], [(.pos, 1, 0)], [(.pos, 1, 1)],
    [(.neg, 0, 0), (.zero, 0, 0)], [(.neg, 1, 0), (.neg, 0, 1)], [(.neg, 1, 0), (.pos, 1, 1)]]

private def epDistWords : List (List (FoldSym × Fin 2 × Fin 2)) := [
    [], [(.neg, 0, 0)], [(.neg, 0, 1)], [(.neg, 1, 0), (.neg, 0, 1)],
    [(.neg, 1, 0), (.pos, 0, 1)], [(.neg, 1, 1)], [(.neg, 1, 1), (.neg, 0, 0)],
    [(.pos, 0, 0)], [(.pos, 0, 1)], [(.pos, 1, 1)]]

private def epOutNat (q : Fin 13) : ℕ := if epAcceptBool q then 1 else 0

private def epOrder : Array ℕ := #[5, 8, 7, 2, 3, 12, 0, 10, 4, 9, 1, 6, 11]
private def epRank : Array ℕ := #[6, 10, 3, 4, 8, 0, 11, 2, 1, 9, 7, 12, 5]

/-- Minimality of `epDFA`: all `13` states are reachable from the initial state and every pair
of distinct states is distinguished by a suffix word. -/
theorem epDFA_minimal :
    (∀ q : Fin 13, ∃ w, epDFA.eval w = q) ∧
      (∀ q₁ q₂ : Fin 13, q₁ ≠ q₂ →
        ∃ w, (epDFA.evalFrom q₁ w ∈ epDFA.accept) ≠ (epDFA.evalFrom q₂ w ∈ epDFA.accept)) := by
  have hreach : ∀ q : Fin 13, epDFA.eval (epReachWords.getD q.val []) = q := by decide
  have hsig_ne : ∀ {q₁ q₂ : Fin 13}, q₁ ≠ q₂ →
      sigOfWords epDFA.evalFrom epOutNat 2 epDistWords q₁ ≠
        sigOfWords epDFA.evalFrom epOutNat 2 epDistWords q₂ :=
    ne_sig_of_sorted (sigOfWords epDFA.evalFrom epOutNat 2 epDistWords) epOrder epRank
      (by decide) (by decide) (by decide)
  refine ⟨fun q ↦ ⟨epReachWords.getD q.val [], hreach q⟩, fun q₁ q₂ hne ↦ ?_⟩
  obtain ⟨w, _, hw⟩ :=
    exists_word_of_sigOfWords_ne epDFA.evalFrom epOutNat 2 epDistWords (hsig_ne hne)
  refine ⟨w, fun heq ↦ hw ?_⟩
  have hiff : (epAcceptBool (epDFA.evalFrom q₁ w) = true) ↔
      (epAcceptBool (epDFA.evalFrom q₂ w) = true) := Eq.to_iff heq
  dsimp only [epOutNat]
  cases hb1 : epAcceptBool (epDFA.evalFrom q₁ w) <;>
    cases hb2 : epAcceptBool (epDFA.evalFrom q₂ w) <;> simp_all

private def epCodes0 : Array ℕ := #[
    50544, 80058, 80102, 90665, 90709, 111399, 111443, 122006, 122050, 140333, 140353, 143148,
    143181, 145631, 145657, 145943, 145969, 148452, 148478, 148699, 148738, 148764, 148790,
    149635, 149674, 149687, 149713, 150168]

private def epCodes1 : Array ℕ := #[
    150194, 150258, 150302, 150623, 150655, 151111,
    151130, 151247, 151260, 151273, 151286, 151507, 151546, 151559, 151572, 151585, 151598,
    159929, 159973, 166535, 166561, 167016, 167042, 168407, 168420, 168433, 168446, 179574]

private def epCodes2 : Array ℕ := #[
    179613, 183786, 183825, 184407, 184451, 185190, 185229, 190802, 190846, 207680, 210488,
    213296, 215168, 216104, 217040, 217508, 217976, 218444, 218912, 225308, 227180, 233732,
    234200, 235604, 246524, 246992, 251204, 252140]

private def epCodes3 : Array ℕ := #[
    252608, 256664, 258068, 275072, 277880,
    280688, 283340, 283496, 284432, 284900, 285217, 285368, 285680, 285836, 286148, 286304,
    294728, 301280, 301748, 303152, 314228, 318596, 319532, 320000, 325621, 342464, 342560,
    342568]

private def epCodes4 : Array ℕ := #[
    345272, 348015, 348028, 348080, 348171, 348184, 350732, 350888, 351824, 351915,
    351928, 352292, 352609, 352760, 352851, 352869, 353072, 353228, 353540, 353631, 353644,
    353696, 353787, 353800, 362120, 368763, 368776, 369140]

private def epCodes5 : Array ℕ := #[
    370544, 370635, 370648, 381776,
    385988, 386924, 387236, 387392, 393013, 409856, 412664, 415472, 418280, 419216, 419684,
    420152, 420620, 421088, 429512, 436064, 436532, 437936, 449168, 453380, 454316, 454784,
    460400]

private def epCodeAt (i : ℕ) : ℕ :=
  if i < 84 then
    if i < 28 then epCodes0.getD i 0
    else if i < 56 then epCodes1.getD (i - 28) 0
    else epCodes2.getD (i - 56) 0
  else
    if i < 112 then epCodes3.getD (i - 84) 0
    else if i < 140 then epCodes4.getD (i - 112) 0
    else epCodes5.getD (i - 140) 0

private lemma epStep_ok0 : ∀ i, 0 ≤ i → i < 0 + 56 → ∀ a ∈ alph3List,
    stepCheckBool epProdStep epStep 167 epCodeAt packEp unpackEp i a = true :=
  forall_lt_add (m := 28) (n := 28)
    (forall_lt_add (m := 14) (n := 14)
      (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 14 (by decide)))
    (forall_lt_add (m := 14) (n := 14)
      (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 14 (by decide)))

private lemma epStep_ok1 : ∀ i, 56 ≤ i → i < 56 + 56 → ∀ a ∈ alph3List,
    stepCheckBool epProdStep epStep 167 epCodeAt packEp unpackEp i a = true :=
  forall_lt_add (m := 28) (n := 28)
    (forall_lt_add (m := 14) (n := 14)
      (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 14 (by decide)))
    (forall_lt_add (m := 14) (n := 14)
      (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 14 (by decide)))

private lemma epStep_ok2 : ∀ i, 112 ≤ i → i < 112 + 55 → ∀ a ∈ alph3List,
    stepCheckBool epProdStep epStep 167 epCodeAt packEp unpackEp i a = true :=
  forall_lt_add (m := 28) (n := 27)
    (forall_lt_add (m := 14) (n := 14)
      (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 14 (by decide)))
    (forall_lt_add (m := 14) (n := 13)
      (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 13 (by decide)))

private lemma epStep_ok : ∀ i, 0 ≤ i → i < 0 + 167 → ∀ a ∈ alph3List,
    stepCheckBool epProdStep epStep 167 epCodeAt packEp unpackEp i a = true :=
  forall_lt_add (m := 112) (n := 55)
    (forall_lt_add (m := 56) (n := 56) epStep_ok0 epStep_ok1) epStep_ok2

private lemma epOut_ok : ∀ i, 0 ≤ i → i < 0 + 167 →
    outCheckBool epProdAcc epAcceptBool epCodeAt unpackEp i = true :=
  forall_lt_add (m := 112) (n := 55)
    (forall_lt_add (m := 56) (n := 56)
      (forall_lt_add (m := 28) (n := 28)
        (forall_lt_of_fin _ 28 (by decide)) (forall_lt_of_fin _ 28 (by decide)))
      (forall_lt_add (m := 28) (n := 28)
        (forall_lt_of_fin _ 28 (by decide)) (forall_lt_of_fin _ 28 (by decide))))
    (forall_lt_add (m := 28) (n := 27)
      (forall_lt_of_fin _ 28 (by decide)) (forall_lt_of_fin _ 27 (by decide)))

private lemma epDFA_eq_epProd (w : List (FoldSym × Fin 2 × Fin 2)) :
    epAcceptBool (epDFA.eval w) =
      epProdAcc (w.foldl epProdStep ⟨0, true, true, 0, 0, 0, 0⟩) := by
  rw [dfa_eval_eq_foldl]
  exact (sim_foldl_bsearch8 epProdStep epStep ⟨0, true, true, 0, 0, 0, 0⟩ 0 epProdAcc
    epAcceptBool 167 epCodeAt packEp unpackEp alph3List mem_alph3List
    (by decide) epStep_ok epOut_ok w).symm

/-- Full tape-level acceptance characterization of the 13-state synchronized DFA `epDFA`. -/
theorem mem_accepts_epDFA (w : List (FoldSym × Fin 2 × Fin 2)) :
    w ∈ epDFA.accepts ↔
      let w₁ := w.map Prod.fst
      let f := unpadFoldSym w₁
      let n := Nat.ofDigits 2 ((w.map fun p ↦ p.2.1).map Fin.val)
      let z := Nat.ofDigits 2 ((w.map fun p ↦ p.2.2).map Fin.val)
      IsFoldSymEncoding w₁ f ∧ 1 ≤ f.length ∧
        ((n = 0 ∧ z = 0) ∨
          (1 ≤ n ∧ n ≤ 2 ^ (f.length - 1) ∧ z = pfRunEndAt f n)) := by
  rw [DFA.mem_accepts]
  change epAcceptBool (epDFA.eval w) = true ↔ _
  dsimp only
  rw [epDFA_eq_epProd, foldl_epProdStep]
  set sfs := w.map Prod.fst; set bns := w.map fun p ↦ p.2.1; set bzs := w.map fun p ↦ p.2.2
  set f := unpadFoldSym sfs with hf_def
  set n := Nat.ofDigits 2 (bns.map Fin.val) with hn_def
  set z := Nat.ofDigits 2 (bzs.map Fin.val) with hz_def
  set sr := subOneRun true bns with hsr_def
  have hlen_sfs_bns : sfs.length = bns.length := by simp [sfs, bns]
  have hlen_bns_bzs : bns.length = bzs.length := by simp [bns, bzs]
  have hlen_sfs_bzs : sfs.length = bzs.length := hlen_sfs_bns.trans hlen_bns_bzs
  have hlen_sr : sr.1.length = bzs.length := (length_subOneRun true bns).trans hlen_bns_bzs
  dsimp only [epProdAcc]
  by_cases hpos : flenPosBool (sfs.foldl flenStep 0) = true
  · obtain ⟨henc, hf1⟩ := (flenPosBool_foldl_flenStep_zero sfs).mp hpos
    rw [← hf_def] at henc hf1
    have hf : IsUnfoldingList f := isUnfoldingList_unpadFoldSym sfs
    rw [hpos]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine Iff.trans ?_
      ⟨fun h ↦ ⟨henc, hf1, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    cases hbor : sr.2
    · have hn_pos : 1 ≤ n := by
        have : n ≠ 0 := fun h0 ↦ by
          have ht := (subOneRun_true_snd bns).mpr h0; rw [hbor] at ht; exact Bool.noConfusion ht
        omega
      have hm_add : Nat.ofDigits 2 (sr.1.map Fin.val) + 1 = n := subOneRun_true_ofDigits hbor
      have hsr_ne : sr.1 ≠ [] := subOneRun_ne_nil_of_false hbor
      have hbns_ne : bns ≠ [] := fun hnil ↦ hsr_ne <| List.eq_nil_of_length_eq_zero <| by
        have hl := length_subOneRun true bns
        rw [← hsr_def, hnil, List.length_nil] at hl
        exact hl
      set m := Nat.ofDigits 2 (sr.1.map Fin.val) with hm_def
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [assocFoldStep_foldl_eq hlen_sfs_bns henc, ← hf_def, ← hn_def]
      have hpow : 2 ^ f.length = 2 * 2 ^ (f.length - 1) := by
        conv_lhs => rw [show f.length = (f.length - 1) + 1 by omega, Nat.pow_succ']
      set is_last := ((sfs.zip bzs).foldl (fun q p ↦ lnk3Step q p.1 p.2) 0 == 0 ||
        (sfs.zip bzs).foldl (fun q p ↦ lnk3Step q p.1 p.2) 0 == 1) &&
        (sr.1.zip bzs).foldl (fun q p ↦ shift2Step q p.1 p.2) 0 == 3
      have hlast_iff : is_last = true ↔ n = 2 ^ (f.length - 1) ∧ z = 2 ^ f.length - 1 := by
        dsimp only [is_last]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          foldl_lnk3Step_zero hlen_sfs_bzs, foldl_shift2Step_eq_three hlen_sr,
          ← hf_def, ← hz_def, ← hm_def]
        refine ⟨fun ⟨⟨_, hz_eq⟩, ⟨_, hzm⟩⟩ ↦ ⟨by omega, hz_eq⟩,
          fun ⟨hn_eq, hz_eq⟩ ↦ ⟨⟨henc, hz_eq⟩, ⟨hsr_ne, by omega⟩⟩⟩
      by_cases hlast : is_last = true
      · obtain ⟨hn_eq, hz_eq⟩ := hlast_iff.mp hlast
        have hE := pfRunEndAt_eq_formula hf hf1 hn_pos (le_of_eq hn_eq)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hn_eq h] at hE
        rw [hlast]; simp only [↓reduceIte, true_iff]
        exact Or.inr ⟨hn_pos, le_of_eq hn_eq, hz_eq.trans hE.symm⟩
      · rw [Bool.eq_false_iff.mpr hlast]; simp only [Bool.false_eq_true, ↓reduceIte]
        rcases pfAt_assocList_cases hf n with ⟨hf2, _, hn_lt, hpn⟩ | ⟨hbad, hp0⟩
        · have hn_le : n ≤ 2 ^ (f.length - 1) := le_of_lt hn_lt
          have hE := pfRunEndAt_eq_formula hf hf1 hn_pos hn_le
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hn_lt)] at hE
          rcases hpn with hp1 | hpn1
          · rw [hp1]
            rw [hp1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hE
            simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq,
              foldl_shift2Step_eq_one hlen_bns_bzs, ← hn_def, ← hz_def]
            refine ⟨fun ⟨_, hz_eq⟩ ↦ Or.inr ⟨hn_pos, hn_le, by omega⟩, ?_⟩
            rintro (⟨hn0, _⟩ | ⟨_, _, hz_eq⟩)
            · omega
            · exact ⟨hbns_ne, by omega⟩
          · rw [hpn1]
            rw [hpn1, ite_eq_right_iff.mpr (by decide)] at hE
            have hne1 : ((-1 : ℤ) == 1) = false := by decide
            rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
              beq_iff_eq, foldl_shift2Step_eq_three hlen_sr, ← hz_def, ← hm_def]
            refine ⟨fun ⟨_, hz_eq⟩ ↦ Or.inr ⟨hn_pos, hn_le, by omega⟩, ?_⟩
            rintro (⟨hn0, _⟩ | ⟨_, _, hz_eq⟩)
            · omega
            · exact ⟨hsr_ne, by omega⟩
        · rw [hp0]
          have h01 : ((0 : ℤ) == 1) = false := by decide
          have h0n1 : ((0 : ℤ) == -1) = false := by decide
          rw [h01, h0n1]; simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
          rintro (⟨hn0, _⟩ | ⟨_, hn_le, hz_eq⟩)
          · omega
          · by_cases hn_eq : n = 2 ^ (f.length - 1)
            · have hE := pfRunEndAt_eq_formula hf hf1 hn_pos hn_le
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hn_eq h] at hE
              exact hlast (hlast_iff.mpr ⟨hn_eq, hz_eq.trans hE⟩)
            · have hn_lt : n < 2 ^ (f.length - 1) := by omega
              have hf2 : 2 ≤ f.length := by
                by_contra hlt; rw [show f.length - 1 = 0 by omega, Nat.pow_zero] at hn_lt; omega
              exact hbad ⟨hf2, hn_pos, hn_lt⟩
    · have hn0 : n = 0 := (subOneRun_true_snd bns).mp hbor
      simp only [↓reduceIte, foldl_allZeroStep_true, ← hz_def]
      rw [hn0]; omega
  · rw [Bool.eq_false_iff.mpr hpos]
    have hnot : ¬ (IsFoldSymEncoding sfs f ∧ 1 ≤ f.length) :=
      fun hc ↦ hpos ((flenPosBool_foldl_flenStep_zero sfs).mpr (by rwa [hf_def] at hc))
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun ⟨h1, h2, _⟩ ↦ hnot ⟨h1, h2⟩

/-- Acceptance of `encodeTape3 f n z L` by `epDFA` for a valid unfolding list `f` and
in-range `n, z < 2 ^ L`. -/
theorem encodeTape3_mem_accepts_epDFA {f : List ℤ} (hf : IsUnfoldingList f)
    {n z L : ℕ} (hL : f.length ≤ L) (hn : n < 2 ^ L) (hz : z < 2 ^ L) :
    encodeTape3 f n z L ∈ epDFA.accepts ↔
      1 ≤ f.length ∧
        ((n = 0 ∧ z = 0) ∨ (1 ≤ n ∧ n ≤ 2 ^ (f.length - 1) ∧ z = pfRunEndAt f n)) := by
  rw [mem_accepts_epDFA]
  simp only [map_fst_encodeTape3 hL, unpadFoldSym_padFoldSym hf L,
    isFoldSymEncoding_padFoldSym hf, map_snd_fst_encodeTape3 hL, ofDigits_lsdBits hn,
    map_snd_snd_encodeTape3 hL, ofDigits_lsdBits hz, true_and]

/-- Walnut `def ep` equivalence expressing `epDFA` acceptance in terms of `spDFA` acceptance and
`X = 2 ^ f.length - 1`. -/
theorem mem_accepts_epDFA_iff_spDFA {f : List ℤ} (hf : IsUnfoldingList f)
    {n z L : ℕ} (hL : f.length ≤ L) (hn : n + 1 < 2 ^ L) (hz : z + 1 < 2 ^ L) :
    encodeTape3 f n z L ∈ epDFA.accepts ↔
      let X := 2 ^ f.length - 1
      (2 * n + 1 ≤ X ∧ encodeTape3 f (n + 1) (z + 1) L ∈ spDFA.accepts) ∨
        (2 * n = X + 1 ∧ z = X) := by
  rw [encodeTape3_mem_accepts_epDFA hf hL (by omega) (by omega),
    encodeTape3_mem_accepts_spDFA hf hL hn hz]
  dsimp only
  by_cases hf1 : 1 ≤ f.length
  · have hpow : 2 ^ f.length = 2 * 2 ^ (f.length - 1) := by
      conv_lhs => rw [show f.length = (f.length - 1) + 1 by omega, Nat.pow_succ']
    have h1pow : 1 ≤ 2 ^ (f.length - 1) := Nat.one_le_two_pow
    have hne : f ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlen : (pfRuns f).length = 2 ^ (f.length - 1) := length_pfRuns hf hne
    rcases eq_or_ne n 0 with rfl | hn0
    · have hS1 : pfRunStartAt f 1 = 1 := pfRunStartAt_one hne
      simp only [hf1, true_and, le_rfl, Nat.zero_add, hS1]; omega
    · by_cases hlt : n < 2 ^ (f.length - 1)
      · have hsucc : pfRunStartAt f (n + 1) = pfRunEndAt f n + 1 :=
          pfRunStartAt_succ (by omega) (by rw [hlen]; exact hlt)
        simp only [hf1, true_and, show n ≠ 0 by omega, false_and, false_or,
          show n + 1 ≠ 0 by omega, hsucc]; omega
      · by_cases heq : n = 2 ^ (f.length - 1)
        · subst heq
          have hlast : pfRunEndAt f (2 ^ (f.length - 1)) = 2 ^ f.length - 1 := by
            rw [← hlen]; exact pfRunEndAt_last hne
          simp only [hf1, true_and, show 2 ^ (f.length - 1) ≠ 0 by omega, false_and, false_or,
            h1pow, le_rfl, hlast]; omega
        · simp only [hf1, true_and]; omega
  · have hf0 : f.length = 0 := by omega
    simp only [hf0, Nat.pow_zero, Nat.sub_self, Nat.zero_add]; omega

/-- Synchronized automata theorem: there exist a `17`-state synchronized DFA computing
`pfRunStartAt` and a `13`-state synchronized DFA computing `pfRunEndAt` simultaneously across
all finite paperfolding unfolding instruction lists. -/
theorem exists_sp_ep_synchronized_automata :
    ∃ (Q_sp Q_ep : Type) (_ : Fintype Q_sp) (_ : Fintype Q_ep)
      (M_sp : DFA (FoldSym × Fin 2 × Fin 2) Q_sp)
      (M_ep : DFA (FoldSym × Fin 2 × Fin 2) Q_ep),
      Fintype.card Q_sp = 17 ∧
      Fintype.card Q_ep = 13 ∧
      (∀ f : List ℤ, IsUnfoldingList f → 1 ≤ f.length →
        ∀ n x L : ℕ, f.length ≤ L → n < 2 ^ L → x < 2 ^ L →
          (encodeTape3 f n x L ∈ M_sp.accepts ↔
            (n = 0 ∧ x = 0) ∨ (1 ≤ n ∧ n ≤ 2 ^ (f.length - 1) ∧ x = pfRunStartAt f n)) ∧
          (encodeTape3 f n x L ∈ M_ep.accepts ↔
            (n = 0 ∧ x = 0) ∨ (1 ≤ n ∧ n ≤ 2 ^ (f.length - 1) ∧ x = pfRunEndAt f n))) := by
  refine ⟨Fin 17, Fin 13, inferInstance, inferInstance, spDFA, epDFA, card_spState, card_epState,
    fun f hf hf1 n x L hL hn hx ↦ ⟨?_, ?_⟩⟩
  · rw [encodeTape3_mem_accepts_spDFA hf hL hn hx]; simp [hf1]
  · rw [encodeTape3_mem_accepts_epDFA hf hL hn hx]; simp [hf1]

/-- Walnut `eval thm3` verification: if `assocDFA` accepts `(f, g)`, `lnkDFA` accepts `(g, y)`
with `1 ≤ n ≤ y`, and `epDFA` accepts `(f, n, t)` on equal-length parallel tracks, then either
`foldDFAO` on `(g, n)` outputs `-1` with `t + 1 = 2 * n`, or it outputs `1` with `t = 2 * n`. -/
theorem walnut_thm3_check {sf sg : List FoldSym} {by_ bn bt : List (Fin 2)}
    (hsg : sg.length = sf.length) (hby : by_.length = sf.length)
    (hbn : bn.length = sf.length) (hbt : bt.length = sf.length)
    (hlnk : sg.zip by_ ∈ lnkDFA.accepts)
    (hassoc : sf.zip sg ∈ assocDFA.accepts)
    (hn1 : 1 ≤ Nat.ofDigits 2 (bn.map Fin.val))
    (hny : Nat.ofDigits 2 (bn.map Fin.val) ≤ Nat.ofDigits 2 (by_.map Fin.val))
    (hep : sf.zip (bn.zip bt) ∈ epDFA.accepts) :
    let n := Nat.ofDigits 2 (bn.map Fin.val)
    let t := Nat.ofDigits 2 (bt.map Fin.val)
    (foldDFAO.output (foldDFAO.eval (sg.zip bn)) = -1 ∧ t + 1 = 2 * n) ∨
      (foldDFAO.output (foldDFAO.eval (sg.zip bn)) = 1 ∧ t = 2 * n) := by
  rw [mem_accepts_assocDFA, List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at hassoc
  obtain ⟨henc_f, henc_g, hf2, hg_eq⟩ := hassoc
  rw [mem_accepts_lnkDFA, List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at hlnk
  obtain ⟨_, hy_eq⟩ := hlnk
  have h1 : (sf.zip (bn.zip bt)).map Prod.fst = sf := List.map_fst_zip (by simp [hbn, hbt])
  have h2s : (sf.zip (bn.zip bt)).map Prod.snd = bn.zip bt :=
    List.map_snd_zip (by simp [hbn, hbt])
  have h2 : (sf.zip (bn.zip bt)).map (fun p ↦ p.2.1) = bn := by
    calc (sf.zip (bn.zip bt)).map (fun p ↦ p.2.1)
      _ = ((sf.zip (bn.zip bt)).map Prod.snd).map Prod.fst := by rw [List.map_map]; rfl
      _ = (bn.zip bt).map Prod.fst := by rw [h2s]
      _ = bn := List.map_fst_zip (by omega)
  have h3 : (sf.zip (bn.zip bt)).map (fun p ↦ p.2.2) = bt := by
    calc (sf.zip (bn.zip bt)).map (fun p ↦ p.2.2)
      _ = ((sf.zip (bn.zip bt)).map Prod.snd).map Prod.snd := by rw [List.map_map]; rfl
      _ = (bn.zip bt).map Prod.snd := by rw [h2s]
      _ = bt := List.map_snd_zip (by omega)
  rw [mem_accepts_epDFA] at hep
  dsimp only at hep ⊢
  rw [h1, h2, h3] at hep
  set f := unpadFoldSym sf; set g := unpadFoldSym sg with hg_def
  set n := Nat.ofDigits 2 (bn.map Fin.val) with hn_def
  set t := Nat.ofDigits 2 (bt.map Fin.val)
  have hg_len : g.length = f.length - 1 := by rw [hg_eq, length_assocList]
  have hn_lt : n < 2 ^ (f.length - 1) := by
    have hpow : 1 ≤ 2 ^ g.length := Nat.one_le_two_pow
    rw [hy_eq, hg_len] at hny; omega
  rcases hep with ⟨_, _, ⟨hn0, _⟩ | ⟨_, _, ht_eq⟩⟩
  · omega
  · have hf_unf : IsUnfoldingList f := isUnfoldingList_unpadFoldSym sf
    have hE := pfRunEndAt_eq_formula hf_unf (by omega) hn1 (le_of_lt hn_lt)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hn_lt)] at hE
    rw [output_eval_foldDFAO, List.map_fst_zip (by omega), List.map_snd_zip (by omega),
      ← hg_def, ← hn_def, ite_eq_left_iff.mpr fun h ↦ absurd henc_g h, hg_eq]
    rcases hf_unf.assocList.pfAt_mem hn1 (by rw [length_assocList]; exact hn_lt) with hp1 | hpn1
    · right
      rw [hp1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hE
      rw [hp1]; exact ⟨rfl, by omega⟩
    · left
      rw [hpn1, ite_eq_right_iff.mpr (by decide)] at hE
      rw [hpn1]; exact ⟨rfl, by omega⟩

end EpAutomaton

section RlAutomaton

private structure RlProdState where
  fl : Fin 7
  bor : Bool
  m0 : Bool
  pbm : Fin 3
  l2m1 : Fin 3
  pgn : Fin 12
  pgm : Fin 12
  deriving DecidableEq

private def rlProdStep (st : RlProdState) (a : FoldSym × Fin 2) : RlProdState :=
  let (sf, bn) := a
  let (bm, nbor) := subOneStep st.bor bn
  ⟨flenStep st.fl sf, nbor, allZeroStep st.m0 bm, fin2ToFin3 bm,
    lnk3Step st.l2m1 sf (shiftOddBit st.pbm), assocFoldStep st.pgn (sf, bn),
    assocFoldStep st.pgm (sf, bm)⟩

private def rlProdOut (st : RlProdState) : ℕ :=
  if !(flenPosBool st.fl) then 0
  else if st.bor then 1
  else
    let is_last := (st.l2m1 == 0 || st.l2m1 == 1) && st.pbm == 0
    let vpn : ℤ := if is_last then -1 else assocFoldOutput st.pgn
    if !is_last && vpn == 0 then 0
    else
      let vpm : ℤ := if st.m0 then 1 else assocFoldOutput st.pgm
      if !st.m0 && vpm == 0 then 0
      else (4 + vpn - vpm).toNat / 2

private def packRl (p : RlProdState × Fin 31) : ℕ :=
  let (st, q) := p
  (((((((st.fl.val * 2 + if st.bor then 1 else 0) * 2 + if st.m0 then 1 else 0) * 3 +
    st.pbm.val) * 3 + st.l2m1.val) * 12 + st.pgn.val) * 12 + st.pgm.val) * 31) + q.val

private def unpackRl (v : ℕ) : RlProdState × Fin 31 :=
  let q := Fin.ofNat 31 v; let v := v / 31
  let pgm := Fin.ofNat 12 v; let v := v / 12
  let pgn := Fin.ofNat 12 v; let v := v / 12
  let l2m1 := Fin.ofNat 3 v; let v := v / 3
  let pbm := Fin.ofNat 3 v; let v := v / 3
  let m0 := v % 2 == 1; let v := v / 2
  let bor := v % 2 == 1; let v := v / 2
  (⟨Fin.ofNat 7 v, bor, m0, pbm, l2m1, pgn, pgm⟩, q)

private lemma foldl_rlProdStep (fl : Fin 7) (bor m0 : Bool) (pbm l2m1 : Fin 3)
    (pgn pgm : Fin 12) (w : List (FoldSym × Fin 2)) :
    let sfs := w.map Prod.fst; let bns := w.map Prod.snd
    let sr := subOneRun bor bns; let sh := shiftOddRun pbm sr.1
    w.foldl rlProdStep ⟨fl, bor, m0, pbm, l2m1, pgn, pgm⟩ =
      ⟨sfs.foldl flenStep fl, sr.2, sr.1.foldl allZeroStep m0, sh.2,
        (sfs.zip sh.1).foldl (fun q p ↦ lnk3Step q p.1 p.2) l2m1,
        (sfs.zip bns).foldl assocFoldStep pgn,
        (sfs.zip sr.1).foldl assocFoldStep pgm⟩ := by
  induction w generalizing fl bor m0 pbm l2m1 pgn pgm with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨sf, bn⟩
    simpa only [List.foldl_cons, List.map_cons, subOneRun, shiftOddRun, List.zip_cons_cons,
      rlProdStep] using
      ih (flenStep fl sf) (subOneStep bor bn).2 (allZeroStep m0 (subOneStep bor bn).1)
        (fin2ToFin3 (subOneStep bor bn).1) (lnk3Step l2m1 sf (shiftOddBit pbm))
        (assocFoldStep pgn (sf, bn)) (assocFoldStep pgm (sf, (subOneStep bor bn).1))

/-- Transition function of the 31-state run-length DFAO `rlDFAO`. -/
def rlStep (q : Fin 31) (a : FoldSym × Fin 2) : Fin 31 :=
  match q.val, alph2Idx a with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5
  | 1, 0 => 6 | 1, 1 => 7 | 1, 2 => 8 | 1, 3 => 3 | 1, 4 => 9 | 1, 5 => 10
  | 2, 0 => 11 | 2, 1 => 12 | 2, 2 => 8 | 2, 3 => 3 | 2, 4 => 13 | 2, 5 => 14
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 3 | 3, 4 => 3 | 3, 5 => 3
  | 4, 0 => 15 | 4, 1 => 16 | 4, 2 => 8 | 4, 3 => 3 | 4, 4 => 17 | 4, 5 => 18
  | 5, 0 => 19 | 5, 1 => 20 | 5, 2 => 8 | 5, 3 => 3 | 5, 4 => 21 | 5, 5 => 22
  | 6, 0 => 6 | 6, 1 => 10 | 6, 2 => 8 | 6, 3 => 3 | 6, 4 => 6 | 6, 5 => 10
  | 7, 0 => 23 | 7, 1 => 24 | 7, 2 => 8 | 7, 3 => 3 | 7, 4 => 25 | 7, 5 => 26
  | 8, 0 => 3 | 8, 1 => 3 | 8, 2 => 8 | 8, 3 => 3 | 8, 4 => 3 | 8, 5 => 3
  | 9, 0 => 9 | 9, 1 => 7 | 9, 2 => 8 | 9, 3 => 3 | 9, 4 => 9 | 9, 5 => 7
  | 10, 0 => 25 | 10, 1 => 27 | 10, 2 => 28 | 10, 3 => 3 | 10, 4 => 29 | 10, 5 => 24
  | 11, 0 => 11 | 11, 1 => 14 | 11, 2 => 28 | 11, 3 => 3 | 11, 4 => 11 | 11, 5 => 14
  | 12, 0 => 25 | 12, 1 => 26 | 12, 2 => 3 | 12, 3 => 3 | 12, 4 => 23 | 12, 5 => 24
  | 13, 0 => 13 | 13, 1 => 12 | 13, 2 => 8 | 13, 3 => 3 | 13, 4 => 13 | 13, 5 => 12
  | 14, 0 => 29 | 14, 1 => 24 | 14, 2 => 3 | 14, 3 => 3 | 14, 4 => 25 | 14, 5 => 27
  | 15, 0 => 15 | 15, 1 => 18 | 15, 2 => 8 | 15, 3 => 3 | 15, 4 => 15 | 15, 5 => 18
  | 16, 0 => 29 | 16, 1 => 24 | 16, 2 => 28 | 16, 3 => 3 | 16, 4 => 25 | 16, 5 => 27
  | 17, 0 => 17 | 17, 1 => 16 | 17, 2 => 8 | 17, 3 => 3 | 17, 4 => 17 | 17, 5 => 16
  | 18, 0 => 25 | 18, 1 => 26 | 18, 2 => 8 | 18, 3 => 3 | 18, 4 => 23 | 18, 5 => 24
  | 19, 0 => 19 | 19, 1 => 22 | 19, 2 => 8 | 19, 3 => 3 | 19, 4 => 19 | 19, 5 => 22
  | 20, 0 => 25 | 20, 1 => 27 | 20, 2 => 3 | 20, 3 => 3 | 20, 4 => 29 | 20, 5 => 24
  | 21, 0 => 21 | 21, 1 => 20 | 21, 2 => 28 | 21, 3 => 3 | 21, 4 => 21 | 21, 5 => 20
  | 22, 0 => 23 | 22, 1 => 24 | 22, 2 => 3 | 22, 3 => 3 | 22, 4 => 25 | 22, 5 => 26
  | 23, 0 => 23 | 23, 1 => 26 | 23, 2 => 8 | 23, 3 => 3 | 23, 4 => 23 | 23, 5 => 26
  | 24, 0 => 25 | 24, 1 => 24 | 24, 2 => 3 | 24, 3 => 3 | 24, 4 => 25 | 24, 5 => 24
  | 25, 0 => 25 | 25, 1 => 24 | 25, 2 => 28 | 25, 3 => 3 | 25, 4 => 25 | 25, 5 => 24
  | 26, 0 => 23 | 26, 1 => 26 | 26, 2 => 3 | 26, 3 => 3 | 26, 4 => 23 | 26, 5 => 26
  | 27, 0 => 29 | 27, 1 => 27 | 27, 2 => 3 | 27, 3 => 3 | 27, 4 => 29 | 27, 5 => 27
  | 28, 0 => 3 | 28, 1 => 3 | 28, 2 => 28 | 28, 3 => 3 | 28, 4 => 3 | 28, 5 => 3
  | 29, 0 => 29 | 29, 1 => 27 | 29, 2 => 30 | 29, 3 => 3 | 29, 4 => 29 | 29, 5 => 27
  | 30, 0 => 3 | 30, 1 => 3 | 30, 2 => 30 | 30, 3 => 3 | 30, 4 => 3 | 30, 5 => 3
  | _, _ => 3

/-- Output function of the 31-state run-length DFAO `rlDFAO`. -/
def rlOutput (q : Fin 31) : ℕ :=
  match q.val with
  | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 13 | 15 | 17 | 18 | 19 | 23 => 1
  | 10 | 11 | 16 | 21 | 25 | 28 => 2
  | 29 | 30 => 3
  | _ => 0

/-- The 31-state DFAO `RL` over `FoldSym × Fin 2` outputting the `n`-th paperfolding run length
`pfRunLenAt f n` on least-significant-digit-first parallel binary tapes. -/
def rlDFAO : TauCeti.DFAO (FoldSym × Fin 2) (Fin 31) ℕ where
  step := rlStep
  start := 0
  output := rlOutput

lemma rlDFAO_def : rlDFAO = ⟨rlStep, 0, rlOutput⟩ := rfl
@[simp, grind =] lemma rlDFAO_start : rlDFAO.start = 0 := rfl

/-- Exact state count `31` of `rlDFAO`. -/
theorem card_rlState : Fintype.card (Fin 31) = 31 := by simp

private def rlReachWords : Array (List (FoldSym × Fin 2)) := #[
    [], [(.neg, 0)], [(.neg, 1)], [(.zero, 0)], [(.pos, 0)], [(.pos, 1)],
    [(.neg, 0), (.neg, 0)], [(.neg, 0), (.neg, 1)], [(.neg, 0), (.zero, 0)],
    [(.neg, 0), (.pos, 0)], [(.neg, 0), (.pos, 1)], [(.neg, 1), (.neg, 0)],
    [(.neg, 1), (.neg, 1)], [(.neg, 1), (.pos, 0)], [(.neg, 1), (.pos, 1)],
    [(.pos, 0), (.neg, 0)], [(.pos, 0), (.neg, 1)], [(.pos, 0), (.pos, 0)],
    [(.pos, 0), (.pos, 1)], [(.pos, 1), (.neg, 0)], [(.pos, 1), (.neg, 1)],
    [(.pos, 1), (.pos, 0)], [(.pos, 1), (.pos, 1)], [(.neg, 0), (.neg, 1), (.neg, 0)],
    [(.neg, 0), (.neg, 1), (.neg, 1)], [(.neg, 0), (.neg, 1), (.pos, 0)],
    [(.neg, 0), (.neg, 1), (.pos, 1)], [(.neg, 0), (.pos, 1), (.neg, 1)],
    [(.neg, 0), (.pos, 1), (.zero, 0)], [(.neg, 0), (.pos, 1), (.pos, 0)],
    [(.neg, 0), (.pos, 1), (.pos, 0), (.zero, 0)]]

private def rlDistWords : List (List (FoldSym × Fin 2)) := [
    [], [(.neg, 0)], [(.neg, 1)], [(.neg, 1), (.neg, 0)], [(.neg, 1), (.pos, 0)], [(.pos, 0)],
    [(.pos, 1)], [(.pos, 1), (.pos, 0)]]

private def rlOrder : Array ℕ := #[
  3, 26, 22, 0, 12, 24, 20, 14, 27, 8, 23, 19, 13, 7, 5, 9,
  1, 15, 6, 4, 17, 18, 2, 28, 25, 21, 11, 10, 16, 30, 29]

private def rlRank : Array ℕ := #[
  3, 16, 22, 0, 19, 14, 18, 13, 9, 15, 27, 26, 4, 12, 7, 17,
  28, 20, 21, 11, 6, 25, 2, 10, 5, 24, 1, 8, 23, 30, 29]

/-- Minimality of `rlDFAO`: all `31` states are reachable from the initial state and every pair
of distinct states is distinguished in output on some suffix word. -/
theorem rlDFAO_minimal :
    (∀ q : Fin 31, ∃ w, rlDFAO.eval w = q) ∧
      (∀ q₁ q₂ : Fin 31, q₁ ≠ q₂ →
        ∃ w, rlDFAO.output (rlDFAO.evalFrom q₁ w) ≠ rlDFAO.output (rlDFAO.evalFrom q₂ w)) := by
  let rlEvalFrom : Fin 31 → List (FoldSym × Fin 2) → Fin 31 := fun q w ↦ w.foldl rlStep q
  have hreach : ∀ q : Fin 31, rlEvalFrom 0 (rlReachWords.getD q.val []) = q := by decide
  have hsig_ne : ∀ {q₁ q₂ : Fin 31}, q₁ ≠ q₂ →
      sigOfWords rlEvalFrom rlOutput 4 rlDistWords q₁ ≠
        sigOfWords rlEvalFrom rlOutput 4 rlDistWords q₂ :=
    ne_sig_of_sorted (sigOfWords rlEvalFrom rlOutput 4 rlDistWords) rlOrder rlRank
      (by decide) (by decide) (by decide)
  refine ⟨fun q ↦ ⟨rlReachWords.getD q.val [], ?_⟩, fun q₁ q₂ hne ↦ ?_⟩
  · rw [dfao_eval_eq_foldl]
    exact hreach q
  · obtain ⟨w, _, hw⟩ :=
      exists_word_of_sigOfWords_ne rlEvalFrom rlOutput 4 rlDistWords (hsig_ne hne)
    refine ⟨w, ?_⟩
    rw [dfao_evalFrom_eq_foldl, dfao_evalFrom_eq_foldl]
    exact hw

private def rlCodes : Array ℕ := #[
    147312, 201657, 202869, 254883, 256095, 322356, 322416, 323461, 323526, 332779, 332845,
    333521, 333585, 346416, 346499, 346573, 346637, 347158, 347245, 347320, 347379, 372786,
    372889, 373532, 373631, 415747, 415812, 416874, 416934, 492252, 505644, 532428, 585996,
    652956, 661884, 666348, 688673, 746705, 809418, 809469, 813660, 816506, 816539, 816858,
    816909, 822588, 827052, 856465, 856817, 907409, 974364, 987756, 1014540, 1068108]

private def rlCodeAt (i : ℕ) : ℕ := rlCodes.getD i 0

private lemma rlStep_ok : ∀ i, 0 ≤ i → i < 0 + 54 → ∀ a ∈ alph2List,
    stepCheckBool rlProdStep rlStep 54 rlCodeAt packRl unpackRl i a = true :=
  forall_lt_add (m := 27) (n := 27)
    (forall_lt_of_fin _ 27 (by decide)) (forall_lt_of_fin _ 27 (by decide))

private lemma rlOut_ok : ∀ i, 0 ≤ i → i < 0 + 54 →
    outCheckBool rlProdOut rlOutput rlCodeAt unpackRl i = true :=
  forall_lt_add (m := 27) (n := 27)
    (forall_lt_of_fin _ 27 (by decide)) (forall_lt_of_fin _ 27 (by decide))

private lemma rlDFAO_eq_rlProd (w : List (FoldSym × Fin 2)) :
    rlDFAO.output (rlDFAO.eval w) =
      rlProdOut (w.foldl rlProdStep ⟨0, true, true, 2, 0, 0, 0⟩) := by
  rw [dfao_eval_eq_foldl]
  exact (sim_foldl_bsearch8 rlProdStep rlStep ⟨0, true, true, 2, 0, 0, 0⟩ 0 rlProdOut
    rlOutput 54 rlCodeAt packRl unpackRl alph2List mem_alph2List
    (by decide) rlStep_ok rlOut_ok w).symm

/-- Full tape-level output characterization of the 31-state run-length DFAO `rlDFAO`. -/
theorem output_eval_rlDFAO (w : List (FoldSym × Fin 2)) :
    rlDFAO.output (rlDFAO.eval w) =
      let w₁ := w.map Prod.fst
      let f := unpadFoldSym w₁
      let n := Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val)
      if IsFoldSymEncoding w₁ f ∧ 1 ≤ f.length then
        if n = 0 then 1
        else if n ≤ 2 ^ (f.length - 1) then pfRunLenAt f n
        else 0
      else 0 := by
  dsimp only
  rw [rlDFAO_eq_rlProd, foldl_rlProdStep]
  set sfs := w.map Prod.fst; set bns := w.map Prod.snd
  set f := unpadFoldSym sfs with hf_def
  set n := Nat.ofDigits 2 (bns.map Fin.val) with hn_def
  set sr := subOneRun true bns with hsr_def
  set sh := shiftOddRun 2 sr.1 with hsh_def
  have hlen_sfs_bns : sfs.length = bns.length := by simp [sfs, bns]
  have hlen_sfs_sr : sfs.length = sr.1.length :=
    hlen_sfs_bns.trans (length_subOneRun true bns).symm
  dsimp only [rlProdOut]
  by_cases hpos : flenPosBool (sfs.foldl flenStep 0) = true
  · obtain ⟨henc, hf1⟩ := (flenPosBool_foldl_flenStep_zero sfs).mp hpos
    rw [← hf_def] at henc hf1
    have hf : IsUnfoldingList f := isUnfoldingList_unpadFoldSym sfs
    rw [hpos]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h : ¬(IsFoldSymEncoding sfs f ∧ 1 ≤ f.length) ↦
      absurd ⟨henc, hf1⟩ h]
    cases hbor : sr.2
    · have hn_pos : 1 ≤ n := by
        have : n ≠ 0 := fun h0 ↦ by
          have ht := (subOneRun_true_snd bns).mpr h0; rw [hbor] at ht; exact Bool.noConfusion ht
        omega
      have hm_add : Nat.ofDigits 2 (sr.1.map Fin.val) + 1 = n := subOneRun_true_ofDigits hbor
      have hsr_ne : sr.1 ≠ [] := subOneRun_ne_nil_of_false hbor
      set m := Nat.ofDigits 2 (sr.1.map Fin.val) with hm_def
      rw [ite_eq_right_iff.mpr fun h0 : n = 0 ↦ by omega]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow : 2 ^ f.length = 2 * 2 ^ (f.length - 1) := by
        conv_lhs => rw [show f.length = (f.length - 1) + 1 by omega, Nat.pow_succ']
      have h1pow : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
      rw [assocFoldStep_foldl_eq hlen_sfs_bns henc, assocFoldStep_foldl_eq hlen_sfs_sr henc,
        ← hf_def, ← hn_def, ← hm_def, show m = n - 1 by omega]
      set is_last := ((sfs.zip sh.1).foldl (fun q p ↦ lnk3Step q p.1 p.2) 0 == 0 ||
        (sfs.zip sh.1).foldl (fun q p ↦ lnk3Step q p.1 p.2) 0 == 1) && sh.2 == 0
      set is_m0 := sr.1.foldl allZeroStep true
      have hil_eq : is_last = true ↔ n = 2 ^ (f.length - 1) := by
        dsimp only [is_last]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        rw [hsh_def, shiftOddRun_two_lnk3 hlen_sfs_sr hsr_ne henc, ← hf_def, ← hm_def]; omega
      have him_eq : is_m0 = true ↔ n = 1 := by
        dsimp only [is_m0]; rw [foldl_allZeroStep_true, ← hm_def]; omega
      by_cases hn_le : n ≤ 2 ^ (f.length - 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn_le h]
        have h2R := two_mul_pfRunLenAt_eq_formula hf hf1 hn_pos hn_le
        have hvpn_ok : (!is_last &&
            ((if is_last = true then (-1 : ℤ) else pfAt (assocList f) n) == 0)) = false := by
          cases hil : is_last
          · have hne_last : n ≠ 2 ^ (f.length - 1) := fun hc ↦ by
              rw [hil_eq.mpr hc] at hil; exact Bool.noConfusion hil
            have hf2 : 2 ≤ f.length := by
              by_contra hlt
              rw [show f.length - 1 = 0 by omega, Nat.pow_zero] at hn_le hne_last
              omega
            rcases hf.assocList.pfAt_mem hn_pos (by rw [length_assocList]; omega) with hp | hp <;>
              simp [hp]
          · simp
        have hvpm_ok : (!is_m0 &&
            ((if is_m0 = true then (1 : ℤ) else pfAt (assocList f) (n - 1)) == 0)) = false := by
          cases him : is_m0
          · have hne1 : n ≠ 1 := fun hc ↦ by
              rw [him_eq.mpr hc] at him; exact Bool.noConfusion him
            have hf2 : 2 ≤ f.length := by
              by_contra hlt; rw [show f.length - 1 = 0 by omega, Nat.pow_zero] at hn_le; omega
            rcases hf.assocList.pfAt_mem (n := n - 1) (by omega)
              (by rw [length_assocList]; omega) with hp | hp <;> simp [hp]
          · simp
        change (if (!is_last && ((if is_last = true then (-1 : ℤ) else pfAt (assocList f) n) ==
            0)) = true then 0 else if (!is_m0 && ((if is_m0 = true then (1 : ℤ) else
            pfAt (assocList f) (n - 1)) == 0)) = true then 0 else _) = pfRunLenAt f n
        rw [hvpn_ok, hvpm_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq_vpn : (if is_last = true then (-1 : ℤ) else pfAt (assocList f) n) =
            if n = 2 ^ (f.length - 1) then (-1 : ℤ) else pfAt (assocList f) n := by
          by_cases hc : n = 2 ^ (f.length - 1)
          · simp [hc, hil_eq.mpr hc]
          · simp [hc, Bool.eq_false_iff.mpr (mt hil_eq.mp hc)]
        have heq_vpm : (if is_m0 = true then (1 : ℤ) else pfAt (assocList f) (n - 1)) =
            if n = 1 then (1 : ℤ) else pfAt (assocList f) (n - 1) := by
          by_cases hc : n = 1
          · simp [hc, him_eq.mpr hc]
          · simp [hc, Bool.eq_false_iff.mpr (mt him_eq.mp hc)]
        rw [heq_vpn, heq_vpm]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_le]
        have hil_f : is_last = false :=
          Bool.eq_false_iff.mpr fun hc ↦ hn_le (le_of_eq (hil_eq.mp hc))
        have hp0 : pfAt (assocList f) n = 0 :=
          pfAt_eq_zero_of_le (by rw [length_assocList]; omega)
        change (if (!is_last && ((if is_last = true then (-1 : ℤ) else pfAt (assocList f) n) ==
            0)) = true then 0 else _) = 0
        simp [hil_f, hp0]
    · have hn0 : n = 0 := (subOneRun_true_snd bns).mp hbor
      simp [hn0]
  · rw [Bool.eq_false_iff.mpr hpos]
    have hnot : ¬ (IsFoldSymEncoding sfs f ∧ 1 ≤ f.length) :=
      fun hc ↦ hpos ((flenPosBool_foldl_flenStep_zero sfs).mpr (by rwa [hf_def] at hc))
    simp [hnot]

/-- Evaluation of `rlDFAO` on `encodeTape2 f n L` returns `pfRunLenAt f n` for every valid
nonempty unfolding list `f` with `f.length ≤ L` and `1 ≤ n ≤ 2 ^ (f.length - 1)`. -/
theorem output_eval_rlDFAO_encodeTape2 {f : List ℤ} (hf : IsUnfoldingList f)
    (hf1 : 1 ≤ f.length) {n L : ℕ} (hL : f.length ≤ L)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ (f.length - 1)) :
    rlDFAO.output (rlDFAO.eval (encodeTape2 f n L)) = pfRunLenAt f n := by
  have h2L : 2 ^ f.length ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have hn_lt : n < 2 ^ L :=
    lt_of_le_of_lt hn2 (lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) h2L)
  rw [output_eval_rlDFAO]
  simp [map_fst_encodeTape2 hL, unpadFoldSym_padFoldSym hf L, isFoldSymEncoding_padFoldSym hf,
    map_snd_encodeTape2 hL, ofDigits_lsdBits hn_lt, hf1, show n ≠ 0 by omega, hn2]

/-- Walnut `def rl` and `def prop4` verification: for `1 ≤ f.length ≤ L` and
`1 ≤ n ≤ 2 ^ (f.length - 1)`, the run length `z` characterized via `spDFA` and `epDFA` as
`1 + (y - x)` coincides with the output of `rlDFAO` (`pfRunLenAt f n`) and lies in `(1, 2, 3)`. -/
theorem walnut_prop4_check {f : List ℤ} (hf : IsUnfoldingList f) (hf1 : 1 ≤ f.length)
    {n L z : ℕ} (hL : f.length ≤ L) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ (f.length - 1)) :
    ((∃ x < 2 ^ L, ∃ y < 2 ^ L,
        encodeTape3 f n x L ∈ spDFA.accepts ∧
        encodeTape3 f n y L ∈ epDFA.accepts ∧
        z = 1 + (y - x)) ↔
      z = rlDFAO.output (rlDFAO.eval (encodeTape2 f n L))) ∧
    (z = rlDFAO.output (rlDFAO.eval (encodeTape2 f n L)) → z = 1 ∨ z = 2 ∨ z = 3) := by
  have h2L : 2 ^ f.length ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have hn_lt : n < 2 ^ L :=
    lt_of_le_of_lt hn2 (lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) h2L)
  have hlen : (pfRuns f).length = 2 ^ (f.length - 1) :=
    length_pfRuns hf (List.ne_nil_of_length_pos (by omega))
  have hS_le_E : pfRunStartAt f n ≤ pfRunEndAt f n :=
    pfRunStartAt_le_pfRunEndAt hn1 (by rw [hlen]; exact hn2)
  have hE_le : pfRunEndAt f n ≤ 2 ^ f.length - 1 :=
    pfRunEndAt_le_two_pow_sub_one hn1 (by rw [hlen]; exact hn2)
  have h1pow : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
  have hsub : 1 + (pfRunEndAt f n - pfRunStartAt f n) = pfRunLenAt f n := by
    have := pfRunEndAt_sub_pfRunStartAt (f := f) hn1 (by rw [hlen]; exact hn2); omega
  rw [output_eval_rlDFAO_encodeTape2 hf hf1 hL hn1 hn2]
  refine ⟨⟨?_, ?_⟩, fun hz ↦ ?_⟩
  · rintro ⟨x, hx, y, hy, hsp, hep, rfl⟩
    rw [encodeTape3_mem_accepts_spDFA hf hL hn_lt hx] at hsp
    rw [encodeTape3_mem_accepts_epDFA hf hL hn_lt hy] at hep
    rcases hsp with ⟨rfl, _⟩ | ⟨_, _, _, rfl⟩
    · omega
    · rcases hep with ⟨_, ⟨rfl, _⟩ | ⟨_, _, rfl⟩⟩
      · omega
      · exact hsub
  · rintro rfl
    refine ⟨pfRunStartAt f n, by omega, pfRunEndAt f n, by omega, ?_, ?_, hsub.symm⟩
    · rw [encodeTape3_mem_accepts_spDFA hf hL hn_lt (by omega)]
      exact Or.inr ⟨hf1, hn1, hn2, rfl⟩
    · rw [encodeTape3_mem_accepts_epDFA hf hL hn_lt (by omega)]
      exact ⟨hf1, Or.inr ⟨hn1, hn2, rfl⟩⟩
  · rw [hz]
    exact hf.pfRunLenAt_mem_one_two_three hn1 (by rw [hlen]; exact hn2)

end RlAutomaton

end Papers.arxiv_2412_17930
