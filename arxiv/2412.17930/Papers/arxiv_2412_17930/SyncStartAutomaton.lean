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

public import Papers.arxiv_2412_17930.Automata

import Mathlib.Tactic.FinCases

/-!
# Synchronized Starting-Position Automaton for Paperfolding Runs

Formalizes the minimal `17`-state synchronized DFA `spDFA` computing starting positions
`pfRunStartAt f n` across all finite unfolding instruction lists, together with its Myhill-Nerode
minimality, full tape-level characterization, and the eight Walnut verification properties
(`tmp1`..`tmp8`) from Section 2 of Jeffrey Shallit, *Runs in Paperfolding Sequences*
(`arXiv:2412.17930v2`, `arxiv2.tex`):

1. **17-state starting-position DFA (`spDFA`)**: `spStep`, `spAcceptBool`, `spDFA`, `card_spState`,
   and Myhill-Nerode minimality `spDFA_minimal`.
2. **Tape-level acceptance characterization**: `mem_accepts_spDFA` and
   `encodeTape3_mem_accepts_spDFA`.
3. **Eight Walnut verification checks (`tmp1`..`tmp8`)**: `spDFA_partial_fun`, `spDFA_zero`,
   `spDFA_one`, `spDFA_last_exists`, `spDFA_past_last`, `spDFA_last_run_const`,
   `spDFA_strictMono`, and `spDFA_boundary_ne`.

## Main declarations

- `spStep`, `spAcceptBool`, `spDFA`, `card_spState`, `spDFA_minimal`.
- `mem_accepts_spDFA`, `encodeTape3_mem_accepts_spDFA`.
- `spDFA_partial_fun`, `spDFA_zero`, `spDFA_one`, `spDFA_last_exists`, `spDFA_past_last`,
  `spDFA_last_run_const`, `spDFA_strictMono`, `spDFA_boundary_ne`.

## Source correspondence

Corresponds to `arxiv2.tex`, Section 2 (`arXiv:2412.17930v2`):
- 17-state `sp` and checks `tmp1`..`tmp8` (`arxiv2.tex:302-367`): `spDFA`, `spDFA_minimal`,
  `mem_accepts_spDFA`, `encodeTape3_mem_accepts_spDFA`, `spDFA_partial_fun` .. `spDFA_boundary_ne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

section PrivateGadgets

private def bsearchStep (arr : Array ℕ) (x lo hi : ℕ) : ℕ × ℕ :=
  let mid := (lo + hi) / 2
  if arr.getD mid 0 ≤ x then (mid, hi) else (lo, mid)

private def bsearch8 (arr : Array ℕ) (x : ℕ) : ℕ :=
  let (lo, hi) := bsearchStep arr x 0 arr.size
  let (lo, hi) := bsearchStep arr x lo hi
  let (lo, hi) := bsearchStep arr x lo hi
  let (lo, hi) := bsearchStep arr x lo hi
  let (lo, hi) := bsearchStep arr x lo hi
  let (lo, hi) := bsearchStep arr x lo hi
  let (lo, hi) := bsearchStep arr x lo hi
  (bsearchStep arr x lo hi).1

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
    (s₁ : S₁) (s₂ : S₂) (arr : Array ℕ) (pack : S₁ × S₂ → ℕ)
    (unpack : ℕ → S₁ × S₂) : Bool :=
  let i₀ := bsearch8 arr (pack (s₁, s₂))
  decide (i₀ < arr.size) && decide (unpack (arr.getD i₀ 0) = (s₁, s₂))

private def stepCheckBool {α S₁ S₂ : Type*} [DecidableEq S₁] [DecidableEq S₂]
    (step₁ : S₁ → α → S₁) (step₂ : S₂ → α → S₂)
    (arr : Array ℕ) (pack : S₁ × S₂ → ℕ) (unpack : ℕ → S₁ × S₂)
    (i : ℕ) (a : α) : Bool :=
  let p := unpack (arr.getD i 0)
  let np := (step₁ p.1 a, step₂ p.2 a)
  let j := bsearch8 arr (pack np)
  decide (j < arr.size) && decide (unpack (arr.getD j 0) = np)

private def outCheckBool {S₁ S₂ β : Type*} [DecidableEq β]
    (out₁ : S₁ → β) (out₂ : S₂ → β) (arr : Array ℕ)
    (unpack : ℕ → S₁ × S₂) (i : ℕ) : Bool :=
  let p := unpack (arr.getD i 0)
  decide (out₁ p.1 = out₂ p.2)

private lemma sim_foldl_bsearch8 {α S₁ S₂ β : Type*}
    [DecidableEq S₁] [DecidableEq S₂] [DecidableEq β]
    (step₁ : S₁ → α → S₁) (step₂ : S₂ → α → S₂)
    (s₁ : S₁) (s₂ : S₂) (out₁ : S₁ → β) (out₂ : S₂ → β)
    (arr : Array ℕ) (pack : S₁ × S₂ → ℕ) (unpack : ℕ → S₁ × S₂)
    (alph : List α) (halph : ∀ a : α, a ∈ alph)
    (h0 : initCheckBool s₁ s₂ arr pack unpack = true)
    (hstep : ∀ i, 0 ≤ i → i < 0 + arr.size → ∀ a ∈ alph,
      stepCheckBool step₁ step₂ arr pack unpack i a = true)
    (hout : ∀ k : Fin arr.size, outCheckBool out₁ out₂ arr unpack k.val = true)
    (w : List α) :
    out₁ (w.foldl step₁ s₁) = out₂ (w.foldl step₂ s₂) := by
  have h0' : bsearch8 arr (pack (s₁, s₂)) < arr.size ∧
      unpack (arr.getD (bsearch8 arr (pack (s₁, s₂))) 0) = (s₁, s₂) := by
    dsimp only [initCheckBool] at h0
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h0
    exact h0
  have hmem : ∀ (v : List α) {i : ℕ}, i < arr.size →
      ∃ j < arr.size,
        unpack (arr.getD j 0) =
          (v.foldl step₁ (unpack (arr.getD i 0)).1,
            v.foldl step₂ (unpack (arr.getD i 0)).2) := by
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
  have h1 : w.foldl step₁ s₁ = (unpack (arr.getD j 0)).1 := (congrArg Prod.fst hjeq).symm
  have h2 : w.foldl step₂ s₂ = (unpack (arr.getD j 0)).2 := (congrArg Prod.snd hjeq).symm
  rw [h1, h2]
  have hout' := hout ⟨j, hj⟩
  dsimp only [outCheckBool] at hout'
  exact of_decide_eq_true hout'

private lemma dfa_eval_eq_foldl {α σ : Type*} (M : DFA α σ) (w : List α) :
    M.eval w = w.foldl M.step M.start := by
  rw [DFA.eval]; generalize M.start = s
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simpa only [DFA.evalFrom_cons, List.foldl_cons] using ih (M.step s a)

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

private lemma foldl_flenStep_zero_ne_six (s : List FoldSym) :
    s.foldl flenStep 0 ≠ 6 ↔ IsFoldSymEncoding s (unpadFoldSym s) := by
  have h := flenClass_foldl_flenStep 0 s
  have hnone : ∀ q : Fin 7, flenClass q ≠ none ↔ q ≠ 6 := fun q ↦ by fin_cases q <;> decide
  rw [← hnone]
  change flenClass (s.foldl flenStep ⟨(0 : Fin 3).val, by omega⟩) ≠ none ↔ _
  rw [h]; split_ifs with henc <;> simp [henc]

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

end PrivateGadgets

section SpAutomaton

private abbrev SpProdState := Fin 7 × Bool × Bool × Bool × Fin 6 × Fin 12

private def spProdStep (st : SpProdState) (a : FoldSym × Fin 2 × Fin 2) : SpProdState :=
  let (sf, bn, bx) := a
  let (fl, bor, zx0, m0, sh2, pg) := st
  let (bm, nbor) := subOneStep bor bn
  (flenStep fl sf, nbor, allZeroStep zx0 bx, allZeroStep m0 bm,
    shift2Step sh2 bm bx, assocFoldStep pg (sf, bm))

private def spProdAcc (st : SpProdState) : Bool :=
  let (fl, bor, zx0, m0, sh2, pg) := st
  if fl == 6 then false
  else if bor then zx0
  else if !(flenPosBool fl) then false
  else if m0 then sh2 == 3
  else if assocFoldOutput pg == 1 then sh2 == 3
  else if assocFoldOutput pg == -1 then sh2 == 1
  else false

private def packSp (p : SpProdState × Fin 17) : ℕ :=
  let ((fl, bor, zx0, m0, sh2, pg), q) := p
  ((((((fl.val * 2 + if bor then 1 else 0) * 2 + if zx0 then 1 else 0) * 2 +
    if m0 then 1 else 0) * 6 + sh2.val) * 12 + pg.val) * 17) + q.val

private def unpackSp (v : ℕ) : SpProdState × Fin 17 :=
  let q := Fin.ofNat 17 v; let v := v / 17
  let pg := Fin.ofNat 12 v; let v := v / 12
  let sh2 := Fin.ofNat 6 v; let v := v / 6
  let m0 := v % 2 == 1; let v := v / 2
  let zx0 := v % 2 == 1; let v := v / 2
  let bor := v % 2 == 1; let v := v / 2
  ((Fin.ofNat 7 v, bor, zx0, m0, sh2, pg), q)

private lemma foldl_spProdStep (fl : Fin 7) (bor zx0 m0 : Bool) (sh2 : Fin 6) (pg : Fin 12)
    (w : List (FoldSym × Fin 2 × Fin 2)) :
    let sfs := w.map Prod.fst; let bns := w.map fun p ↦ p.2.1; let bxs := w.map fun p ↦ p.2.2
    let sr := subOneRun bor bns
    w.foldl spProdStep (fl, bor, zx0, m0, sh2, pg) =
      (sfs.foldl flenStep fl, sr.2, bxs.foldl allZeroStep zx0, sr.1.foldl allZeroStep m0,
        (sr.1.zip bxs).foldl (fun q p ↦ shift2Step q p.1 p.2) sh2,
        (sfs.zip sr.1).foldl assocFoldStep pg) := by
  induction w generalizing fl bor zx0 m0 sh2 pg with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨sf, bn, bx⟩
    simpa only [List.foldl_cons, List.map_cons, subOneRun, List.zip_cons_cons, spProdStep] using
      ih (flenStep fl sf) (subOneStep bor bn).2 (allZeroStep zx0 bx)
        (allZeroStep m0 (subOneStep bor bn).1) (shift2Step sh2 (subOneStep bor bn).1 bx)
        (assocFoldStep pg (sf, (subOneStep bor bn).1))

/-- Transition function of the 17-state synchronized starting-position DFA `spDFA`. -/
def spStep (q : Fin 17) (a : FoldSym × Fin 2 × Fin 2) : Fin 17 :=
  match q.val with
  | 0 => #[1, 2, 3, 4, 5, 6, 6, 6, 7, 8, 9, 10].getD (alph3Idx a) 6
  | 1 => #[11, 12, 6, 6, 5, 6, 6, 6, 11, 6, 6, 13].getD (alph3Idx a) 6
  | 2 => #[6, 6, 6, 13, 6, 6, 6, 6, 6, 12, 6, 6].getD (alph3Idx a) 6
  | 3 => #[3, 6, 14, 6, 6, 6, 6, 6, 3, 6, 14, 6].getD (alph3Idx a) 6
  | 4 => #[4, 6, 15, 6, 5, 6, 6, 6, 4, 6, 15, 6].getD (alph3Idx a) 6
  | 5 => #[6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6].getD (alph3Idx a) 6
  | 6 => #[6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6].getD (alph3Idx a) 6
  | 7 => #[11, 6, 6, 13, 5, 6, 6, 6, 11, 12, 6, 6].getD (alph3Idx a) 6
  | 8 => #[6, 12, 6, 6, 6, 6, 6, 6, 6, 6, 6, 13].getD (alph3Idx a) 6
  | 9 => #[9, 6, 15, 6, 6, 6, 6, 6, 9, 6, 15, 6].getD (alph3Idx a) 6
  | 10 => #[10, 6, 14, 6, 5, 6, 6, 6, 10, 6, 14, 6].getD (alph3Idx a) 6
  | 11 => #[11, 6, 6, 6, 5, 6, 6, 6, 11, 6, 6, 6].getD (alph3Idx a) 6
  | 12 => #[6, 12, 6, 13, 6, 6, 6, 6, 6, 12, 6, 13].getD (alph3Idx a) 6
  | 13 => #[13, 6, 16, 6, 5, 6, 6, 6, 13, 6, 16, 6].getD (alph3Idx a) 6
  | 14 => #[6, 13, 6, 6, 6, 6, 6, 6, 6, 6, 6, 16].getD (alph3Idx a) 6
  | 15 => #[6, 6, 6, 16, 6, 6, 6, 6, 6, 13, 6, 6].getD (alph3Idx a) 6
  | 16 => #[6, 13, 6, 16, 6, 6, 6, 6, 6, 13, 6, 16].getD (alph3Idx a) 6
  | _ => 6

/-- Boolean acceptance predicate of `spDFA`. -/
def spAcceptBool (q : Fin 17) : Bool :=
  match q.val with | 0 | 1 | 4 | 5 | 7 | 10 | 11 | 13 => true | _ => false

/-- The 17-state synchronized DFA `sp` over `FoldSym × Fin 2 × Fin 2` computing starting
positions `pfRunStartAt f n` on least-significant-digit-first parallel binary tapes. -/
def spDFA : DFA (FoldSym × Fin 2 × Fin 2) (Fin 17) where
  step := spStep
  start := 0
  accept := {q | spAcceptBool q = true}

lemma spDFA_def : spDFA = ⟨spStep, 0, {q | spAcceptBool q = true}⟩ := rfl
@[simp, grind =] lemma spDFA_start : spDFA.start = 0 := rfl

/-- Exact state count `17` of `spDFA`. -/
theorem card_spState : Fintype.card (Fin 17) = 17 := by simp

private def spReachWords : Array (List (FoldSym × Fin 2 × Fin 2)) := #[
    [], [(.neg, 0, 0)], [(.neg, 0, 1)], [(.neg, 1, 0)], [(.neg, 1, 1)], [(.zero, 0, 0)],
    [(.zero, 0, 1)], [(.pos, 0, 0)], [(.pos, 0, 1)], [(.pos, 1, 0)], [(.pos, 1, 1)],
    [(.neg, 0, 0), (.neg, 0, 0)], [(.neg, 0, 0), (.neg, 0, 1)], [(.neg, 0, 0), (.pos, 1, 1)],
    [(.neg, 1, 0), (.neg, 1, 0)], [(.neg, 1, 1), (.neg, 1, 0)],
    [(.neg, 0, 0), (.pos, 1, 1), (.neg, 1, 0)]]

private def spDistWords : List (List (FoldSym × Fin 2 × Fin 2)) := [
    [], [(.neg, 0, 0)], [(.neg, 0, 1)], [(.neg, 1, 0), (.neg, 0, 1)],
    [(.neg, 1, 0), (.pos, 0, 1)], [(.neg, 1, 1)], [(.pos, 0, 1)], [(.pos, 1, 1)]]

private def spOutNat (q : Fin 17) : ℕ := if spAcceptBool q then 1 else 0

private def spOrder : Array ℕ :=
  #[6, 8, 15, 2, 12, 9, 3, 14, 16, 5, 11, 1, 7, 0, 4, 10, 13]

private def spRank : Array ℕ :=
  #[13, 11, 3, 6, 14, 9, 0, 12, 1, 5, 15, 10, 4, 16, 7, 2, 8]

/-- Minimality of `spDFA`: all `17` states are reachable from the initial state and every pair
of distinct states is distinguished by a suffix word. -/
theorem spDFA_minimal :
    (∀ q : Fin 17, ∃ w, spDFA.eval w = q) ∧
      (∀ q₁ q₂ : Fin 17, q₁ ≠ q₂ →
        ∃ w, (spDFA.evalFrom q₁ w ∈ spDFA.accept) ≠ (spDFA.evalFrom q₂ w ∈ spDFA.accept)) := by
  have hreach : ∀ q : Fin 17, spDFA.eval (spReachWords.getD q.val []) = q := by decide
  have hsig_ne : ∀ {q₁ q₂ : Fin 17}, q₁ ≠ q₂ →
      sigOfWords spDFA.evalFrom spOutNat 2 spDistWords q₁ ≠
        sigOfWords spDFA.evalFrom spOutNat 2 spDistWords q₂ :=
    ne_sig_of_sorted (sigOfWords spDFA.evalFrom spOutNat 2 spDistWords) spOrder spRank
      (by decide) (by decide) (by decide)
  refine ⟨fun q ↦ ⟨spReachWords.getD q.val [], hreach q⟩, fun q₁ q₂ hne ↦ ?_⟩
  obtain ⟨w, _, hw⟩ :=
    exists_word_of_sigOfWords_ne spDFA.evalFrom spOutNat 2 spDistWords (hsig_ne hne)
  refine ⟨w, fun heq ↦ hw ?_⟩
  have hiff : (spAcceptBool (spDFA.evalFrom q₁ w) = true) ↔
      (spAcceptBool (spDFA.evalFrom q₂ w) = true) := Eq.to_iff heq
  dsimp only [spOutNat]
  cases hb1 : spAcceptBool (spDFA.evalFrom q₁ w) <;>
    cases hb2 : spAcceptBool (spDFA.evalFrom q₂ w) <;> simp_all

private def spCodes : Array ℕ := #[
    8568, 11649, 11706, 13688, 13745, 15540, 15597, 17579, 17636, 19896, 19937, 20127, 20151,
    20311, 20338, 20448, 20500, 20525, 20569, 20644, 20695, 20712, 20729, 20746, 20763, 21441,
    21498, 21851, 21902, 22489, 22539, 23160, 23177, 23194, 23211, 23480, 23537, 25019, 25047,
    25421, 25461, 25625, 25659, 28078, 28112, 29637, 29841, 30045, 30249, 30453, 31269, 31677,
    32289, 32901, 33309, 34737, 35145, 35349, 37184, 37796, 39429, 39633, 39837, 40041, 40245,
    41060, 41469, 42081, 42693, 43101, 44529, 44937, 45141, 47588, 49221, 49340, 49356, 49425,
    49629, 49747, 49765, 49833, 50037, 50156, 50173, 50852, 51261, 51873, 52485, 52604, 52621,
    52893, 54321, 54729, 54933, 57380, 59013, 59217, 59421, 59625, 59829, 60645, 61053, 61665,
    62277, 62685, 64113, 64521, 64725, 67173]

private lemma spStep_ok : ∀ i, 0 ≤ i → i < 0 + spCodes.size → ∀ a ∈ alph3List,
    stepCheckBool spProdStep spStep spCodes packSp unpackSp i a = true := by
  change ∀ i, 0 ≤ i → i < 0 + 110 → ∀ a ∈ alph3List,
    stepCheckBool spProdStep spStep spCodes packSp unpackSp i a = true
  exact forall_lt_add (m := 56) (n := 54)
    (forall_lt_add (m := 28) (n := 28)
      (forall_lt_add (m := 14) (n := 14)
        (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 14 (by decide)))
      (forall_lt_add (m := 14) (n := 14)
        (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 14 (by decide))))
    (forall_lt_add (m := 28) (n := 26)
      (forall_lt_add (m := 14) (n := 14)
        (forall_lt_of_fin _ 14 (by decide)) (forall_lt_of_fin _ 14 (by decide)))
      (forall_lt_add (m := 13) (n := 13)
        (forall_lt_of_fin _ 13 (by decide)) (forall_lt_of_fin _ 13 (by decide))))

private lemma spDFA_eq_spProd (w : List (FoldSym × Fin 2 × Fin 2)) :
    spAcceptBool (spDFA.eval w) =
      spProdAcc (w.foldl spProdStep (0, true, true, true, 0, 0)) := by
  rw [dfa_eval_eq_foldl]
  exact (sim_foldl_bsearch8 spProdStep spStep (0, true, true, true, 0, 0) 0 spProdAcc
    spAcceptBool spCodes packSp unpackSp alph3List mem_alph3List
    (by decide) spStep_ok (by decide) w).symm

/-- Full tape-level acceptance characterization of the 17-state synchronized DFA `spDFA`. -/
theorem mem_accepts_spDFA (w : List (FoldSym × Fin 2 × Fin 2)) :
    w ∈ spDFA.accepts ↔
      let w₁ := w.map Prod.fst
      let f := unpadFoldSym w₁
      let n := Nat.ofDigits 2 ((w.map fun p ↦ p.2.1).map Fin.val)
      let x := Nat.ofDigits 2 ((w.map fun p ↦ p.2.2).map Fin.val)
      IsFoldSymEncoding w₁ f ∧
        ((n = 0 ∧ x = 0) ∨
          (1 ≤ f.length ∧ 1 ≤ n ∧ n ≤ 2 ^ (f.length - 1) ∧ x = pfRunStartAt f n)) := by
  rw [DFA.mem_accepts]
  change spAcceptBool (spDFA.eval w) = true ↔ _
  dsimp only
  rw [spDFA_eq_spProd, foldl_spProdStep]
  set sfs := w.map Prod.fst; set bns := w.map fun p ↦ p.2.1; set bxs := w.map fun p ↦ p.2.2
  set f := unpadFoldSym sfs
  set n := Nat.ofDigits 2 (bns.map Fin.val)
  set x := Nat.ofDigits 2 (bxs.map Fin.val)
  set sr := subOneRun true bns
  have hlen_sr : sr.1.length = bxs.length := (length_subOneRun true bns).trans (by simp [bns, bxs])
  have hlen_sfs_sr : sfs.length = sr.1.length :=
    (by simp [sfs, bns] : sfs.length = bns.length).trans (length_subOneRun true bns).symm
  dsimp only [spProdAcc]
  by_cases hfl6 : sfs.foldl flenStep 0 = 6
  · have hnotenc : ¬ IsFoldSymEncoding sfs f :=
      fun he ↦ (foldl_flenStep_zero_ne_six sfs).mpr he hfl6
    rw [show (sfs.foldl flenStep 0 == 6) = true from beq_iff_eq.mpr hfl6]
    exact ⟨fun h ↦ Bool.noConfusion h, fun ⟨he, _⟩ ↦ absurd he hnotenc⟩
  · have henc : IsFoldSymEncoding sfs f := (foldl_flenStep_zero_ne_six sfs).mp hfl6
    have hf : IsUnfoldingList f := isUnfoldingList_unpadFoldSym sfs
    rw [show (sfs.foldl flenStep 0 == 6) = false from beq_eq_false_iff_ne.mpr hfl6]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Iff.trans ?_ (and_iff_right henc).symm
    cases hbor : sr.2
    · have hn_pos : 1 ≤ n := by
        have hnot0 : n ≠ 0 := fun h0 ↦ by
          have ht := (subOneRun_true_snd bns).mpr h0; rw [hbor] at ht; exact Bool.noConfusion ht
        omega
      have hm_add : Nat.ofDigits 2 (sr.1.map Fin.val) + 1 = n := subOneRun_true_ofDigits hbor
      have hsr_ne : sr.1 ≠ [] := subOneRun_ne_nil_of_false hbor
      set m := Nat.ofDigits 2 (sr.1.map Fin.val)
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : flenPosBool (sfs.foldl flenStep 0) = true
      · have hf1 : 1 ≤ f.length := ((flenPosBool_foldl_flenStep_zero sfs).mp hpos).2
        rw [hpos]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hm0 : sr.1.foldl allZeroStep true = true
        · have hm_zero : m = 0 := (foldl_allZeroStep_true sr.1).mp hm0
          have hn1 : n = 1 := by omega
          rw [hm0]; simp only [↓reduceIte, beq_iff_eq, foldl_shift2Step_eq_three hlen_sr]
          have h1pow : 1 ≤ 2 ^ (f.length - 1) := Nat.one_le_two_pow
          have hS1 : pfRunStartAt f 1 = 1 :=
            pfRunStartAt_one (List.ne_nil_of_length_pos (by omega))
          refine ⟨fun ⟨_, hx_eq⟩ ↦ Or.inr ⟨hf1, by omega, by omega, ?_⟩, ?_⟩
          · rw [hn1, hS1]; omega
          · rintro (⟨hn0, _⟩ | ⟨_, _, _, hx_eq⟩)
            · omega
            · rw [hn1, hS1] at hx_eq
              exact ⟨hsr_ne, by omega⟩
        · have hm_pos : 1 ≤ m := by
            have : m ≠ 0 := fun hz ↦ hm0 ((foldl_allZeroStep_true sr.1).mpr hz); omega
          rw [Bool.eq_false_iff.mpr hm0, assocFoldStep_foldl_eq hlen_sfs_sr henc]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases pfAt_assocList_cases hf m with ⟨hf2, _, hm_lt, hpm⟩ | ⟨hbad, hp0⟩
          · have hn_le : n ≤ 2 ^ (f.length - 1) := by omega
            have hS := pfRunStartAt_eq_formula hf hf1 hn_pos hn_le
            rw [ite_eq_right_iff.mpr fun h1 ↦ by omega, show n - 1 = m by omega] at hS
            rcases hpm with hp1 | hpn1
            · rw [show pfAt (assocList (unpadFoldSym sfs)) m = 1 from hp1]
              rw [hp1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hS
              simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq,
                foldl_shift2Step_eq_three hlen_sr]
              refine ⟨fun ⟨_, hx_eq⟩ ↦ Or.inr ⟨hf1, hn_pos, hn_le, by omega⟩, ?_⟩
              rintro (⟨hn0, _⟩ | ⟨_, _, _, hx_eq⟩)
              · omega
              · exact ⟨hsr_ne, by omega⟩
            · rw [show pfAt (assocList (unpadFoldSym sfs)) m = -1 from hpn1]
              rw [hpn1, ite_eq_right_iff.mpr (by decide)] at hS
              have hne1 : ((-1 : ℤ) == 1) = false := by decide
              rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                beq_iff_eq, foldl_shift2Step_eq_one hlen_sr]
              refine ⟨fun ⟨_, hx_eq⟩ ↦ Or.inr ⟨hf1, hn_pos, hn_le, by omega⟩, ?_⟩
              rintro (⟨hn0, _⟩ | ⟨_, _, _, hx_eq⟩)
              · omega
              · exact ⟨hsr_ne, by omega⟩
          · rw [show pfAt (assocList (unpadFoldSym sfs)) m = 0 from hp0]
            have h01 : ((0 : ℤ) == 1) = false := by decide
            have h0n1 : ((0 : ℤ) == -1) = false := by decide
            rw [h01, h0n1]; simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
            rintro (⟨hn0, _⟩ | ⟨_, _, hn_le, _⟩)
            · omega
            · have hf2 : 2 ≤ f.length := by
                by_contra hlt; rw [show f.length - 1 = 0 by omega, Nat.pow_zero] at hn_le; omega
              exact hbad ⟨hf2, hm_pos, by omega⟩
      · have hnotf1 : ¬ 1 ≤ f.length :=
          fun hf1 ↦ hpos ((flenPosBool_foldl_flenStep_zero sfs).mpr ⟨henc, hf1⟩)
        rw [Bool.eq_false_iff.mpr hpos]; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          false_iff]
        rintro (⟨hn0, _⟩ | ⟨hf1, _⟩) <;> omega
    · have hn0 : n = 0 := (subOneRun_true_snd bns).mp hbor
      simp only [↓reduceIte, foldl_allZeroStep_true]
      change x = 0 ↔ (n = 0 ∧ x = 0) ∨ _
      rw [hn0]; omega

/-- Acceptance of `encodeTape3 f n x L` by `spDFA` for a valid unfolding list `f` and
in-range `n, x < 2 ^ L`. -/
theorem encodeTape3_mem_accepts_spDFA {f : List ℤ} (hf : IsUnfoldingList f)
    {n x L : ℕ} (hL : f.length ≤ L) (hn : n < 2 ^ L) (hx : x < 2 ^ L) :
    encodeTape3 f n x L ∈ spDFA.accepts ↔
      (n = 0 ∧ x = 0) ∨
        (1 ≤ f.length ∧ 1 ≤ n ∧ n ≤ 2 ^ (f.length - 1) ∧ x = pfRunStartAt f n) := by
  rw [mem_accepts_spDFA]
  simp only [map_fst_encodeTape3 hL, unpadFoldSym_padFoldSym hf L,
    isFoldSymEncoding_padFoldSym hf, map_snd_fst_encodeTape3 hL, ofDigits_lsdBits hn,
    map_snd_snd_encodeTape3 hL, ofDigits_lsdBits hx, true_and]

/-- Partial-functionality check for `spDFA`: for fixed `f` and `n`, at most one `x < 2 ^ L` is
accepted on a length-`L` parallel tape. -/
theorem spDFA_partial_fun {f : List ℤ} (hf : IsUnfoldingList f) {n x y L : ℕ}
    (hL : f.length ≤ L) (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (h1 : encodeTape3 f n x L ∈ spDFA.accepts)
    (h2 : encodeTape3 f n y L ∈ spDFA.accepts) :
    x = y := by
  rw [mem_accepts_spDFA] at h1 h2
  simp only [map_fst_encodeTape3 hL, unpadFoldSym_padFoldSym hf L,
    isFoldSymEncoding_padFoldSym hf, map_snd_fst_encodeTape3 hL, ofDigits_lsdBits_mod,
    map_snd_snd_encodeTape3 hL, ofDigits_lsdBits hx, ofDigits_lsdBits hy, true_and] at h1 h2
  rcases h1 with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rcases h2 with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> omega

/-- Base check at `n = 0` for `spDFA`: `encodeTape3 f 0 0 L` is accepted for every valid
unfolding list `f` with `f.length ≤ L`. -/
theorem spDFA_zero {f : List ℤ} (hf : IsUnfoldingList f) {L : ℕ} (hL : f.length ≤ L) :
    encodeTape3 f 0 0 L ∈ spDFA.accepts := by
  rw [encodeTape3_mem_accepts_spDFA hf hL (Nat.two_pow_pos L) (Nat.two_pow_pos L)]
  exact Or.inl ⟨rfl, rfl⟩

/-- First-run check at `n = 1` for `spDFA`: `encodeTape3 f 1 1 L` is accepted whenever
`1 ≤ f.length ≤ L`. -/
theorem spDFA_one {f : List ℤ} (hf : IsUnfoldingList f) (hf1 : 1 ≤ f.length) {L : ℕ}
    (hL : f.length ≤ L) :
    encodeTape3 f 1 1 L ∈ spDFA.accepts := by
  have h1lt : 1 < 2 ^ L := Nat.one_lt_two_pow (by omega)
  rw [encodeTape3_mem_accepts_spDFA hf hL h1lt h1lt]
  exact Or.inr ⟨hf1, le_rfl, Nat.one_le_two_pow,
    (pfRunStartAt_one (List.ne_nil_of_length_pos (by omega))).symm⟩

/-- Final-run existence check for `spDFA`: for `1 ≤ f.length`, there exists `x < 2 ^ f.length`
accepted at run index `2 ^ (f.length - 1)` across all tape lengths `L ≥ f.length`. -/
theorem spDFA_last_exists {f : List ℤ} (hf : IsUnfoldingList f) (hf1 : 1 ≤ f.length) :
    ∃ x < 2 ^ f.length, ∀ L, f.length ≤ L →
      encodeTape3 f (2 ^ (f.length - 1)) x L ∈ spDFA.accepts := by
  have hlen : (pfRuns f).length = 2 ^ (f.length - 1) :=
    length_pfRuns hf (List.ne_nil_of_length_pos (by omega))
  have h1pow : 1 ≤ 2 ^ (f.length - 1) := Nat.one_le_two_pow
  have hx_le : pfRunStartAt f (2 ^ (f.length - 1)) ≤ 2 ^ f.length - 1 :=
    (pfRunStartAt_le_pfRunEndAt h1pow (by rw [hlen])).trans
      (pfRunEndAt_le_two_pow_sub_one h1pow (by rw [hlen]))
  have hpow_pos : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
  have hx_lt : pfRunStartAt f (2 ^ (f.length - 1)) < 2 ^ f.length := by omega
  refine ⟨pfRunStartAt f (2 ^ (f.length - 1)), hx_lt, fun L hL ↦ ?_⟩
  have h2L : 2 ^ f.length ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have hn_lt : 2 ^ (f.length - 1) < 2 ^ L :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) h2L
  rw [encodeTape3_mem_accepts_spDFA hf hL hn_lt (lt_of_lt_of_le hx_lt h2L)]
  exact Or.inr ⟨hf1, h1pow, le_rfl, rfl⟩

/-- Out-of-range rejection check for `spDFA`: no `x` is accepted when `2 ^ f.length < 2 * n`. -/
theorem spDFA_past_last {f : List ℤ} (hf : IsUnfoldingList f) {n L : ℕ}
    (hL : f.length ≤ L) (hn : n < 2 ^ L) (hpast : 2 ^ f.length < 2 * n) (x : ℕ) :
    encodeTape3 f n x L ∉ spDFA.accepts := by
  rw [mem_accepts_spDFA]
  simp only [map_fst_encodeTape3 hL, unpadFoldSym_padFoldSym hf L,
    isFoldSymEncoding_padFoldSym hf, map_snd_fst_encodeTape3 hL, ofDigits_lsdBits hn, true_and]
  have hpos : 0 < 2 ^ f.length := Nat.two_pow_pos f.length
  rintro (⟨hn0, _⟩ | ⟨hf1, _, hn_le, _⟩)
  · omega
  · have hpow : 2 ^ f.length = 2 * 2 ^ (f.length - 1) := by
      conv_lhs => rw [show f.length = (f.length - 1) + 1 by omega, Nat.pow_succ']
    omega

/-- Last-run constancy check for `spDFA`: if `spDFA` accepts `(f, 2 ^ (f.length - 1), x)`, then
`pfAt f` (and `foldDFAO`) is constant across `x ≤ t ≤ 2 ^ f.length - 1`. -/
theorem spDFA_last_run_const {f : List ℤ} (hf : IsUnfoldingList f) (hf1 : 1 ≤ f.length)
    {x t L : ℕ} (hL : f.length ≤ L) (hx : x < 2 ^ L)
    (hacc : encodeTape3 f (2 ^ (f.length - 1)) x L ∈ spDFA.accepts)
    (hxt : x ≤ t) (ht : t ≤ 2 ^ f.length - 1) :
    pfAt f x = pfAt f t ∧
      foldDFAO.output (foldDFAO.eval (encodeTape2 f x L)) =
        foldDFAO.output (foldDFAO.eval (encodeTape2 f t L)) := by
  have h2L : 2 ^ f.length ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have hn_lt : 2 ^ (f.length - 1) < 2 ^ L :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) h2L
  rw [encodeTape3_mem_accepts_spDFA hf hL hn_lt hx] at hacc
  have h1pow : 1 ≤ 2 ^ (f.length - 1) := Nat.one_le_two_pow
  rcases hacc with ⟨h0, _⟩ | ⟨_, _, _, rfl⟩
  · omega
  · have hne : f ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlen : (pfRuns f).length = 2 ^ (f.length - 1) := length_pfRuns hf hne
    have hlast : pfRunEndAt f (2 ^ (f.length - 1)) = 2 ^ f.length - 1 := by
      rw [← hlen]; exact pfRunEndAt_last hne
    have hconst : pfAt f t = pfAt f (pfRunStartAt f (2 ^ (f.length - 1))) :=
      pfAt_eq_pfAt_pfRunStartAt h1pow (by rw [hlen]) hxt (by rw [hlast]; exact ht)
    have hpow_pos : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
    have ht_lt : t < 2 ^ L := lt_of_lt_of_le (by omega : t < 2 ^ f.length) h2L
    refine ⟨hconst.symm, ?_⟩
    rw [output_eval_foldDFAO, output_eval_foldDFAO]
    simp [map_fst_encodeTape2 hL, map_snd_encodeTape2 hL, unpadFoldSym_padFoldSym hf L,
      isFoldSymEncoding_padFoldSym hf, ofDigits_lsdBits hx, ofDigits_lsdBits ht_lt, hconst]

/-- Strict monotonicity check for `spDFA`: accepted starting positions at `n - 1` and `n`
satisfy `x < y` for `1 ≤ n ≤ 2 ^ (f.length - 1)`. -/
theorem spDFA_strictMono {f : List ℤ} (hf : IsUnfoldingList f) (hf1 : 1 ≤ f.length)
    {n x y L : ℕ} (hL : f.length ≤ L) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ (f.length - 1))
    (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (hacc1 : encodeTape3 f (n - 1) x L ∈ spDFA.accepts)
    (hacc2 : encodeTape3 f n y L ∈ spDFA.accepts) :
    x < y := by
  have h2L : 2 ^ f.length ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have hn_lt : n < 2 ^ L :=
    lt_of_le_of_lt hn2 (lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) h2L)
  rw [encodeTape3_mem_accepts_spDFA hf hL (by omega) hx] at hacc1
  rw [encodeTape3_mem_accepts_spDFA hf hL hn_lt hy] at hacc2
  have hlen : (pfRuns f).length = 2 ^ (f.length - 1) :=
    length_pfRuns hf (List.ne_nil_of_length_pos (by omega))
  rcases hacc2 with ⟨rfl, _⟩ | ⟨_, _, _, rfl⟩
  · omega
  · rcases hacc1 with ⟨hm0, rfl⟩ | ⟨_, hm1, _, rfl⟩
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      rw [pfRunStartAt_one (List.ne_nil_of_length_pos (by omega))]; omega
    · exact pfRunStartAt_lt_of_lt hm1 (by omega) (by rw [hlen]; exact hn2)

/-- Run-boundary check for `spDFA`: if `spDFA` accepts `(f, n - 1, y)` and `(f, n, x)` with
`2 ≤ n`, then every position `t` in the `(n - 1)`-th run (`y ≤ t < x`) differs in `pfAt f`
(and `foldDFAO`) from position `x`. -/
theorem spDFA_boundary_ne {f : List ℤ} (hf : IsUnfoldingList f)
    {n x y t L : ℕ} (hL : f.length ≤ L) (hn2 : 2 ≤ n) (hn_lt : n < 2 ^ L)
    (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (hacc1 : encodeTape3 f (n - 1) y L ∈ spDFA.accepts)
    (hacc2 : encodeTape3 f n x L ∈ spDFA.accepts)
    (hyt : y ≤ t) (htx : t < x) :
    pfAt f x ≠ pfAt f t ∧
      foldDFAO.output (foldDFAO.eval (encodeTape2 f x L)) ≠
        foldDFAO.output (foldDFAO.eval (encodeTape2 f t L)) := by
  rw [encodeTape3_mem_accepts_spDFA hf hL (by omega) hy] at hacc1
  rw [encodeTape3_mem_accepts_spDFA hf hL hn_lt hx] at hacc2
  rcases hacc2 with ⟨rfl, _⟩ | ⟨hf1, _, hn_le, rfl⟩
  · omega
  · rcases hacc1 with ⟨hm0, _⟩ | ⟨_, hm1, _, rfl⟩
    · omega
    · have hlen : (pfRuns f).length = 2 ^ (f.length - 1) :=
        length_pfRuns hf (List.ne_nil_of_length_pos (by omega))
      have hsucc : pfRunStartAt f n = pfRunEndAt f (n - 1) + 1 := by
        simpa [show n - 1 + 1 = n by omega] using
          pfRunStartAt_succ (f := f) hm1 (by rw [hlen]; omega)
      have ht_const : pfAt f t = pfAt f (pfRunEndAt f (n - 1)) := by
        rw [pfAt_eq_pfAt_pfRunStartAt hm1 (by rw [hlen]; omega) hyt (by omega),
          pfAt_eq_pfAt_pfRunStartAt hm1 (by rw [hlen]; omega)
            (pfRunStartAt_le_pfRunEndAt hm1 (by rw [hlen]; omega)) le_rfl]
      have hne : pfAt f (pfRunStartAt f n) ≠ pfAt f t := by
        rw [hsucc, ht_const]; exact pfAt_pfRunEndAt_add_one_ne hm1 (by rw [hlen]; omega)
      refine ⟨hne, ?_⟩
      rw [output_eval_foldDFAO, output_eval_foldDFAO]
      simpa [map_fst_encodeTape2 hL, map_snd_encodeTape2 hL, unpadFoldSym_padFoldSym hf L,
        isFoldSymEncoding_padFoldSym hf, ofDigits_lsdBits hx,
        ofDigits_lsdBits (lt_trans htx hx)] using hne

end SpAutomaton

end Papers.arxiv_2412_17930
