module

/- Source paper attribution (adapted work):
Authors: Fernanda Gutiérrez and Bernardo Subercaseaux
Title: Assortment Optimization for Conference Goodies with Indifferent Attendees
Source: arXiv:2403.03330v1 (https://arxiv.org/abs/2403.03330v1)
Copyright © 2024 Fernanda Gutiérrez and Bernardo Subercaseaux.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2403_03330.Model

/-!
# First Emptying Probabilities and Tail Comparison

This module formalizes the bounded coloring counts $h_i(m_1, \dots, m_j)$, the exact joint and
conditional distributions of the first emptying time $\tau$ (`firstEmptyTime`) and first emptying
type $p$ (`firstEmptyType`) under Model $\mathcal{M}$ (`assortmentLaw`), and the monotonicity
comparison showing that goodie types with strictly smaller initial stock are at least as likely to
empty first at every time $t$ and cumulatively up to time $t$.

## Main declarations

- `Papers.arxiv_2403_03330.boundedColorCount`,
  `Papers.arxiv_2403_03330.boundedColorCount_def`,
  `Papers.arxiv_2403_03330.boundedColorCount_zero_colors`,
  `Papers.arxiv_2403_03330.boundedColorCount_zero_left`,
  `Papers.arxiv_2403_03330.boundedColorCount_comp_equiv`,
  `Papers.arxiv_2403_03330.boundedColorCount_of_exists_zero`,
  `Papers.arxiv_2403_03330.boundedColorCount_cons`,
  `Papers.arxiv_2403_03330.boundedColorCount_cons_add`,
  `Papers.arxiv_2403_03330.boundedColorCount_cons_succ`:
  bounded coloring counts $h_i(m_1, \dots, m_j)$ and their recursive decompositions.
- `Papers.arxiv_2403_03330.firstEmptyPathCount`,
  `Papers.arxiv_2403_03330.firstEmptyPathCount_def`,
  `Papers.arxiv_2403_03330.firstEmptyPathCount_eq_zero_of_lt`,
  `Papers.arxiv_2403_03330.firstEmptyPathCount_comp_equiv`:
  exact count of $t$-step histories where type $i$ empties first at time $t$.
- `Papers.arxiv_2403_03330.assortmentLaw_real_firstEmptyType_and_firstEmptyTime`,
  `Papers.arxiv_2403_03330.assortmentLaw_real_firstEmptyTime`,
  `Papers.arxiv_2403_03330.assortmentLaw_real_firstEmptyType_cond_eq_div`:
  exact joint and conditional probabilities for `(firstEmptyType, firstEmptyTime)`.
- `Papers.arxiv_2403_03330.choose_sub_sub_one_mul_choose`:
  symmetric binomial identity used in the inductive comparison step.
- `Papers.arxiv_2403_03330.firstEmptyPathCount_ge_of_one_lt`,
  `Papers.arxiv_2403_03330.firstEmptyPathCount_ge_of_lt`,
  `Papers.arxiv_2403_03330.prob_firstEmptyType_and_firstEmptyTime_eq_ge_of_one_lt`,
  `Papers.arxiv_2403_03330.prob_firstEmptyType_cond_ge_of_one_lt`,
  `Papers.arxiv_2403_03330.prob_firstEmptyType_and_firstEmptyTime_eq_ge`,
  `Papers.arxiv_2403_03330.prob_firstEmptyType_cond_ge_of_lt`,
  `Papers.arxiv_2403_03330.prob_firstEmptyType_and_firstEmptyTime_le_ge`:
  combinatorial, conditional, joint, and cumulative first-emptying probability comparisons.

## Source correspondence

Compiled TeX references in `arXiv:2403.03330`:
- `appendix.tex`: `\label{hiLemFer}` (`boundedColorCount_cons`), `\label{i-xLemaFer}`
  (`boundedColorCount_cons_add`, `boundedColorCount_cons_succ`), `\label{eq:p1t}` and
  `\label{eq:p2t}` (`assortmentLaw_real_firstEmptyType_and_firstEmptyTime`,
  `assortmentLaw_real_firstEmptyType_cond_eq_div`), `\label{lemma:1vn2}`
  (`prob_firstEmptyType_cond_ge_of_one_lt`, generalized from $2 < K$ to $1 < K$),
  `\label{lemma:n1vn2}` (`prob_firstEmptyType_cond_ge_of_lt`,
  `prob_firstEmptyType_and_firstEmptyTime_eq_ge`).
- `chernof-stuff.tex`: `\label{lemma:prob-inequality}`
  (`prob_firstEmptyType_and_firstEmptyTime_le_ge`).

## Formalization notes

In `appendix.tex` (`\label{lemma:n1vn2}`), lines 133--134 apply `\label{i-xLemaFer}` to
$h_{t - n_1 - 1}(n_2 + 1, n_3^K)$ and $h_{t - n_2 - 1}(n_1 + 1, n_3^K)$ but write
$\binom{t - n_1}{n_2}$ and $\binom{t - n_2}{n_1}$ instead of $\binom{t - n_1 - 1}{n_2}$ and
$\binom{t - n_2 - 1}{n_1}$, and lines 158--171 subsequently assert strict dominance with ratio
$(t - n_1)/(t - n_2) > 1$. With the exact binomial factors from `\label{i-xLemaFer}`, the two
products are equal (`choose_sub_sub_one_mul_choose`), which still suffices for the inductive step.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2403_03330

/-! ### Bounded coloring counts -/

/-- Number of ways to color `i` objects with `j` colors so that each color `c` appears strictly
fewer than `m c` times. -/
def boundedColorCount {j : ℕ} (i : ℕ) (m : Fin j → ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin i → Fin j ↦
    ∀ c : Fin j, (Finset.univ.filter fun k ↦ w k = c).card < m c).card

/-- Definitional unfolding of `boundedColorCount`. -/
theorem boundedColorCount_def {j : ℕ} (i : ℕ) (m : Fin j → ℕ) :
    boundedColorCount i m =
      (Finset.univ.filter fun w : Fin i → Fin j ↦
        ∀ c : Fin j, (Finset.univ.filter fun k ↦ w k = c).card < m c).card := rfl

/-- With zero colors (`j = 0`), there is `1` valid coloring when `i = 0` and `0` otherwise. -/
@[simp]
theorem boundedColorCount_zero_colors (i : ℕ) (m : Fin 0 → ℕ) :
    boundedColorCount i m = if i = 0 then 1 else 0 := by
  rw [boundedColorCount_def]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have huniv : (Finset.univ.filter fun w : Fin 0 → Fin 0 ↦
        ∀ c : Fin 0, (Finset.univ.filter fun k ↦ w k = c).card < m c) = Finset.univ := by
      ext w
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · have hemp : (Finset.univ : Finset (Fin i → Fin 0)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun w ↦ Fin.elim0 (w ⟨0, hi⟩)⟩
    simp [hemp, hi.ne']

/-- With zero objects (`i = 0`), there is `1` valid coloring if every color bound is positive and
`0` otherwise. -/
@[simp]
theorem boundedColorCount_zero_left {j : ℕ} (m : Fin j → ℕ) :
    boundedColorCount 0 m = if ∀ c, 0 < m c then 1 else 0 := by
  rw [boundedColorCount_def]
  split_ifs with h
  · have huniv : (Finset.univ.filter fun w : Fin 0 → Fin j ↦
        ∀ c : Fin j, (Finset.univ.filter fun k ↦ w k = c).card < m c) = Finset.univ := by
      ext w
      simp [h]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
  · have hempty : (Finset.univ.filter fun w : Fin 0 → Fin j ↦
        ∀ c : Fin j, (Finset.univ.filter fun k ↦ w k = c).card < m c) = ∅ := by
      ext w
      simp [h]
    rw [hempty, Finset.card_empty]

/-- Permuting or relabeling the color set preserves `boundedColorCount`. -/
theorem boundedColorCount_comp_equiv {j j' : ℕ} (i : ℕ) (m : Fin j → ℕ)
    (σ : Fin j' ≃ Fin j) :
    boundedColorCount i (m ∘ σ) = boundedColorCount i m := by
  rw [boundedColorCount_def, boundedColorCount_def]
  refine Finset.card_bij (fun w _ ↦ σ ∘ w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
    (fun v hv ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro c
    have hfilt : (Finset.univ.filter fun k : Fin i ↦ (σ ∘ w) k = c) =
        Finset.univ.filter fun k : Fin i ↦ w k = σ.symm c := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun h ↦ σ.eq_symm_apply.mpr h, fun h ↦ σ.eq_symm_apply.mp h⟩
    rw [hfilt]
    simpa [Function.comp_apply] using hw (σ.symm c)
  · funext k
    exact σ.injective (congrFun h k)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨σ.symm ∘ v, fun c ↦ ?_, by funext k; simp⟩
    have hfilt : (Finset.univ.filter fun k : Fin i ↦ (σ.symm ∘ v) k = c) =
        Finset.univ.filter fun k : Fin i ↦ v k = σ c := by
      ext k
      simp [Function.comp_apply, Equiv.symm_apply_eq]
    rw [hfilt]
    exact hv (σ c)

/-- If some color has bound `0`, then no valid coloring exists. -/
theorem boundedColorCount_of_exists_zero {j : ℕ} (i : ℕ) {m : Fin j → ℕ}
    (hc : ∃ c, m c = 0) : boundedColorCount i m = 0 := by
  rcases hc with ⟨c, hcz⟩
  rw [boundedColorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ h
  have := h c
  omega

private lemma card_filter_zero_eq_card {j : ℕ} (i r : ℕ) (ms : Fin j → ℕ) :
    (Finset.univ.filter fun w : Fin i → Fin (j + 1) ↦
      (Finset.univ.filter fun k ↦ w k = 0).card = r ∧
      ∀ c : Fin j, (Finset.univ.filter fun k ↦ w k = c.succ).card < ms c).card =
      boundedColorCount (i - r) ms * i.choose r := by
  by_cases hri : r ≤ i
  · let Aset : Finset (Finset (Fin i)) := Finset.univ.powersetCard r
    let S : Finset (Fin i → Fin (j + 1)) :=
      Finset.univ.filter fun w ↦
        (Finset.univ.filter fun k ↦ w k = 0).card = r ∧
        ∀ c : Fin j, (Finset.univ.filter fun k ↦ w k = c.succ).card < ms c
    have hmaps : (S : Set (Fin i → Fin (j + 1))).MapsTo
        (fun w ↦ Finset.univ.filter fun k : Fin i ↦ w k = 0) Aset := by
      intro w hw
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Aset, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact hw.1
    rw [show (Finset.univ.filter _).card = S.card from rfl,
      Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ A ∈ Aset,
        (S.filter fun w ↦ (Finset.univ.filter fun k ↦ w k = 0) = A).card =
          boundedColorCount (i - r) ms := by
      intro A hA
      have hAcard : A.card = r := (Finset.mem_powersetCard.mp hA).2
      have hcard_compl : Fintype.card {k : Fin i // k ∉ A} = i - r := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hAcard]
      let e : Fin (i - r) ≃ {k : Fin i // k ∉ A} :=
        (Fintype.equivFinOfCardEq hcard_compl).symm
      rw [eq_comm, boundedColorCount_def]
      refine Finset.card_bij
        (fun v _ (k : Fin i) ↦ if hk : k ∈ A then (0 : Fin (j + 1))
          else Fin.succ (v (e.symm ⟨k, hk⟩)))
        (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun w hw ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hzero : (Finset.univ.filter fun k : Fin i ↦
            (if hk : k ∈ A then (0 : Fin (j + 1))
              else Fin.succ (v (e.symm ⟨k, hk⟩))) = 0) = A := by
          ext k
          by_cases hk : k ∈ A <;> simp [hk, Fin.succ_ne_zero]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, fun c ↦ ?_⟩, hzero⟩
        · rw [hzero, hAcard]
        · have hbij : (Finset.univ.filter fun k : Fin i ↦
              (if hk : k ∈ A then (0 : Fin (j + 1)) else
                Fin.succ (v (e.symm ⟨k, hk⟩))) = c.succ).card =
              (Finset.univ.filter fun t : Fin (i - r) ↦ v t = c).card := by
            refine Finset.card_bij (fun k hk ↦ e.symm ⟨k, ?_⟩)
              (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun (t : Fin (i - r)) ht ↦ ?_)
            · intro hmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hmem] at hk
              exact Fin.succ_ne_zero c hk.symm
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              by_cases hmem : k ∈ A
              · simp [hmem, (Fin.succ_ne_zero c).symm] at hk
              · simpa [hmem, Fin.succ_inj] using hk
            · exact congrArg Subtype.val (e.symm.injective heq)
            · refine ⟨(e t).1, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              simp [(e t).2, ht]
          rw [hbij]
          exact hv c
      · funext t
        have hval := congrFun h (e t).1
        have hnot : (e t).1 ∉ A := (e t).2
        simp only [dite_eq_right hnot] at hval
        exact Fin.succ_injective _ (by simpa using hval)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hw
        rcases hw with ⟨⟨_, hsucc⟩, hzero⟩
        have hne0 : ∀ (k : Fin i), k ∉ A → w k ≠ 0 := by
          intro k hk hwk
          apply hk
          rw [← hzero]
          simp [hwk]
        refine ⟨fun t ↦ (w (e t).1).pred (hne0 (e t).1 (e t).2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro c
          have hbij : (Finset.univ.filter fun t : Fin (i - r) ↦
              (w (e t).1).pred (hne0 (e t).1 (e t).2) = c).card =
              (Finset.univ.filter fun k : Fin i ↦ w k = c.succ).card := by
            refine Finset.card_bij (fun t _ ↦ (e t).1) (fun t ht ↦ ?_)
              (fun t₁ _ t₂ _ heq ↦ e.injective (Subtype.ext heq)) (fun k hk ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              rw [← ht, Fin.succ_pred]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              have hkA : k ∉ A := fun hmem ↦ by
                have hwk0 : w k = 0 := by
                  have hmem' : k ∈ Finset.univ.filter fun k ↦ w k = 0 := hzero.symm ▸ hmem
                  exact (Finset.mem_filter.mp hmem').2
                exact Fin.succ_ne_zero c (hk.symm.trans hwk0)
              refine ⟨e.symm ⟨k, hkA⟩, ?_, by simp⟩
              apply Fin.succ_injective
              simp [hk]
          rw [hbij]
          exact hsucc c
        · funext k
          by_cases hk : k ∈ A
          · have hwk0 : w k = 0 := by
              have hmem' : k ∈ Finset.univ.filter fun k ↦ w k = 0 := hzero.symm ▸ hk
              exact (Finset.mem_filter.mp hmem').2
            simp [hk, hwk0]
          · simp [hk, Fin.succ_pred]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
      show Aset.card = i.choose r by simp [Aset], mul_comm]
  · have hi_lt : i < r := Nat.lt_of_not_ge hri
    have hempty : (Finset.univ.filter fun w : Fin i → Fin (j + 1) ↦
        (Finset.univ.filter fun k ↦ w k = 0).card = r ∧
        ∀ c : Fin j, (Finset.univ.filter fun k ↦ w k = c.succ).card < ms c) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hr _
      have hle : (Finset.univ.filter fun k : Fin i ↦ w k = 0).card ≤ i := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin i)) (fun k ↦ w k = 0)
      omega
    rw [hempty, Finset.card_empty, Nat.choose_eq_zero_of_lt hi_lt, mul_zero]

/-- Recursive expansion of `boundedColorCount` on the first color bound (`\label{hiLemFer}`):
partitioning by the number `r < m₁` of objects receiving color `0`. -/
theorem boundedColorCount_cons {j : ℕ} (i m₁ : ℕ) (ms : Fin j → ℕ) :
    boundedColorCount i (Fin.cons m₁ ms) =
      ∑ r ∈ Finset.range m₁, boundedColorCount (i - r) ms * i.choose r := by
  rw [boundedColorCount_def]
  let S : Finset (Fin i → Fin (j + 1)) :=
    Finset.univ.filter fun w ↦
      ∀ c : Fin (j + 1), (Finset.univ.filter fun k ↦ w k = c).card <
        (Fin.cons m₁ ms : Fin (j + 1) → ℕ) c
  have hmaps : (S : Set (Fin i → Fin (j + 1))).MapsTo
      (fun w ↦ (Finset.univ.filter fun k : Fin i ↦ w k = 0).card) (Finset.range m₁) := by
    intro w hw
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simpa [Finset.mem_range] using hw 0
  rw [show (Finset.univ.filter _).card = S.card from rfl,
    Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hfilt : (S.filter fun w ↦ (Finset.univ.filter fun k ↦ w k = 0).card = r) =
      Finset.univ.filter fun w : Fin i → Fin (j + 1) ↦
        (Finset.univ.filter fun k ↦ w k = 0).card = r ∧
        ∀ c : Fin j, (Finset.univ.filter fun k ↦ w k = c.succ).card < ms c := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ]
    exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ hr, h2⟩, h1⟩⟩
  rw [hfilt, card_filter_zero_eq_card]

/-- Incrementing the first color bound by `x` (`\label{i-xLemaFer}`). -/
theorem boundedColorCount_cons_add {j : ℕ} (i m₁ x : ℕ) (ms : Fin j → ℕ) :
    boundedColorCount i (Fin.cons (m₁ + x) ms) =
      boundedColorCount i (Fin.cons m₁ ms) +
        ∑ r ∈ Finset.range x, boundedColorCount (i - (m₁ + r)) ms * i.choose (m₁ + r) := by
  rw [boundedColorCount_cons, Finset.sum_range_add, boundedColorCount_cons]

/-- Incrementing the first color bound by `1`. -/
theorem boundedColorCount_cons_succ {j : ℕ} (i m₁ : ℕ) (ms : Fin j → ℕ) :
    boundedColorCount i (Fin.cons (m₁ + 1) ms) =
      boundedColorCount i (Fin.cons m₁ ms) + boundedColorCount (i - m₁) ms * i.choose m₁ := by
  simpa using boundedColorCount_cons_add i m₁ 1 ms

/-! ### Exact first emptying probabilities -/

/-- Number of length-`t` sequences of goodie choices from initial assortment `n₀` in which
goodie type `i` is the first to empty and empties at time `t`. -/
def firstEmptyPathCount {K : ℕ} (n₀ : Fin K → ℕ) (t : ℕ) (i : Fin K) : ℕ :=
  match K, n₀, i with
  | 0, _, i => i.elim0
  | _ + 1, n₀, i =>
    if n₀ i ≤ t then
      boundedColorCount (t - n₀ i) (n₀ ∘ i.succAbove) * (t - 1).choose (n₀ i - 1)
    else
      0

/-- Definitional unfolding of `firstEmptyPathCount` on nonempty type sets `Fin (K + 1)`. -/
theorem firstEmptyPathCount_def {K : ℕ} (n₀ : Fin (K + 1) → ℕ) (t : ℕ) (i : Fin (K + 1)) :
    firstEmptyPathCount n₀ t i =
      if n₀ i ≤ t then
        boundedColorCount (t - n₀ i) (n₀ ∘ i.succAbove) * (t - 1).choose (n₀ i - 1)
      else
        0 := rfl

/-- When `t < n₀ i`, type `i` cannot empty by step `t`, so `firstEmptyPathCount n₀ t i = 0`. -/
theorem firstEmptyPathCount_eq_zero_of_lt {K : ℕ} {n₀ : Fin K → ℕ} {t : ℕ} {i : Fin K}
    (ht : t < n₀ i) : firstEmptyPathCount n₀ t i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [firstEmptyPathCount_def, ite_eq_right (Nat.not_le.mpr ht)]

private def equivComplSuccAbove {k : ℕ} (p : Fin (k + 1)) :
    Fin k ≃ {x : Fin (k + 1) // x ≠ p} :=
  Equiv.ofBijective (fun a ↦ ⟨p.succAbove a, Fin.succAbove_ne p a⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ (Fin.eq_self_or_eq_succAbove p x).elim
       (fun h ↦ False.elim (hx h)) (fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha.symm⟩)⟩

/-- Relabeling goodie types transports `firstEmptyPathCount` equivariantly. -/
theorem firstEmptyPathCount_comp_equiv {K K' : ℕ} (n₀ : Fin K → ℕ) (σ : Fin K' ≃ Fin K)
    (t : ℕ) (i : Fin K') :
    firstEmptyPathCount (n₀ ∘ σ) t i = firstEmptyPathCount n₀ t (σ i) := by
  obtain rfl : K' = K := by simpa using Fintype.card_eq.mpr ⟨σ⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [firstEmptyPathCount_def, firstEmptyPathCount_def, Function.comp_apply]
  split_ifs with h
  · let τ : Fin k ≃ Fin k :=
      (equivComplSuccAbove i).trans
        ((Equiv.subtypeEquiv σ (fun x ↦ by simp [σ.injective.eq_iff])).trans
          (equivComplSuccAbove (σ i)).symm)
    have hcomp : (n₀ ∘ σ) ∘ i.succAbove = (n₀ ∘ (σ i).succAbove) ∘ τ := by
      funext a
      have heq : (σ i).succAbove (τ a) = σ (i.succAbove a) := by
        exact congrArg Subtype.val
          ((equivComplSuccAbove (σ i)).apply_symm_apply
            ((Equiv.subtypeEquiv σ (fun x ↦ by simp [σ.injective.eq_iff]))
              ((equivComplSuccAbove i) a)))
      simp [Function.comp_apply, heq]
    rw [hcomp, boundedColorCount_comp_equiv]
  · rfl

private def stockAfter {K t : ℕ} (n₀ : Fin K → ℕ) (w : Fin t → Fin K)
    (s : Fin (t + 1)) (c : Fin K) : ℕ :=
  n₀ c - (Finset.univ.filter fun k : Fin t ↦ k.1 < s.1 ∧ w k = c).card

private lemma stockAfter_zero {K t : ℕ} (n₀ : Fin K → ℕ) (w : Fin t → Fin K) :
    stockAfter n₀ w 0 = n₀ := by
  ext c
  simp [stockAfter]

private lemma stockAfter_succ {K t : ℕ} (n₀ : Fin K → ℕ) (w : Fin t → Fin K) (s : Fin t) :
    stockAfter n₀ w s.succ =
      Function.update (stockAfter n₀ w s.castSucc) (w s)
        (stockAfter n₀ w s.castSucc (w s) - 1) := by
  ext c
  by_cases hc : c = w s
  · subst hc
    have hfilt : (Finset.univ.filter fun k : Fin t ↦ k.1 < s.succ.1 ∧ w k = w s) =
        insert s (Finset.univ.filter fun k : Fin t ↦ k.1 < s.1 ∧ w k = w s) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Nat.lt_succ_iff]
      constructor
      · intro ⟨hle, hwk⟩
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨hlt, hwk⟩
      · rintro (rfl | ⟨hlt, hwk⟩)
        · exact ⟨le_rfl, rfl⟩
        · exact ⟨hlt.le, hwk⟩
    have hs_not : s ∉ Finset.univ.filter (fun k : Fin t ↦ k.1 < s.1 ∧ w k = w s) := by
      simp
    simp only [stockAfter, hfilt, Finset.card_insert_of_notMem hs_not, Function.update_self,
      Fin.val_castSucc]
    omega
  · have hfilt : (Finset.univ.filter fun k : Fin t ↦ k.1 < s.succ.1 ∧ w k = c) =
        Finset.univ.filter fun k : Fin t ↦ k.1 < s.1 ∧ w k = c := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Nat.lt_succ_iff]
      constructor
      · intro ⟨hle, hwk⟩
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · exact False.elim (hc (by rw [← hwk]; exact congrArg w (Fin.ext heq)))
        · exact ⟨hlt, hwk⟩
      · intro ⟨hlt, hwk⟩
        exact ⟨hlt.le, hwk⟩
    simp only [stockAfter, hfilt, Function.update_of_ne hc, Fin.val_castSucc]

private lemma filter_snoc_lt_card {K m : ℕ} (w' : Fin m → Fin K) (i c : Fin K)
    (s : Fin (m + 1)) :
    (Finset.univ.filter fun k : Fin (m + 1) ↦
      k.1 < s.1 ∧ (Fin.snoc w' i : Fin (m + 1) → Fin K) k = c).card =
      (Finset.univ.filter fun k : Fin m ↦ k.1 < s.1 ∧ w' k = c).card := by
  refine Finset.card_bij
    (fun k hk ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_filter.mp hk).2.1 (Nat.lt_succ_iff.mp s.2)⟩)
    (fun k hk ↦ ?_)
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hlt : k.1 < m := Nat.lt_of_lt_of_le hk.1 (Nat.lt_succ_iff.mp s.2)
    have hkeq : k = (⟨k.1, hlt⟩ : Fin m).castSucc := rfl
    rw [hkeq, Fin.snoc_castSucc] at hk
    exact hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨k.castSucc, ⟨hk.1, ?_⟩, rfl⟩
    rw [Fin.snoc_castSucc]
    exact hk.2

private lemma stockAfter_snoc_castSucc {K m : ℕ} (n₀ : Fin K → ℕ) (w' : Fin m → Fin K)
    (i : Fin K) (s : Fin (m + 1)) (c : Fin K) :
    stockAfter n₀ (Fin.snoc w' i) s.castSucc c =
      n₀ c - (Finset.univ.filter fun k : Fin m ↦ k.1 < s.1 ∧ w' k = c).card := by
  rw [stockAfter, Fin.val_castSucc, filter_snoc_lt_card]

private lemma stockAfter_snoc_last_self {K m : ℕ} (n₀ : Fin K → ℕ) (w' : Fin m → Fin K)
    (i : Fin K) (hcnt : (Finset.univ.filter fun k : Fin m ↦ w' k = i).card = n₀ i - 1)
    (hpos : 0 < n₀ i) :
    stockAfter n₀ (Fin.snoc w' i) (Fin.last (m + 1)) i = 0 := by
  have hlast : stockAfter n₀ (Fin.snoc w' i) (Fin.last (m + 1)) i =
      stockAfter n₀ (Fin.snoc w' i) (Fin.last m).castSucc i - 1 := by
    have hsucc := congrFun (stockAfter_succ n₀ (Fin.snoc w' i) (Fin.last m)) i
    simpa [Fin.succ_last, Fin.snoc_last, Function.update_self] using hsucc
  have hcast : stockAfter n₀ (Fin.snoc w' i) (Fin.last m).castSucc i =
      n₀ i - (Finset.univ.filter fun k : Fin m ↦ w' k = i).card := by
    rw [stockAfter_snoc_castSucc]
    congr 2
    ext k
    simp
  rw [hlast, hcast, hcnt]
  omega

private lemma validStep_sub_le {K : ℕ} {x y : Fin K → ℕ} (h : ValidStep x y) (c : Fin K) :
    x c ≤ y c + 1 := by
  rw [validStep_def] at h
  split_ifs at h with hs
  · rcases h with ⟨j, _, rfl⟩
    by_cases hcj : c = j
    · subst hcj; simp; omega
    · simp [hcj]
  · simp [h]

private lemma validPath_coord_le_add_time {K : ℕ} {n₀ : Fin K → ℕ} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) (s : ℕ) (c : Fin K) : n₀ c ≤ ω s c + s := by
  induction s with
  | zero => simp [hω.1]
  | succ s ih =>
    have hstep := validStep_sub_le (hω.2 s) c
    omega

private lemma validPath_firstEmpty_iff_prefix {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {m : ℕ} {i : Fin K} {ω : ℕ → Fin K → ℕ}
    (hω : ValidPath n₀ ω) :
    (firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = m + 1) ↔
      (∀ s : Fin (m + 1), ∀ c : Fin K, ω s.1 c ≠ 0) ∧ ω (m + 1) i = 0 := by
  constructor
  · rintro ⟨rfl, htau⟩
    refine ⟨fun s c hzc ↦ ?_, ?_⟩
    · have hle : firstEmptyTime ω ≤ s.1 := by
        rw [firstEmptyTime_def]
        exact Nat.sInf_le ⟨c, hω.1 ▸ hpos c, hzc⟩
      omega
    · rw [← htau]
      exact (unique_empty_at_firstEmptyTime_of_validPath hK hpos hω).2
  · rintro ⟨hnonzero, hzero⟩
    have htau : firstEmptyTime ω = m + 1 := by
      rw [firstEmptyTime_def]
      refine le_antisymm (Nat.sInf_le ⟨i, hω.1 ▸ hpos i, hzero⟩) (le_csInf ?_ ?_)
      · exact ⟨m + 1, i, hω.1 ▸ hpos i, hzero⟩
      · rintro t ⟨c, _, htc⟩
        by_contra hlt
        exact hnonzero ⟨t, Nat.lt_of_not_le hlt⟩ c htc
    have huniq := (unique_empty_at_firstEmptyTime_of_validPath hK hpos hω).1
    have htype := (unique_empty_at_firstEmptyTime_of_validPath hK hpos hω).2
    rw [htau] at huniq htype
    exact ⟨huniq.unique htype hzero, htau⟩

private def insertZeroEquiv {k : ℕ} (i : Fin (k + 1)) : Fin (k + 1) ≃ Fin (k + 1) :=
  let f : Fin (k + 1) → Fin (k + 1) := Fin.cases i i.succAbove
  Equiv.ofBijective f
    ⟨fun a b h ↦ by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b => exact False.elim (Fin.succAbove_ne i b h.symm)
      | succ a =>
        cases b using Fin.cases with
        | zero => exact False.elim (Fin.succAbove_ne i a h)
        | succ b => exact congrArg Fin.succ (Fin.succAbove_right_injective h),
     fun y ↦ (Fin.eq_self_or_eq_succAbove i y).elim
       (fun h ↦ ⟨0, by simpa [f] using h.symm⟩)
       (fun ⟨a, ha⟩ ↦ ⟨a.succ, by simpa [f] using ha.symm⟩)⟩

private lemma insertZeroEquiv_zero {k : ℕ} (i : Fin (k + 1)) : insertZeroEquiv i 0 = i := rfl

private lemma insertZeroEquiv_succ {k : ℕ} (i : Fin (k + 1)) (c : Fin k) :
    insertZeroEquiv i c.succ = i.succAbove c := rfl

private lemma assortmentLaw_firstEmpty_eq {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) (t : ℕ) (i : Fin K) :
    assortmentLaw n₀
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} =
      (K : ℝ≥0∞)⁻¹ ^ t * (firstEmptyPathCount n₀ t i : ℝ≥0∞) := by
  by_cases hle : n₀ i ≤ t
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hK).ne'
    have ht_pos : 0 < t := lt_of_lt_of_le (hpos i) hle
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
    let W' : Finset (Fin m → Fin (k + 1)) :=
      Finset.univ.filter fun w' ↦
        (Finset.univ.filter fun s : Fin m ↦ w' s = i).card = n₀ i - 1 ∧
        ∀ c : Fin (k + 1), c ≠ i →
          (Finset.univ.filter fun s : Fin m ↦ w' s = c).card < n₀ c
    let P : Finset (Fin (m + 2) → (Fin (k + 1) → ℕ)) :=
      W'.image fun w' ↦ stockAfter n₀ (Fin.snoc w' i)
    have hW'_nonempty_stock : ∀ w' ∈ W', ∀ s : Fin (m + 1), ∀ c : Fin (k + 1),
        stockAfter n₀ (Fin.snoc w' i) s.castSucc c ≠ 0 := by
      intro w' hw' s c
      simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw'
      rw [stockAfter_snoc_castSucc]
      have hsub : (Finset.univ.filter fun k : Fin m ↦ k.1 < s.1 ∧ w' k = c).card ≤
          (Finset.univ.filter fun k : Fin m ↦ w' k = c).card :=
        Finset.card_le_card fun _ hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk.2
      have hlt : (Finset.univ.filter fun k : Fin m ↦ w' k = c).card < n₀ c := by
        by_cases hci : c = i
        · subst hci; rw [hw'.1]; exact Nat.sub_lt (hpos c) Nat.one_pos
        · exact hw'.2 c hci
      omega
    have hW'_inj : Set.InjOn (fun w' ↦ stockAfter n₀ (Fin.snoc w' i))
        (W' : Set (Fin m → Fin (k + 1))) := by
      intro w₁ hw₁ w₂ hw₂ heq
      funext s
      have hsucc₁ := stockAfter_succ n₀ (Fin.snoc w₁ i) s.castSucc
      have hsucc₂ := stockAfter_succ n₀ (Fin.snoc w₂ i) s.castSucc
      have heq_step : Function.update (stockAfter n₀ (Fin.snoc w₁ i) s.castSucc.castSucc)
          (w₁ s) (stockAfter n₀ (Fin.snoc w₁ i) s.castSucc.castSucc (w₁ s) - 1) =
          Function.update (stockAfter n₀ (Fin.snoc w₁ i) s.castSucc.castSucc)
          (w₂ s) (stockAfter n₀ (Fin.snoc w₁ i) s.castSucc.castSucc (w₂ s) - 1) := by
        have hs₁ := congrFun heq s.castSucc.succ
        have hs₀ := congrFun heq s.castSucc.castSucc
        dsimp only at hs₁ hs₀
        rw [hsucc₁, hsucc₂, Fin.snoc_castSucc, Fin.snoc_castSucc] at hs₁
        rw [← hs₀] at hs₁
        exact hs₁
      exact update_sub_one_injective (stockAfter n₀ (Fin.snoc w₁ i) s.castSucc.castSucc)
        (mem_assortmentSupport.mpr (hW'_nonempty_stock w₁ hw₁ s.castSucc (w₁ s)))
        (mem_assortmentSupport.mpr (hW'_nonempty_stock w₁ hw₁ s.castSucc (w₂ s)))
        heq_step
    have hP_card : P.card = W'.card := Finset.card_image_of_injOn hW'_inj
    have hW'_card : W'.card = firstEmptyPathCount n₀ (m + 1) i := by
      let σ := insertZeroEquiv i
      have hbij : W'.card = (Finset.univ.filter fun w : Fin m → Fin (k + 1) ↦
          (Finset.univ.filter fun s ↦ w s = 0).card = n₀ i - 1 ∧
          ∀ c : Fin k, (Finset.univ.filter fun s ↦ w s = c.succ).card <
            (n₀ ∘ i.succAbove) c).card := by
        refine Finset.card_bij (fun w' _ ↦ σ.symm ∘ w') (fun w' hw' ↦ ?_)
          (fun w₁ _ w₂ _ h ↦ ?_) (fun w hw ↦ ?_)
        · simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
          have h0 : (Finset.univ.filter fun s : Fin m ↦ (σ.symm ∘ w') s = 0) =
              Finset.univ.filter fun s : Fin m ↦ w' s = i := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
              Equiv.symm_apply_eq]
            rw [← insertZeroEquiv_zero i]
          refine ⟨h0 ▸ hw'.1, fun c ↦ ?_⟩
          have hc : (Finset.univ.filter fun s : Fin m ↦ (σ.symm ∘ w') s = c.succ) =
              Finset.univ.filter fun s : Fin m ↦ w' s = i.succAbove c := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
              Equiv.symm_apply_eq]
            rw [← insertZeroEquiv_succ i c]
          rw [hc]
          exact hw'.2 (i.succAbove c) (Fin.succAbove_ne i c)
        · funext s
          exact σ.symm.injective (congrFun h s)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨σ ∘ w, ?_, by funext s; simp⟩
          simp only [W', Finset.mem_filter, Finset.mem_univ, true_and]
          have h0 : (Finset.univ.filter fun s : Fin m ↦ (σ ∘ w) s = i) =
              Finset.univ.filter fun s : Fin m ↦ w s = 0 := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
            have hσ0 : σ 0 = i := insertZeroEquiv_zero i
            rw [← hσ0, σ.apply_eq_iff_eq]
          refine ⟨h0 ▸ hw.1, fun c hci ↦ ?_⟩
          rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨d, rfl⟩
          · exact False.elim (hci rfl)
          · have hd : (Finset.univ.filter fun s : Fin m ↦ (σ ∘ w) s = i.succAbove d) =
                Finset.univ.filter fun s : Fin m ↦ w s = d.succ := by
              ext s
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
              have hσd : σ d.succ = i.succAbove d := insertZeroEquiv_succ i d
              rw [← hσd, σ.apply_eq_iff_eq]
            rw [hd]
            exact hw.2 d
      have hni : 0 < n₀ i := hpos i
      have hsub_eq : m - (n₀ i - 1) = m + 1 - n₀ i := by omega
      rw [hbij, card_filter_zero_eq_card, firstEmptyPathCount_def, ite_eq_left hle, hsub_eq,
        Nat.add_sub_cancel]
    let pref : (ℕ → Fin (k + 1) → ℕ) → (Fin (m + 2) → (Fin (k + 1) → ℕ)) :=
      fun ω s ↦ ω s.1
    have hpref_meas : Measurable pref :=
      Measurable.of_eval fun s ↦ measurable_pi_apply s.1
    have hcongr : {ω : ℕ → Fin (k + 1) → ℕ |
        firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = m + 1}
        =ᵐ[assortmentLaw n₀] pref ⁻¹' (P : Set (Fin (m + 2) → (Fin (k + 1) → ℕ))) := by
      filter_upwards [ae_validPath_assortmentLaw n₀] with ω hω
      rw [validPath_firstEmpty_iff_prefix hK hpos hω]
      constructor
      · rintro ⟨hnonzero, hzero⟩
        have hstep : ∀ s : Fin (m + 1), ∃ c : Fin (k + 1),
            ω (s.1 + 1) = Function.update (ω s.1) c (ω s.1 c - 1) := by
          intro s
          have hsup : assortmentSupport (ω s.1) = Finset.univ := by
            ext c; simp [hnonzero s c]
          have hcard : 1 < (assortmentSupport (ω s.1)).card := by
            rw [hsup, Finset.card_fin]; exact hK
          have hs := hω.2 s.1
          rw [validStep_def, ite_eq_left hcard] at hs
          rcases hs with ⟨c, _, hc⟩
          exact ⟨c, hc⟩
        choose w hw using hstep
        have hstock : ∀ s : Fin (m + 2), ω s.1 = stockAfter n₀ w s := by
          intro s
          induction s using Fin.induction with
          | zero => simp [hω.1, stockAfter_zero]
          | succ s ih =>
            rw [Fin.val_castSucc] at ih
            rw [Fin.val_succ, hw s, ih, stockAfter_succ]
        have hlast_w : w (Fin.last m) = i := by
          by_contra hne
          have hval := congrFun (hw (Fin.last m)) i
          rw [Function.update_of_ne (Ne.symm hne)] at hval
          exact hnonzero (Fin.last m) i (hval.symm.trans hzero)
        let w' : Fin m → Fin (k + 1) := Fin.init w
        have hw_eq : w = Fin.snoc w' i := by
          funext s
          cases s using Fin.lastCases with
          | last => simp [hlast_w]
          | cast s => rw [Fin.snoc_castSucc]; rfl
        have hw'_mem : w' ∈ W' := by
          simp only [W', Finset.mem_filter, Finset.mem_univ, true_and]
          have hless : ∀ c : Fin (k + 1),
              (Finset.univ.filter fun s : Fin m ↦ w' s = c).card < n₀ c := by
            intro c
            have hm_nz := hnonzero (Fin.last m) c
            have hsm := congrFun (hstock (Fin.last m).castSucc) c
            rw [Fin.val_castSucc, hw_eq, stockAfter_snoc_castSucc] at hsm
            have hfilt_m : (Finset.univ.filter fun s : Fin m ↦ s.1 < (Fin.last m).1 ∧
                w' s = c) = Finset.univ.filter fun s : Fin m ↦ w' s = c := by
              ext s; simp
            rw [hsm, hfilt_m] at hm_nz
            omega
          refine ⟨?_, fun c _ ↦ hless c⟩
          have hcast_stock : stockAfter n₀ (Fin.snoc w' i) (Fin.last m).castSucc i =
              n₀ i - (Finset.univ.filter fun s : Fin m ↦ w' s = i).card := by
            rw [stockAfter_snoc_castSucc]
            congr 2
            ext s; simp
          have hupd : ω (m + 1) i =
              (n₀ i - (Finset.univ.filter fun s : Fin m ↦ w' s = i).card) - 1 := by
            have hsucc := congrFun (stockAfter_succ n₀ (Fin.snoc w' i) (Fin.last m)) i
            rw [Fin.succ_last, Fin.snoc_last, Function.update_self, hcast_stock] at hsucc
            have hst := congrFun (hstock (Fin.last (m + 1))) i
            rw [Fin.val_last] at hst
            exact hst.trans ((congrFun (congrArg (stockAfter n₀) hw_eq) (Fin.last (m + 1)) |>
              (congrFun · i)).trans hsucc)
          have hlt := hless i
          omega
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w', hw'_mem, ?_⟩)
        funext s
        exact ((hstock s).trans (congrArg (fun u ↦ stockAfter n₀ u s) hw_eq)).symm
      · intro hp
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨w', hw', hweq⟩
        have hpref_eq : ∀ s : Fin (m + 2), ω s.1 = stockAfter n₀ (Fin.snoc w' i) s :=
          fun s ↦ congrFun hweq.symm s
        refine ⟨fun s c ↦ ?_, ?_⟩
        · rw [← Fin.val_castSucc (n := m + 1) s, hpref_eq s.castSucc]
          exact hW'_nonempty_stock w' hw' s c
        · rw [← Fin.val_last (m + 1), hpref_eq (Fin.last (m + 1))]
          simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw'
          exact stockAfter_snoc_last_self n₀ w' i hw'.1 (hpos i)
    have hP_union : (P : Set (Fin (m + 2) → (Fin (k + 1) → ℕ))) =
        ⋃ p ∈ P, ({p} : Set (Fin (m + 2) → (Fin (k + 1) → ℕ))) := by
      ext p; simp
    rw [measure_congr hcongr, ← Measure.map_apply hpref_meas (Finset.measurableSet P), hP_union,
      measure_biUnion_finset]
    · have hsingle : ∀ p ∈ P,
          ((assortmentLaw n₀).map pref) {p} = ((k + 1 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨w', hw', rfl⟩
        rw [assortmentLaw_def, markovChainLaw_map_prefix_apply_singleton, stockAfter_zero,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        have hstep_mass : ∀ s : Fin (m + 1),
            assortmentKernel (k + 1) (stockAfter n₀ (Fin.snoc w' i) s.castSucc)
              {stockAfter n₀ (Fin.snoc w' i) s.succ} = ((k + 1 : ℝ≥0∞)⁻¹) := by
          intro s
          have hsup : assortmentSupport (stockAfter n₀ (Fin.snoc w' i) s.castSucc) =
              Finset.univ := by
            ext c
            simp [hW'_nonempty_stock w' hw' s c]
          have hcard : 1 < (assortmentSupport (stockAfter n₀ (Fin.snoc w' i) s.castSucc)).card := by
            rw [hsup, Finset.card_fin]; exact hK
          rw [assortmentKernel_apply_singleton, stockAfter_succ,
            assortmentStepPMF_apply_update_sub_one hcard, hsup, Finset.card_fin]
          · simp [Nat.succ_eq_add_one]
          · rw [hsup]
            exact Finset.mem_univ _
        simp [hstep_mass]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul, hP_card, hW'_card,
        mul_comm]
      simp [Nat.succ_eq_add_one]
    · intro p₁ _ p₂ _ hne
      exact Set.disjoint_singleton.mpr hne
    · intro p _
      exact measurableSet_singleton p
  · have ht_lt : t < n₀ i := Nat.lt_of_not_le hle
    rw [firstEmptyPathCount_eq_zero_of_lt ht_lt, Nat.cast_zero, mul_zero]
    have hempty : {ω : ℕ → Fin K → ℕ |
        firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} ∩
        {ω | ValidPath n₀ ω} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨rfl, htau⟩ hω
      have hzero := (unique_empty_at_firstEmptyTime_of_validPath hK hpos hω).2
      rw [htau] at hzero
      have hbound := validPath_coord_le_add_time hω t (firstEmptyType (Nat.zero_lt_of_lt hK) ω)
      rw [hzero, zero_add] at hbound
      exact ht_lt.not_ge hbound
    refine measure_mono_null (s := {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧
        firstEmptyTime ω = t}) (t := {ω | ¬ ValidPath n₀ ω}) (fun ω hmem ↦ ?_) ?_
    · intro hω
      have : ω ∈ ({ω : ℕ → Fin K → ℕ |
          firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} ∩
          {ω | ValidPath n₀ ω}) := ⟨hmem, hω⟩
      rw [hempty] at this
      exact this
    · simpa [ae_iff] using ae_validPath_assortmentLaw n₀

/-- Exact joint probability that type `i` empties first at time `t` (`\label{eq:p1t}`,
`\label{eq:p2t}`). -/
theorem assortmentLaw_real_firstEmptyType_and_firstEmptyTime {K : ℕ} (hK : 1 < K)
    {n₀ : Fin K → ℕ} (hpos : ∀ c, 0 < n₀ c) (t : ℕ) (i : Fin K) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} =
      (K : ℝ)⁻¹ ^ t * (firstEmptyPathCount n₀ t i : ℝ) := by
  rw [Measure.real_def, assortmentLaw_firstEmpty_eq hK hpos t i, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Exact marginal probability that the first emptying time equals `t`. -/
theorem assortmentLaw_real_firstEmptyTime {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) (t : ℕ) :
    (assortmentLaw n₀).real {ω | firstEmptyTime ω = t} =
      (K : ℝ)⁻¹ ^ t * ∑ c : Fin K, (firstEmptyPathCount n₀ t c : ℝ) := by
  have hunion : {ω : ℕ → Fin K → ℕ | firstEmptyTime ω = t} =
      ⋃ c ∈ (Finset.univ : Finset (Fin K)),
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = c ∧ firstEmptyTime ω = t} := by
    ext ω
    simp
  have hmeas : ∀ c : Fin K, MeasurableSet
      {ω : ℕ → Fin K → ℕ | firstEmptyType (Nat.zero_lt_of_lt hK) ω = c ∧
        firstEmptyTime ω = t} := fun c ↦
    ((measurable_firstEmptyType (Nat.zero_lt_of_lt hK)) (measurableSet_singleton c)).inter
      (measurable_firstEmptyTime (measurableSet_singleton t))
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun c : Fin K ↦ {ω : ℕ → Fin K → ℕ |
        firstEmptyType (Nat.zero_lt_of_lt hK) ω = c ∧ firstEmptyTime ω = t}) :=
    fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun ω ⟨h₁, _⟩ ⟨h₂, _⟩ ↦ hne (h₁.symm.trans h₂)
  rw [hunion, measureReal_biUnion_finset hdisj (fun c _ ↦ hmeas c) (fun c _ ↦ measure_ne_top _ _)]
  simp_rw [assortmentLaw_real_firstEmptyType_and_firstEmptyTime hK hpos t, ← Finset.mul_sum]

/-- Conditional probability that type `i` empties first given `firstEmptyTime = t`
(`\label{eq:p1t}`, `\label{eq:p2t}`). Holds for all `t : ℕ`, including when both denominators
are `0`. -/
theorem assortmentLaw_real_firstEmptyType_cond_eq_div {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) (t : ℕ) (i : Fin K) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} /
      (assortmentLaw n₀).real {ω | firstEmptyTime ω = t} =
      (firstEmptyPathCount n₀ t i : ℝ) / ∑ c : Fin K, (firstEmptyPathCount n₀ t c : ℝ) := by
  rw [assortmentLaw_real_firstEmptyType_and_firstEmptyTime hK hpos t i,
    assortmentLaw_real_firstEmptyTime hK hpos t]
  have hK0 : ((K : ℝ)⁻¹) ^ t ≠ 0 :=
    pow_ne_zero t (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  exact mul_div_mul_left _ _ hK0

/-! ### Combinatorial comparison and first-emptying inequalities -/

/-- Corrected binomial product identity from `\label{lemma:n1vn2}`:
`(t - n₁ - 1).choose n₂ * (t - 1).choose n₁ = (t - n₂ - 1).choose n₁ * (t - 1).choose n₂`. -/
theorem choose_sub_sub_one_mul_choose (t n₁ n₂ : ℕ) :
    (t - n₁ - 1).choose n₂ * (t - 1).choose n₁ =
      (t - n₂ - 1).choose n₁ * (t - 1).choose n₂ := by
  have h1 : (t - 1).choose (n₁ + n₂) * (n₁ + n₂).choose n₁ =
      (t - 1).choose n₁ * (t - 1 - n₁).choose n₂ := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul (n := t - 1) (k := n₁ + n₂) (s := n₁) (Nat.le_add_right n₁ n₂)
  have h2 : (t - 1).choose (n₁ + n₂) * (n₁ + n₂).choose n₂ =
      (t - 1).choose n₂ * (t - 1 - n₂).choose n₁ := by
    simpa [Nat.add_sub_cancel_right] using
      Nat.choose_mul (n := t - 1) (k := n₁ + n₂) (s := n₂) (Nat.le_add_left n₂ n₁)
  rw [Nat.sub_right_comm t n₁ 1, Nat.sub_right_comm t n₂ 1, Nat.mul_comm _ ((t - 1).choose n₁),
    Nat.mul_comm _ ((t - 1).choose n₂), ← h1, ← h2, Nat.choose_symm_add]

private lemma firstEmptyPathCount_one_lt_aux {k : ℕ} (n₂ : ℕ) (hn₂ : 1 < n₂)
    (ms : Fin k → ℕ) (t : ℕ) :
    firstEmptyPathCount (Fin.cons n₂ (Fin.cons 1 ms)) t 0 ≤
      firstEmptyPathCount (Fin.cons 1 (Fin.cons n₂ ms)) t 0 := by
  rw [firstEmptyPathCount_def, firstEmptyPathCount_def]
  simp only [Fin.cons_zero]
  by_cases ht : n₂ ≤ t
  · have ht1 : 1 ≤ t := (Nat.lt_of_lt_of_le hn₂ ht).le
    rw [ite_eq_left ht, ite_eq_left ht1]
    have hcons1 : Fin.cons 1 (Fin.cons n₂ ms) ∘ Fin.succAbove 0 = Fin.cons n₂ ms := by
      ext c; cases c using Fin.cases <;> rfl
    have hcons2 : Fin.cons n₂ (Fin.cons 1 ms) ∘ Fin.succAbove 0 = Fin.cons 1 ms := by
      ext c; cases c using Fin.cases <;> rfl
    rw [hcons1, hcons2, Nat.sub_self, Nat.choose_zero_right, mul_one,
      boundedColorCount_cons, boundedColorCount_cons]
    have hsum1 : ∑ r ∈ Finset.range 1,
        boundedColorCount (t - n₂ - r) ms * (t - n₂).choose r =
        boundedColorCount (t - n₂) ms := by
      simp
    rw [hsum1]
    have hmem : n₂ - 1 ∈ Finset.range n₂ := Finset.mem_range.mpr (Nat.sub_lt (by omega) Nat.one_pos)
    have hsub : t - 1 - (n₂ - 1) = t - n₂ := by omega
    simpa [hsub] using Finset.single_le_sum
      (f := fun r ↦ boundedColorCount (t - 1 - r) ms * (t - 1).choose r)
      (fun _ _ ↦ Nat.zero_le _) hmem
  · rw [ite_eq_right ht]
    exact Nat.zero_le _

private lemma firstEmptyPathCount_zero_le_one_aux {k : ℕ} (n₁ n₂ : ℕ)
    (hn₁ : 0 < n₁) (h₁₂ : n₁ < n₂) (ms : Fin k → ℕ) (t : ℕ) :
    firstEmptyPathCount (Fin.cons n₂ (Fin.cons n₁ ms)) t 0 ≤
      firstEmptyPathCount (Fin.cons n₁ (Fin.cons n₂ ms)) t 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₁.ne'
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h₁₂
  subst hd
  induction m generalizing t with
  | zero => exact firstEmptyPathCount_one_lt_aux (1 + d + 1) (by omega) ms t
  | succ m ih =>
    let a := m + 1
    let b := m + 1 + d + 1
    have hab : a < b := by omega
    have ha_pos : 0 < a := Nat.succ_pos m
    rw [firstEmptyPathCount_def, firstEmptyPathCount_def]
    simp only [Fin.cons_zero]
    by_cases ht : b + 1 ≤ t
    · have ht1 : a + 1 ≤ t := (Nat.add_le_add_right hab.le 1).trans ht
      have htb : b ≤ t - 1 := by omega
      have hta : a ≤ t - 1 := by omega
      rw [ite_eq_left (by omega : (m + 1).succ + d + 1 ≤ t),
        ite_eq_left (by omega : (m + 1).succ ≤ t)]
      have hcons1 : Fin.cons (a + 1) (Fin.cons (b + 1) ms) ∘ Fin.succAbove 0 =
          Fin.cons (b + 1) ms := by
        ext c; cases c using Fin.cases <;> rfl
      have hcons2 : Fin.cons (b + 1) (Fin.cons (a + 1) ms) ∘ Fin.succAbove 0 =
          Fin.cons (a + 1) ms := by
        ext c; cases c using Fin.cases <;> rfl
      rw [show (m + 1).succ = a + 1 from rfl, show a + 1 + d + 1 = b + 1 by omega]
      rw [hcons1, hcons2, Nat.add_sub_cancel, Nat.add_sub_cancel,
        show t - (a + 1) = t - a - 1 by omega, show t - (b + 1) = t - b - 1 by omega,
        boundedColorCount_cons_succ (t - b - 1) a ms,
        boundedColorCount_cons_succ (t - a - 1) b ms, Nat.add_mul, Nat.add_mul]
      refine Nat.add_le_add ?_ ?_
      · have hih := ih (t - 1) (Nat.succ_pos m) (by omega)
        rw [firstEmptyPathCount_def, firstEmptyPathCount_def] at hih
        simp only [Fin.cons_zero] at hih
        rw [ite_eq_left (by omega : m.succ + d + 1 ≤ t - 1),
          ite_eq_left (by omega : m.succ ≤ t - 1)] at hih
        have hcons1' : Fin.cons a (Fin.cons b ms) ∘ Fin.succAbove 0 = Fin.cons b ms := by
          ext c; cases c using Fin.cases <;> rfl
        have hcons2' : Fin.cons b (Fin.cons a ms) ∘ Fin.succAbove 0 = Fin.cons a ms := by
          ext c; cases c using Fin.cases <;> rfl
        rw [show m.succ = a from rfl, show a + d + 1 = b by omega] at hih
        rw [hcons1', hcons2', show t - 1 - b = t - b - 1 by omega,
          show t - 1 - a = t - a - 1 by omega, show t - 1 - 1 = t - 2 by omega] at hih
        have hmul_t : boundedColorCount (t - b - 1) (Fin.cons a ms) *
            ((t - 1) * (t - 2).choose (b - 1)) ≤
            boundedColorCount (t - a - 1) (Fin.cons b ms) *
            ((t - 1) * (t - 2).choose (a - 1)) := by
          simpa [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left (t - 1) hih
        have hch_a : (t - 1) * (t - 2).choose (a - 1) = (t - 1).choose a * a := by
          have ht_eq : t - 2 + 1 = t - 1 := by omega
          have ha_eq : a - 1 + 1 = a := Nat.sub_add_cancel ha_pos
          simpa [ht_eq, ha_eq] using Nat.add_one_mul_choose_eq (t - 2) (a - 1)
        have hch_b : (t - 1) * (t - 2).choose (b - 1) = (t - 1).choose b * b := by
          have ht_eq : t - 2 + 1 = t - 1 := by omega
          have hb_eq : b - 1 + 1 = b := by omega
          simpa [ht_eq, hb_eq] using Nat.add_one_mul_choose_eq (t - 2) (b - 1)
        rw [hch_a, hch_b] at hmul_t
        have hle_a : a * (boundedColorCount (t - b - 1) (Fin.cons a ms) * (t - 1).choose b) ≤
            a * (boundedColorCount (t - a - 1) (Fin.cons b ms) * (t - 1).choose a) := by
          calc
            a * (boundedColorCount (t - b - 1) (Fin.cons a ms) * (t - 1).choose b)
              ≤ b * (boundedColorCount (t - b - 1) (Fin.cons a ms) * (t - 1).choose b) :=
                Nat.mul_le_mul_right _ hab.le
            _ = boundedColorCount (t - b - 1) (Fin.cons a ms) * ((t - 1).choose b * b) := by
                ring
            _ ≤ boundedColorCount (t - a - 1) (Fin.cons b ms) * ((t - 1).choose a * a) := hmul_t
            _ = a * (boundedColorCount (t - a - 1) (Fin.cons b ms) * (t - 1).choose a) := by
                ring
        exact Nat.le_of_mul_le_mul_left hle_a ha_pos
      · rw [Nat.mul_assoc, Nat.mul_assoc, show t - b - 1 - a = t - a - 1 - b by omega,
          (choose_sub_sub_one_mul_choose t a b).symm]
    · rw [ite_eq_right (by omega : ¬((m + 1).succ + d + 1 ≤ t))]
      exact Nat.zero_le _

private lemma firstEmptyPathCount_ge_of_pos_lt {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    {i j : Fin K} (hi_pos : 0 < n₀ i) (hij : n₀ i < n₀ j) (t : ℕ) :
    firstEmptyPathCount n₀ t j ≤ firstEmptyPathCount n₀ t i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hne : i ≠ j := fun h ↦ by rw [h] at hij; exact hij.false
  let σ₁ : Fin (k + 2) ≃ Fin (k + 2) := Equiv.swap (0 : Fin (k + 2)) i
  have hj0 : σ₁.symm j ≠ 0 := by
    intro hz
    have : j = σ₁ 0 := (Equiv.symm_apply_eq σ₁).mp hz
    simp only [σ₁, Equiv.swap_apply_left] at this
    exact hne this.symm
  let σ : Fin (k + 2) ≃ Fin (k + 2) :=
    (Equiv.swap (1 : Fin (k + 2)) (σ₁.symm j)).trans σ₁
  have hσ0 : σ 0 = i := by
    have hswap0 : Equiv.swap (1 : Fin (k + 2)) (σ₁.symm j) 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hj0.symm
    rw [Equiv.trans_apply, hswap0, Equiv.swap_apply_left]
  have hσ1 : σ 1 = j := by
    simp [σ, Equiv.swap_apply_left, σ₁]
  let n' := n₀ ∘ σ
  let ms : Fin k → ℕ := fun c ↦ n' c.succ.succ
  have hn' : n' = Fin.cons (n₀ i) (Fin.cons (n₀ j) ms) := by
    ext c
    cases c using Fin.cases with
    | zero => simp [n', hσ0]
    | succ c =>
      cases c using Fin.cases with
      | zero => simp [n', hσ1]
      | succ c => rfl
  have hn'_swap : n' ∘ Equiv.swap (0 : Fin (k + 2)) 1 =
      Fin.cons (n₀ j) (Fin.cons (n₀ i) ms) := by
    ext c
    cases c using Fin.cases with
    | zero => simp [hn']
    | succ c =>
      cases c using Fin.cases with
      | zero => simp [hn']
      | succ c =>
        have hc0 : c.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have hc1 : c.succ.succ ≠ (1 : Fin (k + 2)) := by
          intro h
          exact Fin.succ_ne_zero c (Fin.succ_injective _ h)
        simp [hn', Equiv.swap_apply_of_ne_of_ne hc0 hc1]
  have hi_eq : firstEmptyPathCount n₀ t i =
      firstEmptyPathCount (Fin.cons (n₀ i) (Fin.cons (n₀ j) ms)) t 0 := by
    rw [← hn', ← hσ0, ← firstEmptyPathCount_comp_equiv]
  have hj_eq : firstEmptyPathCount n₀ t j =
      firstEmptyPathCount (Fin.cons (n₀ j) (Fin.cons (n₀ i) ms)) t 0 := by
    rw [← hn'_swap, firstEmptyPathCount_comp_equiv]
    simp only [Equiv.swap_apply_left]
    rw [← hσ1, ← firstEmptyPathCount_comp_equiv]
  rw [hi_eq, hj_eq]
  exact firstEmptyPathCount_zero_le_one_aux (n₀ i) (n₀ j) hi_pos hij ms t

/-- Path-count monotonicity for `n₀ i = 1 < n₀ j` (`\label{lemma:1vn2}` combinatorial form). -/
theorem firstEmptyPathCount_ge_of_one_lt {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    {i j : Fin K} (hi : n₀ i = 1) (hj : 1 < n₀ j) (t : ℕ) :
    firstEmptyPathCount n₀ t j ≤ firstEmptyPathCount n₀ t i :=
  firstEmptyPathCount_ge_of_pos_lt hK (hi ▸ Nat.one_pos) (hi ▸ hj) t

/-- Path-count monotonicity for general `n₀ i < n₀ j` (`\label{lemma:n1vn2}` combinatorial form). -/
theorem firstEmptyPathCount_ge_of_lt {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {i j : Fin K} (hij : n₀ i < n₀ j) (t : ℕ) :
    firstEmptyPathCount n₀ t j ≤ firstEmptyPathCount n₀ t i :=
  firstEmptyPathCount_ge_of_pos_lt hK (hpos i) hij t

/-- Joint probability comparison at time `t` when `n₀ i = 1 < n₀ j` (`\label{lemma:1vn2}`,
joint form, generalized from `2 < K` to `1 < K`). -/
theorem prob_firstEmptyType_and_firstEmptyTime_eq_ge_of_one_lt {K : ℕ} (hK : 1 < K)
    {n₀ : Fin K → ℕ} (hpos : ∀ c, 0 < n₀ c) {i j : Fin K} (hi : n₀ i = 1)
    (hj : 1 < n₀ j) (t : ℕ) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = j ∧ firstEmptyTime ω = t} ≤
      (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} := by
  rw [assortmentLaw_real_firstEmptyType_and_firstEmptyTime hK hpos t j,
    assortmentLaw_real_firstEmptyType_and_firstEmptyTime hK hpos t i]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) t)
  exact_mod_cast firstEmptyPathCount_ge_of_one_lt hK hi hj t

/-- Conditional probability comparison given `firstEmptyTime = t` when `n₀ i = 1 < n₀ j`
(`\label{lemma:1vn2}`, generalized from `2 < K` to `1 < K`). -/
theorem prob_firstEmptyType_cond_ge_of_one_lt {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {i j : Fin K} (hi : n₀ i = 1) (hj : 1 < n₀ j) (t : ℕ) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = j ∧ firstEmptyTime ω = t} /
      (assortmentLaw n₀).real {ω | firstEmptyTime ω = t} ≤
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} /
      (assortmentLaw n₀).real {ω | firstEmptyTime ω = t} :=
  div_le_div_of_nonneg_right
    (prob_firstEmptyType_and_firstEmptyTime_eq_ge_of_one_lt hK hpos hi hj t)
    measureReal_nonneg

/-- Joint probability comparison at time `t` when `n₀ i < n₀ j` (`\label{lemma:n1vn2}`,
joint form). -/
theorem prob_firstEmptyType_and_firstEmptyTime_eq_ge {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {i j : Fin K} (hij : n₀ i < n₀ j) (t : ℕ) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = j ∧ firstEmptyTime ω = t} ≤
      (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} := by
  rw [assortmentLaw_real_firstEmptyType_and_firstEmptyTime hK hpos t j,
    assortmentLaw_real_firstEmptyType_and_firstEmptyTime hK hpos t i]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) t)
  exact_mod_cast firstEmptyPathCount_ge_of_lt hK hpos hij t

/-- Conditional probability comparison given `firstEmptyTime = t` when `n₀ i < n₀ j`
(`\label{lemma:n1vn2}`). -/
theorem prob_firstEmptyType_cond_ge_of_lt {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {i j : Fin K} (hij : n₀ i < n₀ j) (t : ℕ) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = j ∧ firstEmptyTime ω = t} /
      (assortmentLaw n₀).real {ω | firstEmptyTime ω = t} ≤
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = t} /
      (assortmentLaw n₀).real {ω | firstEmptyTime ω = t} :=
  div_le_div_of_nonneg_right
    (prob_firstEmptyType_and_firstEmptyTime_eq_ge hK hpos hij t)
    measureReal_nonneg

private lemma assortmentLaw_real_firstEmptyType_and_firstEmptyTime_le {K : ℕ} (hK : 1 < K)
    (n₀ : Fin K → ℕ) (i : Fin K) (t : ℕ) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω ≤ t} =
      ∑ s ∈ Finset.range (t + 1), (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = s} := by
  have hunion : {ω : ℕ → Fin K → ℕ |
      firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω ≤ t} =
      ⋃ s ∈ Finset.range (t + 1),
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = s} := by
    ext ω
    simp
  have hmeas : ∀ s : ℕ, MeasurableSet
      {ω : ℕ → Fin K → ℕ | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧
        firstEmptyTime ω = s} := fun s ↦
    ((measurable_firstEmptyType (Nat.zero_lt_of_lt hK)) (measurableSet_singleton i)).inter
      (measurable_firstEmptyTime (measurableSet_singleton s))
  have hdisj : (Finset.range (t + 1) : Set ℕ).PairwiseDisjoint
      (fun s : ℕ ↦ {ω : ℕ → Fin K → ℕ |
        firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω = s}) :=
    fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun ω ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hne (h₁.symm.trans h₂)
  rw [hunion, measureReal_biUnion_finset hdisj (fun s _ ↦ hmeas s) (fun s _ ↦ measure_ne_top _ _)]

/-- Cumulative first-emptying probability comparison through time `t`
(`\label{lemma:prob-inequality}`): when `n₀ i < n₀ j`, type `i` is at least as likely as type `j`
to empty first within `t` steps. -/
theorem prob_firstEmptyType_and_firstEmptyTime_le_ge {K : ℕ} (hK : 1 < K) {n₀ : Fin K → ℕ}
    (hpos : ∀ c, 0 < n₀ c) {i j : Fin K} (hij : n₀ i < n₀ j) (t : ℕ) :
    (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = j ∧ firstEmptyTime ω ≤ t} ≤
      (assortmentLaw n₀).real
        {ω | firstEmptyType (Nat.zero_lt_of_lt hK) ω = i ∧ firstEmptyTime ω ≤ t} := by
  rw [assortmentLaw_real_firstEmptyType_and_firstEmptyTime_le hK n₀ j t,
    assortmentLaw_real_firstEmptyType_and_firstEmptyTime_le hK n₀ i t]
  exact Finset.sum_le_sum fun s _ ↦ prob_firstEmptyType_and_firstEmptyTime_eq_ge hK hpos hij s

end Papers.arxiv_2403_03330

end
