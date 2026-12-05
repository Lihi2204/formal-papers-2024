module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "On cover-free
   families of finite vector spaces", arXiv:2407.20614, https://arxiv.org/abs/2407.20614, DOI:
   https://doi.org/10.1016/j.jcta.2025.106131. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20614.AuxSubspaces

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Weight Function Bounds and the Even-Rank Cover-Free Upper Bound

This module completes Subsection 3.1 (Lemma 3.6 and the Theorem 1.2(i) upper bound) and Lemma
3.7(i)–(ii) of *On cover-free families of finite vector spaces* (`arXiv:2407.20614`), proving
$|\mathcal{F}| \le \binom{n - 1}{t}_q / \binom{2t - 1}{t}_q$ for every $(2t)$-uniform
cover-free family $\mathcal{F} \subseteq \left[V \atop 2t\right]$ when $\dim_F V \ge 2t + 1$.

## Main declarations

- `coverFreeWeight`, `coverFreeWeight_def`, `coverFreeWeight_of_notMem`, `coverFreeWeight_nonneg`,
  `sum_coverFreeWeight_eq_one_of_card_eq_one`, `sum_coverFreeWeight_eq_of_one_lt_card_le`,
  `sum_coverFreeWeight_ge`, `sum_coverFreeWeight_eq_iff`, `sum_coverFreeWeight_col_le_one`,
  `sum_coverFreeWeight_row_ge`, `sum_coverFreeWeight_row_eq_iff`: multiplicity-averaged weight
  $\omega_{(F_0, T)}$ and row/column inequalities.
- `card_mul_qBinom_le_of_even_isSubspaceCoverFree`,
  `card_cast_real_le_div_of_even_isSubspaceCoverFree`,
  `extremal_private_and_containingSubfamily_of_card_mul_eq`,
  `exists_extremal_even_isSubspaceCoverFree_fin_three_zmod_two`: main even-rank upper bound,
  extremal rigidity, and concrete $\mathbb{F}_2$ witness.

## Source correspondence

- `main.tex`: Subsection 3.1 weight definition and Lemma 3.6
  (`\label{4}`, `lines 666–758`), Theorem 1.2(i) inequality (`\label{vsc}`,
  `lines 764–802`), and Lemma 3.7 (`\label{l1}`, `lines 814–847`).

## Formalization Notes

1. **Third branch of $\omega_{(F, T)}(A)$ (`main.tex` line 695) — missing multiplicity-averaging
   factor $|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}| / |\mathcal{F}_T|$**:
   Line 695 sets $\omega_{(F, T)}(A) = \bigl(q^{t(t - 1)}\binom{t + 1}{1}_q t_0\bigr)^{-1}$
   independently of $F \in \mathcal{F}_T$; summing over $F \in \mathcal{F}_T$ in `\eqref{eq11}`
   (`line 767`) then multiplies by $|\mathcal{F}_T|$ rather than by the incidence multiplicity
   $|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}|$, exceeding $1$ when a single fiber is
   large (and `\eqref{11}` on `line 717` leaves $A$ unbound). Scaling the third branch at $A \ne T$
   by $|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}| / |\mathcal{F}_T|$
   (`coverFreeWeight`) makes the Lemma 3.6 double count exact, preserves Lemma 3.6 verbatim for each
   $F_0 \in \mathcal{F}_T$, and cancels $|\mathcal{F}_T|$ in `\eqref{eq11}`.
-/

@[expose] public section

namespace Papers.arxiv_2407_20614
open Submodule Real

private lemma two_le_card_ring (F : Type*) [DivisionRing F] [Finite F] : 2 ≤ Nat.card F := by
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma one_le_card_ring (F : Type*) [DivisionRing F] [Finite F] : 1 ≤ Nat.card F :=
  Nat.le_of_lt (two_le_card_ring F)

private lemma qBinom_one_right_eq_div {q : ℝ} (hq : 1 < q) (m : ℕ) :
    qBinom q m 1 = (q ^ m - 1) / (q - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq.ne')]; simpa using qBinom_mul_pow_sub_one_ring q m 0

section VectorSpace

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-! ### 1. Weight Function $\omega_{(F_0, T)}$ and Row Lower Bounds -/

/-- Nonnegative weight $\omega_{(F_0, T)}(A)$ on $t$-dimensional subspaces $A$ associated with
$(F_0, T)$ and $\mathcal{F}$, with the third branch normalized by the multiplicity ratio
$|\{F' \in \mathcal{F}_T : A \in \mathcal{A}(F', T)\}| / |\mathcal{F}_T|$. -/
noncomputable def coverFreeWeight (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ T A : Submodule F V) : ℝ :=
  if F₀ ∈ containingSubfamily ℱ T then
    if (containingSubfamily ℱ T).card = 1 then
      if A = T then 1 else 0
    else if ((containingSubfamily ℱ T).card : ℝ) ≤
        ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) then
      if A = T then
        ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)
      else 0
    else
      if A = T then ((containingSubfamily ℱ T).card : ℝ)⁻¹
      else
        ((((containingSubfamily ℱ T).finite_toSet.sep
            (fun F' ↦ A ∈ auxSubspaces ℱ t F' T)).toFinset.card : ℕ) : ℝ) /
          (((containingSubfamily ℱ T).card : ℝ) * (Nat.card F : ℝ) ^ (t * (t - 1)) *
            (qBinom (Nat.card F) (t + 1) 1 : ℝ) *
            auxDegreeBound (Nat.card F) (Module.finrank F V) t)
  else 0

/-- Definitional unfolding of `coverFreeWeight`. -/
theorem coverFreeWeight_def (ℱ : Finset (Submodule F V)) (t : ℕ) (F₀ T A : Submodule F V) :
    coverFreeWeight ℱ t F₀ T A =
      if F₀ ∈ containingSubfamily ℱ T then
        if (containingSubfamily ℱ T).card = 1 then if A = T then 1 else 0
        else if ((containingSubfamily ℱ T).card : ℝ) ≤
            ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) then
          if A = T then
            ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)
          else 0
        else if A = T then ((containingSubfamily ℱ T).card : ℝ)⁻¹
        else
          ((((containingSubfamily ℱ T).finite_toSet.sep
              (fun F' ↦ A ∈ auxSubspaces ℱ t F' T)).toFinset.card : ℕ) : ℝ) /
            (((containingSubfamily ℱ T).card : ℝ) * (Nat.card F : ℝ) ^ (t * (t - 1)) *
              (qBinom (Nat.card F) (t + 1) 1 : ℝ) *
              auxDegreeBound (Nat.card F) (Module.finrank F V) t)
      else 0 := rfl

/-- Outside $F_0 \in \mathcal{F}_T$, `coverFreeWeight ℱ t F₀ T A` vanishes. -/
theorem coverFreeWeight_of_notMem {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T A : Submodule F V} (hF₀ : F₀ ∉ containingSubfamily ℱ T) :
    coverFreeWeight ℱ t F₀ T A = 0 := by simp [coverFreeWeight_def, hF₀]

private lemma coverFreeWeight_of_card_eq_one {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T : Submodule F V} (hF₀ : F₀ ∈ containingSubfamily ℱ T)
    (hd1 : (containingSubfamily ℱ T).card = 1) (A : Submodule F V) :
    coverFreeWeight ℱ t F₀ T A = if A = T then 1 else 0 := by
  simp only [coverFreeWeight_def, hF₀, hd1, ↓reduceIte]

private lemma coverFreeWeight_of_ne_one_of_le {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T : Submodule F V} (hF₀ : F₀ ∈ containingSubfamily ℱ T)
    (hd1 : (containingSubfamily ℱ T).card ≠ 1)
    (hle : ((containingSubfamily ℱ T).card : ℝ) ≤
      ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1))
    (A : Submodule F V) :
    coverFreeWeight ℱ t F₀ T A =
      if A = T then ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)
      else 0 := by
  simp only [coverFreeWeight_def, hF₀, hd1, hle, ↓reduceIte]

private lemma coverFreeWeight_of_ne_one_of_not_le {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T : Submodule F V} (hF₀ : F₀ ∈ containingSubfamily ℱ T)
    (hd1 : (containingSubfamily ℱ T).card ≠ 1)
    (hnot_le : ¬ ((containingSubfamily ℱ T).card : ℝ) ≤
      ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1))
    (A : Submodule F V) :
    coverFreeWeight ℱ t F₀ T A =
      if A = T then ((containingSubfamily ℱ T).card : ℝ)⁻¹
      else
        ((((containingSubfamily ℱ T).finite_toSet.sep
            (fun F' ↦ A ∈ auxSubspaces ℱ t F' T)).toFinset.card : ℕ) : ℝ) /
          (((containingSubfamily ℱ T).card : ℝ) * (Nat.card F : ℝ) ^ (t * (t - 1)) *
            (qBinom (Nat.card F) (t + 1) 1 : ℝ) *
            auxDegreeBound (Nat.card F) (Module.finrank F V) t) := by
  simp only [coverFreeWeight_def, hF₀, hd1, hnot_le, ↓reduceIte]

/-- `coverFreeWeight` is nonnegative for all arguments. -/
theorem coverFreeWeight_nonneg (ℱ : Finset (Submodule F V)) (t : ℕ)
    (F₀ T A : Submodule F V) : 0 ≤ coverFreeWeight ℱ t F₀ T A := by
  rw [coverFreeWeight_def]
  have hq1 : (1 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast one_le_card_ring F
  have hq0 : (0 : ℝ) ≤ (Nat.card F : ℝ) := zero_le_one.trans hq1
  have ht0 : 0 ≤ auxDegreeBound (Nat.card F) (Module.finrank F V) t := by
    rw [auxDegreeBound_def, le_min_iff]
    exact ⟨qBinom_nonneg hq0 _ _, mul_nonneg (zpow_nonneg hq0 _) (qBinom_nonneg hq0 _ _)⟩
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hq1)) (sub_nonneg.mpr (one_le_pow₀ hq1))
  · norm_num
  · positivity
  · exact div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
        (qBinom_nonneg hq0 _ _)) ht0)
  · norm_num

/-- When $T \in \mathrm{grassmannian}\ F\ V\ t$, $F_0 \in \mathcal{F}_T$, and
$|\mathcal{F}_T| = 1$, the row sum of `coverFreeWeight ℱ t F₀ T` over
`grassmannian F V t` equals $1$. -/
theorem sum_coverFreeWeight_eq_one_of_card_eq_one {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T : Submodule F V} (hT : T ∈ grassmannian F V t)
    (hF₀ : F₀ ∈ containingSubfamily ℱ T) (hcard : (containingSubfamily ℱ T).card = 1) :
    ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A = 1 := by
  simp [coverFreeWeight_of_card_eq_one hF₀ hcard, hT]

/-- When $T \in \mathrm{grassmannian}\ F\ V\ t$, $F_0 \in \mathcal{F}_T$, and
$1 < |\mathcal{F}_T| \le (q^{n - t} - 1) / (q^t - 1)$, the row sum of
`coverFreeWeight ℱ t F₀ T` over `grassmannian F V t` equals $(q^t - 1) / (q^{n - t} - 1)$. -/
theorem sum_coverFreeWeight_eq_of_one_lt_card_le {ℱ : Finset (Submodule F V)} {t : ℕ}
    {F₀ T : Submodule F V} (hT : T ∈ grassmannian F V t)
    (hF₀ : F₀ ∈ containingSubfamily ℱ T) (hgt : 1 < (containingSubfamily ℱ T).card)
    (hle : ((containingSubfamily ℱ T).card : ℝ) ≤
      ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1)) :
    ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
      ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) := by
  simp [coverFreeWeight_of_ne_one_of_le hF₀ (by omega) hle, hT]

/-- At rank $t = 1$, for any $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ 2$ and line
$T \in \mathrm{grassmannian}\ F\ V\ 1$, $|\mathcal{F}_T| \le (q^{n - 1} - 1) / (q - 1)$. -/
theorem card_containingSubfamily_le_of_subset_grassmannian_two
    {ℱ : Finset (Submodule F V)} (hℱ_unif : ℱ ⊆ grassmannian F V 2)
    {T : Submodule F V} (hT : T ∈ grassmannian F V 1) :
    ((containingSubfamily ℱ T).card : ℝ) ≤
      ((Nat.card F : ℝ) ^ (Module.finrank F V - 1) - 1) / ((Nat.card F : ℝ) ^ 1 - 1) := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast two_le_card_ring F
  have hTdim : Module.finrank F T = 1 := mem_grassmannian_iff.mp hT
  have hsub : containingSubfamily ℱ T ⊆ containingSubspaces T 2 := fun F₀ hF₀ ↦ by
    rcases mem_containingSubfamily_iff.mp hF₀ with ⟨hF₀ℱ, hTF₀⟩
    exact mem_containingSubspaces_iff.mpr ⟨hTF₀, mem_grassmannian_iff.mp (hℱ_unif hF₀ℱ)⟩
  have hcard : (containingSubfamily ℱ T).card ≤ qBinom (Nat.card F) (Module.finrank F V - 1) 1 := by
    have h := Finset.card_le_card hsub
    rwa [card_containingSubspaces (by omega : Module.finrank F T ≤ 2), hTdim] at h
  rw [pow_one, ← qBinom_one_right_eq_div hq1, ← qBinom_natCast]
  exact_mod_cast hcard

private lemma sum_coverFreeWeight_gt_of_lt_card {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    {F₀ T : Submodule F V} (hT : T ∈ grassmannian F V t) (hF₀ : F₀ ∈ containingSubfamily ℱ T)
    (hd_gt : ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) <
      ((containingSubfamily ℱ T).card : ℝ)) :
    ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) <
      ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [Nat.mul_one] at hℱ_unif
    exact absurd hd_gt (not_lt_of_ge (card_containingSubfamily_le_of_subset_grassmannian_two
      hℱ_unif hT))
  · classical
    let q := Nat.card F
    let n := Module.finrank F V
    let d := (containingSubfamily ℱ T).card
    have hq2 : 2 ≤ q := two_le_card_ring F
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
    have hqt_pos : (0 : ℝ) < (q : ℝ) ^ t - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
    have hqnt_gt : (q : ℝ) ^ t - 1 < (q : ℝ) ^ (n - t) - 1 :=
      sub_lt_sub_right (pow_lt_pow_right₀ hq1 (by omega : t < n - t)) 1
    have hd_gt1_real : (1 : ℝ) < (d : ℝ) := ((one_lt_div hqt_pos).mpr hqnt_gt).trans hd_gt
    have hd_ne1 : d ≠ 1 := fun h1 ↦ by rw [h1, Nat.cast_one] at hd_gt1_real; linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1_real
    let mult : Submodule F V → ℕ := fun A ↦
      ((containingSubfamily ℱ T).finite_toSet.sep
        (fun F' ↦ A ∈ auxSubspaces ℱ t F' T)).toFinset.card
    let D : ℝ := (d : ℝ) * (q : ℝ) ^ (t * (t - 1)) * (qBinom q (t + 1) 1 : ℝ) *
      auxDegreeBound q n t
    have hmultT : mult T = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro F' hF'
      simp only [Set.Finite.mem_toFinset, Finset.mem_coe, Set.mem_ofPred_eq] at hF'
      exact ne_of_mem_auxSubspaces ht hF'.2 rfl
    have hsum_split : ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
        (d : ℝ)⁻¹ + (∑ A ∈ grassmannian F V t, (mult A : ℝ)) / D := by
      have hite : ∀ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
          (if A = T then (d : ℝ)⁻¹ else 0) + (mult A : ℝ) / D := fun A _ ↦ by
        rw [coverFreeWeight_of_ne_one_of_not_le hF₀ hd_ne1 (not_le.mpr hd_gt)]
        rcases eq_or_ne A T with hAT | hAT
        · simp only [hAT, ↓reduceIte, hmultT, Nat.cast_zero, zero_div, add_zero]; rfl
        · simp only [hAT, ↓reduceIte, zero_add]; rfl
      rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib, ← Finset.sum_div]; simp [hT]
    have hmult_sum : ∑ A ∈ grassmannian F V t, mult A =
        ∑ F' ∈ containingSubfamily ℱ T, (auxSubspaces ℱ t F' T).card := by
      have hL : ∀ A ∈ grassmannian F V t, mult A = ∑ F' ∈ containingSubfamily ℱ T,
          if A ∈ auxSubspaces ℱ t F' T then 1 else 0 := fun A _ ↦ by
        rw [← Finset.card_filter]; exact congrArg Finset.card (by ext F'; simp)
      have hR : ∀ F' ∈ containingSubfamily ℱ T, (auxSubspaces ℱ t F' T).card =
          ∑ A ∈ grassmannian F V t, if A ∈ auxSubspaces ℱ t F' T then 1 else 0 := fun F' _ ↦ by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (auxSubspaces_subset_grassmannian ℱ t F' T)]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
    have hmult_sum_real : ∑ A ∈ grassmannian F V t, (mult A : ℝ) =
        ∑ F' ∈ containingSubfamily ℱ T, ((auxSubspaces ℱ t F' T).card : ℝ) := by
      exact_mod_cast hmult_sum
    have ht0_pos : 0 < auxDegreeBound q n t := auxDegreeBound_pos (by omega) ht
    have hqtp1_pos : 0 < (qBinom q (t + 1) 1 : ℝ) := qBinom_pos (by linarith) (by omega)
    have hpow_pos : 0 < (q : ℝ) ^ (t * (t - 1)) := pow_pos (by linarith) _
    have hD_pos : 0 < D := mul_pos (mul_pos (mul_pos hd_pos hpow_pos) hqtp1_pos) ht0_pos
    have hdiff_pos : 0 < (qBinom q t 1 : ℝ) * (d : ℝ) - (qBinom q (n - t) 1 : ℝ) := by
      rw [qBinom_one_right_eq_div hq1, qBinom_one_right_eq_div hq1, div_mul_eq_mul_div,
        ← sub_div, div_pos_iff_of_pos_right (sub_pos.mpr hq1)]
      linarith [(div_lt_iff₀ hqt_pos).mp hd_gt]
    have hexp_split : (q : ℝ) ^ (t ^ 2 + 1) = (q : ℝ) ^ (t * (t - 1)) * (q : ℝ) ^ (t + 1) := by
      rw [← pow_add]; congr 1; zify [ht]; ring
    have hstep1 : ((qBinom q t 1 : ℝ) * (d : ℝ) - (qBinom q (n - t) 1 : ℝ)) /
        ((d : ℝ) * (qBinom q (t + 1) 1 : ℝ)) < (∑ A ∈ grassmannian F V t, (mult A : ℝ)) / D := by
      have ht0_lt := auxDegreeBound_lt_pow_mul_qBinom hq2 ht2 hn
      have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht0_lt hpow_pos) hdiff_pos
      have hstrict : auxDegreeBound q n t * (q : ℝ) ^ (t * (t - 1)) *
          ((qBinom q t 1 : ℝ) * (d : ℝ) - (qBinom q (n - t) 1 : ℝ)) <
        (q : ℝ) ^ (t ^ 2 + 1) * (qBinom q (n - 2 * t) 1 : ℝ) *
          ((qBinom q t 1 : ℝ) * (d : ℝ) - (qBinom q (n - t) 1 : ℝ)) := by rw [hexp_split]; linarith
      have hlt_sum := hstrict.trans_le
        (hmult_sum_real.symm ▸ le_sum_card_auxSubspaces ht2 (by omega) hℱ_unif hT)
      rw [div_lt_div_iff₀ (mul_pos hd_pos hqtp1_pos) hD_pos]
      dsimp only [D]; nlinarith [mul_pos hd_pos hqtp1_pos, hlt_sum]
    have hstep2 : ((q : ℝ) ^ t - 1) / ((q : ℝ) ^ (n - t) - 1) - (d : ℝ)⁻¹ ≤
        ((qBinom q t 1 : ℝ) * (d : ℝ) - (qBinom q (n - t) 1 : ℝ)) /
          ((d : ℝ) * (qBinom q (t + 1) 1 : ℝ)) := by
      have hqm1_ne : (q : ℝ) - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
      have hsimp : ((qBinom q t 1 : ℝ) * (d : ℝ) - (qBinom q (n - t) 1 : ℝ)) /
          ((d : ℝ) * (qBinom q (t + 1) 1 : ℝ)) =
        (((q : ℝ) ^ t - 1) * (d : ℝ) - ((q : ℝ) ^ (n - t) - 1)) /
          ((d : ℝ) * ((q : ℝ) ^ (t + 1) - 1)) := by
        rw [qBinom_one_right_eq_div hq1, qBinom_one_right_eq_div hq1, qBinom_one_right_eq_div hq1]
        field_simp [hqm1_ne]
      have hnum_pos : 0 ≤ ((q : ℝ) ^ t - 1) * (d : ℝ) - ((q : ℝ) ^ (n - t) - 1) := by
        linarith [(div_lt_iff₀ hqt_pos).mp hd_gt]
      have hden_le : (d : ℝ) * ((q : ℝ) ^ (t + 1) - 1) ≤ (d : ℝ) * ((q : ℝ) ^ (n - t) - 1) :=
        mul_le_mul_of_nonneg_left
          (sub_le_sub_right (pow_le_pow_right₀ hq1.le (by omega : t + 1 ≤ n - t)) 1) hd_pos.le
      have hden_pos : 0 < (d : ℝ) * ((q : ℝ) ^ (t + 1) - 1) :=
        mul_pos hd_pos (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))
      have hid : ((q : ℝ) ^ t - 1) / ((q : ℝ) ^ (n - t) - 1) - (d : ℝ)⁻¹ =
          (((q : ℝ) ^ t - 1) * (d : ℝ) - ((q : ℝ) ^ (n - t) - 1)) /
            ((d : ℝ) * ((q : ℝ) ^ (n - t) - 1)) := by
        field_simp [hd_pos.ne', (hqt_pos.trans hqnt_gt).ne']
      rw [hsimp, hid]; exact div_le_div_of_nonneg_left hnum_pos hden_pos hden_le
    rw [hsum_split]; linarith

/-- Row lower bound for `coverFreeWeight`: for $t \ge 1$, $2t + 1 \le \dim_F V$,
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$,
$T \in \mathrm{grassmannian}\ F\ V\ t$, and $F_0 \in \mathcal{F}_T$,
$$\frac{q^t - 1}{q^{n - t} - 1} \le \sum_{A \in \mathrm{grassmannian}\ F\ V\ t}
\omega_{(F_0, T)}(A).$$ -/
theorem sum_coverFreeWeight_ge {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    {F₀ T : Submodule F V} (hT : T ∈ grassmannian F V t) (hF₀ : F₀ ∈ containingSubfamily ℱ T) :
    ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) ≤
      ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A := by
  let q := Nat.card F
  let n := Module.finrank F V
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast two_le_card_ring F
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨F₀, hF₀⟩)) with hd1 | hd_gt1
  · rw [sum_coverFreeWeight_eq_one_of_card_eq_one hT hF₀ hd1.symm,
      div_le_one (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))]
    exact sub_le_sub_right (pow_le_pow_right₀ hq1.le (by omega : t ≤ n - t)) 1
  · rcases le_or_gt ((containingSubfamily ℱ T).card : ℝ)
        (((q : ℝ) ^ (n - t) - 1) / ((q : ℝ) ^ t - 1)) with hd_le | hd_gt
    · rw [sum_coverFreeWeight_eq_of_one_lt_card_le hT hF₀ hd_gt1 hd_le]
    · exact (sum_coverFreeWeight_gt_of_lt_card ht hn hℱ_unif hT hF₀ hd_gt).le

/-- Exact equality characterization for `sum_coverFreeWeight_ge`: for $t \ge 1$,
$2t + 1 \le \dim_F V$, $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$,
$T \in \mathrm{grassmannian}\ F\ V\ t$, and $F_0 \in \mathcal{F}_T$, the row sum equals
$(q^t - 1) / (q^{n - t} - 1)$ iff $1 < |\mathcal{F}_T| \le (q^{n - t} - 1) / (q^t - 1)$. -/
theorem sum_coverFreeWeight_eq_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t))
    {F₀ T : Submodule F V} (hT : T ∈ grassmannian F V t) (hF₀ : F₀ ∈ containingSubfamily ℱ T) :
    ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
        ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) ↔
      1 < (containingSubfamily ℱ T).card ∧
        ((containingSubfamily ℱ T).card : ℝ) ≤
          ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) := by
  let q := Nat.card F
  let n := Module.finrank F V
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast two_le_card_ring F
  refine ⟨fun hEq ↦ ?_, fun ⟨hd_gt1, hd_le⟩ ↦
    sum_coverFreeWeight_eq_of_one_lt_card_le hT hF₀ hd_gt1 hd_le⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨F₀, hF₀⟩)) with hd1 | hd_gt1
  · rw [sum_coverFreeWeight_eq_one_of_card_eq_one hT hF₀ hd1.symm] at hEq
    have hlt : ((q : ℝ) ^ t - 1) / ((q : ℝ) ^ (n - t) - 1) < 1 :=
      (div_lt_one (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))).mpr
        (sub_lt_sub_right (pow_lt_pow_right₀ hq1 (by omega : t < n - t)) 1)
    linarith
  · refine ⟨hd_gt1, ?_⟩
    by_contra! hd_gt
    linarith [sum_coverFreeWeight_gt_of_lt_card ht hn hℱ_unif hT hF₀ hd_gt]

/-! ### 2. Column Bound, Block Row Bound, Even-Rank Upper Bound, and Extremal Rigidity -/

private lemma sum_grassmannian_sum_containingSubfamily_eq (ℱ : Finset (Submodule F V)) (t : ℕ)
    (g : Submodule F V → Submodule F V → ℝ) :
    ∑ T ∈ grassmannian F V t, ∑ F₀ ∈ containingSubfamily ℱ T, g F₀ T =
      ∑ F₀ ∈ ℱ, ∑ T ∈ grassmannianLe F₀ t, g F₀ T := by
  classical
  have hL : ∀ T ∈ grassmannian F V t,
      ∑ F₀ ∈ containingSubfamily ℱ T, g F₀ T = ∑ F₀ ∈ ℱ, if T ≤ F₀ then g F₀ T else 0 :=
    fun T _ ↦ by rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) (fun _ _ ↦ rfl)
  have hR : ∀ F₀ ∈ ℱ, ∑ T ∈ grassmannianLe F₀ t, g F₀ T =
      ∑ T ∈ grassmannian F V t, if T ≤ F₀ then g F₀ T else 0 := fun F₀ _ ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp [and_comm]) (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]

private lemma triple_sum_coverFreeWeight_eq (ℱ : Finset (Submodule F V)) (t : ℕ) :
    ∑ F₀ ∈ ℱ, ∑ T ∈ grassmannianLe F₀ t, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
      ∑ A ∈ grassmannian F V t, ∑ T ∈ grassmannian F V t,
        ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A := calc
  ∑ F₀ ∈ ℱ, ∑ T ∈ grassmannianLe F₀ t, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A
      = ∑ T ∈ grassmannian F V t, ∑ F₀ ∈ containingSubfamily ℱ T,
          ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A :=
        (sum_grassmannian_sum_containingSubfamily_eq ℱ t _).symm
  _ = ∑ T ∈ grassmannian F V t, ∑ A ∈ grassmannian F V t,
        ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  _ = ∑ A ∈ grassmannian F V t, ∑ T ∈ grassmannian F V t,
        ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A := Finset.sum_comm

/-- Column upper bound for `coverFreeWeight`: for $t \ge 1$,
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$ cover-free, and
$A \in \mathrm{grassmannian}\ F\ V\ t$,
$\sum_{T \in \mathrm{grassmannian}\ F\ V\ t} \sum_{F_0 \in \mathcal{F}_T} \omega_{(F_0, T)}(A)
\le 1$. -/
theorem sum_coverFreeWeight_col_le_one {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {A : Submodule F V} (hA : A ∈ grassmannian F V t) :
    ∑ T ∈ grassmannian F V t, ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A ≤ 1 := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast two_le_card_ring F
  rcases (containingSubfamily ℱ A).eq_empty_or_nonempty with hA_emp | ⟨F_A, hF_A⟩
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · rw [Nat.mul_one] at hℱ_unif
      have hzero : ∀ T ∈ grassmannian F V 1,
          ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ 1 F₀ T A = 0 := fun T hT ↦ by
        rcases eq_or_ne A T with rfl | hAT
        · simp [hA_emp]
        · refine Finset.sum_eq_zero fun F₀ hF₀ ↦ ?_
          by_cases hd1 : (containingSubfamily ℱ T).card = 1
          · simp [coverFreeWeight_of_card_eq_one hF₀ hd1, hAT]
          · simp [coverFreeWeight_of_ne_one_of_le hF₀ hd1
              (card_containingSubfamily_le_of_subset_grassmannian_two hℱ_unif hT), hAT]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; norm_num
    · let mult : Submodule F V → ℕ := fun T ↦
        ((containingSubfamily ℱ T).finite_toSet.sep
          (fun F' ↦ A ∈ auxSubspaces ℱ t F' T)).toFinset.card
      let B : ℝ := auxDegreeBound q n t * (q : ℝ) ^ (t * (t - 1)) * (qBinom q (t + 1) 1 : ℝ)
      have hB_pos : 0 < B := mul_pos
        (mul_pos (auxDegreeBound_pos (one_le_card_ring F) ht) (pow_pos (zero_lt_one.trans hq1) _))
        (qBinom_pos (zero_lt_one.trans hq1).le (by omega))
      have hinner_le : ∀ T ∈ grassmannian F V t,
          ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A ≤ (mult T : ℝ) / B := by
        intro T _; rcases eq_or_ne A T with rfl | hAT
        · rw [hA_emp, Finset.sum_empty]; exact div_nonneg (Nat.cast_nonneg _) hB_pos.le
        · rcases (containingSubfamily ℱ T).eq_empty_or_nonempty with hT_emp | ⟨F_T, hF_T⟩
          · rw [hT_emp, Finset.sum_empty]; exact div_nonneg (Nat.cast_nonneg _) hB_pos.le
          · let d := (containingSubfamily ℱ T).card
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨F_T, hF_T⟩)
            by_cases hd1 : d = 1
            · rw [Finset.sum_eq_zero fun F₀ hF₀ ↦ by
                simp [coverFreeWeight_of_card_eq_one hF₀ hd1, hAT]]
              exact div_nonneg (Nat.cast_nonneg _) hB_pos.le
            · by_cases hd_le : (d : ℝ) ≤ ((q : ℝ) ^ (n - t) - 1) / ((q : ℝ) ^ t - 1)
              · rw [Finset.sum_eq_zero fun F₀ hF₀ ↦ by
                  simp [coverFreeWeight_of_ne_one_of_le hF₀ hd1 hd_le, hAT]]
                exact div_nonneg (Nat.cast_nonneg _) hB_pos.le
              · have hc : ∀ F₀ ∈ containingSubfamily ℱ T,
                    coverFreeWeight ℱ t F₀ T A = (mult T : ℝ) / ((d : ℝ) * B) := fun F₀ hF₀ ↦ by
                  simp only [coverFreeWeight_of_ne_one_of_not_le hF₀ hd1 hd_le, hAT, ↓reduceIte]
                  dsimp only [q, n, d, mult, B]; ring
                rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm (d : ℝ) B,
                  ← mul_div_assoc, mul_comm (d : ℝ), mul_div_mul_right _ _ hd_pos.ne']
      have hmult_eq : ∑ T ∈ grassmannian F V t, (mult T : ℝ) =
          ((∑ F₀ ∈ ℱ, ((grassmannianLe F₀ t).finite_toSet.sep
            (fun T ↦ A ∈ auxSubspaces ℱ t F₀ T)).toFinset.card : ℕ) : ℝ) := by
        have hL : ∀ T ∈ grassmannian F V t, (mult T : ℝ) = ∑ F₀ ∈ containingSubfamily ℱ T,
            if A ∈ auxSubspaces ℱ t F₀ T then (1 : ℝ) else 0 := fun T _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact congrArg Nat.cast (congrArg Finset.card (by ext F'; simp))
        have hR : ∀ F₀ ∈ ℱ, ((((grassmannianLe F₀ t).finite_toSet.sep
            (fun T ↦ A ∈ auxSubspaces ℱ t F₀ T)).toFinset.card : ℕ) : ℝ) =
          ∑ T ∈ grassmannianLe F₀ t, if A ∈ auxSubspaces ℱ t F₀ T then (1 : ℝ) else 0 :=
          fun F₀ _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact congrArg Nat.cast (congrArg Finset.card (by ext T; simp))
        rw [Finset.sum_congr rfl hL, sum_grassmannian_sum_containingSubfamily_eq,
          Nat.cast_sum, Finset.sum_congr rfl hR]
      refine (Finset.sum_le_sum hinner_le).trans ?_
      rw [← Finset.sum_div, div_le_one hB_pos, hmult_eq]
      exact sum_card_auxSubspaces_le ht2 hℱ_unif hℱ hA
  · have hTne_zero : ∀ T ∈ grassmannian F V t, T ≠ A →
        ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A = 0 := by
      intro T _ hTA; refine Finset.sum_eq_zero fun F₀ hF₀ ↦ ?_
      have hmult0 : ((containingSubfamily ℱ T).finite_toSet.sep
          (fun F' ↦ A ∈ auxSubspaces ℱ t F' T)).toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro F' hF'
        simp only [Set.Finite.mem_toFinset, Finset.mem_coe, mem_containingSubfamily_iff,
          Set.mem_ofPred_eq] at hF'
        have hemp := containingSubfamily_eq_empty_of_mem_auxSubspaces ht hℱ_unif hℱ hF'.1.1 hF'.2
        rw [hemp] at hF_A; exact Finset.notMem_empty _ hF_A
      rw [coverFreeWeight_def]
      simp only [hF₀, hTA.symm, ↓reduceIte, hmult0, Finset.card_empty, Nat.cast_zero, zero_div]
      split_ifs <;> rfl
    rw [Finset.sum_eq_single A hTne_zero (fun hnot ↦ False.elim (hnot hA))]
    let d := (containingSubfamily ℱ A).card
    have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨F_A, hF_A⟩
    have hn_ge2t : 2 * t ≤ n :=
      mem_grassmannian_iff.mp (hℱ_unif (mem_containingSubfamily_iff.mp hF_A).1) ▸
        Submodule.finrank_le F_A
    rcases eq_or_lt_of_le hd_pos with hd1 | hd_gt1
    · have hval : ∀ F₀ ∈ containingSubfamily ℱ A, coverFreeWeight ℱ t F₀ A A = 1 :=
        fun F₀ hF₀ ↦ by simp only [coverFreeWeight_of_card_eq_one hF₀ hd1.symm, ↓reduceIte]
      dsimp only [d] at hd1
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one, ← hd1, Nat.cast_one]
    · have hd_ne1 : d ≠ 1 := by omega
      rcases le_or_gt (d : ℝ) (((q : ℝ) ^ (n - t) - 1) / ((q : ℝ) ^ t - 1)) with hd_le | hd_gt
      · have hval : ∀ F₀ ∈ containingSubfamily ℱ A,
            coverFreeWeight ℱ t F₀ A A = ((q : ℝ) ^ t - 1) / ((q : ℝ) ^ (n - t) - 1) :=
          fun F₀ hF₀ ↦ by
            simp only [coverFreeWeight_of_ne_one_of_le hF₀ hd_ne1 hd_le, ↓reduceIte]; rfl
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_div_assoc',
          div_le_one (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))]
        exact (le_div_iff₀ (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))).mp hd_le
      · have hval : ∀ F₀ ∈ containingSubfamily ℱ A, coverFreeWeight ℱ t F₀ A A = (d : ℝ)⁻¹ :=
          fun F₀ hF₀ ↦ by
            simp only [coverFreeWeight_of_ne_one_of_not_le hF₀ hd_ne1 (not_le.mpr hd_gt),
              ↓reduceIte]; rfl
        have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ hd_real_pos.ne']

private lemma row_sum_aux {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (∑ T ∈ grassmannianLe F₀ t, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
      ((privateSubspaces ℱ t F₀).card : ℝ) +
        ∑ T ∈ nonPrivateSubspaces ℱ t F₀, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A) ∧
    (((privateSubspaces ℱ t F₀).card : ℝ) + ((nonPrivateSubspaces ℱ t F₀).card : ℝ) =
      (Nat.card F : ℝ) ^ t * (qBinom (Nat.card F) (2 * t - 1) t : ℝ) +
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ)) ∧
    ((Nat.card F : ℝ) ^ t * (qBinom (Nat.card F) (2 * t - 1) t : ℝ) +
      (qBinom (Nat.card F) (2 * t - 1) t : ℝ) *
        (((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)) =
      (((Nat.card F : ℝ) ^ Module.finrank F V - 1) /
        ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)) *
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ)) ∧
    qBinom (Nat.card F) (2 * t - 1) (t - 1) = qBinom (Nat.card F) (2 * t - 1) t ∧
    ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) < 1 := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast two_le_card_ring F
  have hpriv_sum : ∀ T ∈ privateSubspaces ℱ t F₀,
      ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A = 1 := fun T hT ↦ by
    rcases mem_privateSubspaces_iff.mp hT with ⟨hTg, hpriv⟩
    rcases mem_grassmannianLe_iff.mp hTg with ⟨hTF₀, hTdim⟩
    have hcard1 : (containingSubfamily ℱ T).card = 1 := by
      rw [isPrivateSubspace_iff_containingSubfamily_eq_singleton.mp hpriv, Finset.card_singleton]
    exact sum_coverFreeWeight_eq_one_of_card_eq_one
      (mem_grassmannian_iff.mpr hTdim) (mem_containingSubfamily_iff.mpr ⟨hF₀, hTF₀⟩) hcard1
  have h1 : ∑ T ∈ grassmannianLe F₀ t, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
      ((privateSubspaces ℱ t F₀).card : ℝ) +
        ∑ T ∈ nonPrivateSubspaces ℱ t F₀, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A := by
    rw [← privateSubspaces_union_nonPrivateSubspaces ℱ t F₀,
      Finset.sum_union (disjoint_privateSubspaces_nonPrivateSubspaces ℱ t F₀),
      Finset.sum_congr rfl hpriv_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart := card_privateSubspaces_add_card_nonPrivateSubspaces ℱ t F₀
  rw [mem_grassmannian_iff.mp (hℱ_unif hF₀)] at hpart
  have hrec := qBinom_succ_succ q (2 * t - 1) (t - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * t), Nat.sub_add_cancel ht] at hrec; rw [hrec] at hpart
  have hsymm_nat : qBinom q (2 * t - 1) (t - 1) = qBinom q (2 * t - 1) t := by
    have hs := qBinom_symm q (by omega : t ≤ 2 * t - 1)
    rwa [show 2 * t - 1 - t = t - 1 by omega] at hs
  have h2 : ((privateSubspaces ℱ t F₀).card : ℝ) + ((nonPrivateSubspaces ℱ t F₀).card : ℝ) =
      (q : ℝ) ^ t * (qBinom q (2 * t - 1) t : ℝ) + (qBinom q (2 * t - 1) t : ℝ) := by
    rw [hsymm_nat] at hpart; rw [← qBinom_natCast]; exact_mod_cast hpart
  have hqnt_pos : (0 : ℝ) < (q : ℝ) ^ (n - t) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have h3 : (q : ℝ) ^ t * (qBinom q (2 * t - 1) t : ℝ) +
      (qBinom q (2 * t - 1) t : ℝ) * (((q : ℝ) ^ t - 1) / ((q : ℝ) ^ (n - t) - 1)) =
      (((q : ℝ) ^ n - 1) / ((q : ℝ) ^ (n - t) - 1)) * (qBinom q (2 * t - 1) t : ℝ) := by
    have hpow_n : (q : ℝ) ^ t * (q : ℝ) ^ (n - t) = (q : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : t ≤ n)]
    field_simp [hqnt_pos.ne']; rw [← hpow_n]; ring
  exact ⟨h1, h2, h3, hsymm_nat,
    (div_lt_one hqnt_pos).mpr (sub_lt_sub_right (pow_lt_pow_right₀ hq1 (by omega : t < n - t)) 1)⟩

/-- Block row lower bound: for $t \ge 1$, $2t + 1 \le \dim_F V$,
$\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$ cover-free, and $F_0 \in \mathcal{F}$,
$\frac{q^n - 1}{q^{n - t} - 1} \binom{2t - 1}{t}_q \le \sum_{T \in \mathrm{grassmannianLe}\ F_0\ t}
\sum_{A \in \mathrm{grassmannian}\ F\ V\ t} \omega_{(F_0, T)}(A)$. -/
theorem sum_coverFreeWeight_row_ge {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    (((Nat.card F : ℝ) ^ Module.finrank F V - 1) /
        ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)) *
      (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ≤
      ∑ T ∈ grassmannianLe F₀ t, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A := by
  obtain ⟨hsplit, hpart_real, halg, hsymm_nat, hθ_lt1⟩ := row_sum_aux ht hn hℱ_unif hF₀
  set θ : ℝ := ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)
  have hN_sum : ((nonPrivateSubspaces ℱ t F₀).card : ℝ) * θ ≤
      ∑ T ∈ nonPrivateSubspaces ℱ t F₀, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A := by
    have hs := Finset.sum_le_sum fun T (hT : T ∈ nonPrivateSubspaces ℱ t F₀) ↦ by
      rcases mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp hT).1 with ⟨hTF₀, hd⟩
      exact sum_coverFreeWeight_ge ht hn hℱ_unif (mem_grassmannian_iff.mpr hd)
        (mem_containingSubfamily_iff.mpr ⟨hF₀, hTF₀⟩)
    rwa [Finset.sum_const, nsmul_eq_mul] at hs
  have hN_le : ((nonPrivateSubspaces ℱ t F₀).card : ℝ) ≤
      (qBinom (Nat.card F) (2 * t - 1) t : ℝ) := by
    rw [← qBinom_natCast, ← hsymm_nat]
    exact_mod_cast card_nonPrivateSubspaces_le ht hℱ_unif hℱ hF₀
  rw [hsplit]; linarith [mul_le_mul_of_nonneg_right hN_le (by linarith : 0 ≤ 1 - θ)]

/-- Equality characterization for `sum_coverFreeWeight_row_ge`: equality holds for
$F_0 \in \mathcal{F}$ iff $|N_t(F_0)| = \binom{2t - 1}{t - 1}_q$ and every
$T \in N_t(F_0)$ satisfies $|\mathcal{F}_T| \le (q^{n - t} - 1) / (q^t - 1)$. -/
theorem sum_coverFreeWeight_row_eq_iff {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ : Submodule F V} (hF₀ : F₀ ∈ ℱ) :
    ∑ T ∈ grassmannianLe F₀ t, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
        (((Nat.card F : ℝ) ^ Module.finrank F V - 1) /
          ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)) *
          (qBinom (Nat.card F) (2 * t - 1) t : ℝ) ↔
      (nonPrivateSubspaces ℱ t F₀).card = qBinom (Nat.card F) (2 * t - 1) (t - 1) ∧
        ∀ T ∈ nonPrivateSubspaces ℱ t F₀, ((containingSubfamily ℱ T).card : ℝ) ≤
          ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1) := by
  obtain ⟨hsplit, hpart_real, halg, hsymm_nat, hθ_lt1⟩ := row_sum_aux ht hn hℱ_unif hF₀
  set θ : ℝ := ((Nat.card F : ℝ) ^ t - 1) / ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1)
  have hnonpriv_ge : ∀ T ∈ nonPrivateSubspaces ℱ t F₀,
      θ ≤ ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A := fun T hT ↦ by
    rcases mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp hT).1 with ⟨hTF₀, hd⟩
    exact sum_coverFreeWeight_ge ht hn hℱ_unif (mem_grassmannian_iff.mpr hd)
      (mem_containingSubfamily_iff.mpr ⟨hF₀, hTF₀⟩)
  rw [hsplit]
  refine ⟨fun hEq ↦ ?_, fun ⟨hN_eq, hall_le⟩ ↦ ?_⟩
  · have hN_le_real : ((nonPrivateSubspaces ℱ t F₀).card : ℝ) ≤
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) := by
      rw [← qBinom_natCast, ← hsymm_nat]
      exact_mod_cast card_nonPrivateSubspaces_le ht hℱ_unif hℱ hF₀
    have hN_sum_ge := Finset.sum_le_sum hnonpriv_ge
    have hN_sum_const : ∑ _T ∈ nonPrivateSubspaces ℱ t F₀, θ =
        ((nonPrivateSubspaces ℱ t F₀).card : ℝ) * θ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hN_eq_real : ((nonPrivateSubspaces ℱ t F₀).card : ℝ) =
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) := by
      nlinarith [hEq, halg, hpart_real, hN_sum_ge, hN_sum_const, hθ_lt1, hN_le_real]
    have hN_eq_nat :
        (nonPrivateSubspaces ℱ t F₀).card = qBinom (Nat.card F) (2 * t - 1) (t - 1) := by
      rw [hsymm_nat]; rw [← qBinom_natCast] at hN_eq_real; exact_mod_cast hN_eq_real
    have hsum_eq : ∑ T ∈ nonPrivateSubspaces ℱ t F₀,
        ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A =
          ∑ _T ∈ nonPrivateSubspaces ℱ t F₀, θ := by
      rw [hN_sum_const, hN_eq_real]
      have hcard_eq : ((privateSubspaces ℱ t F₀).card : ℝ) =
          (Nat.card F : ℝ) ^ t * (qBinom (Nat.card F) (2 * t - 1) t : ℝ) := by
        linarith [hpart_real, hN_eq_real]
      linarith [hEq, halg, hcard_eq]
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le hnonpriv_ge).mp hsum_eq.symm
    refine ⟨hN_eq_nat, fun T hT ↦ ?_⟩
    rcases mem_grassmannianLe_iff.mp (mem_nonPrivateSubspaces_iff.mp hT).1 with ⟨hTF₀, hTdim⟩
    exact ((sum_coverFreeWeight_eq_iff ht hn hℱ_unif (mem_grassmannian_iff.mpr hTdim)
      (mem_containingSubfamily_iff.mpr ⟨hF₀, hTF₀⟩)).mp (hterm_eq T hT).symm).2
  · have hterm_eq : ∀ T ∈ nonPrivateSubspaces ℱ t F₀,
        ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A = θ := fun T hT ↦ by
      rcases mem_nonPrivateSubspaces_iff.mp hT with ⟨hTg, hnotpriv⟩
      rcases mem_grassmannianLe_iff.mp hTg with ⟨hTF₀, hTdim⟩
      have hF₀T : F₀ ∈ containingSubfamily ℱ T := mem_containingSubfamily_iff.mpr ⟨hF₀, hTF₀⟩
      have hd_ne1 : (containingSubfamily ℱ T).card ≠ 1 := fun h1 ↦
        hnotpriv (isPrivateSubspace_iff_containingSubfamily_eq_singleton.mpr
          ((card_containingSubfamily_eq_one_iff_eq_singleton hF₀ hTF₀).mp h1))
      have hd_pos : 1 ≤ (containingSubfamily ℱ T).card := Finset.card_pos.mpr ⟨F₀, hF₀T⟩
      exact sum_coverFreeWeight_eq_of_one_lt_card_le (mem_grassmannian_iff.mpr hTdim) hF₀T
        (by omega) (hall_le T hT)
    have hN_eq_real : ((nonPrivateSubspaces ℱ t F₀).card : ℝ) =
        (qBinom (Nat.card F) (2 * t - 1) t : ℝ) := by rw [hN_eq, hsymm_nat, qBinom_natCast]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, hN_eq_real]
    linarith [hpart_real, halg, hN_eq_real]

private lemma qBinom_top_eq_mul_pred {q : ℝ} (hq : 1 < q) {n t : ℕ} (htn : t < n) :
    qBinom q n t = ((q ^ n - 1) / (q ^ (n - t) - 1)) * qBinom q (n - 1) t := by
  have hden_pos : 0 < q ^ (n - t) - 1 := sub_pos.mpr (one_lt_pow₀ hq (by omega))
  have hshift := mul_realQBinom_sub_one q (n : ℝ) t
  have hn1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  rw [hn1, Real.rpow_natCast, (Nat.cast_sub htn.le).symm, Real.rpow_natCast, realQBinom_natCast hq,
    realQBinom_natCast hq] at hshift
  rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne', mul_comm (qBinom q n t)]; exact hshift.symm

/-- Cleared-denominator upper bound on $(2t)$-uniform cover-free families: for $t \ge 1$,
$2t + 1 \le \dim_F V$, and $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$ cover-free,
$|\mathcal{F}| \cdot \binom{2t - 1}{t}_{|F|} \le \binom{\dim_F V - 1}{t}_{|F|}$. -/
theorem card_mul_qBinom_le_of_even_isSubspaceCoverFree {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ) :
    ℱ.card * qBinom (Nat.card F) (2 * t - 1) t ≤
      qBinom (Nat.card F) (Module.finrank F V - 1) t := by
  let q := Nat.card F
  let n := Module.finrank F V
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast two_le_card_ring F
  let R₀ : ℝ := ((q : ℝ) ^ n - 1) / ((q : ℝ) ^ (n - t) - 1)
  have hR₀_pos : 0 < R₀ := div_pos (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))
    (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))
  have hrow : (ℱ.card : ℝ) * (R₀ * (qBinom q (2 * t - 1) t : ℝ)) ≤
      ∑ F₀ ∈ ℱ, ∑ T ∈ grassmannianLe F₀ t, ∑ A ∈ grassmannian F V t,
        coverFreeWeight ℱ t F₀ T A := by
    have hs := Finset.sum_le_sum fun F₀ hF₀ ↦ sum_coverFreeWeight_row_ge ht hn hℱ_unif hℱ hF₀
    rwa [Finset.sum_const, nsmul_eq_mul] at hs
  have hcol : ∑ A ∈ grassmannian F V t, ∑ T ∈ grassmannian F V t,
      ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A ≤
        R₀ * (qBinom q (n - 1) t : ℝ) := by
    have hs := Finset.sum_le_sum fun A hA ↦ sum_coverFreeWeight_col_le_one ht hℱ_unif hℱ hA
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_grassmannian, qBinom_natCast,
      qBinom_top_eq_mul_pred (n := n) hq1 (by omega)] at hs
    exact hs
  have hcomb : R₀ * ((ℱ.card : ℝ) * (qBinom q (2 * t - 1) t : ℝ)) ≤
      R₀ * (qBinom q (n - 1) t : ℝ) := by linarith [hrow, triple_sum_coverFreeWeight_eq ℱ t, hcol]
  have hreal := le_of_mul_le_mul_left hcomb hR₀_pos
  rw [← qBinom_natCast, ← qBinom_natCast] at hreal; exact_mod_cast hreal

/-- Exact real-division upper bound on $(2t)$-uniform cover-free families: for $t \ge 1$,
$2t + 1 \le \dim_F V$, and $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t)$ cover-free,
$|\mathcal{F}| \le \binom{\dim_F V - 1}{t}_{|F|} / \binom{2t - 1}{t}_{|F|}$. -/
theorem card_cast_real_le_div_of_even_isSubspaceCoverFree {ℱ : Finset (Submodule F V)} {t : ℕ}
    (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ) :
    (ℱ.card : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V - 1) t : ℝ) /
      (qBinom (Nat.card F) (2 * t - 1) t : ℝ) := by
  rw [le_div_iff₀ (qBinom_pos (Nat.cast_nonneg _) (by omega : t ≤ 2 * t - 1)),
    ← qBinom_natCast, ← qBinom_natCast]
  exact_mod_cast card_mul_qBinom_le_of_even_isSubspaceCoverFree ht hn hℱ_unif hℱ

/-- Extremal row-and-column rigidity for $(2t)$-uniform cover-free families attaining
$|\mathcal{F}| \cdot \binom{2t - 1}{t}_q = \binom{n - 1}{t}_q$. -/
theorem extremal_private_and_containingSubfamily_of_card_mul_eq
    {ℱ : Finset (Submodule F V)} {t : ℕ} (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ Module.finrank F V)
    (hℱ_unif : ℱ ⊆ grassmannian F V (2 * t)) (hℱ : IsSubspaceCoverFree ℱ)
    (hEq : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V - 1) t) :
    (∀ F₀ ∈ ℱ,
      (privateSubspaces ℱ t F₀).card = (Nat.card F) ^ t * qBinom (Nat.card F) (2 * t - 1) t ∧
        (nonPrivateSubspaces ℱ t F₀).card = qBinom (Nat.card F) (2 * t - 1) (t - 1)) ∧
    (∀ A ∈ grassmannian F V t, (containingSubfamily ℱ A).card = 1 ∨
      ((containingSubfamily ℱ A).card : ℝ) =
        ((Nat.card F : ℝ) ^ (Module.finrank F V - t) - 1) / ((Nat.card F : ℝ) ^ t - 1)) := by
  classical
  let q := Nat.card F
  let n := Module.finrank F V
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast two_le_card_ring F
  let R₀ : ℝ := ((q : ℝ) ^ n - 1) / ((q : ℝ) ^ (n - t) - 1)
  have hEq_real : (ℱ.card : ℝ) * (qBinom q (2 * t - 1) t : ℝ) = (qBinom q (n - 1) t : ℝ) := by
    rw [← qBinom_natCast, ← qBinom_natCast]; exact_mod_cast hEq
  let rowSum : Submodule F V → ℝ := fun F₀ ↦
    ∑ T ∈ grassmannianLe F₀ t, ∑ A ∈ grassmannian F V t, coverFreeWeight ℱ t F₀ T A
  let colSum : Submodule F V → ℝ := fun A ↦
    ∑ T ∈ grassmannian F V t, ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A
  have hdouble : ∑ F₀ ∈ ℱ, rowSum F₀ = ∑ A ∈ grassmannian F V t, colSum A :=
    triple_sum_coverFreeWeight_eq ℱ t
  have hrow_ge : ∀ F₀ ∈ ℱ, R₀ * (qBinom q (2 * t - 1) t : ℝ) ≤ rowSum F₀ :=
    fun F₀ hF₀ ↦ sum_coverFreeWeight_row_ge ht hn hℱ_unif hℱ hF₀
  have hcol_le : ∀ A ∈ grassmannian F V t, colSum A ≤ 1 :=
    fun A hA ↦ sum_coverFreeWeight_col_le_one ht hℱ_unif hℱ hA
  have hlow_eq_high :
      (∑ _F₀ ∈ ℱ, R₀ * (qBinom q (2 * t - 1) t : ℝ)) = ∑ _A ∈ grassmannian F V t, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_grassmannian, qBinom_natCast, qBinom_top_eq_mul_pred (n := n) hq1 (by omega), ← hEq_real]
    ring
  have hrow_sum_le := (Finset.sum_le_sum hcol_le).trans hlow_eq_high.symm.le
  rw [← hdouble] at hrow_sum_le
  have hrow_eq_all : ∀ F₀ ∈ ℱ, rowSum F₀ = R₀ * (qBinom q (2 * t - 1) t : ℝ) :=
    fun F₀ hF₀ ↦ ((Finset.sum_eq_sum_iff_of_le hrow_ge).mp
      (le_antisymm hrow_sum_le (Finset.sum_le_sum hrow_ge)).symm F₀ hF₀).symm
  have hcol_eq_all : ∀ A ∈ grassmannian F V t, colSum A = 1 :=
    (Finset.sum_eq_sum_iff_of_le hcol_le).mp
      (by rw [← hdouble, Finset.sum_congr rfl hrow_eq_all, hlow_eq_high])
  have hpart1_and_bound : ∀ F₀ ∈ ℱ,
      ((privateSubspaces ℱ t F₀).card = q ^ t * qBinom q (2 * t - 1) t ∧
        (nonPrivateSubspaces ℱ t F₀).card = qBinom q (2 * t - 1) (t - 1)) ∧
      ∀ T ∈ nonPrivateSubspaces ℱ t F₀,
        ((containingSubfamily ℱ T).card : ℝ) ≤ ((q : ℝ) ^ (n - t) - 1) / ((q : ℝ) ^ t - 1) := by
    intro F₀ hF₀
    obtain ⟨hN, hall⟩ :=
      (sum_coverFreeWeight_row_eq_iff ht hn hℱ_unif hℱ hF₀).mp (hrow_eq_all F₀ hF₀)
    exact ⟨⟨(card_privateSubspaces_eq_iff_card_nonPrivateSubspaces_eq ht hℱ_unif hF₀).mpr hN,
      hN⟩, hall⟩
  refine ⟨fun F₀ hF₀ ↦ (hpart1_and_bound F₀ hF₀).1, fun A hA ↦ ?_⟩
  have hd_bound : ∀ T ∈ grassmannian F V t, ∀ F₀ ∈ containingSubfamily ℱ T,
      (containingSubfamily ℱ T).card = 1 ∨
        ((containingSubfamily ℱ T).card : ℝ) ≤ ((q : ℝ) ^ (n - t) - 1) / ((q : ℝ) ^ t - 1) := by
    intro T hT F₀ hF₀T
    rcases mem_containingSubfamily_iff.mp hF₀T with ⟨hF₀ℱ, hTF₀⟩
    have hTg := mem_grassmannianLe_iff.mpr ⟨hTF₀, mem_grassmannian_iff.mp hT⟩
    by_cases hpriv : IsPrivateSubspace ℱ F₀ T
    · exact Or.inl (by
        rw [isPrivateSubspace_iff_containingSubfamily_eq_singleton.mp hpriv, Finset.card_singleton])
    · exact Or.inr ((hpart1_and_bound F₀ hF₀ℱ).2 T (mem_nonPrivateSubspaces_iff.mpr ⟨hTg, hpriv⟩))
  have hoff_diag : ∀ T ∈ grassmannian F V t, T ≠ A →
      ∑ F₀ ∈ containingSubfamily ℱ T, coverFreeWeight ℱ t F₀ T A = 0 := by
    intro T hT hTA; refine Finset.sum_eq_zero fun F₀ hF₀T ↦ ?_
    rcases hd_bound T hT F₀ hF₀T with hd1 | hd_le
    · simp [coverFreeWeight_of_card_eq_one hF₀T hd1, hTA.symm]
    · by_cases hd1 : (containingSubfamily ℱ T).card = 1
      · simp [coverFreeWeight_of_card_eq_one hF₀T hd1, hTA.symm]
      · simp [coverFreeWeight_of_ne_one_of_le hF₀T hd1 hd_le, hTA.symm]
  have hcolA := hcol_eq_all A hA
  dsimp only [colSum] at hcolA
  rw [Finset.sum_eq_single A hoff_diag (fun hnot ↦ False.elim (hnot hA))] at hcolA
  have hnonemp : (containingSubfamily ℱ A).Nonempty := by
    by_contra! hemp; rw [hemp, Finset.sum_empty] at hcolA; norm_num at hcolA
  obtain ⟨F_A, hF_A⟩ := hnonemp
  rcases hd_bound A hA F_A hF_A with hd1 | hd_le
  · exact Or.inl hd1
  · by_cases hd1 : (containingSubfamily ℱ A).card = 1
    · exact Or.inl hd1
    · right
      have hval : ∀ F₀ ∈ containingSubfamily ℱ A,
          coverFreeWeight ℱ t F₀ A A = ((q : ℝ) ^ t - 1) / ((q : ℝ) ^ (n - t) - 1) :=
        fun F₀ hF₀ ↦ by simp only [coverFreeWeight_of_ne_one_of_le hF₀ hd1 hd_le, ↓reduceIte]; rfl
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul] at hcolA
      have hqt_pos : (0 : ℝ) < (q : ℝ) ^ t - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
      have hqnt_ne : (q : ℝ) ^ (n - t) - 1 ≠ 0 :=
        (sub_pos.mpr (one_lt_pow₀ hq1 (by omega : n - t ≠ 0))).ne'
      rw [eq_div_iff hqt_pos.ne']
      calc ((containingSubfamily ℱ A).card : ℝ) * ((q : ℝ) ^ t - 1)
          = (((containingSubfamily ℱ A).card : ℝ) *
              (((q : ℝ) ^ t - 1) / ((q : ℝ) ^ (n - t) - 1))) * ((q : ℝ) ^ (n - t) - 1) := by
            field_simp [hqnt_ne]
        _ = (q : ℝ) ^ (n - t) - 1 := by rw [hcolA, one_mul]

end VectorSpace


/-! ### 3. Concrete Extremal Witness over `ZMod 2` -/

/-- Active extremal witness over $\mathbb{F}_2$ ($t = 1, n = 3$): there exists a $2$-uniform
cover-free family $\mathcal{F} \subseteq \mathrm{grassmannian}\ (\mathbb{Z}/2\mathbb{Z})\
(\mathrm{Fin}\ 3 \to \mathbb{Z}/2\mathbb{Z})\ 2$ attaining
$|\mathcal{F}| \cdot \binom{1}{1}_2 = \binom{2}{1}_2 = 3$, together with $F_0 \in \mathcal{F}$ and
lines $T_1, T_2 \in \mathrm{grassmannianLe}\ F_0\ 1$ exhibiting distinct positive weights
$\omega_{(F_0, T_1)}(T_1) = 1$, $\omega_{(F_0, T_2)}(T_2) = 1/3$, and off-diagonal weight
$\omega_{(F_0, T_1)}(T_2) = 0$. -/
theorem exists_extremal_even_isSubspaceCoverFree_fin_three_zmod_two :
    ∃ (ℱ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)))
      (F₀ T₁ T₂ : Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      ℱ ⊆ grassmannian (ZMod 2) (Fin 3 → ZMod 2) (2 * 1) ∧ IsSubspaceCoverFree ℱ ∧
      ℱ.card * qBinom (Nat.card (ZMod 2)) (2 * 1 - 1) 1 =
        qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1) 1 ∧
      F₀ ∈ ℱ ∧ T₁ ∈ grassmannianLe F₀ 1 ∧ T₂ ∈ grassmannianLe F₀ 1 ∧
      coverFreeWeight ℱ 1 F₀ T₁ T₁ = 1 ∧ coverFreeWeight ℱ 1 F₀ T₂ T₂ = 1 / 3 ∧
      coverFreeWeight ℱ 1 F₀ T₁ T₂ = 0 := by
  obtain ⟨ℱ, F₀, hℱ_sub, hℱ_card, hℱ_cf, hF₀, hM_card, hN_card⟩ :=
    exists_isSubspaceCoverFree_fin_three_zmod_two
  have hVdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hEq : ℱ.card * qBinom (Nat.card (ZMod 2)) (2 * 1 - 1) 1 =
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 3 → ZMod 2) - 1) 1 := by
    rw [hℱ_card, Nat.card_zmod 2, hVdim]; decide
  obtain ⟨T₁, hT₁M⟩ := Finset.card_pos.mp (by omega : 0 < (privateSubspaces ℱ 1 F₀).card)
  obtain ⟨T₂, hT₂N⟩ := Finset.card_pos.mp (by omega : 0 < (nonPrivateSubspaces ℱ 1 F₀).card)
  rcases mem_privateSubspaces_iff.mp hT₁M with ⟨hT₁g, hT₁priv⟩
  rcases mem_nonPrivateSubspaces_iff.mp hT₂N with ⟨hT₂g, hT₂notpriv⟩
  have hne : T₂ ≠ T₁ := fun h ↦ hT₂notpriv (h ▸ hT₁priv)
  have hF₀T₁ := mem_containingSubfamily_iff.mpr ⟨hF₀, (mem_grassmannianLe_iff.mp hT₁g).1⟩
  have hF₀T₂ := mem_containingSubfamily_iff.mpr ⟨hF₀, (mem_grassmannianLe_iff.mp hT₂g).1⟩
  have hd₁ : (containingSubfamily ℱ T₁).card = 1 := by
    rw [isPrivateSubspace_iff_containingSubfamily_eq_singleton.mp hT₁priv, Finset.card_singleton]
  have hd₂_ne1 : (containingSubfamily ℱ T₂).card ≠ 1 := fun h1 ↦
    hT₂notpriv (isPrivateSubspace_iff_containingSubfamily_eq_singleton.mpr
      ((card_containingSubfamily_eq_one_iff_eq_singleton hF₀
        (mem_grassmannianLe_iff.mp hT₂g).1).mp h1))
  have hd₂_le := card_containingSubfamily_le_of_subset_grassmannian_two hℱ_sub
    (mem_grassmannian_iff.mpr (mem_grassmannianLe_iff.mp hT₂g).2)
  refine ⟨ℱ, F₀, T₁, T₂, hℱ_sub, hℱ_cf, hEq, hF₀, hT₁g, hT₂g, ?_, ?_, ?_⟩
  · simp [coverFreeWeight_of_card_eq_one hF₀T₁ hd₁]
  · simp only [coverFreeWeight_of_ne_one_of_le hF₀T₂ hd₂_ne1 hd₂_le, ↓reduceIte,
      Nat.card_zmod 2, hVdim]
    norm_num
  · simp [coverFreeWeight_of_card_eq_one hF₀T₁ hd₁, hne]


end Papers.arxiv_2407_20614
