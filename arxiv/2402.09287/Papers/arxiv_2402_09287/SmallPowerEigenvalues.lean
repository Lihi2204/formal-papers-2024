module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Dashdondog Tsedenbayar,
   "On the real and imaginary parts of powers of the Volterra operator", arXiv:2402.09287,
   https://arxiv.org/abs/2402.09287. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09287.FiniteEigenvalues

/-!
# Explicit Nonzero Eigenvalues for Small Powers ($n = 1, 2, 3, 4$)

This module formalizes Theorem `\ref{T:ev}` of Ransford and Tsedenbayar (`arXiv:2402.09287v4`,
Section 2, lines 214–222), determining the exact nonzero eigenvalues of $\mathrm{Re}(V)$,
$\mathrm{Im}(V^2)$, $\mathrm{Re}(V^3)$, and $\mathrm{Im}(V^4)$ from the determinantal
characterization $\det(A - \mu B) = 0$.

## Main declarations

- `Papers.«arxiv-2402.09287».nonZero_eigenvalues_realPart_volterra`:
  the nonzero eigenvalues of $\mathrm{Re}(V)$ are $\{1 / 2\}$.
- `Papers.«arxiv-2402.09287».nonZero_eigenvalues_imaginaryPart_volterraSq`:
  the nonzero eigenvalues of $\mathrm{Im}(V^2)$ are $\{\pm\sqrt{3} / 12\}$.
- `Papers.«arxiv-2402.09287».nonZero_eigenvalues_realPart_volterraCube`:
  the nonzero eigenvalues of $\mathrm{Re}(V^3)$ are $\{-1 / 24, 1 / 48 \pm \sqrt{5} / 80\}$.
- `Papers.«arxiv-2402.09287».nonZero_eigenvalues_imaginaryPart_volterraPowFour`:
  the nonzero eigenvalues of $\mathrm{Im}(V^4)$ are
  $\{\pm\sqrt{1575 \pm 84\sqrt{345}} / 5040\}$.

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v4`), Section 2
  (`\label{S:eigenvalues}`):
  - Theorem `\ref{T:ev}` (lines 214–222)
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap MeasureTheory
open scoped Matrix

section TheoremEv

private lemma det_matA_sub_smul_matB_one (μ : ℂ) :
    Matrix.det (finiteEigenvalueMatA 1 - μ • finiteEigenvalueMatB 1) = 1 - 2 * μ := by
  rw [Matrix.det_unique]; simp [finiteEigenvalueMatA_apply, finiteEigenvalueMatB_apply]; ring

private lemma det_matA_sub_smul_matB_two (μ : ℂ) :
    Matrix.det (finiteEigenvalueMatA 2 - μ • finiteEigenvalueMatB 2) = 4 * μ ^ 2 - 1 / 12 := by
  rw [Matrix.det_fin_two]
  simp [finiteEigenvalueMatA_apply, finiteEigenvalueMatB_apply, Nat.factorial]
  linear_combination (1 / 12 : ℂ) * Complex.I_sq

private lemma det_matA_sub_neg_smul_matB_three (μ : ℂ) :
    Matrix.det (finiteEigenvalueMatA 3 - (-μ) • finiteEigenvalueMatB 3) =
      8 * (μ + 1 / 24) * ((μ - 1 / 48) ^ 2 - 5 / 6400) := by
  rw [Matrix.det_fin_three]
  simp [finiteEigenvalueMatA_apply, finiteEigenvalueMatB_apply, Nat.factorial]; ring

private lemma det_matA_sub_smul_matB_four (μ : ℂ) :
    Matrix.det (finiteEigenvalueMatA 4 - μ • finiteEigenvalueMatB 4) =
      16 * ((μ ^ 2 - 1575 / 5040 ^ 2) ^ 2 - 84 ^ 2 * 345 / 5040 ^ 4) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three,
    finiteEigenvalueMatA_apply, finiteEigenvalueMatB_apply, Nat.factorial, Fin.succAbove]
  linear_combination (μ ^ 2 * (1 / 504) + (Complex.I ^ 2 - 1) * (1 / 870912000)) * Complex.I_sq

/-- **Theorem `\ref{T:ev}` (case $n = 1$)**: The sole nonzero eigenvalue of $\mathrm{Re}(V)$ on
$L^2([0, 1]; \mathbb{C})$ is $1/2$. -/
theorem nonZero_eigenvalues_realPart_volterra :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} = {(1 / 2 : ℂ)} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hop :
      (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
        (ℜ (volterraL2CLM ℂ ^ (2 * 0 + 1)) :
          Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by simp
  rw [hop, hasEigenvalue_realPart_volterraPow_iff_of_odd (m := 0) μ]
  simp only [pow_zero, one_mul, Nat.reduceMul, Nat.reduceAdd, det_matA_sub_smul_matB_one]
  refine ⟨fun ⟨hμ0, hor⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · rcases hor with rfl | h0
    · exact absurd rfl hμ0
    · linear_combination -(1 / 2 : ℂ) * h0
  · subst hμ; exact ⟨by norm_num, Or.inr (by norm_num)⟩

/-- **Theorem `\ref{T:ev}` (case $n = 2$)**: The nonzero eigenvalues of $\mathrm{Im}(V^2)$ on
$L^2([0, 1]; \mathbb{C})$ are $\pm\sqrt{3}/12$. -/
theorem nonZero_eigenvalues_imaginaryPart_volterraSq :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} =
      {((Real.sqrt 3 / 12 : ℝ) : ℂ), ((-Real.sqrt 3 / 12 : ℝ) : ℂ)} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hop :
      (ℑ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
        (ℑ (volterraL2CLM ℂ ^ (2 * (0 + 1))) :
          Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := rfl
  rw [hop, hasEigenvalue_imaginaryPart_volterraPow_iff_of_even_pos (m := 0) μ]
  simp only [pow_one, neg_one_mul, Nat.reduceAdd, Nat.reduceMul, det_matA_sub_smul_matB_two, neg_sq]
  have hsq : (((Real.sqrt 3 / 12 : ℝ) : ℂ)) ^ 2 = (1 / 48 : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfac : 4 * μ ^ 2 - 1 / 12 =
      4 * (μ - ((Real.sqrt 3 / 12 : ℝ) : ℂ)) * (μ - ((-Real.sqrt 3 / 12 : ℝ) : ℂ)) := by
    rw [show ((-Real.sqrt 3 / 12 : ℝ) : ℂ) = -((Real.sqrt 3 / 12 : ℝ) : ℂ) by push_cast; ring]
    linear_combination 4 * hsq
  rw [hfac]
  refine ⟨fun ⟨hμ0, hor⟩ ↦ ?_, fun hor ↦ ?_⟩
  · rcases hor with hneg | hprod
    · exact absurd (neg_eq_zero.mp hneg) hμ0
    · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero] at hprod; exact hprod
  · rcases hor with rfl | rfl
    · refine ⟨?_, Or.inr (by simp)⟩; rw [ne_eq, Complex.ofReal_eq_zero]; positivity
    · refine ⟨?_, Or.inr (by simp)⟩; rw [ne_eq, Complex.ofReal_eq_zero]
      have : 0 < Real.sqrt 3 / 12 := by positivity
      linarith

/-- **Theorem `\ref{T:ev}` (case $n = 3$)**: The nonzero eigenvalues of $\mathrm{Re}(V^3)$ on
$L^2([0, 1]; \mathbb{C})$ are $-1/24$ and $1/48 \pm \sqrt{5}/80$. -/
theorem nonZero_eigenvalues_realPart_volterraCube :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} =
      {(-1 / 24 : ℂ), ((1 / 48 + Real.sqrt 5 / 80 : ℝ) : ℂ),
        ((1 / 48 - Real.sqrt 5 / 80 : ℝ) : ℂ)} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hop :
      (ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
        (ℜ (volterraL2CLM ℂ ^ (2 * 1 + 1)) :
          Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := rfl
  rw [hop, hasEigenvalue_realPart_volterraPow_iff_of_odd (m := 1) μ]
  simp only [pow_one, neg_one_mul, Nat.reduceMul, Nat.reduceAdd, det_matA_sub_neg_smul_matB_three]
  have hsq : (((Real.sqrt 5 / 80 : ℝ) : ℂ)) ^ 2 = (5 / 6400 : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfac : 8 * (μ + 1 / 24) * ((μ - 1 / 48) ^ 2 - 5 / 6400) =
      8 * (μ - (-1 / 24 : ℂ)) *
        (μ - ((1 / 48 + Real.sqrt 5 / 80 : ℝ) : ℂ)) *
        (μ - ((1 / 48 - Real.sqrt 5 / 80 : ℝ) : ℂ)) := by
    rw [show ((1 / 48 + Real.sqrt 5 / 80 : ℝ) : ℂ) = 1 / 48 + ((Real.sqrt 5 / 80 : ℝ) : ℂ) by
      push_cast; ring,
      show ((1 / 48 - Real.sqrt 5 / 80 : ℝ) : ℂ) = 1 / 48 - ((Real.sqrt 5 / 80 : ℝ) : ℂ) by
      push_cast; ring]
    linear_combination 8 * (μ + 1 / 24) * hsq
  rw [hfac]
  refine ⟨fun ⟨hμ0, hor⟩ ↦ ?_, fun hor ↦ ?_⟩
  · rcases hor with hneg | hprod
    · exact absurd (neg_eq_zero.mp hneg) hμ0
    · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero] at hprod
      rcases hprod with (h1 | h2) | h3'
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3')
  · rcases hor with rfl | rfl | rfl
    · exact ⟨by norm_num, Or.inr (by simp)⟩
    · refine ⟨?_, Or.inr (by simp)⟩; rw [ne_eq, Complex.ofReal_eq_zero]; positivity
    · refine ⟨?_, Or.inr (by simp)⟩; rw [ne_eq, Complex.ofReal_eq_zero]
      intro h
      have h1 : Real.sqrt 5 = 5 / 3 := by linarith
      have h2 : Real.sqrt 5 ^ 2 = (5 / 3 : ℝ) ^ 2 := by rw [h1]
      rw [Real.sq_sqrt (by norm_num)] at h2
      norm_num at h2

/-- **Theorem `\ref{T:ev}` (case $n = 4$)**: The nonzero eigenvalues of $\mathrm{Im}(V^4)$ on
$L^2([0, 1]; \mathbb{C})$ are $\pm\sqrt{1575 \pm 84\sqrt{345}}/5040$. -/
theorem nonZero_eigenvalues_imaginaryPart_volterraPowFour :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} =
      {((Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
        ((-Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
        ((Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
        ((-Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ)} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hop :
      (ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
        (ℑ (volterraL2CLM ℂ ^ (2 * (1 + 1))) :
          Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := rfl
  rw [hop, hasEigenvalue_imaginaryPart_volterraPow_iff_of_even_pos (m := 1) μ]
  simp only [Nat.reduceAdd, even_two, Even.neg_pow, one_pow, one_mul, Nat.reduceMul,
    det_matA_sub_smul_matB_four]
  have hinner_pos : 0 < 1575 - 84 * Real.sqrt 345 := by
    have : 84 * Real.sqrt 345 < 1575 := by
      nlinarith [Real.sqrt_nonneg 345, Real.sq_sqrt (show (0 : ℝ) ≤ 345 by norm_num)]
    linarith
  have houter_pos : 0 < 1575 + 84 * Real.sqrt 345 := by positivity
  let r₁ : ℂ := ((Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ)
  let r₂ : ℂ := ((Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ)
  have hr₁_sq : r₁ ^ 2 = (1575 + 84 * (Real.sqrt 345 : ℂ)) / 5040 ^ 2 := by
    dsimp only [r₁]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt houter_pos.le]; push_cast; ring
  have hr₂_sq : r₂ ^ 2 = (1575 - 84 * (Real.sqrt 345 : ℂ)) / 5040 ^ 2 := by
    dsimp only [r₂]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt hinner_pos.le]; push_cast; ring
  have hsq345 : ((Real.sqrt 345 : ℂ)) ^ 2 = 345 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfac :
      16 * ((μ ^ 2 - 1575 / 5040 ^ 2) ^ 2 - 84 ^ 2 * 345 / 5040 ^ 4) =
        16 * (μ - r₁) * (μ - (-r₁)) * (μ - r₂) * (μ - (-r₂)) := by
    have hprod : (μ ^ 2 - r₁ ^ 2) * (μ ^ 2 - r₂ ^ 2) =
        (μ ^ 2 - 1575 / 5040 ^ 2) ^ 2 - 84 ^ 2 * 345 / 5040 ^ 4 := by
      rw [hr₁_sq, hr₂_sq]; linear_combination -(84 ^ 2 / 5040 ^ 4) * hsq345
    rw [← hprod]; ring
  rw [hfac, show -r₁ = ((-Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ) by
    dsimp only [r₁]; push_cast; ring,
    show -r₂ = ((-Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ) by
    dsimp only [r₂]; push_cast; ring]
  refine ⟨fun ⟨hμ0, hor⟩ ↦ ?_, fun hor ↦ ?_⟩
  · rcases hor with h0 | hprod
    · exact absurd h0 hμ0
    · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero] at hprod
      rcases hprod with ((h1 | h2) | h3') | h4'
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3'))
      · exact Or.inr (Or.inr (Or.inr h4'))
  · rcases hor with h1 | h2 | h3' | h4'
    · rw [h1]; refine ⟨?_, Or.inr (by simp [r₁])⟩; rw [ne_eq, Complex.ofReal_eq_zero]; positivity
    · rw [h2]; refine ⟨?_, Or.inr (by simp [r₁])⟩; rw [ne_eq, Complex.ofReal_eq_zero]
      have : 0 < Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 := by positivity
      linarith
    · rw [h3']; refine ⟨?_, Or.inr (by simp [r₂])⟩; rw [ne_eq, Complex.ofReal_eq_zero]; positivity
    · rw [h4']; refine ⟨?_, Or.inr (by simp [r₂])⟩; rw [ne_eq, Complex.ofReal_eq_zero]
      have : 0 < Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 := by positivity
      linarith

end TheoremEv

end Papers.arxiv_2402_09287
