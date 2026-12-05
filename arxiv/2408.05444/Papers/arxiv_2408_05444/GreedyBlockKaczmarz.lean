module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenli Wang, Duo Liu, Gangrong Qu, "Greedy
   randomized block Kaczmarz method for matrix equation AXB=C and its applications in color
   image restoration", arXiv:2408.05444v2, https://arxiv.org/abs/2408.05444. Original paper
   copyright (c) 2024-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05444.StepPreliminaries

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Greedy, Relaxed Greedy, and Maximal Weighted Residual Block Kaczmarz Methods

This module formalizes Section 4 and Section 6 of `arXiv:2408.05444v2`:
- **Remarks 4.1, 4.4, 4.7**: Non-emptiness of the greedy index sets `𝒥_k` (ME-GRBK), `ℋ_k`
  (ME-RGRBK), and `𝒢_k` (ME-MWRBK), and lower bounds on the adaptive thresholds `ζ_k`, `ξ_k`
  (eqs. (4.8)–(4.11)).
- **Remarks 4.3 & 4.6 and `θ`-monotonicity**: Contraction-factor comparisons showing that
  ME-GRBK and ME-RGRBK improve upon the ME-RBK contraction factor, and that `ρ_{k,θ}` is
  strictly decreasing in `θ ∈ (0, 1)`.
- **Theorem 4.2** (eqs. (4.1)–(4.12)): Expected linear convergence of ME-GRBK to the
  minimum-norm solution `X_* = A⁺ C B⁺`.
- **Theorem 4.5** (eqs. (4.13)–(4.15)): Expected linear convergence of ME-RGRBK to `X_*`.
- **Theorem 4.8** (eqs. (4.16)–(4.18)): Deterministic linear convergence of ME-MWRBK to `X_*`,
  together with a counterexample demonstrating the off-by-one product-index typo in eq. (4.16).
- **Section 6**: RGB three-channel color image blur model `B = A X A_cᵀ` and cross-channel
  blurring matrix `A_c`.

## Main declarations

* `Papers.«arxiv-2408.05444».megrbkIndexSet_nonempty`,
  `Papers.«arxiv-2408.05444».mergrbkIndexSet_nonempty`,
  `Papers.«arxiv-2408.05444».memwrbkIndexSet_nonempty`: index-set non-emptiness (Remarks 4.1,
  4.4, 4.7).
* `Papers.«arxiv-2408.05444».megrbk_rate_le_merbk`,
  `Papers.«arxiv-2408.05444».mergrbk_rate_le_merbk`,
  `Papers.«arxiv-2408.05444».mergrbk_rate_antitone_theta`: contraction-factor comparisons
  (Remarks 4.3, 4.6, and `θ`-monotonicity).
* `Papers.«arxiv-2408.05444».theorem_4_2_megrbk_convergence`,
  `Papers.«arxiv-2408.05444».theorem_4_5_mergrbk_convergence`,
  `Papers.«arxiv-2408.05444».theorem_4_8_memwrbk_convergence`: main convergence theorems of
  Section 4.
* `Papers.«arxiv-2408.05444».memwrbk_eq_4_16_literal_counterexample`: disproof of literal
  eq. (4.16) at `k = 0`.
* `Papers.«arxiv-2408.05444».colorImageMatrix`, `Papers.«arxiv-2408.05444».colorImageBlurForward`,
  `Papers.«arxiv-2408.05444».colorImageCrossChannelMatrix`: Section 6 RGB restoration model.

## Source correspondence

Corresponds to `Greedy_randomized_block_Kaczmarz.tex`,
Section 4 (Algorithms 4.1–4.3, Remarks 4.1–4.7, Theorems 4.2, 4.5, 4.8, eqs. (4.1)–(4.18))
and Section 6 (RGB forward model `B = A X A_cᵀ`).
See `README.md#formalization-notes` for the off-by-one product upper limit in eq. (4.16)
(verified by `memwrbk_eq_4_16_literal_counterexample`) and trajectory-measurable product bounds
in eqs. (4.3) and (4.15).
-/

public section

namespace Papers.arxiv_2408_05444

open scoped Matrix Matrix.Norms.Frobenius Kronecker

noncomputable section

section ThresholdAndIndexSets

variable {m p q n : Type*}

private lemma frobenius_norm_sq_pos_of_rows_ne_zero [Fintype m] [Fintype p] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) :
    0 < ‖A‖ ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hpos : 0 < rowNormSq A i₀ := (rowNormSq_pos_iff A i₀).mpr (hA_rows i₀)
  rw [← sum_rowNormSq_eq_frobenius_norm_sq]
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun i _ ↦ rowNormSq_nonneg A i) (Finset.mem_univ i₀))

private lemma two_mul_alpha_sub_pos [Fintype q] [Fintype n] [DecidableEq n]
    {B : Matrix q n ℝ} (hB : B ≠ 0) {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2) :
    0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := by
  have hB_spec_pos : 0 < B.spectralNorm :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg B)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff B).not.mpr hB))
  have hlt : α * B.spectralNorm ^ 2 < 2 := (lt_div_iff₀ (sq_pos_of_pos hB_spec_pos)).mp hαB
  nlinarith

private lemma frobCondNumber_kronecker_sq_pos [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    0 < frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
  classical
  have hκ := frobenius_div_frobCondNumber_kronecker_sq hA hB
  have hsA : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hsB : 0 < B.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hB
  by_contra hle
  push Not at hle
  have hdiv_le : ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
  rw [hκ] at hdiv_le
  nlinarith [sq_pos_of_pos hsA, sq_pos_of_pos hsB]

private lemma matrix_ne_zero_of_rows_ne_zero [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) : A ≠ 0 := by
  intro h0
  obtain ⟨i₀⟩ := ‹Nonempty m›
  apply hA_rows i₀
  rw [h0]
  rfl

private lemma frobenius_div_frobCondNumber_kronecker_sq_eq [Fintype m] [Fintype p] [Fintype q]
    [Fintype n] [Nonempty m] [DecidableEq m] [DecidableEq p] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0) :
    ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
      (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
  have hA : A ≠ 0 := matrix_ne_zero_of_rows_ne_zero hA_rows
  have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt (frobenius_norm_sq_pos_of_rows_ne_zero hA_rows)
  have hκ := frobenius_div_frobCondNumber_kronecker_sq hA hB
  rw [frobenius_norm_kronecker_sq] at hκ
  calc
    ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2
        = (‖A‖ ^ 2 * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) / ‖A‖ ^ 2 := by
          field_simp [hA_sq_ne]
    _ = (A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) / ‖A‖ ^ 2 := by rw [hκ]
    _ = (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by ring

/-- Maximum weighted row residual ratio is at least `‖R‖_F² / ‖A‖_F²` (Remark 4.1). -/
theorem max_rowRatio_ge_div_frobenius [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) (R : Matrix m n ℝ) :
    ‖R‖ ^ 2 / ‖A‖ ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := frobenius_norm_sq_pos_of_rows_ne_zero hA_rows
  rw [div_le_iff₀ hA_sq_pos, ← sum_rowNormSq_eq_frobenius_norm_sq,
    ← sum_rowNormSq_eq_frobenius_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hAi_pos : 0 < rowNormSq A i := (rowNormSq_pos_iff A i).mpr (hA_rows i)
  have hAi_ne : rowNormSq A i ≠ 0 := ne_of_gt hAi_pos
  have hle : rowNormSq R i / rowNormSq A i ≤ M :=
    Finset.le_sup' (fun j : m ↦ rowNormSq R j / rowNormSq A j) (Finset.mem_univ i)
  calc
    rowNormSq R i = (rowNormSq R i / rowNormSq A i) * rowNormSq A i := by
          field_simp [hAi_ne]
    _ ≤ M * rowNormSq A i := mul_le_mul_of_nonneg_right hle (rowNormSq_nonneg A i)

/-- **Remark 4.1**: the ME-GRBK greedy index set `𝒥_k` is always nonempty. -/
theorem megrbkIndexSet_nonempty [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) (R : Matrix m n ℝ) :
    (megrbkIndexSet A R).Nonempty := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : m ↦ rowNormSq R i / rowNormSq A i)
  refine ⟨s, ?_⟩
  rw [mem_megrbkIndexSet, megrbkThreshold_def]
  set M := Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i
  have hAi_pos : 0 < rowNormSq A s := (rowNormSq_pos_iff A s).mpr (hA_rows s)
  have hAi_ne : rowNormSq A s ≠ 0 := ne_of_gt hAi_pos
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := frobenius_norm_sq_pos_of_rows_ne_zero hA_rows
  have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt hA_sq_pos
  by_cases hR : R = 0
  · subst hR
    simp [rowNormSq_def]
  · have hR_sq_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
    have hR_sq_ne : ‖R‖ ^ 2 ≠ 0 := ne_of_gt hR_sq_pos
    have hM := max_rowRatio_ge_div_frobenius hA_rows R
    have hs_eq : rowNormSq R s = M * rowNormSq A s := by
      have h1 : rowNormSq R s / rowNormSq A s = M := hs.symm
      calc
        rowNormSq R s = (rowNormSq R s / rowNormSq A s) * rowNormSq A s := by
              field_simp [hAi_ne]
        _ = M * rowNormSq A s := by rw [h1]
    have hthresh :
        (1 / 2) * (M / ‖R‖ ^ 2 + 1 / ‖A‖ ^ 2) * rowNormSq A s * ‖R‖ ^ 2 =
          (1 / 2) * (M + ‖R‖ ^ 2 / ‖A‖ ^ 2) * rowNormSq A s := by
      field_simp [hR_sq_ne, hA_sq_ne]
    rw [hthresh, hs_eq]
    have hhalf : (1 / 2) * (M + ‖R‖ ^ 2 / ‖A‖ ^ 2) ≤ M := by linarith
    exact mul_le_mul_of_nonneg_right hhalf (rowNormSq_nonneg A s)

/-- Masked residual energy `∑ i ∈ 𝒥_k, ‖R_{i,:}‖₂²` is positive whenever `R ≠ 0` and all rows of
`A` are nonzero. -/
theorem megrbk_masked_energy_pos [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) {R : Matrix m n ℝ} (hR : R ≠ 0) :
    0 < ∑ i ∈ megrbkIndexSet A R, rowNormSq R i := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : m ↦ rowNormSq R i / rowNormSq A i)
  have hs_mem : s ∈ megrbkIndexSet A R := by
    obtain ⟨t, ht⟩ := megrbkIndexSet_nonempty hA_rows R
    rw [mem_megrbkIndexSet] at ht ⊢
    have hst : rowNormSq R s / rowNormSq A s =
        Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ rowNormSq R i / rowNormSq A i) := hs.symm
    have hle : rowNormSq R t / rowNormSq A t ≤ rowNormSq R s / rowNormSq A s := by
      rw [hst]
      exact Finset.le_sup' (fun i : m ↦ rowNormSq R i / rowNormSq A i) (Finset.mem_univ t)
    have hAs_pos : 0 < rowNormSq A s := (rowNormSq_pos_iff A s).mpr (hA_rows s)
    have hAt_pos : 0 < rowNormSq A t := (rowNormSq_pos_iff A t).mpr (hA_rows t)
    have h1 : megrbkThreshold A R * ‖R‖ ^ 2 ≤ rowNormSq R t / rowNormSq A t := by
      rw [le_div_iff₀ hAt_pos]
      linarith
    have h2 : megrbkThreshold A R * ‖R‖ ^ 2 ≤ rowNormSq R s / rowNormSq A s := h1.trans hle
    rw [le_div_iff₀ hAs_pos] at h2
    linarith
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := frobenius_norm_sq_pos_of_rows_ne_zero hA_rows
  have hR_sq_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
  have hM_pos : 0 < rowNormSq R s / rowNormSq A s := by
    rw [← hs]
    exact lt_of_lt_of_le (div_pos hR_sq_pos hA_sq_pos) (max_rowRatio_ge_div_frobenius hA_rows R)
  have hAs_pos : 0 < rowNormSq A s := (rowNormSq_pos_iff A s).mpr (hA_rows s)
  have hRs_pos : 0 < rowNormSq R s := (div_pos_iff_of_pos_right hAs_pos).mp hM_pos
  exact lt_of_lt_of_le hRs_pos
    (Finset.single_le_sum (fun i _ ↦ rowNormSq_nonneg R i) hs_mem)

/-- **Remark 4.4**: the ME-RGRBK relaxed greedy index set `ℋ_k` is nonempty for `θ ≤ 1`. -/
theorem mergrbkIndexSet_nonempty [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) (R : Matrix m n ℝ)
    {θ : ℝ} (hθ1 : θ ≤ 1) :
    (mergrbkIndexSet A R θ).Nonempty := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : m ↦ rowNormSq R i / rowNormSq A i)
  refine ⟨s, ?_⟩
  rw [mem_mergrbkIndexSet, mergrbkThreshold_def]
  set M := Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i
  have hAi_pos : 0 < rowNormSq A s := (rowNormSq_pos_iff A s).mpr (hA_rows s)
  have hAi_ne : rowNormSq A s ≠ 0 := ne_of_gt hAi_pos
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := frobenius_norm_sq_pos_of_rows_ne_zero hA_rows
  have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt hA_sq_pos
  by_cases hR : R = 0
  · subst hR
    simp [rowNormSq_def]
  · have hR_sq_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
    have hR_sq_ne : ‖R‖ ^ 2 ≠ 0 := ne_of_gt hR_sq_pos
    have hM := max_rowRatio_ge_div_frobenius hA_rows R
    have hs_eq : rowNormSq R s = M * rowNormSq A s := by
      have h1 : rowNormSq R s / rowNormSq A s = M := hs.symm
      calc
        rowNormSq R s = (rowNormSq R s / rowNormSq A s) * rowNormSq A s := by
              field_simp [hAi_ne]
        _ = M * rowNormSq A s := by rw [h1]
    have hthresh :
        ((θ / ‖R‖ ^ 2) * M + (1 - θ) / ‖A‖ ^ 2) * rowNormSq A s * ‖R‖ ^ 2 =
          (θ * M + (1 - θ) * (‖R‖ ^ 2 / ‖A‖ ^ 2)) * rowNormSq A s := by
      field_simp [hR_sq_ne, hA_sq_ne]
    rw [hthresh, hs_eq]
    have hcomb : θ * M + (1 - θ) * (‖R‖ ^ 2 / ‖A‖ ^ 2) ≤ M := by
      have h1 : (1 - θ) * (‖R‖ ^ 2 / ‖A‖ ^ 2) ≤ (1 - θ) * M :=
        mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hθ1)
      linarith
    exact mul_le_mul_of_nonneg_right hcomb (rowNormSq_nonneg A s)

/-- Masked residual energy `∑ i ∈ ℋ_k, ‖R_{i,:}‖₂²` is positive whenever `R ≠ 0`, `θ ≤ 1`,
and all rows of `A` are nonzero. -/
theorem mergrbk_masked_energy_pos [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) {R : Matrix m n ℝ} (hR : R ≠ 0)
    {θ : ℝ} (hθ1 : θ ≤ 1) :
    0 < ∑ i ∈ mergrbkIndexSet A R θ, rowNormSq R i := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : m ↦ rowNormSq R i / rowNormSq A i)
  have hs_mem : s ∈ mergrbkIndexSet A R θ := by
    obtain ⟨t, ht⟩ := mergrbkIndexSet_nonempty hA_rows R hθ1
    rw [mem_mergrbkIndexSet] at ht ⊢
    have hst : rowNormSq R s / rowNormSq A s =
        Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ rowNormSq R i / rowNormSq A i) := hs.symm
    have hle : rowNormSq R t / rowNormSq A t ≤ rowNormSq R s / rowNormSq A s := by
      rw [hst]
      exact Finset.le_sup' (fun i : m ↦ rowNormSq R i / rowNormSq A i) (Finset.mem_univ t)
    have hAs_pos : 0 < rowNormSq A s := (rowNormSq_pos_iff A s).mpr (hA_rows s)
    have hAt_pos : 0 < rowNormSq A t := (rowNormSq_pos_iff A t).mpr (hA_rows t)
    have h1 : mergrbkThreshold A R θ * ‖R‖ ^ 2 ≤ rowNormSq R t / rowNormSq A t := by
      rw [le_div_iff₀ hAt_pos]
      linarith
    have h2 : mergrbkThreshold A R θ * ‖R‖ ^ 2 ≤ rowNormSq R s / rowNormSq A s := h1.trans hle
    rw [le_div_iff₀ hAs_pos] at h2
    linarith
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := frobenius_norm_sq_pos_of_rows_ne_zero hA_rows
  have hR_sq_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
  have hM_pos : 0 < rowNormSq R s / rowNormSq A s := by
    rw [← hs]
    exact lt_of_lt_of_le (div_pos hR_sq_pos hA_sq_pos) (max_rowRatio_ge_div_frobenius hA_rows R)
  have hAs_pos : 0 < rowNormSq A s := (rowNormSq_pos_iff A s).mpr (hA_rows s)
  have hRs_pos : 0 < rowNormSq R s := (div_pos_iff_of_pos_right hAs_pos).mp hM_pos
  exact lt_of_lt_of_le hRs_pos
    (Finset.single_le_sum (fun i _ ↦ rowNormSq_nonneg R i) hs_mem)

/-- Active row-energy `γ_k = ∑_{i ∉ Ω_k} ‖A_{i,:}‖₂²`. -/
theorem activeRowEnergy_eq_sum_sdiff [Fintype m] [Fintype p] [Fintype n] [DecidableEq m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) :
    activeRowEnergy A R = ∑ i ∈ Finset.univ \ zeroResidualSet R, rowNormSq A i := by
  rw [activeRowEnergy_def, ← sum_rowNormSq_eq_frobenius_norm_sq]
  have hsub : zeroResidualSet R ⊆ Finset.univ := Finset.subset_univ _
  have hpart := Finset.sum_sdiff (f := fun i : m ↦ rowNormSq A i) hsub
  linarith

/-- Active row-energy satisfies `0 < γ_k ≤ ‖A‖_F²` whenever `A` has nonzero rows and `R ≠ 0`. -/
theorem activeRowEnergy_pos_and_le [Fintype m] [Fintype p] [Fintype n]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) {R : Matrix m n ℝ} (hR : R ≠ 0) :
    0 < activeRowEnergy A R ∧ activeRowEnergy A R ≤ ‖A‖ ^ 2 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [activeRowEnergy_eq_sum_sdiff]
    have hex : ∃ i₀ : m, R i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hR
      ext i j
      exact congrFun (hall i) j
    obtain ⟨i₀, hi₀⟩ := hex
    have hmem : i₀ ∈ Finset.univ \ zeroResidualSet R := by
      rw [Finset.mem_sdiff, mem_zeroResidualSet, rowNormSq_eq_zero_iff]
      exact ⟨Finset.mem_univ i₀, hi₀⟩
    have hpos : 0 < rowNormSq A i₀ := (rowNormSq_pos_iff A i₀).mpr (hA_rows i₀)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun i _ ↦ rowNormSq_nonneg A i) hmem)
  · rw [activeRowEnergy_def]
    have hnonneg : 0 ≤ ∑ i ∈ zeroResidualSet R, rowNormSq A i :=
      Finset.sum_nonneg fun i _ ↦ rowNormSq_nonneg A i
    linarith

/-- Sharp active-energy ratio bound `‖R‖_F² / γ_k ≤ max_i (‖R_{i,:}‖₂² / ‖A_{i,:}‖₂²)`
(eq. (4.9)). -/
theorem max_rowRatio_ge_div_activeRowEnergy [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) {R : Matrix m n ℝ}
    (hR : R ≠ 0) :
    ‖R‖ ^ 2 / activeRowEnergy A R ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i := by
  classical
  set M := Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i
  obtain ⟨hγ_pos, _⟩ := activeRowEnergy_pos_and_le hA_rows hR
  rw [div_le_iff₀ hγ_pos, activeRowEnergy_eq_sum_sdiff, ← sum_rowNormSq_eq_frobenius_norm_sq,
    Finset.mul_sum]
  have hsplit : ∑ i : m, rowNormSq R i =
      ∑ i ∈ Finset.univ \ zeroResidualSet R, rowNormSq R i := by
    have hpart := Finset.sum_sdiff (f := fun i : m ↦ rowNormSq R i)
      (Finset.subset_univ (zeroResidualSet R))
    have hzero : ∑ i ∈ zeroResidualSet R, rowNormSq R i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact (mem_zeroResidualSet R i).mp hi
    linarith
  rw [hsplit]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hAi_pos : 0 < rowNormSq A i := (rowNormSq_pos_iff A i).mpr (hA_rows i)
  have hAi_ne : rowNormSq A i ≠ 0 := ne_of_gt hAi_pos
  have hle : rowNormSq R i / rowNormSq A i ≤ M :=
    Finset.le_sup' (fun j : m ↦ rowNormSq R j / rowNormSq A j) (Finset.mem_univ i)
  calc
    rowNormSq R i = (rowNormSq R i / rowNormSq A i) * rowNormSq A i := by
          field_simp [hAi_ne]
    _ ≤ M * rowNormSq A i := mul_le_mul_of_nonneg_right hle (rowNormSq_nonneg A i)

/-- Lower bound `ζ_k ≥ 1 / ‖A‖_F²` when `R ≠ 0` (eqs. (4.8), (4.10)). -/
theorem megrbkThreshold_ge_inv_frobenius_sq [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) {R : Matrix m n ℝ} (hR : R ≠ 0) :
    1 / ‖A‖ ^ 2 ≤ megrbkThreshold A R := by
  rw [megrbkThreshold_def]
  have hR_sq_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
  have hM := max_rowRatio_ge_div_frobenius hA_rows R
  have hdiv : (‖R‖ ^ 2 / ‖A‖ ^ 2) / ‖R‖ ^ 2 ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) /
        ‖R‖ ^ 2 :=
    div_le_div_of_nonneg_right hM (le_of_lt hR_sq_pos)
  have hsimp : (‖R‖ ^ 2 / ‖A‖ ^ 2) / ‖R‖ ^ 2 = 1 / ‖A‖ ^ 2 := by
    field_simp [ne_of_gt hR_sq_pos]
  linarith

/-- Sharp active-energy lower bound `ζ_k ≥ (1 / 2) * (1 / γ_k + 1 / ‖A‖_F²)` when `R ≠ 0`
(eqs. (4.9), (4.11)). -/
theorem megrbkThreshold_ge_half_inv_active [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) {R : Matrix m n ℝ}
    (hR : R ≠ 0) :
    (1 / 2) * (1 / activeRowEnergy A R + 1 / ‖A‖ ^ 2) ≤ megrbkThreshold A R := by
  rw [megrbkThreshold_def]
  have hR_sq_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
  have hM := max_rowRatio_ge_div_activeRowEnergy hA_rows hR
  have hdiv : (‖R‖ ^ 2 / activeRowEnergy A R) / ‖R‖ ^ 2 ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) /
        ‖R‖ ^ 2 :=
    div_le_div_of_nonneg_right hM (le_of_lt hR_sq_pos)
  have hsimp : (‖R‖ ^ 2 / activeRowEnergy A R) / ‖R‖ ^ 2 = 1 / activeRowEnergy A R := by
    field_simp [ne_of_gt hR_sq_pos]
  linarith

/-- Active-energy lower bound on `ξ_k` for `θ ≥ 0` when `R ≠ 0`. -/
theorem mergrbkThreshold_ge_inv_active [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    {A : Matrix m p ℝ} (hA_rows : ∀ i : m, A i ≠ 0) {R : Matrix m n ℝ}
    (hR : R ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    θ / activeRowEnergy A R + (1 - θ) / ‖A‖ ^ 2 ≤ mergrbkThreshold A R θ := by
  rw [mergrbkThreshold_def]
  have hR_sq_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
  have hM := max_rowRatio_ge_div_activeRowEnergy hA_rows hR
  have hdiv : (‖R‖ ^ 2 / activeRowEnergy A R) / ‖R‖ ^ 2 ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) /
        ‖R‖ ^ 2 :=
    div_le_div_of_nonneg_right hM (le_of_lt hR_sq_pos)
  have hsimp : (‖R‖ ^ 2 / activeRowEnergy A R) / ‖R‖ ^ 2 = 1 / activeRowEnergy A R := by
    field_simp [ne_of_gt hR_sq_pos]
  have hmul : θ * (1 / activeRowEnergy A R) ≤
      θ * ((Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) /
        ‖R‖ ^ 2) := by
    rw [← hsimp]
    exact mul_le_mul_of_nonneg_left hdiv hθ0
  have hrewrite :
      (θ / ‖R‖ ^ 2) *
          (Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) =
        θ * ((Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i) /
          ‖R‖ ^ 2) := by
    ring
  rw [hrewrite]
  linarith [show θ * (1 / activeRowEnergy A R) = θ / activeRowEnergy A R by ring]

/-- **Remark 4.7**: the ME-MWRBK maximal weighted residual index set `𝒢_k` is always nonempty. -/
theorem memwrbkIndexSet_nonempty [Fintype m] [Fintype p] [Fintype n] [Nonempty m]
    (A : Matrix m p ℝ) (R : Matrix m n ℝ) :
    (memwrbkIndexSet A R).Nonempty := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : m ↦ rowNormSq R i / rowNormSq A i)
  exact ⟨s, (mem_memwrbkIndexSet A R s).mpr hs.symm⟩

end ThresholdAndIndexSets

section RateComparisonAndMonotonicity

variable {m p q n : Type*}

/-- Adaptive factor `φ_k` satisfies `‖B‖_F² ≤ φ_k` whenever `0 < γ_k ≤ ‖A‖_F²`. -/
theorem megrbkPhi_ge_frobenius_sq [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (R : Matrix m n ℝ)
    (hγ_pos : 0 < activeRowEnergy A R) (hγ_le : activeRowEnergy A R ≤ ‖A‖ ^ 2) :
    ‖B‖ ^ 2 ≤ megrbkPhi A B R := by
  rw [megrbkPhi_def, frobenius_norm_kronecker_sq]
  have hdiv : ‖A‖ ^ 2 * ‖B‖ ^ 2 / (2 * activeRowEnergy A R) ≥ ‖B‖ ^ 2 / 2 := by
    rw [ge_iff_le, div_le_div_iff₀ zero_lt_two (by linarith)]
    nlinarith [sq_nonneg ‖B‖]
  linarith

/-- Relaxed adaptive factor `ϕ_k` satisfies `‖B‖_F² ≤ ϕ_k` whenever `0 ≤ θ` and
`0 < γ_k ≤ ‖A‖_F²`. -/
theorem mergrbkPhi_ge_frobenius_sq [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (R : Matrix m n ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hγ_pos : 0 < activeRowEnergy A R) (hγ_le : activeRowEnergy A R ≤ ‖A‖ ^ 2) :
    ‖B‖ ^ 2 ≤ mergrbkPhi A B R θ := by
  rw [mergrbkPhi_def, frobenius_norm_kronecker_sq]
  have hdiv : ‖B‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖A‖ ^ 2 / activeRowEnergy A R := by
    rw [le_div_iff₀ hγ_pos]
    nlinarith [sq_nonneg ‖B‖]
  have hmul : θ * ‖B‖ ^ 2 ≤ θ * (‖B‖ ^ 2 * ‖A‖ ^ 2 / activeRowEnergy A R) :=
    mul_le_mul_of_nonneg_left hdiv hθ0
  have hrewrite : θ * (‖A‖ ^ 2 * ‖B‖ ^ 2) / activeRowEnergy A R =
      θ * (‖B‖ ^ 2 * ‖A‖ ^ 2 / activeRowEnergy A R) := by ring
  rw [hrewrite]
  linarith

/-- **Remark 4.3**: the ME-GRBK contraction factors `ρ_0` and `ρ_k` are at most the ME-RBK
contraction factor `ρ = 1 - ((2 α - α² ‖B‖₂²) / ‖A‖_F²) σ_min²(A) σ_min²(B)`. -/
theorem megrbk_rate_le_merbk [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq p] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2) (R : Matrix m n ℝ) :
    let ρ := 1 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
      A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2
    megrbkInitRate A B α ≤ ρ ∧ megrbkStepRate A B α R ≤ ρ := by
  intro ρ
  have hA : A ≠ 0 := matrix_ne_zero_of_rows_ne_zero hA_rows
  have hB_spec_pos : 0 < B.spectralNorm :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg B)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff B).not.mpr hB))
  have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := two_mul_alpha_sub_pos hB hα0 hαB
  have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt (frobenius_norm_sq_pos_of_rows_ne_zero hA_rows)
  have hident : ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
      (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 :=
    frobenius_div_frobCondNumber_kronecker_sq_eq hA_rows hB
  have hinit : megrbkInitRate A B α = ρ := by
    rw [megrbkInitRate_def]
    dsimp only [ρ]
    rw [mul_div_assoc, hident]
    ring
  have hκ_pos : 0 < frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := frobCondNumber_kronecker_sq_pos hA hB
  refine ⟨le_of_eq hinit, ?_⟩
  rw [megrbkStepRate_def]
  split_ifs with hR
  · rw [← hinit, megrbkInitRate_def]
    have hα_le : 2 * α - α ^ 2 * B.spectralNorm ^ 2 ≤ 1 / B.spectralNorm ^ 2 := by
      have hsq : 0 ≤ (α * B.spectralNorm - 1 / B.spectralNorm) ^ 2 := sq_nonneg _
      have hBsp_ne : B.spectralNorm ≠ 0 := ne_of_gt hB_spec_pos
      have hexp : (α * B.spectralNorm - 1 / B.spectralNorm) ^ 2 =
          α ^ 2 * B.spectralNorm ^ 2 - 2 * α + 1 / B.spectralNorm ^ 2 := by
        field_simp [hBsp_ne]
        ring
      linarith
    have hσA_le : A.minPosSingularValue ^ 2 ≤ ‖A‖ ^ 2 := by
      have h1 : A.minPosSingularValue ≤ A.spectralNorm := by
        rw [Matrix.spectralNorm_def]
        exact Matrix.minPosSingularValue_le_opNorm A
      have h2 : A.spectralNorm ≤ ‖A‖ := Matrix.spectralNorm_le_frobenius_norm A
      nlinarith [Matrix.minPosSingularValue_nonneg A, Matrix.spectralNorm_nonneg A]
    have hσB_le : B.minPosSingularValue ^ 2 ≤ B.spectralNorm ^ 2 := by
      have h1 : B.minPosSingularValue ≤ B.spectralNorm := by
        rw [Matrix.spectralNorm_def]
        exact Matrix.minPosSingularValue_le_opNorm B
      nlinarith [Matrix.minPosSingularValue_nonneg B, Matrix.spectralNorm_nonneg B]
    have hBsp_ne : B.spectralNorm ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hB_spec_pos)
    have hprod_le :
        ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 ≤ 1 := by
      calc
        ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
            A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2
            ≤ ((1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖A‖ ^ 2 * B.spectralNorm ^ 2 := by
              have h1 : (2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2 ≤
                  (1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2 :=
                div_le_div_of_nonneg_right hα_le (sq_nonneg _)
              have h2 : ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
                  A.minPosSingularValue ^ 2 ≤
                  ((1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖A‖ ^ 2 :=
                mul_le_mul h1 hσA_le (sq_nonneg _)
                  (div_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
              exact mul_le_mul h2 hσB_le (sq_nonneg _)
                (mul_nonneg (div_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
                  (sq_nonneg _))
        _ = 1 := by field_simp [hA_sq_ne, hBsp_ne]
    rw [mul_div_assoc, hident]
    linarith [show (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
        ((1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) =
      ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
        A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 by ring]
  · obtain ⟨hγ_pos, hγ_le⟩ := activeRowEnergy_pos_and_le hA_rows hR
    have hφ := megrbkPhi_ge_frobenius_sq A B R hγ_pos hγ_le
    rw [← hinit, megrbkInitRate_def]
    have hdiv_le : (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 /
        frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤
        (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkPhi A B R /
          frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hφ (le_of_lt hstep_pos))
        (le_of_lt hκ_pos)
    linarith

/-- **Remark 4.6**: for `θ ≥ 0`, the ME-RGRBK contraction factor `ρ_{k,θ}` is at most the
ME-RBK contraction factor `ρ`. -/
theorem mergrbk_rate_le_merbk [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq p] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2) (R : Matrix m n ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) :
    mergrbkStepRate A B α R θ ≤
      1 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
        A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
  have hcomp := (megrbk_rate_le_merbk hA_rows hB hα0 hαB R).2
  rw [megrbkStepRate_def] at hcomp
  rw [mergrbkStepRate_def]
  split_ifs with hR
  · split_ifs at hcomp
    exact hcomp
  · split_ifs at hcomp
    obtain ⟨hγ_pos, hγ_le⟩ := activeRowEnergy_pos_and_le hA_rows hR
    have hϕ := mergrbkPhi_ge_frobenius_sq A B R hθ0 hγ_pos hγ_le
    have hA : A ≠ 0 := matrix_ne_zero_of_rows_ne_zero hA_rows
    have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := two_mul_alpha_sub_pos hB hα0 hαB
    have hκ_pos : 0 < frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := frobCondNumber_kronecker_sq_pos hA hB
    have hdiv_le : (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 /
        frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤
        (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkPhi A B R θ /
          frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hϕ (le_of_lt hstep_pos))
        (le_of_lt hκ_pos)
    have hident : ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
        (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 :=
      frobenius_div_frobCondNumber_kronecker_sq_eq hA_rows hB
    have hrewrite :
        1 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 =
        1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
      rw [mul_div_assoc, hident]
      ring
    rw [hrewrite]
    linarith

/-- Strict `θ`-monotonicity of `ρ_{k,θ}` (Section 4, lines 1122–1128): when `R ≠ 0` and
`0 < γ_k < ‖A‖_F²`, `ρ_{k,θ}` is strictly decreasing in `θ`. -/
theorem mergrbk_rate_antitone_theta [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2)
    {R : Matrix m n ℝ} (hR : R ≠ 0)
    (hγ_pos : 0 < activeRowEnergy A R) (hγ_lt : activeRowEnergy A R < ‖A‖ ^ 2)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    mergrbkStepRate A B α R θ₂ < mergrbkStepRate A B α R θ₁ := by
  classical
  simp only [mergrbkStepRate_def, hR, ↓reduceIte]
  have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := two_mul_alpha_sub_pos hB hα0 hαB
  have hκ_pos : 0 < frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := frobCondNumber_kronecker_sq_pos hA hB
  have hB_sq_pos : 0 < ‖B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB)
  have hϕ_lt : mergrbkPhi A B R θ₁ < mergrbkPhi A B R θ₂ := by
    rw [mergrbkPhi_def, mergrbkPhi_def, frobenius_norm_kronecker_sq]
    have hdiff :
        (θ₂ * (‖A‖ ^ 2 * ‖B‖ ^ 2) / activeRowEnergy A R + (1 - θ₂) * ‖B‖ ^ 2) -
          (θ₁ * (‖A‖ ^ 2 * ‖B‖ ^ 2) / activeRowEnergy A R + (1 - θ₁) * ‖B‖ ^ 2) =
        (θ₂ - θ₁) * ‖B‖ ^ 2 * (‖A‖ ^ 2 / activeRowEnergy A R - 1) := by ring
    have hratio : 1 < ‖A‖ ^ 2 / activeRowEnergy A R := (one_lt_div hγ_pos).mpr hγ_lt
    have hpos : 0 < (θ₂ - θ₁) * ‖B‖ ^ 2 * (‖A‖ ^ 2 / activeRowEnergy A R - 1) :=
      mul_pos (mul_pos (sub_pos.mpr hθ) hB_sq_pos) (sub_pos.mpr hratio)
    linarith
  have hdiv_lt : (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkPhi A B R θ₁ /
      frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 <
      (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkPhi A B R θ₂ /
        frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hϕ_lt hstep_pos) hκ_pos
  linarith

end RateComparisonAndMonotonicity

section GreedyConvergence

variable {m p q n : Type*}

private lemma greedy_one_step_bound [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ} {X_star : Matrix p q ℝ}
    (hsol : A * X_star * B = C) (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2)
    {X : Matrix p q ℝ}
    (hX_mem : WithLp.toLp 2 (X - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin)
    {J : Finset m} {i_j : m} (hi_j : i_j ∈ J) {ζ : ℝ} (hζ_nonneg : 0 ≤ ζ)
    (hJ : ∀ i ∈ J, ζ * rowNormSq A i * ‖C - A * X * B‖ ^ 2 ≤ rowNormSq (C - A * X * B) i)
    {P : PMF m}
    (hP : 0 < ∑ i ∈ J, rowNormSq (C - A * X * B) i →
      ∀ i : m, (P i).toReal =
        if i ∈ J then
          rowNormSq (C - A * X * B) i / ∑ j ∈ J, rowNormSq (C - A * X * B) j
        else 0) :
    ∑ i : m, (P i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
      (1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ζ * ‖Bᵀ ⊗ₖ A‖ ^ 2 /
        frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) * ‖X - X_star‖ ^ 2 := by
  classical
  have hA : A ≠ 0 := matrix_ne_zero_of_rows_ne_zero hA_rows
  have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := two_mul_alpha_sub_pos hB hα0 hαB
  set R := C - A * X * B
  have hres_eq : R = -(A * (X - X_star) * B) := by
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
    abel
  have hres_norm_sq : ‖R‖ ^ 2 = ‖A * (X - X_star) * B‖ ^ 2 := by
    rw [hres_eq, norm_neg]
  obtain ⟨_, hker_lb⟩ := norm_mul_mul_sq_ge_of_mem_range_kronecker hA hB hX_mem
  have hsum_P_one : ∑ i : m, (P i).toReal = 1 := by
    have h1 := PMF.tsum_coe P
    rw [tsum_fintype] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top P i), ENNReal.toReal_one] at h2
    exact h2
  have hfejer_sum :
      ∑ i : m, (P i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
        ‖X - X_star‖ ^ 2 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
          ∑ i : m, (P i).toReal * (rowNormSq R i / rowNormSq A i) := by
    calc
      ∑ i : m, (P i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2
          ≤ ∑ i : m, (P i).toReal *
              (‖X - X_star‖ ^ 2 -
                ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A i) * rowNormSq R i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (norm_rowBlockStep_sub_sq_le hsol α (hA_rows i) X) ENNReal.toReal_nonneg
      _ = ∑ i : m, ((P i).toReal * ‖X - X_star‖ ^ 2 -
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
              ((P i).toReal * (rowNormSq R i / rowNormSq A i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : m, (P i).toReal) * ‖X - X_star‖ ^ 2 -
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
              ∑ i : m, (P i).toReal * (rowNormSq R i / rowNormSq A i) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
      _ = ‖X - X_star‖ ^ 2 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
            ∑ i : m, (P i).toReal * (rowNormSq R i / rowNormSq A i) := by
            rw [hsum_P_one, one_mul]
  have havg : ζ * ‖R‖ ^ 2 ≤
      ∑ i : m, (P i).toReal * (rowNormSq R i / rowNormSq A i) := by
    by_cases hS : 0 < ∑ i ∈ J, rowNormSq R i
    · have hP_val := hP hS
      have hS_ne : ∑ j ∈ J, rowNormSq R j ≠ 0 := ne_of_gt hS
      simp_rw [hP_val]
      rw [← Finset.sum_subset (Finset.subset_univ J)
        (fun i _ hi ↦ by simp [hi])]
      have hterm : ∀ i ∈ J,
          (if i ∈ J then rowNormSq R i / ∑ j ∈ J, rowNormSq R j else 0) *
            (rowNormSq R i / rowNormSq A i) ≥
          (rowNormSq R i / ∑ j ∈ J, rowNormSq R j) * (ζ * ‖R‖ ^ 2) := by
        intro i hi
        simp only [hi, ↓reduceIte, ge_iff_le]
        have hAi_pos : 0 < rowNormSq A i := (rowNormSq_pos_iff A i).mpr (hA_rows i)
        have hratio : ζ * ‖R‖ ^ 2 ≤ rowNormSq R i / rowNormSq A i := by
          rw [le_div_iff₀ hAi_pos]
          linarith [hJ i hi]
        exact mul_le_mul_of_nonneg_left hratio
          (div_nonneg (rowNormSq_nonneg R i) (le_of_lt hS))
      calc
        ζ * ‖R‖ ^ 2
            = (∑ i ∈ J, rowNormSq R i / ∑ j ∈ J, rowNormSq R j) * (ζ * ‖R‖ ^ 2) := by
              rw [← Finset.sum_div, div_self hS_ne, one_mul]
        _ = ∑ i ∈ J, (rowNormSq R i / ∑ j ∈ J, rowNormSq R j) * (ζ * ‖R‖ ^ 2) := by
              rw [Finset.sum_mul]
        _ ≤ ∑ i ∈ J, (if i ∈ J then rowNormSq R i / ∑ j ∈ J, rowNormSq R j else 0) *
              (rowNormSq R i / rowNormSq A i) :=
              Finset.sum_le_sum hterm
    · push Not at hS
      have hnonneg_J : ∀ i ∈ J, 0 ≤ rowNormSq R i := fun i _ ↦ rowNormSq_nonneg R i
      have heq0 : ∑ i ∈ J, rowNormSq R i = 0 :=
        le_antisymm hS (Finset.sum_nonneg hnonneg_J)
      have hzero_J : ∀ i ∈ J, rowNormSq R i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg_J).mp heq0
      have hRi₀ : rowNormSq R i_j = 0 := hzero_J i_j hi_j
      have hle0 := hJ i_j hi_j
      rw [hRi₀] at hle0
      have hAi₀ : 0 < rowNormSq A i_j := (rowNormSq_pos_iff A i_j).mpr (hA_rows i_j)
      have hζR : ζ * ‖R‖ ^ 2 = 0 := by
        have hprod0 : ζ * rowNormSq A i_j * ‖R‖ ^ 2 = 0 := by
          have hnn : 0 ≤ ζ * rowNormSq A i_j * ‖R‖ ^ 2 :=
            mul_nonneg (mul_nonneg hζ_nonneg (le_of_lt hAi₀)) (sq_nonneg _)
          linarith
        rcases mul_eq_zero.mp hprod0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with hζ0 | hA0
          · rw [hζ0, zero_mul]
          · exact absurd hA0 (ne_of_gt hAi₀)
        · rw [h2, mul_zero]
      rw [hζR]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg (rowNormSq_nonneg R i) (rowNormSq_nonneg A i))
  have hcoeff : 0 ≤ (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ζ :=
    mul_nonneg (le_of_lt hstep_pos) hζ_nonneg
  calc
    ∑ i : m, (P i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2
        ≤ ‖X - X_star‖ ^ 2 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (ζ * ‖R‖ ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left havg (le_of_lt hstep_pos)
          linarith
    _ = ‖X - X_star‖ ^ 2 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) * ζ) *
          ‖A * (X - X_star) * B‖ ^ 2 := by
          rw [hres_norm_sq]
          ring
    _ ≤ ‖X - X_star‖ ^ 2 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) * ζ) *
          ((‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) * ‖X - X_star‖ ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hker_lb hcoeff
          linarith
    _ = (1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ζ * ‖Bᵀ ⊗ₖ A‖ ^ 2 /
          frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) * ‖X - X_star‖ ^ 2 := by ring

private lemma step_rate_nonneg [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    (α : ℝ) :
    0 ≤ megrbkInitRate A B α := by
  classical
  have hB_spec_pos : 0 < B.spectralNorm :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg B)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff B).not.mpr hB))
  have hα_le : 2 * α - α ^ 2 * B.spectralNorm ^ 2 ≤ 1 / B.spectralNorm ^ 2 := by
    have hsq : 0 ≤ (α * B.spectralNorm - 1 / B.spectralNorm) ^ 2 := sq_nonneg _
    have hBsp_ne : B.spectralNorm ≠ 0 := ne_of_gt hB_spec_pos
    have hexp : (α * B.spectralNorm - 1 / B.spectralNorm) ^ 2 =
        α ^ 2 * B.spectralNorm ^ 2 - 2 * α + 1 / B.spectralNorm ^ 2 := by
      field_simp [hBsp_ne]
      ring
    linarith
  have hσA_le : A.minPosSingularValue ^ 2 ≤ ‖A‖ ^ 2 := by
    have h1 : A.minPosSingularValue ≤ A.spectralNorm := by
      rw [Matrix.spectralNorm_def]
      exact Matrix.minPosSingularValue_le_opNorm A
    have h2 : A.spectralNorm ≤ ‖A‖ := Matrix.spectralNorm_le_frobenius_norm A
    nlinarith [Matrix.minPosSingularValue_nonneg A, Matrix.spectralNorm_nonneg A]
  have hσB_le : B.minPosSingularValue ^ 2 ≤ B.spectralNorm ^ 2 := by
    have h1 : B.minPosSingularValue ≤ B.spectralNorm := by
      rw [Matrix.spectralNorm_def]
      exact Matrix.minPosSingularValue_le_opNorm B
    nlinarith [Matrix.minPosSingularValue_nonneg B, Matrix.spectralNorm_nonneg B]
  have hA : A ≠ 0 := matrix_ne_zero_of_rows_ne_zero hA_rows
  have hA_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt (frobenius_norm_sq_pos_of_rows_ne_zero hA_rows)
  have hBsp_ne : B.spectralNorm ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hB_spec_pos)
  have hident : ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
      (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
    have hκ := frobenius_div_frobCondNumber_kronecker_sq hA hB
    rw [frobenius_norm_kronecker_sq] at hκ
    calc
      ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2
          = (‖A‖ ^ 2 * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) / ‖A‖ ^ 2 := by
            field_simp [hA_ne]
      _ = (A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) / ‖A‖ ^ 2 := by rw [hκ]
      _ = (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by ring
  rw [megrbkInitRate_def, mul_div_assoc, hident]
  have hprod_le :
      ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
        A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 ≤ 1 := by
    calc
      ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2
          ≤ ((1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖A‖ ^ 2 * B.spectralNorm ^ 2 := by
            have h1 : (2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2 ≤
                (1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2 :=
              div_le_div_of_nonneg_right hα_le (sq_nonneg _)
            have h2 : ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
                A.minPosSingularValue ^ 2 ≤
                ((1 / B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖A‖ ^ 2 :=
              mul_le_mul h1 hσA_le (sq_nonneg _)
                (div_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
            exact mul_le_mul h2 hσB_le (sq_nonneg _)
              (mul_nonneg (div_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
                (sq_nonneg _))
      _ = 1 := by field_simp [hA_ne, hBsp_ne]
  linarith [show (2 * α - α ^ 2 * B.spectralNorm ^ 2) *
      ((1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) =
    ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
      A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 by ring]

/-- **Theorem 4.2** (eqs. (4.1)–(4.3), (4.12)): when `A * X * B = C` is consistent, `A` has nonzero
rows, `B ≠ 0`, `0 < α < 2 / ‖B‖₂²`, and `vec(X⁰) ∈ R(B ⊗ Aᵀ)`, the ME-GRBK iterates satisfy:
1. Initial step bound (eq. (4.1)): `E[‖X¹ - X_*‖_F²] ≤ ρ_0 ‖X⁰ - X_*‖_F²`.
2. Conditional step bound (eq. (4.2)) and full-expectation step bound (eq. (4.12)):
   `E_k[‖X^{k+1} - X_*‖_F²] ≤ ρ_k ‖X^k - X_*‖_F²` and
   `E[‖X^{k+1} - X_*‖_F²] ≤ E[ρ_k ‖X^k - X_*‖_F²]`.
3. Geometric convergence (corrected eq. (4.3)): `E[‖X^{k+1} - X_*‖_F²] ≤ ρ_0^{k+1} ‖X⁰ - X_*‖_F²`
   and `lim_{k → ∞} E[‖X^k - X_*‖_F²] = 0`. -/
theorem theorem_4_2_megrbk_convergence [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ}
    (hcons : IsConsistent A B C) (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2)
    {X₀ : Matrix p q ℝ}
    (hX₀ : WithLp.toLp 2 X₀.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin) :
    let X_star := leastNormSol A B C
    let stepPMF := fun X : Matrix p q ℝ ↦ megrbkStepPMF A (C - A * X * B)
    let traj : ∀ {k : ℕ}, (Fin k → m) → Matrix p q ℝ := kaczmarzTrajApply A B C α X₀
    let trajPMF := kaczmarzTrajPMF A B C α X₀ stepPMF
    (kaczmarzExpectation (trajPMF 1) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
      megrbkInitRate A B α * ‖X₀ - X_star‖ ^ 2) ∧
    (∀ (k : ℕ) (ω : Fin k → m),
      ∑ i : m, (stepPMF (traj ω) i).toReal * ‖rowBlockStep A B C α i (traj ω) - X_star‖ ^ 2 ≤
        megrbkStepRate A B α (C - A * traj ω * B) * ‖traj ω - X_star‖ ^ 2) ∧
    (∀ k : ℕ,
      kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
        kaczmarzExpectation (trajPMF k) (fun ω ↦
          megrbkStepRate A B α (C - A * traj ω * B) * ‖traj ω - X_star‖ ^ 2)) ∧
    (∀ k : ℕ,
      kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
        megrbkInitRate A B α ^ (k + 1) * ‖X₀ - X_star‖ ^ 2) ∧
    megrbkInitRate A B α < 1 ∧
    Filter.Tendsto
      (fun k : ℕ ↦ kaczmarzExpectation (trajPMF k) (fun ω ↦ ‖traj ω - X_star‖ ^ 2))
      Filter.atTop (nhds 0) := by
  classical
  intro X_star stepPMF traj trajPMF
  have hA : A ≠ 0 := matrix_ne_zero_of_rows_ne_zero hA_rows
  have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := two_mul_alpha_sub_pos hB hα0 hαB
  have hκ_pos : 0 < frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := frobCondNumber_kronecker_sq_pos hA hB
  have hsol : A * X_star * B = C := leastNormSol_mul_eq_of_isConsistent hcons
  have htraj_mem : ∀ {l : ℕ} (ω : Fin l → m),
      WithLp.toLp 2 (traj ω).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    intro l
    induction l with
    | zero =>
      intro ω
      dsimp only [traj]
      rw [kaczmarzTrajApply_zero]
      exact hX₀
    | succ l ih =>
      intro ω
      dsimp only [traj]
      rw [← Fin.snoc_init_self ω, kaczmarzTrajApply_snoc]
      exact rowBlockStep_vec_mem_range_kronecker A B C α _ (ih (Fin.init ω))
  have htraj_range : ∀ {l : ℕ} (ω : Fin l → m),
      WithLp.toLp 2 (traj ω - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    intro l ω
    rw [Matrix.vec_sub, WithLp.toLp_sub]
    exact Submodule.sub_mem _ (htraj_mem ω) (leastNormSol_vec_mem_range_kronecker A B C)
  have hζ_nonneg : ∀ R : Matrix m n ℝ, 0 ≤ megrbkThreshold A R := by
    intro R
    rw [megrbkThreshold_def]
    have hM_nonneg : 0 ≤
        Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i := by
      obtain ⟨i₀⟩ := ‹Nonempty m›
      exact le_trans (div_nonneg (rowNormSq_nonneg R i₀) (rowNormSq_nonneg A i₀))
        (Finset.le_sup' (fun i : m ↦ rowNormSq R i / rowNormSq A i) (Finset.mem_univ i₀))
    exact mul_nonneg (by positivity)
      (add_nonneg (div_nonneg hM_nonneg (sq_nonneg _)) (one_div_nonneg.mpr (sq_nonneg _)))
  have hbound_init : ∀ (X : Matrix p q ℝ),
      WithLp.toLp 2 (X - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin →
      ∑ i : m, (stepPMF X i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
        megrbkInitRate A B α * ‖X - X_star‖ ^ 2 := by
    intro X hX
    set R := C - A * X * B
    obtain ⟨i_j, hi_j⟩ := megrbkIndexSet_nonempty hA_rows R
    have h1 := greedy_one_step_bound hsol hA_rows hB hα0 hαB hX hi_j (hζ_nonneg R)
      (fun i hi ↦ (mem_megrbkIndexSet A R i).mp hi)
      (fun hS i ↦ megrbkStepPMF_toReal_of_pos hS i)
    by_cases hR : R = 0
    · have hX_eq : X = X_star := by
        have hker0 : A * (X - X_star) * B = 0 := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
          have hR' : C - A * X * B = 0 := hR
          rw [sub_eq_zero] at hR'
          rw [hR', sub_self]
        obtain ⟨_, hker_lb⟩ := norm_mul_mul_sq_ge_of_mem_range_kronecker hA hB hX
        rw [hker0, norm_zero] at hker_lb
        have hcoeff_pos : 0 < ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
          rw [frobenius_div_frobCondNumber_kronecker_sq hA hB]
          have hsA : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
          have hsB : 0 < B.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hB
          exact mul_pos (sq_pos_of_pos hsA) (sq_pos_of_pos hsB)
        have hnorm0 : ‖X - X_star‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖X - X_star‖]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have hstep0 : ∀ i : m, rowBlockStep A B C α i X_star = X_star := by
        intro i
        rw [rowBlockStep_def, hsol, sub_self]
        ext r c
        simp [Matrix.mul_apply, Matrix.vecMulVec]
      rw [hX_eq, sub_self, norm_zero]
      simp [hstep0]
    · have hζ_lb := megrbkThreshold_ge_inv_frobenius_sq hA_rows hR
      have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt (frobenius_norm_sq_pos_of_rows_ne_zero hA_rows)
      have hprod_lb : ‖B‖ ^ 2 ≤ megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2 := by
        rw [frobenius_norm_kronecker_sq]
        calc
          ‖B‖ ^ 2 = (1 / ‖A‖ ^ 2) * (‖A‖ ^ 2 * ‖B‖ ^ 2) := by field_simp [hA_sq_ne]
          _ ≤ megrbkThreshold A R * (‖A‖ ^ 2 * ‖B‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hζ_lb (by positivity)
      have hrate_le :
          1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2 /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤ megrbkInitRate A B α := by
        rw [megrbkInitRate_def]
        have hdiv_le :
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2) /
              frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_lb (le_of_lt hstep_pos))
            (le_of_lt hκ_pos)
        linarith [show (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2 /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
          (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2) /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right hrate_le (sq_nonneg _))
  have hbound_step : ∀ (X : Matrix p q ℝ),
      WithLp.toLp 2 (X - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin →
      ∑ i : m, (stepPMF X i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
        megrbkStepRate A B α (C - A * X * B) * ‖X - X_star‖ ^ 2 := by
    intro X hX
    set R := C - A * X * B
    obtain ⟨i_j, hi_j⟩ := megrbkIndexSet_nonempty hA_rows R
    have h1 := greedy_one_step_bound hsol hA_rows hB hα0 hαB hX hi_j (hζ_nonneg R)
      (fun i hi ↦ (mem_megrbkIndexSet A R i).mp hi)
      (fun hS i ↦ megrbkStepPMF_toReal_of_pos hS i)
    rw [megrbkStepRate_def]
    split_ifs with hR
    · have hX_eq : X = X_star := by
        have hker0 : A * (X - X_star) * B = 0 := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
          have hR' : C - A * X * B = 0 := hR
          rw [sub_eq_zero] at hR'
          rw [hR', sub_self]
        obtain ⟨_, hker_lb⟩ := norm_mul_mul_sq_ge_of_mem_range_kronecker hA hB hX
        rw [hker0, norm_zero] at hker_lb
        have hcoeff_pos : 0 < ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
          rw [frobenius_div_frobCondNumber_kronecker_sq hA hB]
          have hsA : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
          have hsB : 0 < B.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hB
          exact mul_pos (sq_pos_of_pos hsA) (sq_pos_of_pos hsB)
        have hnorm0 : ‖X - X_star‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖X - X_star‖]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have hstep0 : ∀ i : m, rowBlockStep A B C α i X_star = X_star := by
        intro i
        rw [rowBlockStep_def, hsol, sub_self]
        ext r c
        simp [Matrix.mul_apply, Matrix.vecMulVec]
      rw [hX_eq, sub_self, norm_zero]
      simp [hstep0]
    · obtain ⟨hγ_pos, _⟩ := activeRowEnergy_pos_and_le hA_rows hR
      have hζ_lb := megrbkThreshold_ge_half_inv_active hA_rows hR
      have hprod_lb : megrbkPhi A B R ≤ megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2 := by
        rw [megrbkPhi_def, frobenius_norm_kronecker_sq]
        have hγ_ne : activeRowEnergy A R ≠ 0 := ne_of_gt hγ_pos
        have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt (frobenius_norm_sq_pos_of_rows_ne_zero hA_rows)
        calc
          ‖A‖ ^ 2 * ‖B‖ ^ 2 / (2 * activeRowEnergy A R) + ‖B‖ ^ 2 / 2
              = (1 / 2) * (1 / activeRowEnergy A R + 1 / ‖A‖ ^ 2) *
                  (‖A‖ ^ 2 * ‖B‖ ^ 2) := by
                field_simp [hγ_ne, hA_sq_ne]
          _ ≤ megrbkThreshold A R * (‖A‖ ^ 2 * ‖B‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hζ_lb (by positivity)
      have hrate_le :
          1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2 /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤
          1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkPhi A B R /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
        have hdiv_le :
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkPhi A B R /
              frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2) /
              frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_lb (le_of_lt hstep_pos))
            (le_of_lt hκ_pos)
        linarith [show (2 * α - α ^ 2 * B.spectralNorm ^ 2) * megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2 /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
          (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (megrbkThreshold A R * ‖Bᵀ ⊗ₖ A‖ ^ 2) /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right hrate_le (sq_nonneg _))
  have hstep_le_init : ∀ R : Matrix m n ℝ,
      megrbkStepRate A B α R ≤ megrbkInitRate A B α := by
    intro R
    have hcomp := megrbk_rate_le_merbk hA_rows hB hα0 hαB R
    have hident : ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
        (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 :=
      frobenius_div_frobCondNumber_kronecker_sq_eq hA_rows hB
    have hinit : megrbkInitRate A B α =
        1 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
      rw [megrbkInitRate_def, mul_div_assoc, hident]
      ring
    linarith [hcomp.2]
  have hρ0_nonneg : 0 ≤ megrbkInitRate A B α := step_rate_nonneg hA_rows hB α
  have hfull_step : ∀ k : ℕ,
      kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
        kaczmarzExpectation (trajPMF k) (fun ω ↦
          megrbkStepRate A B α (C - A * traj ω * B) * ‖traj ω - X_star‖ ^ 2) := by
    intro k
    dsimp only [trajPMF]
    rw [kaczmarzExpectation_succ_tower]
    refine kaczmarzExpectation_mono _ fun ω ↦ ?_
    have hsnoc : ∀ i : m, traj (Fin.snoc ω i) = rowBlockStep A B C α i (traj ω) := by
      intro i
      dsimp only [traj]
      exact kaczmarzTrajApply_snoc A B C α X₀ ω i
    simp_rw [hsnoc]
    exact hbound_step (traj ω) (htraj_range ω)
  have hgeom : ∀ k : ℕ,
      kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
        megrbkInitRate A B α ^ (k + 1) * ‖X₀ - X_star‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      dsimp only [trajPMF]
      rw [kaczmarzExpectation_succ_tower, kaczmarzExpectation_zero]
      dsimp only [traj]
      rw [kaczmarzTrajApply_zero, pow_one]
      have hX₀_range :
          WithLp.toLp 2 (X₀ - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
        simpa [traj, kaczmarzTrajApply_zero] using htraj_range (l := 0) Fin.elim0
      have h0 := hbound_init X₀ hX₀_range
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h0
      rw [kaczmarzTrajApply_snoc, kaczmarzTrajApply_zero]
    | succ k ih =>
      have h1 := hfull_step (k + 1)
      have h2 :
          kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦
            megrbkStepRate A B α (C - A * traj ω * B) * ‖traj ω - X_star‖ ^ 2) ≤
          kaczmarzExpectation (trajPMF (k + 1))
            (fun ω ↦ megrbkInitRate A B α * ‖traj ω - X_star‖ ^ 2) :=
        kaczmarzExpectation_mono _ fun ω ↦
          mul_le_mul_of_nonneg_right (hstep_le_init _) (sq_nonneg _)
      have hpull :
          kaczmarzExpectation (trajPMF (k + 1))
            (fun ω ↦ megrbkInitRate A B α * ‖traj ω - X_star‖ ^ 2) =
          megrbkInitRate A B α *
            kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) := by
        rw [kaczmarzExpectation_def, kaczmarzExpectation_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [hpull] at h2
      calc
        kaczmarzExpectation (trajPMF (k + 2)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2)
            ≤ megrbkInitRate A B α *
                kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) :=
              h1.trans h2
        _ ≤ megrbkInitRate A B α * (megrbkInitRate A B α ^ (k + 1) * ‖X₀ - X_star‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ih hρ0_nonneg
        _ = megrbkInitRate A B α ^ (k + 2) * ‖X₀ - X_star‖ ^ 2 := by ring
  have hρ0_lt_one : megrbkInitRate A B α < 1 := by
    rw [megrbkInitRate_def]
    have hB_sq_pos : 0 < ‖B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB)
    have hterm_pos :
        0 < (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
      div_pos (mul_pos hstep_pos hB_sq_pos) hκ_pos
    linarith
  have htendsto :
      Filter.Tendsto
        (fun k : ℕ ↦ kaczmarzExpectation (trajPMF k) (fun ω ↦ ‖traj ω - X_star‖ ^ 2))
        Filter.atTop (nhds 0) :=
    tendsto_zero_of_nonneg_le_pow_mul hρ0_nonneg hρ0_lt_one
      (fun k ↦ kaczmarzExpectation_nonneg _ fun _ ↦ sq_nonneg _) hgeom
  refine ⟨?_, ?_, hfull_step, hgeom, hρ0_lt_one, htendsto⟩
  · simpa [pow_one] using hgeom 0
  · intro k ω
    exact hbound_step (traj ω) (htraj_range ω)

/-- **Theorem 4.5** (eqs. (4.13)–(4.15)): when `A * X * B = C` is consistent, `A` has nonzero
rows, `B ≠ 0`, `0 < α < 2 / ‖B‖₂²`, `θ ∈ (0, 1)`, and `vec(X⁰) ∈ R(B ⊗ Aᵀ)`, the ME-RGRBK
iterates satisfy:
1. Initial step bound (eq. (4.13)): `E[‖X¹ - X_*‖_F²] ≤ ρ_0 ‖X⁰ - X_*‖_F²`.
2. Conditional step bound (eq. (4.14)): `E_k[‖X^{k+1} - X_*‖_F²] ≤ ρ_{k,θ} ‖X^k - X_*‖_F²`.
3. Geometric convergence (corrected eq. (4.15)):
   `E[‖X^{k+1} - X_*‖_F²] ≤ ρ_0^{k+1} ‖X⁰ - X_*‖_F²` with `ρ_0 < 1`, and
   `lim_{k → ∞} E[‖X^k - X_*‖_F²] = 0`. -/
theorem theorem_4_5_mergrbk_convergence [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ}
    (hcons : IsConsistent A B C) (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {X₀ : Matrix p q ℝ}
    (hX₀ : WithLp.toLp 2 X₀.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin) :
    let X_star := leastNormSol A B C
    let stepPMF := fun X : Matrix p q ℝ ↦ mergrbkStepPMF A (C - A * X * B) θ
    let traj : ∀ {k : ℕ}, (Fin k → m) → Matrix p q ℝ := kaczmarzTrajApply A B C α X₀
    let trajPMF := kaczmarzTrajPMF A B C α X₀ stepPMF
    (kaczmarzExpectation (trajPMF 1) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
      megrbkInitRate A B α * ‖X₀ - X_star‖ ^ 2) ∧
    (∀ (k : ℕ) (ω : Fin k → m),
      ∑ i : m, (stepPMF (traj ω) i).toReal * ‖rowBlockStep A B C α i (traj ω) - X_star‖ ^ 2 ≤
        mergrbkStepRate A B α (C - A * traj ω * B) θ * ‖traj ω - X_star‖ ^ 2) ∧
    (∀ k : ℕ,
      kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
        kaczmarzExpectation (trajPMF k) (fun ω ↦
          mergrbkStepRate A B α (C - A * traj ω * B) θ * ‖traj ω - X_star‖ ^ 2)) ∧
    (∀ k : ℕ,
      kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
        megrbkInitRate A B α ^ (k + 1) * ‖X₀ - X_star‖ ^ 2) ∧
    megrbkInitRate A B α < 1 ∧
    Filter.Tendsto
      (fun k : ℕ ↦ kaczmarzExpectation (trajPMF k) (fun ω ↦ ‖traj ω - X_star‖ ^ 2))
      Filter.atTop (nhds 0) := by
  classical
  intro X_star stepPMF traj trajPMF
  have hA : A ≠ 0 := matrix_ne_zero_of_rows_ne_zero hA_rows
  have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := two_mul_alpha_sub_pos hB hα0 hαB
  have hκ_pos : 0 < frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := frobCondNumber_kronecker_sq_pos hA hB
  have hsol : A * X_star * B = C := leastNormSol_mul_eq_of_isConsistent hcons
  have htraj_mem : ∀ {l : ℕ} (ω : Fin l → m),
      WithLp.toLp 2 (traj ω).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    intro l
    induction l with
    | zero =>
      intro ω
      dsimp only [traj]
      rw [kaczmarzTrajApply_zero]
      exact hX₀
    | succ l ih =>
      intro ω
      dsimp only [traj]
      rw [← Fin.snoc_init_self ω, kaczmarzTrajApply_snoc]
      exact rowBlockStep_vec_mem_range_kronecker A B C α _ (ih (Fin.init ω))
  have htraj_range : ∀ {l : ℕ} (ω : Fin l → m),
      WithLp.toLp 2 (traj ω - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    intro l ω
    rw [Matrix.vec_sub, WithLp.toLp_sub]
    exact Submodule.sub_mem _ (htraj_mem ω) (leastNormSol_vec_mem_range_kronecker A B C)
  have hξ_nonneg : ∀ R : Matrix m n ℝ, 0 ≤ mergrbkThreshold A R θ := by
    intro R
    rw [mergrbkThreshold_def]
    have hM_nonneg : 0 ≤
        Finset.univ.sup' Finset.univ_nonempty fun i : m ↦ rowNormSq R i / rowNormSq A i := by
      obtain ⟨i₀⟩ := ‹Nonempty m›
      exact le_trans (div_nonneg (rowNormSq_nonneg R i₀) (rowNormSq_nonneg A i₀))
        (Finset.le_sup' (fun i : m ↦ rowNormSq R i / rowNormSq A i) (Finset.mem_univ i₀))
    exact add_nonneg (mul_nonneg (div_nonneg (le_of_lt hθ0) (sq_nonneg _)) hM_nonneg)
      (div_nonneg (sub_nonneg.mpr (le_of_lt hθ1)) (sq_nonneg _))
  have hbound_init : ∀ (X : Matrix p q ℝ),
      WithLp.toLp 2 (X - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin →
      ∑ i : m, (stepPMF X i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
        megrbkInitRate A B α * ‖X - X_star‖ ^ 2 := by
    intro X hX
    set R := C - A * X * B
    obtain ⟨i_j, hi_j⟩ := mergrbkIndexSet_nonempty hA_rows R (le_of_lt hθ1)
    have h1 := greedy_one_step_bound hsol hA_rows hB hα0 hαB hX hi_j (hξ_nonneg R)
      (fun i hi ↦ (mem_mergrbkIndexSet A R θ i).mp hi)
      (fun hS i ↦ mergrbkStepPMF_toReal_of_pos hS i)
    by_cases hR : R = 0
    · have hX_eq : X = X_star := by
        have hker0 : A * (X - X_star) * B = 0 := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
          have hR' : C - A * X * B = 0 := hR
          rw [sub_eq_zero] at hR'
          rw [hR', sub_self]
        obtain ⟨_, hker_lb⟩ := norm_mul_mul_sq_ge_of_mem_range_kronecker hA hB hX
        rw [hker0, norm_zero] at hker_lb
        have hcoeff_pos : 0 < ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
          rw [frobenius_div_frobCondNumber_kronecker_sq hA hB]
          have hsA : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
          have hsB : 0 < B.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hB
          exact mul_pos (sq_pos_of_pos hsA) (sq_pos_of_pos hsB)
        have hnorm0 : ‖X - X_star‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖X - X_star‖]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have hstep0 : ∀ i : m, rowBlockStep A B C α i X_star = X_star := by
        intro i
        rw [rowBlockStep_def, hsol, sub_self]
        ext r c
        simp [Matrix.mul_apply, Matrix.vecMulVec]
      rw [hX_eq, sub_self, norm_zero]
      simp [hstep0]
    · have hξ_lb : 1 / ‖A‖ ^ 2 ≤ mergrbkThreshold A R θ := by
        have h1 := mergrbkThreshold_ge_inv_active hA_rows hR (le_of_lt hθ0)
        obtain ⟨hγ_pos, hγ_le⟩ := activeRowEnergy_pos_and_le hA_rows hR
        have hinv_le : 1 / ‖A‖ ^ 2 ≤ 1 / activeRowEnergy A R :=
          one_div_le_one_div_of_le hγ_pos hγ_le
        have hmul : θ * (1 / ‖A‖ ^ 2) ≤ θ * (1 / activeRowEnergy A R) :=
          mul_le_mul_of_nonneg_left hinv_le (le_of_lt hθ0)
        linarith [show θ * (1 / activeRowEnergy A R) = θ / activeRowEnergy A R by ring,
          show θ * (1 / ‖A‖ ^ 2) + (1 - θ) / ‖A‖ ^ 2 = 1 / ‖A‖ ^ 2 by ring]
      have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt (frobenius_norm_sq_pos_of_rows_ne_zero hA_rows)
      have hprod_lb : ‖B‖ ^ 2 ≤ mergrbkThreshold A R θ * ‖Bᵀ ⊗ₖ A‖ ^ 2 := by
        rw [frobenius_norm_kronecker_sq]
        calc
          ‖B‖ ^ 2 = (1 / ‖A‖ ^ 2) * (‖A‖ ^ 2 * ‖B‖ ^ 2) := by field_simp [hA_sq_ne]
          _ ≤ mergrbkThreshold A R θ * (‖A‖ ^ 2 * ‖B‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hξ_lb (by positivity)
      have hrate_le :
          1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkThreshold A R θ * ‖Bᵀ ⊗ₖ A‖ ^ 2 /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤ megrbkInitRate A B α := by
        rw [megrbkInitRate_def]
        have hdiv_le :
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (mergrbkThreshold A R θ * ‖Bᵀ ⊗ₖ A‖ ^ 2) /
              frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_lb (le_of_lt hstep_pos))
            (le_of_lt hκ_pos)
        linarith [show (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkThreshold A R θ *
            ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
          (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (mergrbkThreshold A R θ * ‖Bᵀ ⊗ₖ A‖ ^ 2) /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right hrate_le (sq_nonneg _))
  have hbound_step : ∀ (X : Matrix p q ℝ),
      WithLp.toLp 2 (X - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin →
      ∑ i : m, (stepPMF X i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
        mergrbkStepRate A B α (C - A * X * B) θ * ‖X - X_star‖ ^ 2 := by
    intro X hX
    set R := C - A * X * B
    obtain ⟨i_j, hi_j⟩ := mergrbkIndexSet_nonempty hA_rows R (le_of_lt hθ1)
    have h1 := greedy_one_step_bound hsol hA_rows hB hα0 hαB hX hi_j (hξ_nonneg R)
      (fun i hi ↦ (mem_mergrbkIndexSet A R θ i).mp hi)
      (fun hS i ↦ mergrbkStepPMF_toReal_of_pos hS i)
    rw [mergrbkStepRate_def]
    split_ifs with hR
    · have hX_eq : X = X_star := by
        have hker0 : A * (X - X_star) * B = 0 := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
          have hR' : C - A * X * B = 0 := hR
          rw [sub_eq_zero] at hR'
          rw [hR', sub_self]
        obtain ⟨_, hker_lb⟩ := norm_mul_mul_sq_ge_of_mem_range_kronecker hA hB hX
        rw [hker0, norm_zero] at hker_lb
        have hcoeff_pos : 0 < ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
          rw [frobenius_div_frobCondNumber_kronecker_sq hA hB]
          have hsA : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
          have hsB : 0 < B.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hB
          exact mul_pos (sq_pos_of_pos hsA) (sq_pos_of_pos hsB)
        have hnorm0 : ‖X - X_star‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖X - X_star‖]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
      have hstep0 : ∀ i : m, rowBlockStep A B C α i X_star = X_star := by
        intro i
        rw [rowBlockStep_def, hsol, sub_self]
        ext r c
        simp [Matrix.mul_apply, Matrix.vecMulVec]
      rw [hX_eq, sub_self, norm_zero]
      simp [hstep0]
    · obtain ⟨hγ_pos, _⟩ := activeRowEnergy_pos_and_le hA_rows hR
      have hξ_lb := mergrbkThreshold_ge_inv_active hA_rows hR (le_of_lt hθ0)
      have hprod_lb : mergrbkPhi A B R θ ≤ mergrbkThreshold A R θ * ‖Bᵀ ⊗ₖ A‖ ^ 2 := by
        rw [mergrbkPhi_def, frobenius_norm_kronecker_sq]
        have hγ_ne : activeRowEnergy A R ≠ 0 := ne_of_gt hγ_pos
        have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt (frobenius_norm_sq_pos_of_rows_ne_zero hA_rows)
        calc
          θ * (‖A‖ ^ 2 * ‖B‖ ^ 2) / activeRowEnergy A R + (1 - θ) * ‖B‖ ^ 2
              = (θ / activeRowEnergy A R + (1 - θ) / ‖A‖ ^ 2) *
                  (‖A‖ ^ 2 * ‖B‖ ^ 2) := by
                field_simp [hγ_ne, hA_sq_ne]
          _ ≤ mergrbkThreshold A R θ * (‖A‖ ^ 2 * ‖B‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hξ_lb (by positivity)
      have hrate_le :
          1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkThreshold A R θ * ‖Bᵀ ⊗ₖ A‖ ^ 2 /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤
          1 - (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkPhi A B R θ /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 := by
        have hdiv_le :
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkPhi A B R θ /
              frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 ≤
            (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (mergrbkThreshold A R θ * ‖Bᵀ ⊗ₖ A‖ ^ 2) /
              frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_lb (le_of_lt hstep_pos))
            (le_of_lt hκ_pos)
        linarith [show (2 * α - α ^ 2 * B.spectralNorm ^ 2) * mergrbkThreshold A R θ *
            ‖Bᵀ ⊗ₖ A‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
          (2 * α - α ^ 2 * B.spectralNorm ^ 2) * (mergrbkThreshold A R θ * ‖Bᵀ ⊗ₖ A‖ ^ 2) /
            frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right hrate_le (sq_nonneg _))
  have hstep_le_init : ∀ R : Matrix m n ℝ,
      mergrbkStepRate A B α R θ ≤ megrbkInitRate A B α := by
    intro R
    have hcomp := mergrbk_rate_le_merbk hA_rows hB hα0 hαB R (le_of_lt hθ0)
    have hA_sq_ne : ‖A‖ ^ 2 ≠ 0 := ne_of_gt (frobenius_norm_sq_pos_of_rows_ne_zero hA_rows)
    have hident : ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 =
        (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
      have hκ := frobenius_div_frobCondNumber_kronecker_sq hA hB
      rw [frobenius_norm_kronecker_sq] at hκ
      calc
        ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2
            = (‖A‖ ^ 2 * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2) / ‖A‖ ^ 2 := by
              field_simp [hA_sq_ne]
        _ = (A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2) / ‖A‖ ^ 2 := by rw [hκ]
        _ = (1 / ‖A‖ ^ 2) * A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by ring
    have hinit : megrbkInitRate A B α =
        1 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 := by
      rw [megrbkInitRate_def, mul_div_assoc, hident]
      ring
    linarith
  have hρ0_nonneg : 0 ≤ megrbkInitRate A B α := step_rate_nonneg hA_rows hB α
  have hfull_step : ∀ k : ℕ,
      kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
        kaczmarzExpectation (trajPMF k) (fun ω ↦
          mergrbkStepRate A B α (C - A * traj ω * B) θ * ‖traj ω - X_star‖ ^ 2) := by
    intro k
    dsimp only [trajPMF]
    rw [kaczmarzExpectation_succ_tower]
    refine kaczmarzExpectation_mono _ fun ω ↦ ?_
    have hsnoc : ∀ i : m, traj (Fin.snoc ω i) = rowBlockStep A B C α i (traj ω) := by
      intro i
      dsimp only [traj]
      exact kaczmarzTrajApply_snoc A B C α X₀ ω i
    simp_rw [hsnoc]
    exact hbound_step (traj ω) (htraj_range ω)
  have hgeom : ∀ k : ℕ,
      kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) ≤
        megrbkInitRate A B α ^ (k + 1) * ‖X₀ - X_star‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      dsimp only [trajPMF]
      rw [kaczmarzExpectation_succ_tower, kaczmarzExpectation_zero]
      dsimp only [traj]
      rw [kaczmarzTrajApply_zero, pow_one]
      have hX₀_range :
          WithLp.toLp 2 (X₀ - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
        simpa [traj, kaczmarzTrajApply_zero] using htraj_range (l := 0) Fin.elim0
      have h0 := hbound_init X₀ hX₀_range
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h0
      rw [kaczmarzTrajApply_snoc, kaczmarzTrajApply_zero]
    | succ k ih =>
      have h1 := hfull_step (k + 1)
      have h2 :
          kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦
            mergrbkStepRate A B α (C - A * traj ω * B) θ * ‖traj ω - X_star‖ ^ 2) ≤
          kaczmarzExpectation (trajPMF (k + 1))
            (fun ω ↦ megrbkInitRate A B α * ‖traj ω - X_star‖ ^ 2) :=
        kaczmarzExpectation_mono _ fun ω ↦
          mul_le_mul_of_nonneg_right (hstep_le_init _) (sq_nonneg _)
      have hpull :
          kaczmarzExpectation (trajPMF (k + 1))
            (fun ω ↦ megrbkInitRate A B α * ‖traj ω - X_star‖ ^ 2) =
          megrbkInitRate A B α *
            kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) := by
        rw [kaczmarzExpectation_def, kaczmarzExpectation_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [hpull] at h2
      calc
        kaczmarzExpectation (trajPMF (k + 2)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2)
            ≤ megrbkInitRate A B α *
                kaczmarzExpectation (trajPMF (k + 1)) (fun ω ↦ ‖traj ω - X_star‖ ^ 2) :=
              h1.trans h2
        _ ≤ megrbkInitRate A B α * (megrbkInitRate A B α ^ (k + 1) * ‖X₀ - X_star‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ih hρ0_nonneg
        _ = megrbkInitRate A B α ^ (k + 2) * ‖X₀ - X_star‖ ^ 2 := by ring
  have hρ0_lt_one : megrbkInitRate A B α < 1 := by
    rw [megrbkInitRate_def]
    have hB_sq_pos : 0 < ‖B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB)
    have hterm_pos :
        0 < (2 * α - α ^ 2 * B.spectralNorm ^ 2) * ‖B‖ ^ 2 / frobCondNumber (Bᵀ ⊗ₖ A) ^ 2 :=
      div_pos (mul_pos hstep_pos hB_sq_pos) hκ_pos
    linarith
  have htendsto :
      Filter.Tendsto
        (fun k : ℕ ↦ kaczmarzExpectation (trajPMF k) (fun ω ↦ ‖traj ω - X_star‖ ^ 2))
        Filter.atTop (nhds 0) :=
    tendsto_zero_of_nonneg_le_pow_mul hρ0_nonneg hρ0_lt_one
      (fun k ↦ kaczmarzExpectation_nonneg _ fun _ ↦ sq_nonneg _) hgeom
  refine ⟨?_, ?_, hfull_step, hgeom, hρ0_lt_one, htendsto⟩
  · simpa [pow_one] using hgeom 0
  · intro k ω
    exact hbound_step (traj ω) (htraj_range ω)

end GreedyConvergence

end

end Papers.arxiv_2408_05444
