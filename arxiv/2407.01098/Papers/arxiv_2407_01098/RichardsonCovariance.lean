module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassilis Kalantzis, Yuanzhe Xi, Lior
   Horesh, Yousef Saad, "Straggler-Tolerant Stationary Methods for Linear Systems",
   arXiv:2407.01098, https://arxiv.org/abs/2407.01098, DOI: https://doi.org/10.1137/24m1673346.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Papers.arxiv_2407_01098.SamplingRealizations

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Iteration-Count Effects and Covariance Structure for Straggler Richardson (`arXiv:2407.01098`)

Analytical identities and asymptotic limits for straggler-tolerant Richardson iteration starting
from $\widehat{z}_0 = \omega v$ (`arXiv:2407.01098`):
1. Random iteration matrices `stragglerIterMatrix` ($I - \widehat{\omega} D_{\mathcal{T}} A$),
   cumulative product sums `stragglerMatrixSum` ($F_m$), and $\widehat{z}_m = \omega (F_m + I) v$.
2. Finite Neumann-series expectation $\mathbb{E}[\widehat{z}_m]$, nonsingular closed form, limits
   $\mathbb{E}[\widehat{z}_m] \to A^{-1} v$,
   $\mathbb{E}[\widehat{z}_m]\mathbb{E}[\widehat{z}_m]^{\top} \to A^{-1} v v^{\top} A^{-\top}$,
   and $\mathbb{E}[F_m] \to (\omega A)^{-1} - I$.
3. Covariance decompositions via `ProbabilityTheory.vecCov` and `ProbabilityTheory.vecCrossCov`,
   the four-term second-moment decomposition of $\mathbb{E}[\widehat{z}_m \widehat{z}_m^{\top}]$,
   constant outer-product factorizations, and asymptotic isolation of
   $\omega^2 \mathbb{E}[F_m v v^{\top} F_m^{\top}]$.
4. Double-sum expansion $\mathbb{E}[F_m v v^{\top} F_m^{\top}] = \sum_{j,k} E_{jk}$ via
   `stragglerProdMoment`, cross-covariance decomposition $E_{jk} = \mu_j \mu_k^{\top} + C_{jk}$,
   and vanishing of the deterministic rank-one term as $m \to \infty$ for fixed $j, k$.

## Main declarations

- `Papers.arxiv_2407_01098.stragglerIterMatrix`, `Papers.arxiv_2407_01098.stragglerMatrixSum`,
  `Papers.arxiv_2407_01098.stragglerMatrixSum_eq_sum_Icc`,
  `Papers.arxiv_2407_01098.stragglerRichardsonIter_smul_eq_stragglerMatrixSum`.
- `Papers.arxiv_2407_01098.integral_stragglerRichardsonIter_smul_eq_geom_sum`,
  `Papers.arxiv_2407_01098.geom_sum_one_sub_expected_smul_eq`,
  `Papers.arxiv_2407_01098.integral_stragglerRichardsonIter_smul_eq_inv_mul`,
  `Papers.arxiv_2407_01098.tendsto_integral_stragglerRichardsonIter_smul`,
  `Papers.arxiv_2407_01098.tendsto_vecMulVec_integral_stragglerRichardsonIter_smul`.
- `Papers.arxiv_2407_01098.integral_vecMulVec_stragglerRichardsonIter_smul_eq_factored`,
  `Papers.arxiv_2407_01098.integral_vecMulVec_stragglerRichardsonIter_smul_eq_four_terms`,
  `Papers.arxiv_2407_01098.integral_stragglerMatrixSum`,
  `Papers.arxiv_2407_01098.tendsto_integral_stragglerMatrixSum`,
  `Papers.arxiv_2407_01098.tendsto_vecCov_sub_smul_quad_moment`.
- `Papers.arxiv_2407_01098.stragglerProdMoment`,
  `Papers.arxiv_2407_01098.stragglerProdMoment_eq_vecMulVec_integral_add_vecCrossCov`,
  `Papers.arxiv_2407_01098.integral_stragglerMatrixSum_vecMulVec_mul_transpose`,
  `Papers.arxiv_2407_01098.stragglerProdMoment_eq_add_vecCrossCov`,
  `Papers.arxiv_2407_01098.tendsto_expected_pow_vecMulVec_expected_pow_transpose`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2407.01098`) Section 3.3
(`\label{eq:variance}`,
lines 553–656).

## Formalization Notes

None in the analytical identities and limits covered by this module.
-/

public section

namespace Papers.arxiv_2407_01098

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator BigOperators

section StragglerMatrixSum

/-- Single-step straggler Richardson iteration matrix $I - \widehat{\omega} D_U A$. -/
def stragglerIterMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : Finset ι) : Matrix ι ι R :=
  1 - ω_hat • (rowSelectionMatrix (R := R) U * A)

theorem stragglerIterMatrix_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : Finset ι) :
    stragglerIterMatrix A ω_hat U = 1 - ω_hat • (rowSelectionMatrix (R := R) U * A) := by rfl

/-- Splitting identity $I - \widehat{\omega} D_U A = I - \widehat{\omega} A + E_U$. -/
theorem stragglerIterMatrix_eq_add_errMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (ω_hat : R) (U : Finset ι) :
    stragglerIterMatrix A ω_hat U = 1 - ω_hat • A + errMatrix A ω_hat U := by
  rw [stragglerIterMatrix_def, one_sub_smul_rowSelectionMatrix_mul_eq]

/-- Cumulative random iteration-matrix sum $F_m = \sum_{j=0}^{m-1} \mathrm{revProd}(M, j, m - j)$
(0-indexed form of $\sum_{j=1}^m \prod_{i=j}^m (I - \widehat{\omega} A + E_i)$). -/
def stragglerMatrixSum {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : ℕ → Finset ι) (m : ℕ) : Matrix ι ι R :=
  ∑ j ∈ Finset.range m, revProd (fun i ↦ stragglerIterMatrix A ω_hat (U i)) j (m - j)

theorem stragglerMatrixSum_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : ℕ → Finset ι) (m : ℕ) :
    stragglerMatrixSum A ω_hat U m =
      ∑ j ∈ Finset.range m, revProd (fun i ↦ stragglerIterMatrix A ω_hat (U i)) j (m - j) := by rfl

@[simp, grind =]
theorem stragglerMatrixSum_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : ℕ → Finset ι) :
    stragglerMatrixSum A ω_hat U 0 = 0 := by simp [stragglerMatrixSum_def]

private lemma stragglerMatrixSum_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : ℕ → Finset ι) (m : ℕ) :
    stragglerMatrixSum A ω_hat U (m + 1) =
      stragglerIterMatrix A ω_hat (U m) * (stragglerMatrixSum A ω_hat U m + 1) := by
  rw [stragglerMatrixSum_def, Finset.sum_range_succ, show m + 1 - m = 1 by omega, revProd_one,
    mul_add, mul_one, stragglerMatrixSum_def, Finset.mul_sum]
  refine congrArg (· + stragglerIterMatrix A ω_hat (U m)) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have := Finset.mem_range.mp hj
  rw [show m + 1 - j = (m - j) + 1 by omega, revProd_succ, show j + (m - j) = m by omega]

/-- Reindexing of `stragglerMatrixSum` by product length $k = m - j \in \{1, \dots, m\}$. -/
theorem stragglerMatrixSum_eq_sum_Icc {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : ℕ → Finset ι) (m : ℕ) :
    stragglerMatrixSum A ω_hat U m =
      ∑ k ∈ Finset.Icc 1 m, revProd (fun i ↦ stragglerIterMatrix A ω_hat (U i)) (m - k) k := by
  rw [stragglerMatrixSum_def]
  refine Finset.sum_bij (fun j _ ↦ m - j)
    (fun j hj ↦ by have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun k hk ↦ by
      have := Finset.mem_Icc.mp hk; exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩)
    fun j hj ↦ by have := Finset.mem_range.mp hj; rw [show m - (m - j) = j by omega]

/-- Pathwise identity $\widehat{z}_m = \omega (F_m + I) v$ when $\widehat{z}_0 = \omega v$. -/
theorem stragglerRichardsonIter_smul_eq_stragglerMatrixSum {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (ω_hat ω : R) (v : ι → R) (U : ℕ → Finset ι) (m : ℕ) :
    stragglerRichardsonIter A ω_hat ω v U (ω • v) m =
      ω • ((stragglerMatrixSum A ω_hat U m + 1) *ᵥ v) := by
  induction m with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih =>
    rw [stragglerRichardsonIter_succ, stragglerRichardsonStep_def, ← stragglerIterMatrix_def, ih,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, stragglerMatrixSum_succ, Matrix.add_mulVec,
      Matrix.one_mulVec, smul_add]

/-- Uniform Euclidean operator-norm bound $\|I - \widehat{\omega} D_U A\| \le
1 + |\widehat{\omega}| \|A\|$. -/
theorem l2_opNorm_stragglerIterMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) (U : Finset ι) :
    ‖stragglerIterMatrix A ω_hat U‖ ≤ 1 + |ω_hat| * ‖A‖ := by
  rw [stragglerIterMatrix_def]
  have h1 : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 :=
    rowSelectionMatrix_univ (ι := ι) (R := ℝ) ▸ l2_opNorm_rowSelectionMatrix_le_one Finset.univ
  have hDA : ‖rowSelectionMatrix (R := ℝ) U * A‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (l2_opNorm_rowSelectionMatrix_le_one U)
      (norm_nonneg A)).trans (one_mul _).le)
  calc ‖(1 : Matrix ι ι ℝ) - ω_hat • (rowSelectionMatrix (R := ℝ) U * A)‖
      ≤ ‖(1 : Matrix ι ι ℝ)‖ + ‖ω_hat • (rowSelectionMatrix (R := ℝ) U * A)‖ := norm_sub_le _ _
    _ = ‖(1 : Matrix ι ι ℝ)‖ + |ω_hat| * ‖rowSelectionMatrix (R := ℝ) U * A‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 + |ω_hat| * ‖A‖ := add_le_add h1 (mul_le_mul_of_nonneg_left hDA (abs_nonneg ω_hat))

end StragglerMatrixSum

section HelpersAndIntegrability

private lemma vecMulVec_mulVec_mulVec {ι R : Type*} [Fintype ι] [CommSemiring R]
    (P Q : Matrix ι ι R) (v w : ι → R) :
    Matrix.vecMulVec (P *ᵥ v) (Q *ᵥ w) = P * Matrix.vecMulVec v w * Qᵀ := by
  ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_smul_smul {ι R : Type*} [CommSemiring R] (a b : R) (v w : ι → R) :
    Matrix.vecMulVec (a • v) (b • w) = (a * b) • Matrix.vecMulVec v w := by
  ext i j; simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma continuous_vecMulVec {ι : Type*} :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ Matrix.vecMulVec p.1 p.2 :=
  continuous_matrix fun i j ↦ by
    change Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 i * p.2 j; fun_prop

private lemma continuous_matrixTranspose {ι : Type*} :
    Continuous (Matrix.transpose : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
  continuous_matrix fun i j ↦ by change Continuous fun M : Matrix ι ι ℝ ↦ M j i; fun_prop

private lemma ratio_mul_unbiased_eq_omega {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (h0 : IsCondUniformSubset μ (T 0) (S 0)) {ω_hat ω : ℝ}
    (hω_hat : ω_hat = ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ω) :
    ((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat = ω := by
  have _hne : Nonempty ι := h0.nonempty
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ ≠ 0 := h0.integral_T_pos.ne'
  rw [hω_hat]; field_simp

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [DecidableEq ι]

private lemma isUnit_smul_matrix {A : Matrix ι ι ℝ} {c : ℝ} (hc : c ≠ 0) (hA : IsUnit A) :
    IsUnit (c • A) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢; rw [Matrix.det_smul]
  exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hc)) hA

private lemma smul_matrix_inv {A : Matrix ι ι ℝ} {c : ℝ} (hc : c ≠ 0) (hA : IsUnit A) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hdet : IsUnit (c • A).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_matrix hc hA)
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hmul : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hdetA]
  calc (c • A)⁻¹ = (c • A)⁻¹ * ((c • A) * (c⁻¹ • A⁻¹)) := by rw [hmul, Matrix.mul_one]
    _ = c⁻¹ • A⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma ne_zero_and_isUnit_of_spectralRadius_lt_one [Nonempty ι] {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) : ω ≠ 0 ∧ IsUnit A := by
  have hUnit : IsUnit (ω • A) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_spectralRadius_map_lt_one hrho
  have hdet : (ω • A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  rw [Matrix.det_smul] at hdet
  exact ⟨fun h0 ↦ left_ne_zero_of_mul hdet (by rw [h0, zero_pow Fintype.card_ne_zero]),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet))⟩

private lemma tendsto_geom_sum_succ {A : Matrix ι ι ℝ} {ω : ℝ}
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), (1 - ω • A) ^ k) atTop (𝓝 (ω • A)⁻¹) := by
  simpa only [sub_sub_cancel, Function.comp_def] using
    (tendsto_geom_sum_of_spectralRadius_map_lt_one hrho).comp (tendsto_add_atTop_nat 1)

private lemma sum_Icc_one_eq_sum_range_sub_one (G : Matrix ι ι ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, G ^ j = (∑ k ∈ Finset.range (m + 1), G ^ k) - 1 := by
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero, add_comm, add_sub_cancel_right]

private lemma l2_opNorm_revProd_stragglerIterMatrix_le
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) (U : ℕ → Finset ι) (j k : ℕ) :
    ‖revProd (fun i ↦ stragglerIterMatrix A ω_hat (U i)) j k‖ ≤ (1 + |ω_hat| * ‖A‖) ^ k := by
  induction k with
  | zero =>
    rw [revProd_zero, pow_zero, ← rowSelectionMatrix_univ]
    exact l2_opNorm_rowSelectionMatrix_le_one Finset.univ
  | succ k ih =>
    rw [revProd_succ, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul
      (l2_opNorm_stragglerIterMatrix_le A ω_hat (U (j + k))) ih (norm_nonneg _) (by positivity))

private lemma measurable_revProd_stragglerIterMatrix {S : ℕ → Ω → Finset ι}
    (hMeasS : ∀ i, Measurable (S i)) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (j k : ℕ) :
    Measurable fun ω₀ ↦ revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j k :=
  measurable_matrixRevProd
    (fun i ↦ (Measurable.of_discrete (f := stragglerIterMatrix A ω_hat)).comp (hMeasS i)) j k

private lemma integrable_revProd_stragglerIterMatrix [IsProbabilityMeasure μ]
    {S : ℕ → Ω → Finset ι} (hMeasS : ∀ i, Measurable (S i))
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) (j k : ℕ) :
    Integrable (fun ω₀ ↦ revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j k) μ :=
  Integrable.of_bound
    (measurable_revProd_stragglerIterMatrix hMeasS A ω_hat j k).aestronglyMeasurable
    ((1 + |ω_hat| * ‖A‖) ^ k) (Eventually.of_forall fun ω₀ ↦
      l2_opNorm_revProd_stragglerIterMatrix_le A ω_hat (fun i ↦ S i ω₀) j k)

private lemma integrable_stragglerMatrixSum [IsProbabilityMeasure μ] {S : ℕ → Ω → Finset ι}
    (hMeasS : ∀ i, Measurable (S i)) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (m : ℕ) :
    Integrable (fun ω₀ ↦ stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m) μ := by
  simp_rw [stragglerMatrixSum_def]
  exact integrable_finsetSum _ fun j _ ↦
    integrable_revProd_stragglerIterMatrix hMeasS A ω_hat j (m - j)

private lemma integrable_quad_matrix [IsProbabilityMeasure μ] {P Q : Ω → Matrix ι ι ℝ}
    (hMP : Measurable P) (hMQ : Measurable Q) {BP BQ : ℝ}
    (hBP : ∀ ω₀, ‖P ω₀‖ ≤ BP) (hBQ : ∀ ω₀, ‖Q ω₀‖ ≤ BQ) (V : Matrix ι ι ℝ) :
    Integrable (fun ω₀ ↦ P ω₀ * V * (Q ω₀)ᵀ) μ := by
  refine Integrable.of_bound
    ((hMP.mul measurable_const).mul
      (continuous_matrixTranspose.measurable.comp hMQ)).aestronglyMeasurable
    (BP * ‖V‖ * BQ) (Eventually.of_forall fun ω₀ ↦ ?_)
  have hBP₀ : 0 ≤ BP := (norm_nonneg (P ω₀)).trans (hBP ω₀)
  have hQt : ‖(Q ω₀)ᵀ‖ = ‖Q ω₀‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  calc ‖P ω₀ * V * (Q ω₀)ᵀ‖ ≤ ‖P ω₀ * V‖ * ‖(Q ω₀)ᵀ‖ := norm_mul_le _ _
    _ ≤ (‖P ω₀‖ * ‖V‖) * ‖Q ω₀‖ := by
        rw [hQt]; exact mul_le_mul (norm_mul_le _ _) le_rfl (norm_nonneg _) (by positivity)
    _ ≤ (BP * ‖V‖) * BQ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hBP ω₀) (norm_nonneg V)) (hBQ ω₀)
          (norm_nonneg _) (mul_nonneg hBP₀ (norm_nonneg V))

end HelpersAndIntegrability

section MeanIterationEffects

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι] {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}

/-- Expectation of a $k$-step ordered product of independent straggler iteration matrices. -/
theorem integral_revProd_stragglerIterMatrix
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) (j k : ℕ) :
    ∫ ω₀, revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j k ∂μ =
      (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ k :=
  integral_matrixRevProd_const_of_iIndepFun
    (hIndep.comp (fun _ ↦ stragglerIterMatrix A ω_hat) (fun _ ↦ Measurable.of_discrete))
    (fun i ↦ (Measurable.of_discrete (f := stragglerIterMatrix A ω_hat)).comp
      (hModel i).measurable_S)
    (fun i ↦ by simpa only [Function.comp_def, stragglerIterMatrix_def] using
      (hModel i).integrable_one_sub_smul_rowSelectionMatrix_mul A ω_hat)
    (fun i ↦ by simpa only [Function.comp_apply, stragglerIterMatrix_def, hMeanT i] using
      (hModel i).integral_one_sub_smul_rowSelectionMatrix_mul A ω_hat) j k

/-- Expectation $\mathbb{E}[F_m] = \sum_{j=1}^m \left(I - \frac{\mathbb{E}[T_0]}{N}
\widehat{\omega} A\right)^j$ of `stragglerMatrixSum`. -/
theorem integral_stragglerMatrixSum
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) (m : ℕ) :
    ∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m ∂μ =
      ∑ j ∈ Finset.Icc 1 m,
        (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ j := by
  simp_rw [stragglerMatrixSum_eq_sum_Icc]
  rw [integral_finsetSum _ fun j _ ↦
    integrable_revProd_stragglerIterMatrix (fun i ↦ (hModel i).measurable_S) A ω_hat (m - j) j]
  exact Finset.sum_congr rfl fun j _ ↦
    integral_revProd_stragglerIterMatrix hModel hIndep hMeanT A ω_hat (m - j) j

/-- Finite geometric-sum formula for $\mathbb{E}[\widehat{z}_m]$ when $\widehat{z}_0 = \omega v$. -/
theorem integral_stragglerRichardsonIter_smul_eq_geom_sum
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω_hat ω : ℝ) (v : ι → ℝ) (m : ℕ) :
    ∫ ω₀, stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m ∂μ =
      ω • ((∑ k ∈ Finset.range (m + 1),
        (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ k) *ᵥ v) := by
  simp_rw [stragglerRichardsonIter_smul_eq_stragglerMatrixSum]
  have hIntF := integrable_stragglerMatrixSum (μ := μ) (fun i ↦ (hModel i).measurable_S) A ω_hat m
  have hIntF1 : Integrable (fun ω₀ ↦ stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m + 1) μ :=
    hIntF.add (integrable_const 1)
  rw [integral_smul, ← integral_matrix_mulVec hIntF1 v]; congr 2
  have hadd : ∫ ω₀, (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m + 1) ∂μ =
      (∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m ∂μ) + 1 := by
    simpa only [Pi.add_apply, integral_const, probReal_univ, one_smul] using
      integral_add hIntF (integrable_const (1 : Matrix ι ι ℝ))
  rw [hadd, integral_stragglerMatrixSum hModel hIndep hMeanT A ω_hat m,
    sum_Icc_one_eq_sum_range_sub_one, sub_add_cancel]

/-- Closed-form finite geometric-series identity when `A` is nonsingular and
$\widehat{\omega} \ne 0$. -/
theorem geom_sum_one_sub_expected_smul_eq (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i))
    {A : Matrix ι ι ℝ} (hA : IsUnit A) {ω_hat : ℝ} (hω_hat : ω_hat ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ k =
      ((((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A)⁻¹ *
        (1 - (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ (m + 1)) := by
  have _hne : Nonempty ι := (hModel 0).nonempty
  have hc : ((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat ≠ 0 :=
    mul_ne_zero (div_ne_zero (hModel 0).integral_T_pos.ne'
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hω_hat
  have hUnit :
      IsUnit (1 - (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A)) := by
    rw [sub_sub_cancel]; exact isUnit_smul_matrix hc hA
  simpa only [sub_sub_cancel] using geom_sum_eq_inv_one_sub_mul hUnit (m + 1)

/-- Nonsingular closed form for $\mathbb{E}[\widehat{z}_m]$ when $\widehat{z}_0 = \omega v$, `A` is
nonsingular, and $\widehat{\omega} \ne 0$. -/
theorem integral_stragglerRichardsonIter_smul_eq_inv_mul
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    {A : Matrix ι ι ℝ} (hA : IsUnit A) {ω_hat : ℝ} (hω_hat : ω_hat ≠ 0)
    (ω : ℝ) (v : ι → ℝ) (m : ℕ) :
    ∫ ω₀, stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m ∂μ =
      ω • ((((((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A)⁻¹ *
        (1 - (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ (m + 1)))
          *ᵥ v) := by
  rw [integral_stragglerRichardsonIter_smul_eq_geom_sum hModel hIndep hMeanT A ω_hat ω v m,
    geom_sum_one_sub_expected_smul_eq hModel hA hω_hat m]

/-- Mean convergence $\mathbb{E}[\widehat{z}_m] \to A^{-1} v$ as $m \to \infty$ for
$\widehat{z}_0 = \omega v$ under $\widehat{\omega} = \frac{N}{\mathbb{E}[T_0]} \omega$ and
$\rho(I - \omega A) < 1$. -/
theorem tendsto_integral_stragglerRichardsonIter_smul
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) {A : Matrix ι ι ℝ} {ω_hat ω : ℝ}
    (hω_hat : ω_hat = ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ω)
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v : ι → ℝ) :
    Tendsto (fun m ↦ ∫ ω₀, stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m ∂μ)
      atTop (𝓝 (A⁻¹ *ᵥ v)) := by
  have _hne : Nonempty ι := (hModel 0).nonempty
  obtain ⟨hω_ne, hA⟩ := ne_zero_and_isUnit_of_spectralRadius_lt_one hrho
  simp_rw [integral_stragglerRichardsonIter_smul_eq_geom_sum hModel hIndep hMeanT A ω_hat ω v,
    ratio_mul_unbiased_eq_omega (hModel 0) hω_hat]
  have hmv : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ v := by
    rw [show (fun M : Matrix ι ι ℝ ↦ M *ᵥ v) = ⇑(matrixMulVecCLM v) from
      funext fun M ↦ (matrixMulVecCLM_apply v M).symm]
    exact (matrixMulVecCLM v).continuous
  rw [← show ω • ((ω • A)⁻¹ *ᵥ v) = A⁻¹ *ᵥ v by
    rw [smul_matrix_inv hω_ne hA, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hω_ne, one_smul]]
  exact ((hmv.const_smul ω).tendsto (ω • A)⁻¹).comp (tendsto_geom_sum_succ hrho)

/-- Outer-product convergence $\mathbb{E}[\widehat{z}_m] \mathbb{E}[\widehat{z}_m]^{\top} \to
A^{-1} v v^{\top} (A^{-1})^{\top}$ as $m \to \infty$ for $\widehat{z}_0 = \omega v$. -/
theorem tendsto_vecMulVec_integral_stragglerRichardsonIter_smul
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) {A : Matrix ι ι ℝ} {ω_hat ω : ℝ}
    (hω_hat : ω_hat = ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ω)
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v : ι → ℝ) :
    Tendsto
      (fun m ↦ Matrix.vecMulVec
        (∫ ω₀, stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m ∂μ)
        (∫ ω₀, stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m ∂μ))
      atTop (𝓝 (A⁻¹ * Matrix.vecMulVec v v * (A⁻¹)ᵀ)) := by
  have hmean := tendsto_integral_stragglerRichardsonIter_smul hModel hIndep hMeanT hω_hat hrho v
  rw [← vecMulVec_mulVec_mulVec A⁻¹ A⁻¹ v v]
  exact (continuous_vecMulVec.tendsto (A⁻¹ *ᵥ v, A⁻¹ *ᵥ v)).comp (hmean.prodMk_nhds hmean)

/-- Asymptotic convergence $\mathbb{E}[F_m] \to (\omega A)^{-1} - I$ as $m \to \infty$ under
$\widehat{\omega} = \frac{N}{\mathbb{E}[T_0]} \omega$ and $\rho(I - \omega A) < 1$. -/
theorem tendsto_integral_stragglerMatrixSum
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) {A : Matrix ι ι ℝ} {ω_hat ω : ℝ}
    (hω_hat : ω_hat = ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ω)
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) :
    Tendsto (fun m ↦ ∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m ∂μ)
      atTop (𝓝 ((ω • A)⁻¹ - 1)) := by
  simp_rw [integral_stragglerMatrixSum hModel hIndep hMeanT A ω_hat,
    ratio_mul_unbiased_eq_omega (hModel 0) hω_hat, sum_Icc_one_eq_sum_range_sub_one]
  exact (tendsto_geom_sum_succ hrho).sub tendsto_const_nhds

end MeanIterationEffects

section CovarianceAndSecondMoment

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma integrable_pi_of_memLp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) : Integrable X μ := by
  classical
  have hsum : X = fun ω ↦ ∑ i : ι, (X ω i) • Pi.single i (1 : ℝ) := by
    funext ω; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact integrable_finsetSum _ fun i _ ↦ ((hX i).integrable one_le_two).smul_const _

private lemma vecCrossCov_eq_integral_vecMulVec_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    ProbabilityTheory.vecCrossCov μ X Y =
      (∫ ω, Matrix.vecMulVec (X ω) (Y ω) ∂μ) -
        Matrix.vecMulVec (∫ ω, X ω ∂μ) (∫ ω, Y ω ∂μ) := by
  have hIntX : Integrable X μ := integrable_pi_of_memLp hX
  have hIntY : Integrable Y μ := integrable_pi_of_memLp hY
  have hIntXY : Integrable (fun ω ↦ Matrix.vecMulVec (X ω) (Y ω)) μ := by
    have hsum : (fun ω ↦ Matrix.vecMulVec (X ω) (Y ω)) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, (X ω i * Y ω j) • Matrix.single i j (1 : ℝ) := by
      funext ω; ext r c
      rw [Matrix.vecMulVec_apply, Matrix.sum_apply, Finset.sum_eq_single r]
      · rw [Matrix.sum_apply, Finset.sum_eq_single c]
        · simp
        · intro j _ hjc; simp [hjc]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      · intro i _ hir
        rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hir]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    rw [hsum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((hX i).integrable_mul (hY j)).smul_const _
  ext i j
  have hXi : (∫ ω, X ω ∂μ) i = ∫ ω, X ω i ∂μ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).integral_comp_comm hIntX).symm
  have hYj : (∫ ω, Y ω ∂μ) j = ∫ ω, Y ω j ∂μ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).integral_comp_comm hIntY).symm
  rw [ProbabilityTheory.vecCrossCov_apply, ProbabilityTheory.covariance_eq_sub (hX i) (hY j),
    Matrix.sub_apply, integral_matrix_apply hIntXY i j, Matrix.vecMulVec_apply, hXi, hYj]
  rfl

omit [DecidableEq ι] in
private lemma measurable_mulVec_apply {M : Ω → Matrix ι ι ℝ} (hM : Measurable M)
    (v : ι → ℝ) (i : ι) : Measurable fun ω ↦ (M ω *ᵥ v) i := by
  classical
  simp_rw [← matrixMulVecCLM_apply]
  exact (continuous_apply i).measurable.comp ((matrixMulVecCLM v).continuous.measurable.comp hM)

private lemma norm_mulVec_apply_le (M : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    ‖(M *ᵥ v) i‖ ≤ ‖M‖ * ∑ j : ι, |v j| := by
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M i j)
    (abs_nonneg _)

private lemma memLp_revProd_mulVec {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → Finset ι} (hMeasS : ∀ i, Measurable (S i))
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) (v : ι → ℝ) (a b : ℕ) (i : ι) :
    MemLp (fun ω₀ ↦
      (revProd (fun j ↦ stragglerIterMatrix A ω_hat (S j ω₀)) a b *ᵥ v) i) 2 μ := by
  have hM := measurable_mulVec_apply
    (measurable_revProd_stragglerIterMatrix hMeasS A ω_hat a b) v i
  refine MemLp.of_bound hM.aestronglyMeasurable
    ((1 + |ω_hat| * ‖A‖) ^ b * ∑ j : ι, |v j|) (Eventually.of_forall fun ω₀ ↦ ?_)
  exact (norm_mulVec_apply_le _ v i).trans (mul_le_mul_of_nonneg_right
    (l2_opNorm_revProd_stragglerIterMatrix_le A ω_hat (fun j ↦ S j ω₀) a b)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

private lemma memLp_stragglerRichardsonIter_smul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → Finset ι} (hMeasS : ∀ i, Measurable (S i))
    (A : Matrix ι ι ℝ) (ω_hat ω : ℝ) (v : ι → ℝ) (m : ℕ) (i : ι) :
    MemLp (fun ω₀ ↦
      stragglerRichardsonIter A ω_hat ω v (fun j ↦ S j ω₀) (ω • v) m i) 2 μ := by
  have hF_meas : Measurable fun ω₀ ↦ stragglerMatrixSum A ω_hat (fun j ↦ S j ω₀) m := by
    simp_rw [stragglerMatrixSum_def]
    exact Finset.measurable_sum _ fun j _ ↦
      measurable_revProd_stragglerIterMatrix hMeasS A ω_hat j (m - j)
  have hM : Measurable fun ω₀ ↦
      stragglerRichardsonIter A ω_hat ω v (fun j ↦ S j ω₀) (ω • v) m i := by
    simp_rw [stragglerRichardsonIter_smul_eq_stragglerMatrixSum, Pi.smul_apply, smul_eq_mul]
    exact measurable_const.mul (measurable_mulVec_apply (hF_meas.add measurable_const) v i)
  let B : ℝ := |ω| *
    (((∑ j ∈ Finset.range m, (1 + |ω_hat| * ‖A‖) ^ (m - j)) + ‖(1 : Matrix ι ι ℝ)‖) *
      ∑ j : ι, |v j|)
  refine MemLp.of_bound hM.aestronglyMeasurable B (Eventually.of_forall fun ω₀ ↦ ?_)
  rw [stragglerRichardsonIter_smul_eq_stragglerMatrixSum, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
  have hF_bound : ‖stragglerMatrixSum A ω_hat (fun j ↦ S j ω₀) m + 1‖ ≤
      (∑ j ∈ Finset.range m, (1 + |ω_hat| * ‖A‖) ^ (m - j)) + ‖(1 : Matrix ι ι ℝ)‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [stragglerMatrixSum_def]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      l2_opNorm_revProd_stragglerIterMatrix_le A ω_hat (fun k ↦ S k ω₀) j (m - j))
  exact mul_le_mul_of_nonneg_left
    ((norm_mulVec_apply_le _ v i).trans (mul_le_mul_of_nonneg_right hF_bound
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    (abs_nonneg ω)

/-- Pairwise product-moment matrix
$E_{jk} = \mathbb{E}\left[(\mathrm{revProd}\,M\,j\,(m - j)) v v^{\top}
(\mathrm{revProd}\,M\,k\,(m - k))^{\top}\right]$ ($0 \le j, k < m$ corresponding to 1-indexed
$1 \le j', k' \le m$ with exponents $m - j$ and $m - k$). -/
noncomputable def stragglerProdMoment (μ : Measure Ω) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (v : ι → ℝ)
    (S : ℕ → Ω → Finset ι) (m j k : ℕ) : Matrix ι ι ℝ :=
  ∫ ω₀, revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j (m - j) *
    Matrix.vecMulVec v v *
    (revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) k (m - k))ᵀ ∂μ

theorem stragglerProdMoment_def (μ : Measure Ω) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (v : ι → ℝ)
    (S : ℕ → Ω → Finset ι) (m j k : ℕ) :
    stragglerProdMoment μ A ω_hat v S m j k =
      ∫ ω₀, revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j (m - j) *
        Matrix.vecMulVec v v *
        (revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) k (m - k))ᵀ ∂μ := by rfl

/-- Factored second-moment identity $\mathbb{E}[\widehat{z}_m \widehat{z}_m^{\top}] =
\omega^2 \mathbb{E}[(F_m + I) v v^{\top} (I + F_m^{\top})]$ for $\widehat{z}_0 = \omega v$. -/
theorem integral_vecMulVec_stragglerRichardsonIter_smul_eq_factored
    (μ : Measure Ω) (S : ℕ → Ω → Finset ι) (A : Matrix ι ι ℝ) (ω_hat ω : ℝ)
    (v : ι → ℝ) (m : ℕ) :
    ∫ ω₀, Matrix.vecMulVec
        (stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m)
        (stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m) ∂μ =
      ω ^ 2 • ∫ ω₀,
        (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m + 1) * Matrix.vecMulVec v v *
          (1 + (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ) ∂μ := by
  let F := fun ω₀ ↦ stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m
  have hpt : ∀ ω₀ : Ω, Matrix.vecMulVec
      (stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m)
      (stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m) =
      ω ^ 2 • ((F ω₀ + 1) * Matrix.vecMulVec v v * (1 + (F ω₀)ᵀ)) := fun ω₀ ↦ by
    rw [stragglerRichardsonIter_smul_eq_stragglerMatrixSum, vecMulVec_smul_smul, ← sq,
      vecMulVec_mulVec_mulVec, Matrix.transpose_add, Matrix.transpose_one, add_comm (F ω₀)ᵀ 1]
  simp_rw [hpt, integral_smul]; rfl

/-- Decomposition of $E_{jk}$ into the outer product of expectations plus the cross-covariance
matrix $C_{jk}$. -/
theorem stragglerProdMoment_eq_vecMulVec_integral_add_vecCrossCov
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ℕ → Ω → Finset ι}
    (hMeasS : ∀ i, Measurable (S i)) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (v : ι → ℝ)
    (m j k : ℕ) :
    stragglerProdMoment μ A ω_hat v S m j k =
      Matrix.vecMulVec
        (∫ ω₀, revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j (m - j) *ᵥ v ∂μ)
        (∫ ω₀, revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) k (m - k) *ᵥ v ∂μ) +
      ProbabilityTheory.vecCrossCov μ
        (fun ω₀ ↦ revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j (m - j) *ᵥ v)
        (fun ω₀ ↦ revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) k (m - k) *ᵥ v) := by
  rw [stragglerProdMoment_def, vecCrossCov_eq_integral_vecMulVec_sub
    (memLp_revProd_mulVec hMeasS A ω_hat v j (m - j))
    (memLp_revProd_mulVec hMeasS A ω_hat v k (m - k))]
  simp_rw [vecMulVec_mulVec_mulVec]
  abel

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_stragglerMatrixSum_quad {S : ℕ → Ω → Finset ι}
    (hMeasS : ∀ i, Measurable (S i)) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (V : Matrix ι ι ℝ) (m : ℕ) :
    Integrable (fun ω₀ ↦ stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m * V *
      (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ) μ ∧
    ∀ ω₀ : Ω, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m * V *
        (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j (m - j) * V *
          (revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) k (m - k))ᵀ := by
  have hexp : ∀ ω₀ : Ω, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m * V *
      (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j (m - j) * V *
          (revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) k (m - k))ᵀ := fun ω₀ ↦ by
    rw [stragglerMatrixSum_def, Matrix.transpose_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  refine ⟨?_, hexp⟩
  simp_rw [hexp]
  exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ integrable_quad_matrix
    (measurable_revProd_stragglerIterMatrix hMeasS A ω_hat j (m - j))
    (measurable_revProd_stragglerIterMatrix hMeasS A ω_hat k (m - k))
    (fun ω₀ ↦ l2_opNorm_revProd_stragglerIterMatrix_le A ω_hat (fun i ↦ S i ω₀) j (m - j))
    (fun ω₀ ↦ l2_opNorm_revProd_stragglerIterMatrix_le A ω_hat (fun i ↦ S i ω₀) k (m - k)) V

/-- Double-sum expansion $\mathbb{E}[F_m v v^{\top} F_m^{\top}] =
\sum_{j=0}^{m-1} \sum_{k=0}^{m-1} E_{jk}$ in terms of `stragglerProdMoment`. -/
theorem integral_stragglerMatrixSum_vecMulVec_mul_transpose {S : ℕ → Ω → Finset ι}
    (hMeasS : ∀ i, Measurable (S i)) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (v : ι → ℝ) (m : ℕ) :
    ∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m * Matrix.vecMulVec v v *
        (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ ∂μ =
      ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
        stragglerProdMoment μ A ω_hat v S m j k := by
  let P (j : ℕ) (ω₀ : Ω) := revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j (m - j)
  simp_rw [(integrable_stragglerMatrixSum_quad (μ := μ) hMeasS A ω_hat
    (Matrix.vecMulVec v v) m).2]
  have hInt : ∀ j k : ℕ, Integrable (fun ω₀ ↦ P j ω₀ * Matrix.vecMulVec v v * (P k ω₀)ᵀ) μ :=
    fun j k ↦ integrable_quad_matrix
      (measurable_revProd_stragglerIterMatrix hMeasS A ω_hat j (m - j))
      (measurable_revProd_stragglerIterMatrix hMeasS A ω_hat k (m - k))
      (fun ω₀ ↦ l2_opNorm_revProd_stragglerIterMatrix_le A ω_hat (fun i ↦ S i ω₀) j (m - j))
      (fun ω₀ ↦ l2_opNorm_revProd_stragglerIterMatrix_le A ω_hat (fun i ↦ S i ω₀) k (m - k))
      (Matrix.vecMulVec v v)
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hInt j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hInt j k]; rfl

/-- Four-term expansion of $\mathbb{E}[\widehat{z}_m \widehat{z}_m^{\top}]$ for
$\widehat{z}_0 = \omega v$:
$\omega^2 \left(\mathbb{E}[F_m v v^{\top} F_m^{\top}] + \mathbb{E}[v v^{\top} F_m^{\top}] +
\mathbb{E}[F_m v v^{\top}] + \mathbb{E}[v v^{\top}]\right)$. -/
theorem integral_vecMulVec_stragglerRichardsonIter_smul_eq_four_terms {S : ℕ → Ω → Finset ι}
    (hMeasS : ∀ i, Measurable (S i)) (A : Matrix ι ι ℝ) (ω_hat ω : ℝ) (v : ι → ℝ) (m : ℕ) :
    ∫ ω₀, Matrix.vecMulVec
        (stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m)
        (stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m) ∂μ =
      ω ^ 2 •
        ((∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m * Matrix.vecMulVec v v *
            (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ ∂μ) +
          (∫ ω₀, Matrix.vecMulVec v v *
            (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ ∂μ) +
          (∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m * Matrix.vecMulVec v v ∂μ) +
          (∫ _ω₀, Matrix.vecMulVec v v ∂μ)) := by
  rw [integral_vecMulVec_stragglerRichardsonIter_smul_eq_factored]; congr 1
  let F : Ω → Matrix ι ι ℝ := fun ω₀ ↦ stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m
  let V : Matrix ι ι ℝ := Matrix.vecMulVec v v
  have hIntF : Integrable F μ := integrable_stragglerMatrixSum hMeasS A ω_hat m
  have hIntFT : Integrable (fun ω₀ ↦ (F ω₀)ᵀ) μ := by
    simpa only [Function.comp_def, matrixTransposeCLM_apply] using
      matrixTransposeCLM.integrable_comp hIntF
  have hI₁ : Integrable (fun ω₀ ↦ F ω₀ * V * (F ω₀)ᵀ) μ :=
    (integrable_stragglerMatrixSum_quad hMeasS A ω_hat V m).1
  have hI₂ : Integrable (fun ω₀ ↦ V * (F ω₀)ᵀ) μ := hIntFT.const_mul V
  have hI₃ : Integrable (fun ω₀ ↦ F ω₀ * V) μ := hIntF.mul_const V
  have hI₄ : Integrable (fun _ω₀ : Ω ↦ V) μ := integrable_const V
  have hI₁₂ : Integrable (fun ω₀ ↦ F ω₀ * V * (F ω₀)ᵀ + V * (F ω₀)ᵀ) μ := hI₁.add hI₂
  have hI₁₂₃ : Integrable (fun ω₀ ↦ F ω₀ * V * (F ω₀)ᵀ + V * (F ω₀)ᵀ + F ω₀ * V) μ :=
    hI₁₂.add hI₃
  change ∫ ω₀, (F ω₀ + 1) * V * (1 + (F ω₀)ᵀ) ∂μ =
    (∫ ω₀, F ω₀ * V * (F ω₀)ᵀ ∂μ) + (∫ ω₀, V * (F ω₀)ᵀ ∂μ) +
      (∫ ω₀, F ω₀ * V ∂μ) + (∫ _ω₀, V ∂μ)
  have hexp : ∀ ω₀, (F ω₀ + 1) * V * (1 + (F ω₀)ᵀ) =
      F ω₀ * V * (F ω₀)ᵀ + V * (F ω₀)ᵀ + F ω₀ * V + V := fun ω₀ ↦ by
    rw [add_mul, one_mul, mul_add, add_mul, add_mul, mul_one, mul_one]; abel
  simp_rw [hexp]
  rw [integral_add hI₁₂₃ hI₄, integral_add hI₁₂ hI₃, integral_add hI₁ hI₂]

/-- Factorization $\mathbb{E}[F_m v v^{\top}] = \mathbb{E}[F_m] v v^{\top}$ for constant `v`. -/
theorem integral_stragglerMatrixSum_mul_vecMulVec {S : ℕ → Ω → Finset ι}
    (hMeasS : ∀ i, Measurable (S i)) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (v : ι → ℝ) (m : ℕ) :
    ∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m * Matrix.vecMulVec v v ∂μ =
      (∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m ∂μ) * Matrix.vecMulVec v v :=
  ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip (Matrix.vecMulVec v v)).integral_comp_comm
    (integrable_stragglerMatrixSum hMeasS A ω_hat m)

/-- Factorization $\mathbb{E}[v v^{\top} F_m^{\top}] = v v^{\top} \mathbb{E}[F_m]^{\top}$ for
constant `v`. -/
theorem integral_vecMulVec_mul_stragglerMatrixSum_transpose {S : ℕ → Ω → Finset ι}
    (hMeasS : ∀ i, Measurable (S i)) (A : Matrix ι ι ℝ) (ω_hat : ℝ) (v : ι → ℝ) (m : ℕ) :
    ∫ ω₀, Matrix.vecMulVec v v * (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ ∂μ =
      Matrix.vecMulVec v v * (∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m ∂μ)ᵀ := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    matrixTransposeCLM_apply] using
    (((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) (Matrix.vecMulVec v v)).comp
      matrixTransposeCLM).integral_comp_comm (integrable_stragglerMatrixSum hMeasS A ω_hat m))

/-- Asymptotic convergence of $\mathrm{Cov}(\widehat{z}_m) -
\omega^2 \mathbb{E}[F_m v v^{\top} F_m^{\top}]$ to a constant matrix as $m \to \infty$ when
$\widehat{z}_0 = \omega v$, $\widehat{\omega} = \frac{N}{\mathbb{E}[T_0]} \omega$, and
$\rho(I - \omega A) < 1$. -/
theorem tendsto_vecCov_sub_smul_quad_moment {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) {A : Matrix ι ι ℝ} {ω_hat ω : ℝ}
    (hω_hat : ω_hat = ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ω)
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v : ι → ℝ) :
    Tendsto
      (fun m ↦ ProbabilityTheory.vecCov μ
          (fun ω₀ ↦ stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m) -
        ω ^ 2 • ∫ ω₀, stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m * Matrix.vecMulVec v v *
          (stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m)ᵀ ∂μ)
      atTop
      (𝓝 (ω ^ 2 • (Matrix.vecMulVec v v * ((ω • A)⁻¹ - 1)ᵀ +
          ((ω • A)⁻¹ - 1) * Matrix.vecMulVec v v + Matrix.vecMulVec v v) -
        A⁻¹ * Matrix.vecMulVec v v * (A⁻¹)ᵀ)) := by
  have hMeasS : ∀ i, Measurable (S i) := fun i ↦ (hModel i).measurable_S
  let z_hat (m : ℕ) (ω₀ : Ω) := stragglerRichardsonIter A ω_hat ω v (fun i ↦ S i ω₀) (ω • v) m
  let F (m : ℕ) (ω₀ : Ω) := stragglerMatrixSum A ω_hat (fun i ↦ S i ω₀) m
  let V := Matrix.vecMulVec v v
  have heq : ∀ m : ℕ, ProbabilityTheory.vecCov μ (z_hat m) -
        ω ^ 2 • ∫ ω₀, F m ω₀ * V * (F m ω₀)ᵀ ∂μ =
      ω ^ 2 • (V * (∫ ω₀, F m ω₀ ∂μ)ᵀ + (∫ ω₀, F m ω₀ ∂μ) * V + V) -
        Matrix.vecMulVec (∫ ω₀, z_hat m ω₀ ∂μ) (∫ ω₀, z_hat m ω₀ ∂μ) := fun m ↦ by
    have hMemLp : ∀ i, MemLp (fun ω₀ ↦ z_hat m ω₀ i) 2 μ :=
      memLp_stragglerRichardsonIter_smul hMeasS A ω_hat ω v m
    rw [← ProbabilityTheory.vecCrossCov_self μ (z_hat m),
      vecCrossCov_eq_integral_vecMulVec_sub hMemLp hMemLp,
      integral_vecMulVec_stragglerRichardsonIter_smul_eq_four_terms hMeasS A ω_hat ω v m,
      integral_vecMulVec_mul_stragglerMatrixSum_transpose hMeasS A ω_hat v m,
      integral_stragglerMatrixSum_mul_vecMulVec hMeasS A ω_hat v m,
      integral_const, probReal_univ, one_smul]
    simp only [smul_add]; abel
  change Tendsto
    (fun m ↦ ProbabilityTheory.vecCov μ (z_hat m) - ω ^ 2 • ∫ ω₀, F m ω₀ * V * (F m ω₀)ᵀ ∂μ)
    atTop _
  simp_rw [heq]
  have hF := tendsto_integral_stragglerMatrixSum hModel hIndep hMeanT hω_hat hrho
  have hFT : Tendsto (fun m ↦ V * (∫ ω₀, F m ω₀ ∂μ)ᵀ) atTop (𝓝 (V * ((ω • A)⁻¹ - 1)ᵀ)) :=
    tendsto_const_nhds.mul ((continuous_matrixTranspose.tendsto _).comp hF)
  exact (tendsto_const_nhds.smul ((hFT.add (hF.mul tendsto_const_nhds)).add
    tendsto_const_nhds)).sub
    (tendsto_vecMulVec_integral_stragglerRichardsonIter_smul hModel hIndep hMeanT hω_hat hrho v)

/-- Closed-form cross-covariance decomposition of $E_{jk}$ under independent conditional-uniform
row sampling:
$E_{jk} = \left(I - \frac{\mathbb{E}[T_0]}{N} \widehat{\omega} A\right)^{m - j} v v^{\top}
\left(I - \frac{\mathbb{E}[T_0]}{N} \widehat{\omega} A^{\top}\right)^{m - k} + C_{jk}$. -/
theorem stragglerProdMoment_eq_add_vecCrossCov {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) (hIndep : iIndepFun S μ)
    (hMeanT : ∀ i, ∫ ω₀, (T i ω₀ : ℝ) ∂μ = ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ)
    (A : Matrix ι ι ℝ) (ω_hat : ℝ) (v : ι → ℝ) (m j k : ℕ) :
    stragglerProdMoment μ A ω_hat v S m j k =
      (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ (m - j) *
        Matrix.vecMulVec v v *
        (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • Aᵀ) ^ (m - k) +
      ProbabilityTheory.vecCrossCov μ
        (fun ω₀ ↦ revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) j (m - j) *ᵥ v)
        (fun ω₀ ↦ revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) k (m - k) *ᵥ v) := by
  rw [stragglerProdMoment_eq_vecMulVec_integral_add_vecCrossCov
    (fun i ↦ (hModel i).measurable_S)]; congr 1
  have hIntP : ∀ a b : ℕ,
      Integrable (fun ω₀ ↦ revProd (fun i ↦ stragglerIterMatrix A ω_hat (S i ω₀)) a b) μ :=
    fun a b ↦ integrable_revProd_stragglerIterMatrix
      (fun i ↦ (hModel i).measurable_S) A ω_hat a b
  rw [← integral_matrix_mulVec (hIntP j (m - j)) v,
    ← integral_matrix_mulVec (hIntP k (m - k)) v,
    integral_revProd_stragglerIterMatrix hModel hIndep hMeanT A ω_hat j (m - j),
    integral_revProd_stragglerIterMatrix hModel hIndep hMeanT A ω_hat k (m - k),
    vecMulVec_mulVec_mulVec, Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul]

/-- For fixed `j` and `k`, when $\widehat{\omega} = \frac{N}{\mathbb{E}[T_0]} \omega$ and
$\rho(I - \omega A) < 1$, the deterministic rank-one term
$\left(I - \frac{\mathbb{E}[T_0]}{N} \widehat{\omega} A\right)^{m - j} v v^{\top}
\left(I - \frac{\mathbb{E}[T_0]}{N} \widehat{\omega} A^{\top}\right)^{m - k}$ converges to `0` as
$m \to \infty$. -/
theorem tendsto_expected_pow_vecMulVec_expected_pow_transpose
    {T : ℕ → Ω → ℕ} {S : ℕ → Ω → Finset ι}
    (hModel : ∀ i, IsCondUniformSubset μ (T i) (S i)) {A : Matrix ι ι ℝ} {ω_hat ω : ℝ}
    (hω_hat : ω_hat = ((Fintype.card ι : ℝ) / ∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) * ω)
    (hrho : spectralRadius ℂ ((1 - ω • A).map Complex.ofReal) < 1) (v : ι → ℝ) (j k : ℕ) :
    Tendsto
      (fun m : ℕ ↦
        (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • A) ^ (m - j) *
          Matrix.vecMulVec v v *
          (1 - (((∫ ω₀, (T 0 ω₀ : ℝ) ∂μ) / (Fintype.card ι : ℝ)) * ω_hat) • Aᵀ) ^ (m - k))
      atTop (𝓝 0) := by
  simp_rw [ratio_mul_unbiased_eq_omega (hModel 0) hω_hat]
  have hpow : Tendsto (fun n : ℕ ↦ (1 - ω • A) ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one (1 - ω • A)).mpr hrho
  have hsub : ∀ r : ℕ, Tendsto (fun m : ℕ ↦ m - r) atTop atTop := fun r ↦
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + r, fun m hm ↦ by omega⟩
  have hleft : Tendsto (fun m : ℕ ↦ (1 - ω • A) ^ (m - j)) atTop (𝓝 0) := hpow.comp (hsub j)
  have hright : Tendsto (fun m : ℕ ↦ (1 - ω • Aᵀ) ^ (m - k)) atTop (𝓝 0) := by
    have htr : ∀ n : ℕ, (1 - ω • Aᵀ) ^ n = ((1 - ω • A) ^ n)ᵀ := fun n ↦ by
      rw [Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
    simp_rw [htr]
    simpa only [Function.comp_def, Matrix.transpose_zero] using
      (continuous_matrixTranspose.tendsto (0 : Matrix ι ι ℝ)).comp (hpow.comp (hsub k))
  simpa only [zero_mul, mul_zero] using (hleft.mul tendsto_const_nhds).mul hright

end CovarianceAndSecondMoment

end Papers.arxiv_2407_01098
