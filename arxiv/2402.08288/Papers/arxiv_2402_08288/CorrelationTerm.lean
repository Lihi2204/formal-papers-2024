module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.UniformMoM

import PaperLib.Probability.GaussianTail.SudakovMinoration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Single-Link Correlation Estimation via Sudakov Minoration and Uniform MoM

Helper module supporting Proposition `prop:Estimation_correlation_term`
(`main.tex`, L1147–1265):

* `projectedCovMatrix`: the projected covariance matrix `Σ_F = P_F Σ P_F` on a subspace `F`.
* `sudakov_l2_net_subspaceUnitBall`: Sudakov minoration metric-entropy bound constructing a finite
  `L₂(μ)` `ε`-net `𝒩 ⊆ S` of any subset `S ⊆ subspaceUnitBall F` with
  `log |𝒩| ≤ 441 * Tr(Σ_F) / ε ^ 2`.
* `corrFunc`: bilinear correlation observable `y ↦ ⟪y, z⟫ * ⟪y, θ⟫`.
* `rademacher_finset_centeredDiff_corr_le`: Rademacher complexity upper bound on finite subsets of
  `centeredDiffClass μ (corrFunc z '' S)` (`main.tex:1210-1236`).
* `estimate_correlation_fixed_z`: single-link uniform Median-of-Means concentration over all
  `θ ∈ subspaceUnitBall Eᗮ` for any fixed direction `z ∈ ℝ^d`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_08288

/-! ### 1. Projected Covariance Matrix and Bilinear Correlation Observables -/

section ProjectedCov

/-- Projected covariance matrix `Σ_F = P_F Σ P_F` of `μ` onto a subspace `F ⊆ ℝ^d`. -/
noncomputable def projectedCovMatrix {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  orthProjMatrix F * TauCeti.covMatrix μ * orthProjMatrix F

lemma projectedCovMatrix_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    projectedCovMatrix μ F = orthProjMatrix F * TauCeti.covMatrix μ * orthProjMatrix F := rfl

private lemma herm_transpose_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by
  ext i j; simpa [Matrix.conjTranspose] using congrFun (congrFun hA i) j

lemma projectedCovMatrix_posSemidef {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (projectedCovMatrix μ F).PosSemidef := by
  rw [projectedCovMatrix_def]
  have hP : (orthProjMatrix F)ᵀ = orthProjMatrix F :=
    herm_transpose_eq (orthProjMatrix_isHermitian F)
  have h1 := (TauCeti.posSemidef_covMatrix μ hμ2).conjTranspose_mul_mul_same (orthProjMatrix F)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hP, Matrix.mul_assoc] using h1

lemma projectedCovMatrix_trace_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    0 ≤ (projectedCovMatrix μ F).trace := by
  have hpsd := projectedCovMatrix_posSemidef μ hμ2 F
  rw [← sum_orderedEigenvalue_eq_trace hpsd.isHermitian]
  exact Finset.sum_nonneg fun i _ ↦ orderedEigenvalue_nonneg hpsd (i.1 + 1)

lemma opNorm_projectedCovMatrix_le_trace {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    opNorm (projectedCovMatrix μ F) ≤ (projectedCovMatrix μ F).trace := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [opNorm_def, Matrix.trace]
  · have hpsd := projectedCovMatrix_posSemidef μ hμ2 F
    rw [← orderedEigenvalue_one_eq_opNorm hd hpsd,
      ← sum_orderedEigenvalue_eq_trace hpsd.isHermitian]
    have h0 : (⟨0, hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    exact Finset.single_le_sum (fun i _ ↦ orderedEigenvalue_nonneg hpsd (i.1 + 1)) h0

lemma marginalVar_eq_quadForm_projectedCovMatrix {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ F) :
    marginalVar μ θ = quadForm (projectedCovMatrix μ F) θ := by
  have hPθ : (orthProjMatrix F).toEuclideanLin θ = θ := by
    rw [orthProjMatrix_toEuclideanLin]
    exact Submodule.starProjection_mem_subspace_eq_self ⟨θ, hθ⟩
  have hPsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (orthProjMatrix_isHermitian F)
  rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean θ, quadForm_def, quadForm_def,
    projectedCovMatrix_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  change ⟪θ, (TauCeti.covMatrix μ).toEuclideanLin θ⟫ =
    ⟪θ, (orthProjMatrix F).toEuclideanLin
      ((TauCeti.covMatrix μ).toEuclideanLin ((orthProjMatrix F).toEuclideanLin θ))⟫
  rw [hPθ, ← hPsym, hPθ]

lemma marginalVar_le_opNorm_projectedCovMatrix {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ F) :
    marginalVar μ θ ≤ opNorm (projectedCovMatrix μ F) * ‖θ‖ ^ 2 := by
  rw [marginalVar_eq_quadForm_projectedCovMatrix hμ2 hmean hθ, quadForm_def]
  have h := (le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm (projectedCovMatrix μ F) θ θ)
  linarith [show opNorm (projectedCovMatrix μ F) * ‖θ‖ * ‖θ‖ =
    opNorm (projectedCovMatrix μ F) * ‖θ‖ ^ 2 by ring]

/-- Bilinear correlation observable `y ↦ ⟪y, z⟫ * ⟪y, θ⟫`. -/
noncomputable def corrFunc {d : ℕ} (z θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun y ↦ ⟪y, z⟫ * ⟪y, θ⟫

lemma corrFunc_def {d : ℕ} (z θ : EuclideanSpace ℝ (Fin d)) :
    corrFunc z θ = fun y ↦ ⟪y, z⟫ * ⟪y, θ⟫ := rfl

@[simp]
lemma corrFunc_apply {d : ℕ} (z θ y : EuclideanSpace ℝ (Fin d)) :
    corrFunc z θ y = ⟪y, z⟫ * ⟪y, θ⟫ := rfl

lemma measurable_corrFunc {d : ℕ} (z θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (corrFunc z θ) := by
  rw [corrFunc_def]; fun_prop

private lemma holderTriple_4_4_2 : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h1 : ((4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹).toReal = ((2 : ENNReal)⁻¹).toReal := by
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_inv]; norm_num
  exact (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp h1⟩

private lemma memLp_four_inner {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} (h4 : MemLp id 4 μ)
    (u : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, u⟫) 4 μ := by
  simpa [real_inner_comm] using (innerSL ℝ u).comp_memLp' h4

lemma memLp_two_corrFunc {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} (h4 : MemLp id 4 μ)
    (z θ : EuclideanSpace ℝ (Fin d)) :
    MemLp (corrFunc z θ) 2 μ := by
  have := holderTriple_4_4_2
  rw [corrFunc_def]
  exact (memLp_four_inner h4 z).fun_mul (memLp_four_inner h4 θ)

lemma integral_corrFunc_eq_covMatrix {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    (z θ : EuclideanSpace ℝ (Fin d)) :
    ∫ y, corrFunc z θ y ∂μ = ⟪z, (TauCeti.covMatrix μ).toEuclideanLin θ⟫ := by
  have hmean' : μ[id] = 0 := hmean
  rw [← TauCeti.covarianceBilin_eq_covMatrix μ hμ2 z θ, covarianceBilin_apply hμ2 z θ, hmean']
  simp [real_inner_comm]

/-- `L²` Cauchy–Schwarz inequality for real-valued functions:
`∫ f * g ∂ν ≤ √(∫ f² ∂ν) * √(∫ g² ∂ν)`. -/
private lemma integral_mul_le_sqrt_mul_sqrt {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f g : β → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ y, f y * g y ∂ν ≤ Real.sqrt (∫ y, (f y) ^ 2 ∂ν) * Real.sqrt (∫ y, (g y) ^ 2 ∂ν) := by
  have habs_int : Integrable (fun y ↦ |f y| * |g y|) ν := hf.abs.integrable_mul hg.abs
  have h1 : ∫ y, f y * g y ∂ν ≤ ∫ y, |f y| * |g y| ∂ν :=
    integral_mono (hf.integrable_mul hg) habs_int fun y ↦ (le_abs_self _).trans_eq (abs_mul _ _)
  set A : ℝ := ∫ y, (f y) ^ 2 ∂ν
  set B : ℝ := ∫ y, (g y) ^ 2 ∂ν
  set C : ℝ := ∫ y, |f y| * |g y| ∂ν
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ y, (t * |f y| + |g y|) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun y ↦ (t * |f y| + |g y|) ^ 2) =
        fun y ↦ (t ^ 2 * (f y) ^ 2 + 2 * t * (|f y| * |g y|)) + (g y) ^ 2 := by
      ext y; rw [add_sq, mul_pow, sq_abs, sq_abs]; ring
    rw [hexp,
      integral_add (f := fun y ↦ t ^ 2 * (f y) ^ 2 + 2 * t * (|f y| * |g y|))
        (g := fun y ↦ (g y) ^ 2)
        ((hf.integrable_sq.const_mul _).add (habs_int.const_mul _)) hg.integrable_sq,
      integral_add (hf.integrable_sq.const_mul _) (habs_int.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hC_le : C ≤ Real.sqrt A * Real.sqrt B := by
    by_cases hA0 : A = 0
    · rw [hA0, Real.sqrt_zero, zero_mul]
      by_contra hlt; push Not at hlt
      have h0 := hquad (-(B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_add] at h0
      have hs : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp [hlt.ne']
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hdisc := mul_nonneg (hquad (-C / A)) hA_pos.le
      have hs : ((-C / A) ^ 2 * A + 2 * (-C / A) * C + B) * A = A * B - C ^ 2 := by
        field_simp [hA_pos.ne']; ring
      rw [← Real.sqrt_mul hA_nn]
      exact Real.le_sqrt_of_sq_le (by linarith)
  exact h1.trans hC_le

lemma integral_sq_corrFunc_le {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (z θ : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (corrFunc z θ y) ^ 2 ∂μ ≤ κ ^ 4 * marginalVar μ z * marginalVar μ θ := by
  have := holderTriple_4_4_2
  have h1 : (fun y ↦ (corrFunc z θ y) ^ 2) = fun y ↦ ⟪y, z⟫ ^ 2 * ⟪y, θ⟫ ^ 2 := by
    ext y; simp; ring
  rw [h1]
  have hsq2 : ∀ w : EuclideanSpace ℝ (Fin d), MemLp (fun y ↦ ⟪y, w⟫ ^ 2) 2 μ := fun w ↦ by
    simpa [sq] using (memLp_four_inner hL4.2.1 w).fun_mul (memLp_four_inner hL4.2.1 w)
  have h4 : ∀ w : EuclideanSpace ℝ (Fin d),
      Real.sqrt (∫ y, (⟪y, w⟫ ^ 2) ^ 2 ∂μ) ≤ κ ^ 2 * marginalVar μ w := fun w ↦ by
    have hpow : (fun y ↦ (⟪y, w⟫ ^ 2) ^ 2) = fun y ↦ ⟪y, w⟫ ^ 4 := by ext y; ring
    rw [hpow]
    calc Real.sqrt (∫ y, ⟪y, w⟫ ^ 4 ∂μ)
        ≤ Real.sqrt (κ ^ 4 * (marginalVar μ w) ^ 2) := Real.sqrt_le_sqrt (hL4.fourth_moment_le w)
      _ = Real.sqrt ((κ ^ 2 * marginalVar μ w) ^ 2) := by congr 1; ring
      _ = κ ^ 2 * marginalVar μ w :=
          Real.sqrt_sq (mul_nonneg (sq_nonneg κ) (marginalVar_nonneg μ w))
  calc ∫ y, ⟪y, z⟫ ^ 2 * ⟪y, θ⟫ ^ 2 ∂μ
      ≤ Real.sqrt (∫ y, (⟪y, z⟫ ^ 2) ^ 2 ∂μ) * Real.sqrt (∫ y, (⟪y, θ⟫ ^ 2) ^ 2 ∂μ) :=
        integral_mul_le_sqrt_mul_sqrt (hsq2 z) (hsq2 θ)
    _ ≤ (κ ^ 2 * marginalVar μ z) * (κ ^ 2 * marginalVar μ θ) :=
        mul_le_mul (h4 z) (h4 θ) (Real.sqrt_nonneg _)
          (mul_nonneg (sq_nonneg κ) (marginalVar_nonneg μ z))
    _ = κ ^ 4 * marginalVar μ z * marginalVar μ θ := by ring

lemma integral_sq_sub_corrFunc_le {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (z θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ∫ y, (corrFunc z θ₁ y - corrFunc z θ₂ y) ^ 2 ∂μ ≤
      (κ ^ 2 * marginalStd μ z * marginalStd μ (θ₁ - θ₂)) ^ 2 := by
  have heq : (fun y ↦ (corrFunc z θ₁ y - corrFunc z θ₂ y) ^ 2) =
      fun y ↦ (corrFunc z (θ₁ - θ₂) y) ^ 2 := by
    ext y; simp only [corrFunc_apply, inner_sub_right]; ring
  rw [heq]
  exact (integral_sq_corrFunc_le hL4 z (θ₁ - θ₂)).trans_eq (by
    rw [mul_pow, mul_pow, marginalStd_sq, marginalStd_sq]; ring)

end ProjectedCov

/-! ### 2. Sudakov `L₂(μ)` Metric-Entropy Bound on Subspace Unit Balls -/

section SudakovL2Net

/-- Adjoint identity for real matrix actions on Euclidean space:
`⟪u, A v⟫ = ⟪Aᵀ u, v⟫`. -/
private lemma inner_toEuclideanLin_eq_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪Aᵀ.toEuclideanLin u, v⟫ := by
  have h := LinearMap.adjoint_inner_left A.toEuclideanLin v u
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.symm

/-- Second moment identity for a linear map applied to a standard Gaussian vector:
`𝔼_{g ~ N(0, I_d)} ‖A g‖² = Tr(A Aᵀ)`. -/
private lemma stdGaussian_integral_norm_sq_toEuclideanLin {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ g, ‖A.toEuclideanLin g‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = (A * Aᵀ).trace := by
  set γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hcov : TauCeti.covMatrix γ = 1 := by
    dsimp only [γ]; rw [← multivariateGaussian_zero_one]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have hmem2 : MemLp id 2 γ := (satisfiesBasicAssumption_stdGaussian d).1.memLp_two
  have hmean : ∫ g, g ∂γ = 0 := integral_id_stdGaussian
  have hinner_sq : ∀ w : EuclideanSpace ℝ (Fin d), ∫ g, ⟪g, w⟫ ^ 2 ∂γ = ‖w‖ ^ 2 := fun w ↦ by
    have h := marginalVar_eq_quadForm_covMatrix hmem2 hmean w
    rw [marginalVar_def, hcov, quadForm_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      map_one] at h
    simpa [real_inner_self_eq_norm_sq] using h
  have hcoord : ∀ (g : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      (A.toEuclideanLin g) i = ⟪g, Aᵀ.toEuclideanLin (EuclideanSpace.single i 1)⟫ := fun g i ↦ by
    have h1 : (A.toEuclideanLin g) i = ⟪EuclideanSpace.single i (1 : ℝ), A.toEuclideanLin g⟫ := by
      simp [EuclideanSpace.inner_single_left]
    rw [h1, inner_toEuclideanLin_eq_transpose, real_inner_comm]
  have hnorm_sq : ∀ g : EuclideanSpace ℝ (Fin d),
      ‖A.toEuclideanLin g‖ ^ 2 =
        ∑ i : Fin d, ⟪g, Aᵀ.toEuclideanLin (EuclideanSpace.single i 1)⟫ ^ 2 := fun g ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hcoord g i, Real.norm_eq_abs, sq_abs]
  have hint_i : ∀ i : Fin d,
      Integrable (fun g ↦ ⟪g, Aᵀ.toEuclideanLin (EuclideanSpace.single i 1)⟫ ^ 2) γ := fun i ↦ by
    have hlin : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦
        ⟪g, Aᵀ.toEuclideanLin (EuclideanSpace.single i 1)⟫) 2 γ := by
      simpa [real_inner_comm] using
        (innerSL ℝ (Aᵀ.toEuclideanLin (EuclideanSpace.single i 1))).comp_memLp' hmem2
    exact hlin.integrable_sq
  simp_rw [hnorm_sq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [hinner_sq, Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  have hvec : ∀ j, (Aᵀ.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))).ofLp j = A i j :=
    fun j ↦ by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [Matrix.transpose_apply, PiLp.single_apply]
  simp [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hvec]

/-- Cauchy–Schwarz on a probability space: `(∫ f ∂ν) ^ 2 ≤ ∫ (f ^ 2) ∂ν`. -/
private lemma sq_integral_le_integral_sq {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {f : β → ℝ} (hf2 : MemLp f 2 ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂ν := by
  have hint1 : Integrable f ν := hf2.integrable one_le_two
  have hint2 : Integrable (fun x ↦ (f x) ^ 2) ν := hf2.integrable_sq
  set c : ℝ := ∫ x, f x ∂ν
  have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ ((f x) ^ 2 - 2 * c * f x) + c ^ 2 := by
    ext x; ring
  rw [hexp,
    integral_add (f := fun x ↦ (f x) ^ 2 - 2 * c * f x) (g := fun _ ↦ c ^ 2)
      (hint2.sub (hint1.const_mul _)) (integrable_const _),
    integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h0
  dsimp only [c] at h0; linarith

/-- **Sudakov `L₂(μ)` metric-entropy bound on subspace unit balls** (`main.tex:1195-1208`):
for any centred `L₂(μ)` distribution `μ`, subspace `F ⊆ ℝ^d`, subset `S ⊆ subspaceUnitBall F`, and
`ε > 0`, there exists a finite `ε`-net `𝒩 ⊆ S` under `marginalStd μ` satisfying
`Real.log (𝒩.card : ℝ) ≤ 441 * (projectedCovMatrix μ F).trace / ε ^ 2`. -/
theorem sudakov_l2_net_subspaceUnitBall {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ subspaceUnitBall F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin d)),
      (𝒩 : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
      (∀ θ ∈ S, ∃ θ' ∈ 𝒩, marginalStd μ (θ - θ') ≤ ε) ∧
      Real.log (𝒩.card : ℝ) ≤ 441 * (projectedCovMatrix μ F).trace / ε ^ 2 := by
  classical
  set Cov : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix μ
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Cov
  set P : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix F
  have hCov_psd : Cov.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ2
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Cov)
  have hRt : Rᵀ = R := herm_transpose_eq hR_psd.isHermitian
  have hPt : Pᵀ = P := herm_transpose_eq (orthProjMatrix_isHermitian F)
  have hRR : R * R = Cov := by simpa [R, hRt] using hCov_psd.sqrt_mul_transpose_sqrt
  have hSq : ∀ w : EuclideanSpace ℝ (Fin d), marginalStd μ w = ‖R.toEuclideanLin w‖ := fun w ↦ by
    rw [marginalStd_def, marginalVar_eq_quadForm_covMatrix hμ2 hmean w, quadForm_def]
    have hin : ⟪R.toEuclideanLin w, R.toEuclideanLin w⟫ = ⟪w, Cov.toEuclideanLin w⟫ := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin R (1 : Matrix (Fin d) (Fin d) ℝ) w
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hRt, Matrix.mul_one, hRR] using h
    rw [← hin, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have htr_nn : 0 ≤ (projectedCovMatrix μ F).trace := projectedCovMatrix_trace_nonneg μ hμ2 F
  set γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hγ_mem2 : MemLp id 2 γ := (satisfiesBasicAssumption_stdGaussian d).1.memLp_two
  have hsep_bound : ∀ 𝒩 : Finset (EuclideanSpace ℝ (Fin d)),
      𝒩.Nonempty → (𝒩 : Set (EuclideanSpace ℝ (Fin d))) ⊆ S →
      (∀ u ∈ 𝒩, ∀ v ∈ 𝒩, u ≠ v → ε < marginalStd μ (u - v)) →
      Real.log (𝒩.card : ℝ) ≤ 441 * (projectedCovMatrix μ F).trace / ε ^ 2 := by
    intro 𝒩 h𝒩_ne h𝒩_sub hsep
    have : Nonempty 𝒩 := h𝒩_ne.to_subtype
    let x : 𝒩 → EuclideanSpace ℝ (Fin d) := fun u ↦ R.toEuclideanLin u.1
    have hx_sep : ∀ u v : 𝒩, u ≠ v → ε ≤ ‖x u - x v‖ := fun u v huv ↦ by
      have h1 := (hsep u.1 u.2 v.1 v.2 (fun h ↦ huv (Subtype.ext h))).le
      rwa [hSq, map_sub] at h1
    have hsud := log_card_le_div_sq_euclideanSpace x hε hx_sep
    rw [Fintype.card_coe] at hsud
    let supG : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦
      𝒩.sup' h𝒩_ne fun u ↦ ⟪R.toEuclideanLin u, g⟫
    have hsupG_eq : ∀ g : EuclideanSpace ℝ (Fin d),
        Finset.univ.sup' Finset.univ_nonempty (fun u : 𝒩 ↦ ⟪x u, g⟫) = supG g := fun g ↦
      le_antisymm
        ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun u _ ↦
          Finset.le_sup' (f := fun v ↦ ⟪R.toEuclideanLin v, g⟫) u.2)
        ((Finset.sup'_le_iff h𝒩_ne _).mpr fun v hv ↦
          @Finset.le_sup' ℝ 𝒩 _ Finset.univ (fun u : 𝒩 ↦ ⟪x u, g⟫) ⟨v, hv⟩ (Finset.mem_univ _))
    simp_rw [hsupG_eq] at hsud
    have hsupG_le : ∀ g : EuclideanSpace ℝ (Fin d),
        supG g ≤ ‖(P * R).toEuclideanLin g‖ := fun g ↦ by
      refine (Finset.sup'_le_iff h𝒩_ne _).mpr fun u hu ↦ ?_
      have huF := mem_subspaceUnitBall_iff.mp (hS (h𝒩_sub hu))
      have hPu : P.toEuclideanLin u = u := by
        rw [orthProjMatrix_toEuclideanLin]
        exact Submodule.starProjection_mem_subspace_eq_self ⟨u, huF.2⟩
      have hadj : ⟪R.toEuclideanLin u, g⟫ = ⟪u, (P * R).toEuclideanLin g⟫ := by
        calc ⟪R.toEuclideanLin u, g⟫ = ⟪g, R.toEuclideanLin u⟫ := real_inner_comm _ _
          _ = ⟪Rᵀ.toEuclideanLin g, u⟫ := inner_toEuclideanLin_eq_transpose R g u
          _ = ⟪u, R.toEuclideanLin g⟫ := by rw [hRt, real_inner_comm]
          _ = ⟪P.toEuclideanLin u, R.toEuclideanLin g⟫ := by rw [hPu]
          _ = ⟪u, P.toEuclideanLin (R.toEuclideanLin g)⟫ := by
              rw [real_inner_comm, inner_toEuclideanLin_eq_transpose P _ _, hPt, real_inner_comm]
          _ = ⟪u, (P * R).toEuclideanLin g⟫ := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [hadj]
      calc ⟪u, (P * R).toEuclideanLin g⟫ ≤ |⟪u, (P * R).toEuclideanLin g⟫| := le_abs_self _
        _ ≤ ‖u‖ * ‖(P * R).toEuclideanLin g‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖(P * R).toEuclideanLin g‖ := by gcongr; exact huF.1
        _ = ‖(P * R).toEuclideanLin g‖ := one_mul _
    have ⟨u₀, hu₀⟩ := h𝒩_ne
    have hPR_mem2 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖(P * R).toEuclideanLin g‖) 2 γ :=
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (P * R)).comp_memLp' hγ_mem2).norm).ae_eq
        (ae_of_all _ fun g ↦ by simp [Matrix.toEuclideanCLM_apply])
    have hu₀_int : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪R.toEuclideanLin u₀, g⟫) γ :=
      ((innerSL ℝ (R.toEuclideanLin u₀)).comp_memLp' hγ_mem2).integrable one_le_two
    have hsupG_ge : ∀ g : EuclideanSpace ℝ (Fin d), ⟪R.toEuclideanLin u₀, g⟫ ≤ supG g := fun g ↦
      Finset.le_sup' (fun u ↦ ⟪R.toEuclideanLin u, g⟫) hu₀
    have hsupG_int : Integrable supG γ := by
      have hcont : Continuous supG :=
        Continuous.finset_sup'_apply h𝒩_ne fun u _ ↦ continuous_const.inner continuous_id
      refine Integrable.mono' ((hPR_mem2.integrable one_le_two).add hu₀_int.abs)
        hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg (le_add_of_nonneg_left (norm_nonneg _))).trans
          ((neg_abs_le _).trans (hsupG_ge g)),
        (hsupG_le g).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
    have hsupG_nn : 0 ≤ ∫ g, supG g ∂γ := by
      have h0 : ∫ g, ⟪R.toEuclideanLin u₀, g⟫ ∂γ = 0 :=
        integral_strongDual_stdGaussian (innerSL ℝ _)
      rw [← h0]; exact integral_mono hu₀_int hsupG_int hsupG_ge
    have hint_le : ∫ g, supG g ∂γ ≤ ∫ g, ‖(P * R).toEuclideanLin g‖ ∂γ :=
      integral_mono hsupG_int (hPR_mem2.integrable one_le_two) hsupG_le
    have hsq_le : (∫ g, supG g ∂γ) ^ 2 ≤ (projectedCovMatrix μ F).trace := by
      calc (∫ g, supG g ∂γ) ^ 2
          ≤ (∫ g, ‖(P * R).toEuclideanLin g‖ ∂γ) ^ 2 := pow_le_pow_left₀ hsupG_nn hint_le 2
        _ ≤ ∫ g, ‖(P * R).toEuclideanLin g‖ ^ 2 ∂γ := sq_integral_le_integral_sq hPR_mem2
        _ = ((P * R) * (P * R)ᵀ).trace := stdGaussian_integral_norm_sq_toEuclideanLin (P * R)
        _ = (projectedCovMatrix μ F).trace := by
            rw [projectedCovMatrix_def, Matrix.transpose_mul, hRt, hPt, Matrix.mul_assoc,
              ← Matrix.mul_assoc R R P, hRR, ← Matrix.mul_assoc]
    have hsc : (1 / 21 : ℝ) ≤ sudakovConst := one_div_twenty_one_le_sudakovConst
    have hsc_pos : 0 < sudakovConst := by linarith
    have hinv_le : (sudakovConst * ε)⁻¹ ^ 2 ≤ 441 / ε ^ 2 := by
      rw [inv_pow, div_eq_mul_inv, show (441 : ℝ) = 21 ^ 2 by norm_num,
        inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ 21 * sudakovConst := by linarith
      calc (1 : ℝ) ≤ (21 * sudakovConst) ^ 2 := by nlinarith
        _ = (21 ^ 2 * (ε ^ 2)⁻¹) * (sudakovConst * ε) ^ 2 := by field_simp [hε.ne']
    calc Real.log (𝒩.card : ℝ) ≤ ((∫ g, supG g ∂γ) / (sudakovConst * ε)) ^ 2 := hsud
      _ = (∫ g, supG g ∂γ) ^ 2 * (sudakovConst * ε)⁻¹ ^ 2 := by rw [div_eq_mul_inv, mul_pow]
      _ ≤ (projectedCovMatrix μ F).trace * (441 / ε ^ 2) :=
          mul_le_mul hsq_le hinv_le (sq_nonneg _) htr_nn
      _ = 441 * (projectedCovMatrix μ F).trace / ε ^ 2 := by ring
  let M : ℕ := ⌊Real.exp (441 * (projectedCovMatrix μ F).trace / ε ^ 2)⌋₊ + 1
  let Pcard (k : ℕ) : Prop := ∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin d)),
    𝒩.card = k ∧ (𝒩 : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧
    ∀ u ∈ 𝒩, ∀ v ∈ 𝒩, u ≠ v → ε < marginalStd μ (u - v)
  have hP0 : Pcard 0 := ⟨∅, rfl, by simp, by simp⟩
  have hP_bdd : ∀ k, Pcard k → k ≤ M := fun k ⟨𝒩, hk, hsub, hsep⟩ ↦ by
    rcases 𝒩.eq_empty_or_nonempty with rfl | hne
    · simp at hk; omega
    · have hexp : (𝒩.card : ℝ) ≤ Real.exp (441 * (projectedCovMatrix μ F).trace / ε ^ 2) := by
        rw [← Real.exp_log (Nat.cast_pos.mpr hne.card_pos)]
        exact Real.exp_le_exp.mpr (hsep_bound 𝒩 hne hsub hsep)
      have := Nat.le_floor hexp; omega
  set k_max : ℕ := Nat.findGreatest Pcard M
  obtain ⟨𝒩, h𝒩_card, h𝒩_sub, h𝒩_sep⟩ := Nat.findGreatest_spec (Nat.zero_le M) hP0
  refine ⟨𝒩, h𝒩_sub, fun θ hθ ↦ ?_, ?_⟩
  · by_cases hmem : θ ∈ 𝒩
    · exact ⟨θ, hmem, by rw [sub_self, marginalStd_def, marginalVar_def]; simp [hε.le]⟩
    · by_contra hfar; push Not at hfar
      have hPsucc : Pcard (k_max + 1) := by
        refine ⟨insert θ 𝒩, by rw [Finset.card_insert_of_notMem hmem, h𝒩_card], ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hθ
          · exact h𝒩_sub hu'
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact (huv rfl).elim
            · exact hfar v hv'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · have hsym : marginalStd μ (u - v) = marginalStd μ (v - u) := by
                rw [marginalStd_def, marginalStd_def, marginalVar_def, marginalVar_def]
                congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by
                  dsimp only; rw [← neg_sub v u, inner_neg_right, neg_sq])
              rw [hsym]; exact hfar u hu'
            · exact h𝒩_sep u hu' v hv' huv
      have := Nat.le_findGreatest (hP_bdd (k_max + 1) hPsucc) hPsucc; omega
  · rcases 𝒩.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero]; positivity
    · exact hsep_bound 𝒩 hne h𝒩_sub h𝒩_sep

end SudakovL2Net

/-! ### 3. Rademacher Complexity Bound for Bilinear Correlation Differences -/

section CorrRademacher

/-- Orthogonal Rademacher expectation identity in a Euclidean space:
`𝔼_{ε : ι → ℤˣ} ‖∑ i, (ε i) • v i‖² = ∑ i, ‖v i‖²`. -/
private lemma expect_norm_sq_rademacher_sum {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • v i‖ ^ 2) = ∑ i : ι, ‖v i‖ ^ 2 := by
  have hexp : ∀ ε : ι → ℤˣ, ‖∑ i : ι, ((ε i : ℤ) : ℝ) • v i‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * ⟪v i, v j⟫ := fun ε ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]
  simp_rw [hexp, Finset.expect_sum_comm]
  have hdiag : ∀ i j : ι,
      (𝔼 ε : ι → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * ⟪v i, v j⟫) =
        if i = j then ‖v i‖ ^ 2 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      have h1 : ∀ ε : ι → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) * ⟪v i, v i⟫ = ‖v i‖ ^ 2 :=
        fun ε ↦ by
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      simp_rw [h1]; exact Finset.expect_const Finset.univ_nonempty _
    · simp only [hij, ite_false]
      let flip : (ι → ℤˣ) ≃ (ι → ℤˣ) :=
        { toFun := fun ε k ↦ if k = i then -ε k else ε k
          invFun := fun ε k ↦ if k = i then -ε k else ε k
          left_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk]
          right_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
      have hneg := Fintype.expect_equiv flip
        (fun ε ↦ ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * ⟪v i, v j⟫)
        (fun ε ↦ -(((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * ⟪v i, v j⟫))
        (fun ε ↦ by simp [flip, Ne.symm hij])
      rw [Finset.expect_neg_distrib] at hneg
      linarith
  simp_rw [hdiag]; simp

/-- Scalar Rademacher expectation identity: `𝔼_{ε : ι → ℤˣ} (∑ i, ε i)^2 = |ι|`. -/
private lemma expect_sq_rademacher_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (𝔼 ε : ι → ℤˣ, (∑ i : ι, ((ε i : ℤ) : ℝ)) ^ 2) = (Fintype.card ι : ℝ) := by
  have h := expect_norm_sq_rademacher_sum (d := 1)
    (fun _ : ι ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hlhs : ∀ ε : ι → ℤˣ,
      ‖∑ i : ι, ((ε i : ℤ) : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 =
        (∑ i : ι, ((ε i : ℤ) : ℝ)) ^ 2 := fun ε ↦ by
    rw [← Finset.sum_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, sq_abs]
  have hrhs : (∑ _i : ι, ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2) =
      (Fintype.card ι : ℝ) := by simp
  simpa [hlhs, hrhs] using h

/-- Trace identity for projected covariance: `∑ k, marginalVar μ (P_F e_k) = Tr(Σ_F)`. -/
private lemma sum_marginalVar_orthProj_single_eq_trace {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∑ k : Fin d, marginalVar μ ((orthProjMatrix F).toEuclideanLin (EuclideanSpace.single k 1)) =
      (projectedCovMatrix μ F).trace := by
  have hPsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (orthProjMatrix_isHermitian F)
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean, quadForm_def]
  have h1 : ⟪(orthProjMatrix F).toEuclideanLin (EuclideanSpace.single k 1),
        (TauCeti.covMatrix μ).toEuclideanLin
          ((orthProjMatrix F).toEuclideanLin (EuclideanSpace.single k 1))⟫ =
      ⟪EuclideanSpace.single k 1,
        (projectedCovMatrix μ F).toEuclideanLin (EuclideanSpace.single k 1)⟫ := by
    have hmul : (projectedCovMatrix μ F).toEuclideanLin (EuclideanSpace.single k 1) =
        (orthProjMatrix F).toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin
          ((orthProjMatrix F).toEuclideanLin (EuclideanSpace.single k 1))) := by
      rw [projectedCovMatrix_def]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, hPsym]
  rw [h1, EuclideanSpace.inner_single_left, map_one, one_mul, ← Matrix.toEuclideanCLM_apply]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (projectedCovMatrix μ F) (EuclideanSpace.single k 1)) k = _
  rw [Matrix.toEuclideanCLM_apply_apply]; simp [PiLp.single_apply]

/-- Finite expectation Cauchy–Schwarz: `(𝔼 f)^2 ≤ 𝔼 (f^2)`. -/
private lemma sq_expect_le_expect_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (𝔼 a : α, f a) ^ 2 ≤ 𝔼 a : α, (f a) ^ 2 := by
  set c₀ : ℝ := 𝔼 a : α, f a
  have h0 : 0 ≤ 𝔼 a : α, (f a - c₀) ^ 2 := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∀ a, (f a - c₀) ^ 2 = (f a) ^ 2 - 2 * c₀ * f a + c₀ ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty] at h0
  dsimp only [c₀] at h0; linarith

/-- Second-moment bound for the projected product:
`𝔼[⟪X, z⟫² ‖P_F X‖²] ≤ κ⁴ σ²(z) Tr(Σ_F)`. -/
private lemma integral_inner_sq_mul_proj_norm_sq_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ y, ⟪y, z⟫ ^ 2 * ‖(orthProjMatrix F).toEuclideanLin y‖ ^ 2 ∂μ ≤
      κ ^ 4 * marginalVar μ z * (projectedCovMatrix μ F).trace := by
  have : IsProbabilityMeasure μ := hL4.1
  set P : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix F
  have hPsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (orthProjMatrix_isHermitian F)
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖P.toEuclideanLin y‖ ^ 2 =
        ∑ k : Fin d, ⟪y, P.toEuclideanLin (EuclideanSpace.single k 1)⟫ ^ 2 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : (P.toEuclideanLin y) k = ⟪y, P.toEuclideanLin (EuclideanSpace.single k 1)⟫ := by
      have h1 : (P.toEuclideanLin y) k = ⟪EuclideanSpace.single k (1 : ℝ), P.toEuclideanLin y⟫ :=
        by simp [EuclideanSpace.inner_single_left]
      rw [h1, ← hPsym, real_inner_comm]
    rw [hc, Real.norm_eq_abs, sq_abs]
  have hrew : (fun y ↦ ⟪y, z⟫ ^ 2 * ‖P.toEuclideanLin y‖ ^ 2) =
      fun y ↦ ∑ k : Fin d, (corrFunc z (P.toEuclideanLin (EuclideanSpace.single k 1)) y) ^ 2 := by
    ext y; rw [hnorm y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [corrFunc_apply]; ring
  rw [hrew, integral_finsetSum Finset.univ fun k _ ↦ (memLp_two_corrFunc hL4.2.1 z _).integrable_sq]
  calc ∑ k : Fin d, ∫ y, (corrFunc z (P.toEuclideanLin (EuclideanSpace.single k 1)) y) ^ 2 ∂μ
      ≤ ∑ k : Fin d, κ ^ 4 * marginalVar μ z *
          marginalVar μ (P.toEuclideanLin (EuclideanSpace.single k 1)) :=
        Finset.sum_le_sum fun k _ ↦ integral_sq_corrFunc_le hL4 z _
    _ = κ ^ 4 * marginalVar μ z *
          ∑ k : Fin d, marginalVar μ (P.toEuclideanLin (EuclideanSpace.single k 1)) := by
        rw [Finset.mul_sum]
    _ = κ ^ 4 * marginalVar μ z * (projectedCovMatrix μ F).trace := by
        rw [sum_marginalVar_orthProj_single_eq_trace hL4.memLp_two hL4.2.2.1 F]

/-- Rademacher complexity upper bound on any finite subset `T` of the centered difference class of
bilinear correlation observables `{y ↦ ⟪y, z⟫ * ⟪y, θ⟫ | θ ∈ S}` (`S ⊆ subspaceUnitBall F`,
`main.tex:1210-1236`). -/
theorem rademacher_finset_centeredDiff_corr_le {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ subspaceUnitBall F)
    (z : EuclideanSpace ℝ (Fin d))
    {T : Finset (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hT_sub : (T : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ centeredDiffClass μ (corrFunc z '' S)) :
    absPopulationRademacherComplexity ι μ (T : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ≤
      4 * κ ^ 2 * marginalStd μ z *
        Real.sqrt ((projectedCovMatrix μ F).trace / (Fintype.card ι : ℝ)) := by
  classical
  have : IsProbabilityMeasure μ := hL4.1
  have hrhs_nn : 0 ≤ 4 * κ ^ 2 * marginalStd μ z *
      Real.sqrt ((projectedCovMatrix μ F).trace / (Fintype.card ι : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) (marginalStd_nonneg μ z)) (Real.sqrt_nonneg _)
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · simp only [Finset.coe_empty, absPopulationRademacherComplexity_empty]; exact hrhs_nn
  by_cases hz0 : marginalVar μ z = 0
  · have hae_z : ∀ᵐ y ∂μ, ⟪y, z⟫ = 0 := by
      have hint_z : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, z⟫ ^ 2) μ :=
        ((innerSL ℝ z).comp_memLp' hL4.memLp_two).integrable_sq.congr
          (ae_of_all _ fun y ↦ by simp [real_inner_comm])
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_z).mp hz0] with
        y hy
      exact sq_eq_zero_iff.mp hy
    have hmean0 : ∀ θ, ∫ y, corrFunc z θ y ∂μ = 0 := fun θ ↦
      integral_eq_zero_of_ae (hae_z.mono fun y hy ↦ by simp [corrFunc_apply, hy])
    have hae_pi : ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ μ), ∀ i : ι, ⟪x i, z⟫ = 0 :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : ι ↦ μ) i).quasiMeasurePreserving.ae hae_z
    rw [absPopulationRademacherComplexity_def]
    have hrad0 : ∫ x : ι → EuclideanSpace ℝ (Fin d),
        absEmpiricalRademacherComplexity (T : Set (EuclideanSpace ℝ (Fin d) → ℝ)) x
        ∂(Measure.pi fun _ : ι ↦ μ) = 0 := by
      refine integral_eq_zero_of_ae (hae_pi.mono fun x hx ↦ ?_)
      rw [absEmpiricalRademacherComplexity_def]
      have hzero : ∀ ε : ι → ℤˣ,
          sSup ((fun (w : EuclideanSpace ℝ (Fin d) → ℝ) ↦
            |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((ε i : ℤ) : ℝ) * w (x i)|) ''
            (T : Set (EuclideanSpace ℝ (Fin d) → ℝ))) = 0 := fun ε ↦ by
        rw [← Finset.sup'_eq_csSup_image T hT_ne]
        refine le_antisymm ((Finset.sup'_le_iff hT_ne _).mpr fun w hw ↦ ?_) ?_
        · obtain ⟨_, ⟨θ₁, _, rfl⟩, _, ⟨θ₂, _, rfl⟩, rfl⟩ := hT_sub hw
          have hint_sub : ∫ y, (corrFunc z θ₁ y - corrFunc z θ₂ y) ∂μ = 0 := by
            rw [integral_sub ((memLp_two_corrFunc hL4.2.1 z θ₁).integrable one_le_two)
              ((memLp_two_corrFunc hL4.2.1 z θ₂).integrable one_le_two), hmean0, hmean0, sub_self]
          have hsum0 : ∑ i : ι, ((ε i : ℤ) : ℝ) * ((corrFunc z θ₁ (x i) - corrFunc z θ₂ (x i)) -
              ∫ y, (corrFunc z θ₁ y - corrFunc z θ₂ y) ∂μ) = 0 := by
            rw [hint_sub]; simp [corrFunc_apply, hx]
          rw [hsum0, mul_zero, abs_zero]
        · obtain ⟨w₀, hw₀⟩ := hT_ne
          exact (abs_nonneg _).trans
            (Finset.le_sup' (fun w : EuclideanSpace ℝ (Fin d) → ℝ ↦
              |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((ε i : ℤ) : ℝ) * w (x i)|) hw₀)
      simp_rw [hzero]; exact Finset.expect_const Finset.univ_nonempty 0
    rw [hrad0]; exact hrhs_nn
  have hz_pos : 0 < marginalVar μ z := lt_of_le_of_ne (marginalVar_nonneg μ z) (Ne.symm hz0)
  have hκ_ge1 : 1 ≤ κ := one_le_of_satisfiesL4L2Equiv hL4 hz_pos
  have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set P : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix F
  have hPsym : P.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (orthProjMatrix_isHermitian F)
  have hPSz_le : ‖P.toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin z)‖ ≤
      Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z := by
    set w : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin z)
    by_cases hw0 : w = 0
    · simp only [hw0, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (marginalStd_nonneg μ z)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hwF : w ∈ F := by
      dsimp only [w, P]; rw [orthProjMatrix_toEuclideanLin]; exact F.starProjection_apply_mem _
    have hPw : P.toEuclideanLin w = w := by
      dsimp only [P]; rw [orthProjMatrix_toEuclideanLin]
      exact Submodule.starProjection_mem_subspace_eq_self ⟨w, hwF⟩
    have hnorm_sq : ‖w‖ ^ 2 = ∫ y, corrFunc z w y ∂μ := by
      rw [integral_corrFunc_eq_covMatrix hL4.memLp_two hL4.2.2.1, ← real_inner_self_eq_norm_sq]
      calc ⟪w, w⟫ = ⟪P.toEuclideanLin w, (TauCeti.covMatrix μ).toEuclideanLin z⟫ := by
            dsimp only [w]; rw [← hPsym]
        _ = ⟪w, (TauCeti.covMatrix μ).toEuclideanLin z⟫ := by rw [hPw]
        _ = ⟪z, (TauCeti.covMatrix μ).toEuclideanLin w⟫ := by
            have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr
              (TauCeti.posSemidef_covMatrix μ hL4.memLp_two).isHermitian
            rw [real_inner_comm]; exact h z w
    have hcs : ∫ y, corrFunc z w y ∂μ ≤ marginalStd μ z * marginalStd μ w := by
      have hz2 : MemLp (fun y ↦ ⟪y, z⟫) 2 μ := by
        simpa [real_inner_comm] using (innerSL ℝ z).comp_memLp' hL4.memLp_two
      have hw2 : MemLp (fun y ↦ ⟪y, w⟫) 2 μ := by
        simpa [real_inner_comm] using (innerSL ℝ w).comp_memLp' hL4.memLp_two
      simpa only [corrFunc_apply, marginalStd_def, marginalVar_def] using
        integral_mul_le_sqrt_mul_sqrt hz2 hw2
    have hmw : marginalStd μ w ≤ Real.sqrt (opNorm (projectedCovMatrix μ F)) * ‖w‖ := by
      rw [marginalStd_def]
      calc Real.sqrt (marginalVar μ w)
          ≤ Real.sqrt (opNorm (projectedCovMatrix μ F) * ‖w‖ ^ 2) :=
            Real.sqrt_le_sqrt (marginalVar_le_opNorm_projectedCovMatrix hL4.memLp_two hL4.2.2.1 hwF)
        _ = Real.sqrt (opNorm (projectedCovMatrix μ F)) * ‖w‖ := by
            rw [Real.sqrt_mul (opNorm_nonneg _), Real.sqrt_sq (norm_nonneg w)]
    have hsq_le : ‖w‖ ^ 2 ≤
        (Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z) * ‖w‖ := by
      calc ‖w‖ ^ 2 ≤ marginalStd μ z * marginalStd μ w := hnorm_sq ▸ hcs
        _ ≤ marginalStd μ z * (Real.sqrt (opNorm (projectedCovMatrix μ F)) * ‖w‖) :=
            mul_le_mul_of_nonneg_left hmw (marginalStd_nonneg μ z)
        _ = (Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z) * ‖w‖ := by ring
    nlinarith
  let P_ι : Measure (ι → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : ι ↦ μ
  let term1 (x : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
    2 * (Fintype.card ι : ℝ)⁻¹ * 𝔼 ε : ι → ℤˣ,
      ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖
  let term2 : ℝ := 2 * (Fintype.card ι : ℝ)⁻¹ *
    (Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z) *
    𝔼 ε : ι → ℤˣ, |∑ i : ι, ((ε i : ℤ) : ℝ)|
  have hpt : ∀ x : ι → EuclideanSpace ℝ (Fin d),
      absEmpiricalRademacherComplexity (T : Set (EuclideanSpace ℝ (Fin d) → ℝ)) x ≤
        term1 x + term2 := fun x ↦ by
    rw [absEmpiricalRademacherComplexity_def]
    have hinner : ∀ ε : ι → ℤˣ,
        sSup ((fun (w : EuclideanSpace ℝ (Fin d) → ℝ) ↦
            |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((ε i : ℤ) : ℝ) * w (x i)|) ''
            (T : Set (EuclideanSpace ℝ (Fin d) → ℝ))) ≤
          2 * (Fintype.card ι : ℝ)⁻¹ *
            ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖ +
          2 * (Fintype.card ι : ℝ)⁻¹ *
            (Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z) *
            |∑ i : ι, ((ε i : ℤ) : ℝ)| := fun ε ↦ by
      rw [← Finset.sup'_eq_csSup_image T hT_ne]
      refine (Finset.sup'_le_iff hT_ne _).mpr fun w hw ↦ ?_
      obtain ⟨_, ⟨θ₁, hθ₁, rfl⟩, _, ⟨θ₂, hθ₂, rfl⟩, rfl⟩ := hT_sub hw
      set θ : EuclideanSpace ℝ (Fin d) := θ₁ - θ₂
      have hθF : θ ∈ F := F.sub_mem (hS hθ₁).2 (hS hθ₂).2
      have hθ_norm : ‖θ‖ ≤ 2 := by
        calc ‖θ₁ - θ₂‖ ≤ ‖θ₁‖ + ‖θ₂‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (mem_subspaceUnitBall_iff.mp (hS hθ₁)).1
              (mem_subspaceUnitBall_iff.mp (hS hθ₂)).1
          _ = 2 := by norm_num
      have hPθ : P.toEuclideanLin θ = θ := by
        dsimp only [P]; rw [orthProjMatrix_toEuclideanLin]
        exact Submodule.starProjection_mem_subspace_eq_self ⟨θ, hθF⟩
      have hmean_θ : ∫ y, (corrFunc z θ₁ y - corrFunc z θ₂ y) ∂μ =
          ⟪P.toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin z), θ⟫ := by
        have hsub : (fun y ↦ corrFunc z θ₁ y - corrFunc z θ₂ y) = corrFunc z θ := by
          ext y; simp only [corrFunc_apply, θ, inner_sub_right]; ring
        have hCovSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (TauCeti.posSemidef_covMatrix μ hL4.memLp_two).isHermitian
        calc ∫ y, (corrFunc z θ₁ y - corrFunc z θ₂ y) ∂μ
            = ⟪z, (TauCeti.covMatrix μ).toEuclideanLin θ⟫ := by
                rw [hsub, integral_corrFunc_eq_covMatrix hL4.memLp_two hL4.2.2.1]
          _ = ⟪(TauCeti.covMatrix μ).toEuclideanLin z, θ⟫ := (hCovSym z θ).symm
          _ = ⟪(TauCeti.covMatrix μ).toEuclideanLin z, P.toEuclideanLin θ⟫ := by rw [hPθ]
          _ = ⟪P.toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin z), θ⟫ := (hPsym _ θ).symm
      have hsplit : ∑ i : ι, ((ε i : ℤ) : ℝ) *
            ((corrFunc z θ₁ (x i) - corrFunc z θ₂ (x i)) -
              ∫ y, (corrFunc z θ₁ y - corrFunc z θ₂ y) ∂μ) =
          ⟪∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i), θ⟫ -
          (∑ i : ι, ((ε i : ℤ) : ℝ)) *
            ⟪P.toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin z), θ⟫ := by
        rw [hmean_θ, Finset.sum_mul, sum_inner, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hPx : ⟪P.toEuclideanLin (x i), θ⟫ = ⟪x i, θ⟫ := by rw [hPsym, hPθ]
        rw [inner_smul_left, conj_trivial, hPx]
        simp only [corrFunc_apply, θ, inner_sub_right]; ring
      rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hι_pos)]
      have h1 : |⟪∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i), θ⟫| ≤
          2 * ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖ := by
        calc _ ≤ ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖ * ‖θ‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖ * 2 := by gcongr
          _ = _ := by ring
      have h2 : |(∑ i : ι, ((ε i : ℤ) : ℝ)) *
            ⟪P.toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin z), θ⟫| ≤
          2 * (Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z) *
            |∑ i : ι, ((ε i : ℤ) : ℝ)| := by
        rw [abs_mul]
        have h3 : |⟪P.toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin z), θ⟫| ≤
            2 * (Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z) := by
          calc _ ≤ ‖P.toEuclideanLin ((TauCeti.covMatrix μ).toEuclideanLin z)‖ * ‖θ‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ (Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z) * 2 :=
                mul_le_mul hPSz_le hθ_norm (norm_nonneg _)
                  (mul_nonneg (Real.sqrt_nonneg _) (marginalStd_nonneg μ z))
            _ = _ := by ring
        calc _ ≤ |∑ i : ι, ((ε i : ℤ) : ℝ)| *
              (2 * (Real.sqrt (opNorm (projectedCovMatrix μ F)) * marginalStd μ z)) := by gcongr
          _ = _ := by ring
      have htri := (abs_sub _ _).trans (add_le_add h1 h2)
      calc (Fintype.card ι : ℝ)⁻¹ * _
          ≤ (Fintype.card ι : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = _ := by ring
    calc 𝔼 ε : ι → ℤˣ, _
        ≤ 𝔼 ε : ι → ℤˣ, _ := Finset.expect_le_expect fun ε _ ↦ hinner ε
      _ = term1 x + term2 := by
          rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
  have hterm1_mem2 : MemLp (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
      𝔼 ε : ι → ℤˣ, ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) 2 P_ι := by
    have hε_mem2 : ∀ ε : ι → ℤˣ, MemLp (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
        ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) 2 P_ι := fun ε ↦ by
      have hsum : ∀ s : Finset ι, MemLp (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
          ∑ i ∈ s, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)) 2 P_ι := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have h1 : MemLp (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
              (((ε a : ℤ) : ℝ) * ⟪x a, z⟫) • P.toEuclideanLin (x a)) 2 P_ι := by
            have := holderTriple_4_4_2
            have ha4 : MemLp (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
                ((ε a : ℤ) : ℝ) * ⟪x a, z⟫) 4 P_ι :=
              ((memLp_four_inner hL4.2.1 z).comp_measurePreserving
                (measurePreserving_eval (fun _ : ι ↦ μ) a)).const_mul _
            have hb4 : MemLp (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
                P.toEuclideanLin (x a)) 4 P_ι :=
              ((Matrix.toEuclideanCLM (𝕜 := ℝ) P).comp_memLp' hL4.2.1).comp_measurePreserving
                (measurePreserving_eval (fun _ : ι ↦ μ) a)
            exact ha4.smul hb4
          have heq : (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
                ∑ i ∈ insert a s, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)) =
              (fun x ↦ (((ε a : ℤ) : ℝ) * ⟪x a, z⟫) • P.toEuclideanLin (x a)) +
              (fun x ↦ ∑ i ∈ s, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)) := by
            ext x; simp [Finset.sum_insert ha]
          rw [heq]; exact h1.add ih
      exact (hsum Finset.univ).norm
    have hsum_eps : ∀ s : Finset (ι → ℤˣ), MemLp (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
        ∑ ε ∈ s, ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) 2 P_ι :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have heq : (fun x : ι → EuclideanSpace ℝ (Fin d) ↦ ∑ ε ∈ insert a s,
                ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) =
              (fun x ↦ ‖∑ i : ι, (((a i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) +
              (fun x ↦ ∑ ε ∈ s,
                ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) := by
            ext x; simp [Finset.sum_insert ha]
          rw [heq]; exact (hε_mem2 a).add ih
    simpa [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using
      (hsum_eps Finset.univ).const_mul ((Fintype.card (ι → ℤˣ) : ℝ)⁻¹)
  have hinv_sqrt : (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (Fintype.card ι : ℝ) =
      (Real.sqrt (Fintype.card ι : ℝ))⁻¹ := by
    have hs_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hι_pos
    field_simp [hι_pos.ne', hs_pos.ne']; exact Real.sq_sqrt hι_pos.le
  have hterm1_le : ∫ x, term1 x ∂P_ι ≤
      2 * κ ^ 2 * marginalStd μ z *
        Real.sqrt ((projectedCovMatrix μ F).trace / (Fintype.card ι : ℝ)) := by
    have hsq_pt : ∀ x : ι → EuclideanSpace ℝ (Fin d),
        (𝔼 ε : ι → ℤˣ, ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) ^ 2 ≤
          ∑ i : ι, ⟪x i, z⟫ ^ 2 * ‖P.toEuclideanLin (x i)‖ ^ 2 := fun x ↦ by
      calc _ ≤ 𝔼 ε : ι → ℤˣ,
            ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖ ^ 2 :=
            sq_expect_le_expect_sq _
        _ = 𝔼 ε : ι → ℤˣ,
            ‖∑ i : ι, ((ε i : ℤ) : ℝ) • (⟪x i, z⟫ • P.toEuclideanLin (x i))‖ ^ 2 := by
            refine Finset.expect_congr rfl fun ε _ ↦ congrArg (‖·‖ ^ 2)
              (Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _)
        _ = ∑ i : ι, ‖⟪x i, z⟫ • P.toEuclideanLin (x i)‖ ^ 2 := expect_norm_sq_rademacher_sum _
        _ = ∑ i : ι, ⟪x i, z⟫ ^ 2 * ‖P.toEuclideanLin (x i)‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hint_i : ∀ i : ι,
        Integrable (fun x : ι → EuclideanSpace ℝ (Fin d) ↦
          ⟪x i, z⟫ ^ 2 * ‖P.toEuclideanLin (x i)‖ ^ 2) P_ι := fun i ↦ by
      have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ⟪y, z⟫ ^ 2 * ‖P.toEuclideanLin y‖ ^ 2) μ := by
        have := holderTriple_4_4_2
        have h1 : MemLp (fun y ↦ ⟪y, z⟫ ^ 2) 2 μ := by
          simpa [sq] using (memLp_four_inner hL4.2.1 z).fun_mul (memLp_four_inner hL4.2.1 z)
        have h2 : MemLp (fun y ↦ ‖P.toEuclideanLin y‖ ^ 2) 2 μ := by
          have hp4 := ((Matrix.toEuclideanCLM (𝕜 := ℝ) P).comp_memLp' hL4.2.1).norm
          simpa [sq] using hp4.fun_mul hp4
        exact h1.integrable_mul h2
      exact (measurePreserving_eval (fun _ : ι ↦ μ) i).integrable_comp_of_integrable hbase
    have hEsq : (∫ x, (𝔼 ε : ι → ℤˣ,
          ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) ∂P_ι) ^ 2 ≤
        (Fintype.card ι : ℝ) * (κ ^ 4 * marginalVar μ z * (projectedCovMatrix μ F).trace) := by
      calc _ ≤ ∫ x, (𝔼 ε : ι → ℤˣ,
            ‖∑ i : ι, (((ε i : ℤ) : ℝ) * ⟪x i, z⟫) • P.toEuclideanLin (x i)‖) ^ 2 ∂P_ι :=
            sq_integral_le_integral_sq hterm1_mem2
        _ ≤ ∫ x, (∑ i : ι, ⟪x i, z⟫ ^ 2 * ‖P.toEuclideanLin (x i)‖ ^ 2) ∂P_ι :=
            integral_mono hterm1_mem2.integrable_sq (integrable_finsetSum Finset.univ fun i _ ↦
              hint_i i) hsq_pt
        _ = ∑ i : ι, ∫ x, ⟪x i, z⟫ ^ 2 * ‖P.toEuclideanLin (x i)‖ ^ 2 ∂P_ι :=
            integral_finsetSum Finset.univ fun i _ ↦ hint_i i
        _ = ∑ _i : ι, ∫ y, ⟪y, z⟫ ^ 2 * ‖P.toEuclideanLin y‖ ^ 2 ∂μ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hmp := measurePreserving_eval (fun _ : ι ↦ μ) i
            have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
                ⟪y, z⟫ ^ 2 * ‖P.toEuclideanLin y‖ ^ 2) := by
              have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
                  ⟪y, z⟫ ^ 2 * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) P) y‖ ^ 2) := by fun_prop
              simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hc.measurable
            have h := integral_map (μ := P_ι) hmp.measurable.aemeasurable hm.aestronglyMeasurable
            rw [hmp.map_eq] at h; exact h.symm
        _ ≤ ∑ _i : ι, (κ ^ 4 * marginalVar μ z * (projectedCovMatrix μ F).trace) :=
            Finset.sum_le_sum fun _ _ ↦ integral_inner_sq_mul_proj_norm_sq_le hL4 F z
        _ = (Fintype.card ι : ℝ) * (κ ^ 4 * marginalVar μ z * (projectedCovMatrix μ F).trace) := by
            simp
    have hE_le := Real.le_sqrt_of_sq_le hEsq
    have hsqrt_eq : Real.sqrt ((Fintype.card ι : ℝ) *
          (κ ^ 4 * marginalVar μ z * (projectedCovMatrix μ F).trace)) =
        Real.sqrt (Fintype.card ι : ℝ) * κ ^ 2 * marginalStd μ z *
          Real.sqrt ((projectedCovMatrix μ F).trace) := by
      have htr_nn := projectedCovMatrix_trace_nonneg μ hL4.memLp_two F
      rw [Real.sqrt_mul hι_pos.le, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), show κ ^ 4 = (κ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg κ), marginalStd_def]; ring
    rw [hsqrt_eq] at hE_le; dsimp only [term1]; rw [integral_const_mul]
    calc 2 * (Fintype.card ι : ℝ)⁻¹ * _
        ≤ 2 * (Fintype.card ι : ℝ)⁻¹ * (Real.sqrt (Fintype.card ι : ℝ) * κ ^ 2 *
            marginalStd μ z * Real.sqrt ((projectedCovMatrix μ F).trace)) := by gcongr
      _ = 2 * κ ^ 2 * marginalStd μ z *
            Real.sqrt ((projectedCovMatrix μ F).trace / (Fintype.card ι : ℝ)) := by
          rw [Real.sqrt_div (projectedCovMatrix_trace_nonneg μ hL4.memLp_two F), div_eq_mul_inv]
          linear_combination
            (2 * κ ^ 2 * marginalStd μ z * Real.sqrt (projectedCovMatrix μ F).trace) * hinv_sqrt
  have hterm2_le : term2 ≤ 2 * κ ^ 2 * marginalStd μ z *
      Real.sqrt ((projectedCovMatrix μ F).trace / (Fintype.card ι : ℝ)) := by
    have hσ_nn : 0 ≤ marginalStd μ z := marginalStd_nonneg μ z
    have hrad1 : (𝔼 ε : ι → ℤˣ, |∑ i : ι, ((ε i : ℤ) : ℝ)|) ≤ Real.sqrt (Fintype.card ι : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (𝔼 ε : ι → ℤˣ, |∑ i : ι, ((ε i : ℤ) : ℝ)|) ^ 2
          ≤ 𝔼 ε : ι → ℤˣ, |∑ i : ι, ((ε i : ℤ) : ℝ)| ^ 2 := sq_expect_le_expect_sq _
        _ = 𝔼 ε : ι → ℤˣ, (∑ i : ι, ((ε i : ℤ) : ℝ)) ^ 2 := by simp_rw [sq_abs]
        _ = (Fintype.card ι : ℝ) := expect_sq_rademacher_sum_one
    have hop_le : Real.sqrt (opNorm (projectedCovMatrix μ F)) ≤
        Real.sqrt ((projectedCovMatrix μ F).trace) :=
      Real.sqrt_le_sqrt (opNorm_projectedCovMatrix_le_trace μ hL4.memLp_two F)
    have h1_le_κ2 : 1 ≤ κ ^ 2 := by nlinarith
    dsimp only [term2]
    calc 2 * (Fintype.card ι : ℝ)⁻¹ * (Real.sqrt (opNorm (projectedCovMatrix μ F)) *
            marginalStd μ z) * (𝔼 ε : ι → ℤˣ, |∑ i : ι, ((ε i : ℤ) : ℝ)|)
        ≤ 2 * (Fintype.card ι : ℝ)⁻¹ * (Real.sqrt ((projectedCovMatrix μ F).trace) *
            marginalStd μ z) * Real.sqrt (Fintype.card ι : ℝ) := by gcongr
      _ = 2 * 1 * marginalStd μ z *
            Real.sqrt ((projectedCovMatrix μ F).trace / (Fintype.card ι : ℝ)) := by
          rw [Real.sqrt_div (projectedCovMatrix_trace_nonneg μ hL4.memLp_two F), div_eq_mul_inv]
          linear_combination
            (2 * Real.sqrt (projectedCovMatrix μ F).trace * marginalStd μ z) * hinv_sqrt
      _ ≤ 2 * κ ^ 2 * marginalStd μ z *
            Real.sqrt ((projectedCovMatrix μ F).trace / (Fintype.card ι : ℝ)) := by gcongr
  have hT_meas : ∀ w ∈ T, Measurable w := fun w hw ↦ by
    obtain ⟨_, ⟨θ₁, _, rfl⟩, _, ⟨θ₂, _, rfl⟩, rfl⟩ := hT_sub hw
    exact ((measurable_corrFunc z θ₁).sub (measurable_corrFunc z θ₂)).sub measurable_const
  have hT_int : ∀ w ∈ T, Integrable w μ := fun w hw ↦ by
    obtain ⟨_, ⟨θ₁, _, rfl⟩, _, ⟨θ₂, _, rfl⟩, rfl⟩ := hT_sub hw
    exact (((memLp_two_corrFunc hL4.2.1 z θ₁).integrable one_le_two).sub
      ((memLp_two_corrFunc hL4.2.1 z θ₂).integrable one_le_two)).sub (integrable_const _)
  rw [absPopulationRademacherComplexity_def]
  calc ∫ x, absEmpiricalRademacherComplexity (T : Set _) x ∂P_ι
      ≤ ∫ x, (term1 x + term2) ∂P_ι :=
        integral_mono (integrable_absEmpiricalRademacherComplexity_finset μ hT_meas hT_int)
          (((hterm1_mem2.integrable one_le_two).const_mul _).add (integrable_const _)) hpt
    _ = (∫ x, term1 x ∂P_ι) + term2 := by
        rw [integral_add ((hterm1_mem2.integrable one_le_two).const_mul _) (integrable_const _),
          integral_const, probReal_univ, one_smul]
    _ ≤ _ := by linarith

end CorrRademacher

/-! ### 4. Single-Link Uniform MoM Estimation on `subspaceUnitBall Eᗮ` -/

section SingleLink

/-- Lipschitz continuity of `medianOfMeans` under uniform coordinatewise perturbation. -/
private lemma abs_medianOfMeans_sub_le {n m : ℕ} [NeZero n] [NeZero m]
    (a b : Fin n → Fin m → ℝ) {ε : ℝ} (hε : ∀ j i, |a j i - b j i| ≤ ε) :
    |medianOfMeans a - medianOfMeans b| ≤ ε := by
  have h1 : medianOfMeans a ≤ medianOfMeans b + ε := by
    have hm : medianOfMeans a ≤ medianOfMeans (fun j i ↦ b j i + ε) :=
      medianOfMeans_mono fun j i ↦ by linarith [(abs_le.mp (hε j i)).2]
    have ha : medianOfMeans (fun j i ↦ b j i + ε) = medianOfMeans b + ε := by
      simpa using medianOfMeans_affine (a := 1) zero_le_one ε b
    linarith
  have h2 : medianOfMeans b ≤ medianOfMeans a + ε := by
    have hm : medianOfMeans b ≤ medianOfMeans (fun j i ↦ a j i + ε) :=
      medianOfMeans_mono fun j i ↦ by linarith [(abs_le.mp (hε j i)).1]
    have ha : medianOfMeans (fun j i ↦ a j i + ε) = medianOfMeans a + ε := by
      simpa using medianOfMeans_affine (a := 1) zero_le_one ε a
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Block-mean Chebyshev bound for `corrFunc z θ` (`θ ∈ subspaceUnitBall F`):
for `η₀ = √20 * κ^2 * σ(z) * √(opNorm Σ_F) / √m`, the exceedance probability is at most `1 / 20`. -/
private lemma block_corr_chebyshev_le {d m : ℕ} (hm : 1 ≤ m)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ subspaceUnitBall F) :
    let P_m : Measure (Fin m → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin m ↦ μ
    P_m.real {y : Fin m → EuclideanSpace ℝ (Fin d) |
      Real.sqrt 20 * κ ^ 2 * marginalStd μ z * Real.sqrt (opNorm (projectedCovMatrix μ F)) /
          Real.sqrt (m : ℝ) <
        |sampleMean (fun i : Fin m ↦ corrFunc z θ (y i)) - ∫ a, corrFunc z θ a ∂μ|} ≤ 1 / 20 := by
  intro P_m; have : IsProbabilityMeasure μ := hL4.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ corrFunc z θ y - ∫ a, corrFunc z θ a ∂μ
  have hw_meas : Measurable w := (measurable_corrFunc z θ).sub measurable_const
  have hw_mem2 : MemLp w 2 μ := (memLp_two_corrFunc hL4.2.1 z θ).sub (memLp_const _)
  have hw_mean : ∫ y, w y ∂μ = 0 := by
    dsimp only [w]
    rw [integral_sub ((memLp_two_corrFunc hL4.2.1 z θ).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hw_var : ∫ y, (w y) ^ 2 ∂μ ≤ κ ^ 4 * marginalVar μ z * opNorm (projectedCovMatrix μ F) := by
    have h1 : ∫ y, (w y) ^ 2 ∂μ ≤ ∫ y, (corrFunc z θ y) ^ 2 ∂μ := by
      set c₀ : ℝ := ∫ a, corrFunc z θ a ∂μ
      have hint2 := (memLp_two_corrFunc hL4.2.1 z θ).integrable_sq
      have hint1 := (memLp_two_corrFunc hL4.2.1 z θ).integrable one_le_two
      have hexp : (fun y ↦ (w y) ^ 2) =
          fun y ↦ ((corrFunc z θ y) ^ 2 - 2 * c₀ * corrFunc z θ y) + c₀ ^ 2 := by
        ext y; simp only [w, c₀]; ring
      rw [hexp,
        integral_add (f := fun y ↦ (corrFunc z θ y) ^ 2 - 2 * c₀ * corrFunc z θ y)
          (g := fun _ ↦ c₀ ^ 2) (hint2.sub (hint1.const_mul _)) (integrable_const _),
        integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      dsimp only [c₀]; nlinarith [sq_nonneg c₀]
    have hθ_var : marginalVar μ θ ≤ opNorm (projectedCovMatrix μ F) := by
      rw [mem_subspaceUnitBall_iff] at hθ
      calc marginalVar μ θ
          ≤ opNorm (projectedCovMatrix μ F) * ‖θ‖ ^ 2 :=
            marginalVar_le_opNorm_projectedCovMatrix hL4.memLp_two hL4.2.2.1 hθ.2
        _ ≤ opNorm (projectedCovMatrix μ F) * 1 ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hθ.1 2) (opNorm_nonneg _)
        _ = opNorm (projectedCovMatrix μ F) := by ring
    exact h1.trans ((integral_sq_corrFunc_le hL4 z θ).trans
      (mul_le_mul_of_nonneg_left hθ_var (mul_nonneg (by positivity) (marginalVar_nonneg μ z))))
  have hmp : ∀ i : Fin m, MeasurePreserving (Function.eval i) P_m μ :=
    fun i ↦ measurePreserving_eval (fun _ : Fin m ↦ μ) i
  have hsum2 : ∀ s : Finset (Fin m),
      MemLp (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, w (y i)) 2 P_m := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ insert a s, w (y i)) =
          (w ∘ Function.eval a) + fun y ↦ ∑ i ∈ s, w (y i) := by
        ext y; simp [Finset.sum_insert ha]
      rw [heq]; exact (hw_mem2.comp_measurePreserving (hmp a)).add ih
  have hsm2 : MemLp (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦
      sampleMean (fun i : Fin m ↦ w (y i))) 2 P_m := by
    simpa [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul] using
      (hsum2 Finset.univ).const_mul ((m : ℝ)⁻¹)
  have hint_sm : Integrable (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦
      (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2) P_m := hsm2.integrable_sq
  have hE_sm : ∫ y : Fin m → EuclideanSpace ℝ (Fin d),
      (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 ∂P_m = (m : ℝ)⁻¹ * ∫ a, (w a) ^ 2 ∂μ := by
    have hrew : ∀ y : Fin m → EuclideanSpace ℝ (Fin d), (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 =
        ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, w (y i) * w (y j) := fun y ↦ by
      rw [sampleMean_apply, Fintype.card_fin, div_pow, div_eq_inv_mul, sq (∑ i : Fin m, w (y i)),
        Finset.sum_mul_sum]
    have hpi : ∀ i j : Fin m, Integrable (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦
        w (y i) * w (y j)) P_m := fun i j ↦
      (hw_mem2.comp_measurePreserving (hmp i)).integrable_mul
        (hw_mem2.comp_measurePreserving (hmp j))
    simp_rw [hrew, integral_const_mul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpi i j]
    have ht : ∀ i j : Fin m, ∫ y : Fin m → EuclideanSpace ℝ (Fin d), w (y i) * w (y j) ∂P_m =
        if i = j then ∫ a, (w a) ^ 2 ∂μ else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp only [ite_true, ← sq]
        have h := integral_map (μ := P_m) (hmp i).measurable.aemeasurable
          (hw_meas.pow_const 2).aestronglyMeasurable
        rw [(hmp i).map_eq] at h; exact h.symm
      · simp only [hij, ite_false]
        have hind : IndepFun (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦ w (y i))
            (fun y : Fin m → EuclideanSpace ℝ (Fin d) ↦ w (y j)) P_m :=
          ((iIndepFun_pi (μ := fun _ : Fin m ↦ μ) (X := fun _ a ↦ a)
            (fun _ ↦ aemeasurable_id)).indepFun hij).comp hw_meas hw_meas
        have hm_i : ∫ y : Fin m → EuclideanSpace ℝ (Fin d), w (y i) ∂P_m = 0 := by
          have h := integral_map (μ := P_m) (hmp i).measurable.aemeasurable
            hw_meas.aestronglyMeasurable
          rw [(hmp i).map_eq] at h; rw [← h, hw_mean]
        rw [IndepFun.integral_fun_mul_eq_mul_integral hind
          (hw_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
          (hw_meas.comp (measurable_pi_apply j)).aestronglyMeasurable, hm_i, zero_mul]
    have hs : ∑ i : Fin m, ∫ y : Fin m → EuclideanSpace ℝ (Fin d),
        (∑ j : Fin m, w (y i) * w (y j)) ∂P_m = (m : ℝ) * ∫ a, (w a) ^ 2 ∂μ := by
      calc _ = ∑ i : Fin m, ∑ j : Fin m, ∫ y, w (y i) * w (y j) ∂P_m :=
              Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hpi i j
        _ = ∑ i : Fin m, ∑ j : Fin m, (if i = j then ∫ a, (w a) ^ 2 ∂μ else 0) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ht i j
        _ = (m : ℝ) * ∫ a, (w a) ^ 2 ∂μ := by simp
    rw [hs]; field_simp [hm_pos.ne']
  set t : ℝ := Real.sqrt 20 * κ ^ 2 * marginalStd μ z *
    Real.sqrt (opNorm (projectedCovMatrix μ F)) / Real.sqrt (m : ℝ)
  have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg (mul_nonneg (by positivity) (marginalStd_nonneg μ z))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hdiff : ∀ (y : Fin m → EuclideanSpace ℝ (Fin d)),
      sampleMean (fun i : Fin m ↦ corrFunc z θ (y i)) - ∫ a, corrFunc z θ a ∂μ =
      sampleMean (fun i : Fin m ↦ w (y i)) := fun y ↦ by
    simp only [sampleMean_apply, Fintype.card_fin, w, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; field_simp [hm_pos.ne']
  have htsq : t ^ 2 = (20 : ℝ) * ((m : ℝ)⁻¹ * (κ ^ 4 * marginalVar μ z *
      opNorm (projectedCovMatrix μ F))) := by
    dsimp only [t]; rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      marginalStd_sq, Real.sq_sqrt (opNorm_nonneg _), Real.sq_sqrt hm_pos.le]; ring
  by_cases ht0 : t = 0
  · have hE0 : ∫ y : Fin m → EuclideanSpace ℝ (Fin d),
        (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 ∂P_m = 0 := by
      have h0 : (m : ℝ)⁻¹ * (κ ^ 4 * marginalVar μ z * opNorm (projectedCovMatrix μ F)) = 0 := by
        rw [ht0, zero_pow two_ne_zero] at htsq; linarith
      exact le_antisymm (hE_sm ▸ (mul_le_mul_of_nonneg_left hw_var (by positivity)).trans_eq h0)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae : ∀ᵐ y ∂P_m, sampleMean (fun i : Fin m ↦ w (y i)) = 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sm).mp hE0).mono fun _ hy ↦
        sq_eq_zero_iff.mp hy
    have hmeas0 : P_m {y | t < |sampleMean (fun i : Fin m ↦ corrFunc z θ (y i)) -
        ∫ a, corrFunc z θ a ∂μ|} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with y hy
      rw [hdiff y, hy, abs_zero, ht0]; exact lt_irrefl _
    rw [measureReal_def, hmeas0, ENNReal.toReal_zero]; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
    have hsub : {y : Fin m → EuclideanSpace ℝ (Fin d) |
          t < |sampleMean (fun i : Fin m ↦ corrFunc z θ (y i)) - ∫ a, corrFunc z θ a ∂μ|} ⊆
        {y : Fin m → EuclideanSpace ℝ (Fin d) |
          t ^ 2 ≤ (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2} := fun y hy ↦ by
      simp only [Set.mem_ofPred_eq, hdiff y] at hy ⊢
      exact (pow_le_pow_left₀ ht_nn hy.le 2).trans_eq (sq_abs _)
    have hmarkov : t ^ 2 * P_m.real {y | t ^ 2 ≤ (sampleMean (fun i ↦ w (y i))) ^ 2} ≤
        (m : ℝ)⁻¹ * (κ ^ 4 * marginalVar μ z * opNorm (projectedCovMatrix μ F)) := by
      have h1 : t ^ 2 * P_m.real {y | t ^ 2 ≤ (sampleMean (fun i ↦ w (y i))) ^ 2} ≤
          ∫ y, (sampleMean (fun i ↦ w (y i))) ^ 2 ∂P_m := by
        simpa [measureReal_def] using
          mul_meas_ge_le_integral_of_nonneg (ae_of_all P_m fun _ ↦ sq_nonneg _) hint_sm (t ^ 2)
      rw [hE_sm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hw_var (by positivity))
    have hmul : t ^ 2 * P_m.real {y | t < |sampleMean (fun i : Fin m ↦ corrFunc z θ (y i)) -
        ∫ a, corrFunc z θ a ∂μ|} ≤ t ^ 2 * (1 / 20 : ℝ) := by
      calc _ ≤ t ^ 2 * P_m.real {y | t ^ 2 ≤ (sampleMean (fun i ↦ w (y i))) ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P_m _)) (sq_nonneg t)
        _ ≤ (m : ℝ)⁻¹ * (κ ^ 4 * marginalVar μ z * opNorm (projectedCovMatrix μ F)) := hmarkov
        _ = t ^ 2 * (1 / 20 : ℝ) := by rw [htsq]; ring
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos ht_pos)

/-- Countable dense subset of `subspaceUnitBall F` for any subspace `F ⊆ ℝ^d`. -/
private lemma exists_countable_dense_subspaceUnitBall {d : ℕ}
    (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ D : Set (EuclideanSpace ℝ (Fin d)),
      D.Countable ∧ D ⊆ subspaceUnitBall F ∧ subspaceUnitBall F ⊆ closure D := by
  let r := Module.finrank ℝ F; let b := Module.finBasis ℝ F
  let linComb (a : Fin r → ℝ) : EuclideanSpace ℝ (Fin d) := ∑ k : Fin r, a k • (b k : _)
  let D : Set (EuclideanSpace ℝ (Fin d)) :=
    (Set.range fun (q : Fin r → ℚ) ↦ linComb fun k ↦ (q k : ℝ)) ∩ subspaceUnitBall F
  refine ⟨D, (Set.countable_range _).mono Set.inter_subset_left, Set.inter_subset_right, ?_⟩
  intro θ hθ; rw [Metric.mem_closure_iff]; intro ε hε; rw [mem_subspaceUnitBall_iff] at hθ
  set s : ℝ := max 0 (1 - ε / 2)
  have hs_nn : 0 ≤ s := le_max_left _ _; have hs_lt1 : s < 1 := max_lt zero_lt_one (by linarith)
  set θ' : EuclideanSpace ℝ (Fin d) := s • θ
  have hθ'_mem : θ' ∈ F := F.smul_mem s hθ.2
  have hθ'_norm : ‖θ'‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs_nn]
    exact (mul_le_mul_of_nonneg_left hθ.1 hs_nn).trans_lt (by rw [mul_one]; exact hs_lt1)
  have hdist_shrink : dist θ θ' ≤ ε / 2 := by
    rw [dist_eq_norm, show θ - θ' = (1 - s) • θ by dsimp only [θ']; rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_left hθ.1 (by linarith)).trans
      (by linarith [le_max_right (0 : ℝ) (1 - ε / 2)])
  let a₀ : Fin r → ℝ := fun k ↦ b.repr ⟨θ', hθ'_mem⟩ k
  have ha₀ : linComb a₀ = θ' := by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congrArg (Subtype.val : F → EuclideanSpace ℝ (Fin d)) (b.sum_repr ⟨θ', hθ'_mem⟩)
  set δ : ℝ := min (ε / 2) (1 - ‖θ'‖)
  have hcont : Continuous linComb := by dsimp only [linComb]; fun_prop
  have hdense : DenseRange (fun (q : Fin r → ℚ) (k : Fin r) ↦ (q k : ℝ)) := by
    rw [denseRange_iff_closure_range]
    have heq : Set.range (fun (q : Fin r → ℚ) (k : Fin r) ↦ (q k : ℝ)) =
        Set.univ.pi (fun _ : Fin r ↦ Set.range (Rat.cast : ℚ → ℝ)) := by
      ext a; simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun ⟨q, hq⟩ k ↦ ⟨q k, congrFun hq k⟩,
        fun h ↦ by choose q hq using h; exact ⟨q, funext hq⟩⟩
    rw [heq, closure_pi_set]; simp [Rat.denseRange_cast.closure_range]
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  obtain ⟨q, hq⟩ := hdense.exists_mem_open (Metric.isOpen_ball.preimage hcont)
    ⟨a₀, show dist (linComb a₀) θ' < δ by rw [ha₀, dist_self]; exact hδ_pos⟩
  set w : EuclideanSpace ℝ (Fin d) := linComb fun k ↦ (q k : ℝ)
  have hw_dist : dist w θ' < δ := hq
  have hw_norm : ‖w‖ ≤ 1 := by
    have h1 : ‖w - θ'‖ < 1 - ‖θ'‖ := (dist_eq_norm w θ' ▸ hw_dist).trans_le (min_le_right _ _)
    linarith [norm_sub_norm_le w θ']
  refine ⟨w, ⟨⟨q, rfl⟩, mem_subspaceUnitBall_iff.mpr ⟨hw_norm, F.sum_mem fun k _ ↦
    F.smul_mem _ (b k).2⟩⟩, ?_⟩
  linarith [dist_triangle θ θ' w, (dist_comm θ' w ▸ hw_dist).trans_le (min_le_left _ _)]

/-- On a probability space, an event containing an almost-everywhere set has real probability 1. -/
private lemma probReal_eq_one_of_ae_subset {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {p : α → Prop} {A : Set α} (hae : ∀ᵐ x ∂ν, p x)
    (hsub : {x | p x} ⊆ A) : ν.real A = 1 := by
  have h1 : ν {x | p x} = 1 := le_antisymm prob_le_one <| by
    have hle := measure_union_le (μ := ν) {x | p x} {x | p x}ᶜ
    rw [Set.union_compl_self, measure_univ, show ν {x | p x}ᶜ = 0 by rwa [ae_iff] at hae,
      add_zero] at hle
    exact hle
  rw [measureReal_def, le_antisymm prob_le_one (h1 ▸ measure_mono hsub), ENNReal.toReal_one]

/-- **Single-link uniform Median-of-Means correlation bound** (`main.tex:1185-1260`):
for any fixed direction `z ∈ ℝ^d`, subspace `E ⊆ ℝ^d`, and `1 ≤ n ≤ N` (`m = N / n`,
`hnm : n * (N / n) ≤ N`), under `SatisfiesL4L2Equiv μ κ`, with probability at least
`1 - exp (-(1 / 100) * n)`, simultaneously for all `θ ∈ subspaceUnitBall Eᗮ`,
```
|momFuncEst hnm x (corrFunc z θ) - ⟪z, Σ θ⟫|
  ≤ κ² σ(z) (7 √(‖Σ_{E^⊥}‖_{2→2}) √(n / N) + 2897 √(Tr(Σ_{E^⊥}) / N)).
``` -/
theorem estimate_correlation_fixed_z {d N n : ℕ} [NeZero n] (hnN : n ≤ N)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) :
    1 - Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ θ ∈ subspaceUnitBall Eᗮ,
          |momFuncEst (Nat.mul_div_le N n) x (corrFunc z θ) -
              ⟪z, (TauCeti.covMatrix μ).toEuclideanLin θ⟫| ≤
            κ ^ 2 * marginalStd μ z *
              (7 * Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) *
                  Real.sqrt ((n : ℝ) / (N : ℝ)) +
                2897 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)))} := by
  classical
  have : IsProbabilityMeasure μ := hL4.1
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  set m : ℕ := N / n; have hm : 1 ≤ m := Nat.div_pos hnN (by omega)
  have : NeZero m := ⟨by omega⟩; have hnm : n * m ≤ N := Nat.mul_div_le N n
  have hN_le2 : N ≤ 2 * (n * m) := by
    have h1 : N % n < n := Nat.mod_lt N (by omega)
    have h2 : n * m + N % n = N := Nat.div_add_mod N n
    have h3 : n ≤ n * m := Nat.le_mul_of_pos_right n (by omega)
    omega
  set P_N : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin N ↦ μ
  set R_rhs : ℝ := κ ^ 2 * marginalStd μ z *
    (7 * Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) * Real.sqrt ((n : ℝ) / (N : ℝ)) +
      2897 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)))
  have hR_nn : 0 ≤ R_rhs :=
    mul_nonneg (mul_nonneg (sq_nonneg κ) (marginalStd_nonneg μ z)) (by positivity)
  set G_ev : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ θ ∈ subspaceUnitBall Eᗮ,
      |momFuncEst hnm x (corrFunc z θ) - ⟪z, (TauCeti.covMatrix μ).toEuclideanLin θ⟫| ≤ R_rhs}
  by_cases hz0 : marginalVar μ z = 0
  · have hae_z : ∀ᵐ y ∂μ, ⟪y, z⟫ = 0 := by
      have hint_z : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, z⟫ ^ 2) μ :=
        ((innerSL ℝ z).comp_memLp' hL4.memLp_two).integrable_sq.congr
          (ae_of_all _ fun y ↦ by simp [real_inner_comm])
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_z).mp hz0] with
        y hy
      exact sq_eq_zero_iff.mp hy
    have hae_N : ∀ᵐ x ∂P_N, ∀ k : Fin N, ⟪x k, z⟫ = 0 :=
      ae_all_iff.mpr fun k ↦
        (measurePreserving_eval (fun _ : Fin N ↦ μ) k).quasiMeasurePreserving.ae hae_z
    have hcov0 : ∀ θ, ⟪z, (TauCeti.covMatrix μ).toEuclideanLin θ⟫ = 0 := fun θ ↦ by
      rw [← integral_corrFunc_eq_covMatrix hL4.memLp_two hL4.2.2.1]
      exact integral_eq_zero_of_ae (hae_z.mono fun y hy ↦ by simp [corrFunc_apply, hy])
    have hprob1 : P_N.real G_ev = 1 := probReal_eq_one_of_ae_subset hae_N fun x hx θ _ ↦ by
      rw [hcov0 θ, sub_zero, momFuncEst_def]
      have h0 : (fun (j : Fin n) (i : Fin m) ↦ corrFunc z θ (toBlocks hnm x j i)) = 0 := by
        ext j i; simp only [corrFunc_apply, toBlocks_def, Pi.zero_apply, hx _, zero_mul]
      rw [h0, show medianOfMeans (0 : Fin n → Fin m → ℝ) = 0 from medianOfMeans_const 0, abs_zero]
      exact hR_nn
    change 1 - Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) ≤ P_N.real G_ev
    rw [hprob1]; linarith [Real.exp_pos (-(1 / 100 : ℝ) * (n : ℝ))]
  by_cases htr0 : (projectedCovMatrix μ Eᗮ).trace = 0
  · set P : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix Eᗮ
    have hPsym : P.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (orthProjMatrix_isHermitian Eᗮ)
    have hvar_k : ∀ k : Fin d,
        marginalVar μ (P.toEuclideanLin (EuclideanSpace.single k 1)) = 0 := by
      have hsum0 : ∑ k : Fin d,
          marginalVar μ (P.toEuclideanLin (EuclideanSpace.single k 1)) = 0 := by
        rw [sum_marginalVar_orthProj_single_eq_trace hL4.memLp_two hL4.2.2.1 Eᗮ, htr0]
      exact fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        marginalVar_nonneg μ _).mp hsum0 k (Finset.mem_univ k)
    have hae_P : ∀ᵐ y ∂μ, P.toEuclideanLin y = 0 := by
      have hae_k : ∀ k : Fin d, ∀ᵐ y ∂μ, ⟪y, P.toEuclideanLin (EuclideanSpace.single k 1)⟫ = 0 :=
        fun k ↦ by
          set v_k : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin (EuclideanSpace.single k 1)
          have hint_k : Integrable (fun y ↦ ⟪y, v_k⟫ ^ 2) μ :=
            ((innerSL ℝ v_k).comp_memLp' hL4.memLp_two).integrable_sq.congr
              (ae_of_all _ fun y ↦ by simp [real_inner_comm])
          filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_k).mp
            (hvar_k k)] with y hy
          exact sq_eq_zero_iff.mp hy
      filter_upwards [ae_all_iff.mpr hae_k] with y hy; ext k
      have h1 : (P.toEuclideanLin y) k = ⟪y, P.toEuclideanLin (EuclideanSpace.single k 1)⟫ := by
        have h2 : (P.toEuclideanLin y) k =
            ⟪EuclideanSpace.single k (1 : ℝ), P.toEuclideanLin y⟫ := by
          simp [EuclideanSpace.inner_single_left]
        rw [h2, ← hPsym, real_inner_comm]
      rw [h1, hy k]; rfl
    have hae_N : ∀ᵐ x ∂P_N, ∀ k : Fin N, P.toEuclideanLin (x k) = 0 :=
      ae_all_iff.mpr fun k ↦
        (measurePreserving_eval (fun _ : Fin N ↦ μ) k).quasiMeasurePreserving.ae hae_P
    have hcov0 : ∀ θ ∈ Eᗮ, ⟪z, (TauCeti.covMatrix μ).toEuclideanLin θ⟫ = 0 := fun θ hθ ↦ by
      rw [← integral_corrFunc_eq_covMatrix hL4.memLp_two hL4.2.2.1]
      have hPθ : P.toEuclideanLin θ = θ := by
        dsimp only [P]; rw [orthProjMatrix_toEuclideanLin]
        exact Submodule.starProjection_mem_subspace_eq_self ⟨θ, hθ⟩
      refine integral_eq_zero_of_ae (hae_P.mono fun y hy ↦ ?_)
      change ⟪y, z⟫ * ⟪y, θ⟫ = 0
      rw [← hPθ, ← hPsym, hy, inner_zero_left, mul_zero]
    have hprob1 : P_N.real G_ev = 1 := probReal_eq_one_of_ae_subset hae_N fun x hx θ hθ ↦ by
      have hθE : θ ∈ Eᗮ := (mem_subspaceUnitBall_iff.mp hθ).2
      have hPθ : P.toEuclideanLin θ = θ := by
        dsimp only [P]; rw [orthProjMatrix_toEuclideanLin]
        exact Submodule.starProjection_mem_subspace_eq_self ⟨θ, hθE⟩
      rw [hcov0 θ hθE, sub_zero, momFuncEst_def]
      have h0 : (fun (j : Fin n) (i : Fin m) ↦ corrFunc z θ (toBlocks hnm x j i)) = 0 := by
        ext j i; simp only [corrFunc_apply, toBlocks_def, Pi.zero_apply]
        rw [← hPθ, ← hPsym, hx, inner_zero_left, mul_zero]
      rw [h0, show medianOfMeans (0 : Fin n → Fin m → ℝ) = 0 from medianOfMeans_const 0, abs_zero]
      exact hR_nn
    change 1 - Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) ≤ P_N.real G_ev
    rw [hprob1]; linarith [Real.exp_pos (-(1 / 100 : ℝ) * (n : ℝ))]
  have hz_pos : 0 < marginalVar μ z := lt_of_le_of_ne (marginalVar_nonneg μ z) (Ne.symm hz0)
  have htr_pos : 0 < (projectedCovMatrix μ Eᗮ).trace :=
    lt_of_le_of_ne (projectedCovMatrix_trace_nonneg μ hL4.memLp_two Eᗮ) (Ne.symm htr0)
  have hκ_ge1 : 1 ≤ κ := one_le_of_satisfiesL4L2Equiv hL4 hz_pos
  have hσz_pos : 0 < marginalStd μ z := Real.sqrt_pos.mpr hz_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := exists_countable_dense_subspaceUnitBall Eᗮ
  let ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ) := corrFunc z '' D
  set ε : ℝ := Real.sqrt (14700 * (projectedCovMatrix μ Eᗮ).trace / (n : ℝ))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨𝒩θ, h𝒩θ_sub, h𝒩θ_cov, h𝒩θ_log⟩ :=
    sudakov_l2_net_subspaceUnitBall hL4.memLp_two hL4.2.2.1 Eᗮ hD_sub hε_pos
  set η₀ : ℝ := Real.sqrt 20 * κ ^ 2 * marginalStd μ z *
    Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) / Real.sqrt (m : ℝ)
  set η₁ : ℝ := κ ^ 2 * marginalStd μ z * ε
  set η₂ : ℝ := 2048 * κ ^ 2 * marginalStd μ z *
    Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / ((n : ℝ) * (m : ℝ)))
  have hη₁_nn : 0 ≤ η₁ := by positivity
  have hη₂_pos : 0 < η₂ := by positivity
  have hη_rel : 16 * η₁ / Real.sqrt (m : ℝ) ≤ η₂ := by
    have hεm : ε / Real.sqrt (m : ℝ) =
        Real.sqrt 14700 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / ((n : ℝ) * (m : ℝ))) := by
      dsimp only [ε]
      rw [← Real.sqrt_div (by positivity), div_div, mul_div_assoc, Real.sqrt_mul (by norm_num)]
    have h16 : 16 * Real.sqrt 14700 ≤ 2048 := by
      have hsq : Real.sqrt 14700 ≤ 128 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hrew : 16 * η₁ / Real.sqrt (m : ℝ) =
        (16 * Real.sqrt 14700) * (κ ^ 2 * marginalStd μ z *
          Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / ((n : ℝ) * (m : ℝ)))) := by
      dsimp only [η₁]; rw [mul_div_assoc, mul_div_assoc, hεm]; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h16 (by positivity)).trans_eq (by dsimp only [η₂]; ring)
  let 𝒩 : Finset (EuclideanSpace ℝ (Fin d) → ℝ) := 𝒩θ.image (corrFunc z)
  have h𝒩_sub : (𝒩 : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ ℱ := by
    rintro _ h; obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp h; exact ⟨θ, h𝒩θ_sub hθ, rfl⟩
  have h𝒩_cover : ∀ f ∈ ℱ, ∃ g ∈ 𝒩, ∫ a, (f a - g a) ^ 2 ∂μ ≤ η₁ ^ 2 := by
    rintro _ ⟨θ, hθ, rfl⟩; obtain ⟨θ', hθ', hdist⟩ := h𝒩θ_cov θ hθ
    refine ⟨corrFunc z θ', Finset.mem_image_of_mem _ hθ', ?_⟩
    exact (integral_sq_sub_corrFunc_le hL4 z θ θ').trans (pow_le_pow_left₀
      (mul_nonneg (by positivity) (marginalStd_nonneg μ _))
      (mul_le_mul_of_nonneg_left hdist (by positivity)) 2)
  have h𝒩_card : Real.log (𝒩.card : ℝ) ≤
      (1 / 100 : ℝ) * (n : ℝ) * Real.log (Real.exp 1 / (1 / 20 : ℝ)) := by
    have hlog_ge3 : (3 : ℝ) ≤ Real.log (Real.exp 1 / (1 / 20 : ℝ)) := by
      rw [show Real.exp 1 / (1 / 20 : ℝ) = Real.exp 1 * 20 by ring,
        Real.log_mul (Real.exp_ne_zero 1) (by norm_num), Real.log_exp]
      have h20 : (Real.exp 1) ^ 2 ≤ (20 : ℝ) := by
        have := Real.exp_one_lt_d9; nlinarith [Real.exp_pos 1]
      have hlog20 : (2 : ℝ) ≤ Real.log 20 := by
        calc (2 : ℝ) = Real.log ((Real.exp 1) ^ 2) := by rw [Real.log_pow, Real.log_exp]; norm_num
          _ ≤ Real.log 20 := Real.log_le_log (by positivity) h20
      linarith
    have hε_sq : ε ^ 2 = 14700 * (projectedCovMatrix μ Eᗮ).trace / (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hcard_le : Real.log (𝒩.card : ℝ) ≤ Real.log (𝒩θ.card : ℝ) := by
      rcases 𝒩.eq_empty_or_nonempty with h0 | hne
      · simp only [h0, Finset.card_empty, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (Nat.cast_pos.mpr hne.card_pos)
          (by exact_mod_cast Finset.card_image_le)
    calc Real.log (𝒩.card : ℝ) ≤ Real.log (𝒩θ.card : ℝ) := hcard_le
      _ ≤ 441 * (projectedCovMatrix μ Eᗮ).trace / ε ^ 2 := h𝒩θ_log
      _ = (3 / 100 : ℝ) * (n : ℝ) := by rw [hε_sq]; field_simp [htr_pos.ne', hn_pos.ne']; ring
      _ ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.log (Real.exp 1 / (1 / 20 : ℝ)) := by nlinarith
  have humom := uniform_median_of_means_of_finset_rademacher (ℱ := ℱ) μ hm hnm (hD_count.image _)
    (fun f hf ↦ by obtain ⟨θ, _, rfl⟩ := hf; exact measurable_corrFunc z θ)
    (fun f hf ↦ by obtain ⟨θ, _, rfl⟩ := hf; exact memLp_two_corrFunc hL4.2.1 z θ)
    hη₁_nn hη₂_pos (by norm_num : (0 : ℝ) < 1 / 20) le_rfl hη_rel
    (fun f hf ↦ by obtain ⟨θ, hθ, rfl⟩ := hf; exact block_corr_chebyshev_le hm hL4 Eᗮ z (hD_sub hθ))
    h𝒩_sub h𝒩_cover h𝒩_card
    (fun T hT_sub ↦ by
      have hrad :=
        rademacher_finset_centeredDiff_corr_le (ι := Fin n × Fin m) hL4 Eᗮ hD_sub z hT_sub
      have hcard_eq : (Fintype.card (Fin n × Fin m) : ℝ) = (n : ℝ) * (m : ℝ) := by
        simp [Fintype.card_prod, Fintype.card_fin]
      rw [hcard_eq] at hrad; exact hrad.trans_eq (by dsimp only [η₂]; ring))
  have hsum_le : η₀ + η₂ ≤ R_rhs := by
    have hN2r : (N : ℝ) ≤ 2 * ((n : ℝ) * (m : ℝ)) := by exact_mod_cast hN_le2
    have hη0_le : η₀ ≤ κ ^ 2 * marginalStd μ z *
        (7 * Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) * Real.sqrt ((n : ℝ) / (N : ℝ))) := by
      have hrat : Real.sqrt 20 / Real.sqrt (m : ℝ) ≤ 7 * Real.sqrt ((n : ℝ) / (N : ℝ)) := by
        have hsq : (Real.sqrt 20 / Real.sqrt (m : ℝ)) ^ 2 ≤
            (7 * Real.sqrt ((n : ℝ) / (N : ℝ))) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hm_pos.le,
            Real.sq_sqrt (by positivity), div_le_iff₀ hm_pos]
          have h2 : 20 ≤ 49 * (n : ℝ) * (m : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr (by nlinarith)
          linarith [show (7 : ℝ) ^ 2 * ((n : ℝ) / (N : ℝ)) * (m : ℝ) =
            49 * (n : ℝ) * (m : ℝ) / (N : ℝ) by ring]
        nlinarith [sq_nonneg (Real.sqrt 20 / Real.sqrt (m : ℝ) - 7 * Real.sqrt ((n : ℝ) / (N : ℝ))),
          div_nonneg (Real.sqrt_nonneg 20) (Real.sqrt_nonneg (m : ℝ)),
          mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (Real.sqrt_nonneg ((n : ℝ) / (N : ℝ)))]
      calc η₀ = (Real.sqrt 20 / Real.sqrt (m : ℝ)) *
              (κ ^ 2 * marginalStd μ z * Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ))) := by
            dsimp only [η₀]; ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right hrat (by positivity :
              0 ≤ κ ^ 2 * marginalStd μ z * Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)))
            linarith
    have hη2_le : η₂ ≤ κ ^ 2 * marginalStd μ z *
        (2897 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ))) := by
      have hrat : 2048 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / ((n : ℝ) * (m : ℝ))) ≤
          2897 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)) := by
        have hsq : (2048 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / ((n : ℝ) * (m : ℝ)))) ^ 2 ≤
            (2897 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hnm_inv : ((n : ℝ) * (m : ℝ))⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            calc (1 : ℝ) = (N : ℝ) * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN_pos.ne').symm
              _ ≤ (2 * ((n : ℝ) * (m : ℝ))) * (N : ℝ)⁻¹ := by gcongr
              _ = 2 * (N : ℝ)⁻¹ * ((n : ℝ) * (m : ℝ)) := by ring
          have hinv : (N : ℝ)⁻¹ * 2048 ^ 2 * 2 ≤ (N : ℝ)⁻¹ * 2897 ^ 2 := by
            have : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos; nlinarith
          calc 2048 ^ 2 * ((projectedCovMatrix μ Eᗮ).trace / ((n : ℝ) * (m : ℝ)))
              = (projectedCovMatrix μ Eᗮ).trace * (2048 ^ 2 * ((n : ℝ) * (m : ℝ))⁻¹) := by
                  rw [div_eq_mul_inv]; ring
            _ ≤ (projectedCovMatrix μ Eᗮ).trace * (2048 ^ 2 * (2 * (N : ℝ)⁻¹)) := by gcongr
            _ = (projectedCovMatrix μ Eᗮ).trace * ((N : ℝ)⁻¹ * 2048 ^ 2 * 2) := by ring
            _ ≤ (projectedCovMatrix μ Eᗮ).trace * ((N : ℝ)⁻¹ * 2897 ^ 2) := by gcongr
            _ = 2897 ^ 2 * ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)) := by
                  rw [div_eq_mul_inv]; ring
        have ha : 0 ≤ 2048 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / ((n : ℝ) * (m : ℝ))) :=
          by positivity
        have hb : 0 ≤ 2897 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)) := by positivity
        nlinarith [sq_nonneg (2048 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace /
            ((n : ℝ) * (m : ℝ))) - 2897 * Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)))]
      exact (mul_le_mul_of_nonneg_left hrat (by positivity)).trans_eq' (by dsimp only [η₂]; ring)
    dsimp only [R_rhs]; linarith
  have hsub : {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ f ∈ ℱ,
        |momFuncEst hnm x f - ∫ a, f a ∂μ| ≤ η₀ + η₂} ⊆
      {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ θ ∈ subspaceUnitBall Eᗮ,
        |momFuncEst hnm x (corrFunc z θ) - ⟪z, (TauCeti.covMatrix μ).toEuclideanLin θ⟫| ≤
          R_rhs} := fun x hx θ hθ ↦ by
    let Φ (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
      |momFuncEst hnm x (corrFunc z v) - ⟪z, (TauCeti.covMatrix μ).toEuclideanLin v⟫|
    have hcont_mom :
        Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ momFuncEst hnm x (corrFunc z v) := by
      let C : ℝ := ∑ k : Fin N, |⟪x k, z⟫| * ‖x k‖
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ by positivity
      refine Metric.continuous_iff.mpr fun v₀ ε' hε' ↦ ⟨ε' / (C + 1), by positivity, fun v hv ↦ ?_⟩
      rw [Real.dist_eq, momFuncEst_def, momFuncEst_def]
      have hdiff : ∀ j i, |corrFunc z v (toBlocks hnm x j i) -
          corrFunc z v₀ (toBlocks hnm x j i)| ≤ C * dist v v₀ := fun j i ↦ by
        set y : EuclideanSpace ℝ (Fin d) := x (blockIndex hnm j i)
        have hy : |corrFunc z v y - corrFunc z v₀ y| ≤ (|⟪y, z⟫| * ‖y‖) * dist v v₀ := by
          rw [corrFunc_apply, corrFunc_apply, ← mul_sub, ← inner_sub_right, abs_mul, dist_eq_norm]
          calc |⟪y, z⟫| * |⟪y, v - v₀⟫|
              ≤ |⟪y, z⟫| * (‖y‖ * ‖v - v₀‖) := by gcongr; exact abs_real_inner_le_norm _ _
            _ = _ := by ring
        have hleC : |⟪y, z⟫| * ‖y‖ ≤ C :=
          Finset.single_le_sum (f := fun k : Fin N ↦ |⟪x k, z⟫| * ‖x k‖)
            (fun k _ ↦ by positivity) (Finset.mem_univ (blockIndex hnm j i))
        exact hy.trans (mul_le_mul_of_nonneg_right hleC dist_nonneg)
      calc |medianOfMeans (fun j i ↦ corrFunc z v (toBlocks hnm x j i)) -
              medianOfMeans (fun j i ↦ corrFunc z v₀ (toBlocks hnm x j i))|
          ≤ C * dist v v₀ := abs_medianOfMeans_sub_le _ _ hdiff
        _ ≤ C * (ε' / (C + 1)) := mul_le_mul_of_nonneg_left hv.le hC_nn
        _ < (C + 1) * (ε' / (C + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε' := mul_div_cancel₀ ε' (by positivity)
    have hcont_Φ : Continuous Φ :=
      (hcont_mom.sub (continuous_const.inner
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix μ)).continuous)).abs
    have hD_in : D ⊆ {v : EuclideanSpace ℝ (Fin d) | Φ v ≤ R_rhs} := fun v hv ↦ by
      have h1 := hx (corrFunc z v) ⟨v, hv, rfl⟩
      rw [integral_corrFunc_eq_covMatrix hL4.memLp_two hL4.2.2.1] at h1; exact h1.trans hsum_le
    exact (isClosed_le hcont_Φ continuous_const).closure_subset_iff.mpr hD_in (hD_dense hθ)
  exact humom.trans (measureReal_mono hsub (measure_ne_top P_N _))

end SingleLink

end Papers.arxiv_2402_08288
