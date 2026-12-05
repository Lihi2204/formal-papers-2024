module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Papers.arxiv_2411_17084.Potential
public import Papers.arxiv_2411_17084.Preliminaries
public import Papers.arxiv_2411_17084.RWMKernel
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Adaptive Random-Walk Metropolis: Total-Variation Lipschitzness and Local Minorization

This module proves the two quantitative kernel regularity bounds required for adaptive RWM
convergence in Section 6 of Austin Brown and Jeffrey S. Rosenthal, *Upper and lower bounds on
the subgeometric convergence of adaptive Markov chain Monte Carlo* (`arXiv:2411.17084`), under
standard Lean axioms:

1. Uniform Frobenius total-variation Lipschitzness of the RWM transition kernel
   `‖P_{γ'}(x, ·) - P_γ(x, ·)‖_TV ≤ (d / λ_min) ‖γ' - γ‖_F` (`probTVDist_rwmKernel_le`).
2. Simultaneous local Doeblin minorization on closed balls
   (`isSmallSetDoeblinMinorized_rwmKernel_closedBall`).

## Main declarations

* `Papers.arxiv_2411_17084.gaussianPDF_sub_abs_integral_le`: L¹ sensitivity bound
  `∫ |f_{γ'}(y) - f_γ(y)| dy ≤ (d / λ_min) ‖γ' - γ‖_F` for centered Gaussian densities.
* `Papers.arxiv_2411_17084.probTVDist_rwmKernel_le`: uniform Frobenius TV-Lipschitz bound for
  `rwmKernel U hU`.
* `Papers.arxiv_2411_17084.isSmallSetDoeblinMinorized_rwmKernel_closedBall`: simultaneous Doeblin
  minorization on bounded sets by normalized Lebesgue measure on `closedBall 0 (max R 1)`.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 6 (lines 1344–1377).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2411_17084

/-! ### 1. Matrix Inverse Quadratic Bound and Gaussian Moment Identities -/

section GaussianSensHelpers

private lemma CovParam.inv_quad_le {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ : CovParam d lamMin lamMax) (v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ γ.1⁻¹ *ᵥ v.ofLp ≤ lamMin⁻¹ * ‖v‖ ^ 2 := by
  have heig_pos : ∀ i : Fin d, 0 < γ.isHermitian.eigenvalues i := fun i ↦
    lt_of_lt_of_le hmin (γ.eigenvalues_mem_Icc i).1
  have hspec := γ.isHermitian.spectral_theorem
  let U := (γ.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let w : Fin d → ℝ := Uᵀ *ᵥ v.ofLp
  have hU1 : Uᵀ * U = 1 := by
    have := γ.isHermitian.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using this
  have hU2 : U * Uᵀ = 1 := by
    have := γ.isHermitian.eigenvectorUnitary.2.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using this
  have hinv_eq : γ.1⁻¹ = U * Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
    have hmul :
        (U * Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * Uᵀ) * γ.1 = 1 := by
      conv_lhs =>
        rhs
        rw [hspec]
      change (U * Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * Uᵀ) *
          (U * Matrix.diagonal (RCLike.ofReal ∘ γ.isHermitian.eigenvalues) * Uᵀ) = 1
      calc
        (U * Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * Uᵀ) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ γ.isHermitian.eigenvalues) * Uᵀ)
          = U * Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * (Uᵀ * U) *
              Matrix.diagonal (RCLike.ofReal ∘ γ.isHermitian.eigenvalues) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * ((Matrix.diagonal fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) *
              Matrix.diagonal (RCLike.ofReal ∘ γ.isHermitian.eigenvalues)) * Uᵀ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; simp [(heig_pos i).ne']
            · simp [hij]
        _ = 1 := by rw [Matrix.mul_one, hU2]
    exact Matrix.inv_eq_left_inv hmul
  have hw_sq : w ⬝ᵥ w = ‖v‖ ^ 2 := by
    have hv2 : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    calc
      w ⬝ᵥ w = (v.ofLp ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v.ofLp) := by
          simp only [w, Matrix.mulVec_transpose]
      _ = v.ofLp ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ v.ofLp)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = v.ofLp ⬝ᵥ ((U * Uᵀ) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = v.ofLp ⬝ᵥ v.ofLp := by rw [hU2, Matrix.one_mulVec]
      _ = ‖v‖ ^ 2 := hv2
  calc
    v.ofLp ⬝ᵥ γ.1⁻¹ *ᵥ v.ofLp
      = v.ofLp ⬝ᵥ (U * Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * Uᵀ) *ᵥ
          v.ofLp := by rw [hinv_eq]
    _ = v.ofLp ⬝ᵥ U *ᵥ (Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) *ᵥ w) := by
          simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = w ⬝ᵥ Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) *ᵥ w := by
          rw [Matrix.dotProduct_mulVec]
          congr 1
          exact (Matrix.mulVec_transpose U v.ofLp).symm
    _ = ∑ i : Fin d, (γ.isHermitian.eigenvalues i)⁻¹ * (w i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal, sq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ ≤ ∑ i : Fin d, lamMin⁻¹ * (w i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (inv_le_inv₀ (heig_pos i) hmin).mpr (γ.eigenvalues_mem_Icc i).1
    _ = lamMin⁻¹ * (w ⬝ᵥ w) := by
          rw [← Finset.mul_sum]; simp [dotProduct, sq]
    _ = lamMin⁻¹ * ‖v‖ ^ 2 := by rw [hw_sq]

private lemma abs_trace_mul_le_frobenius {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    open scoped Matrix.Norms.Frobenius in |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  open scoped Matrix.Norms.Frobenius in
  have htr : (A * B).trace = ∑ p : Fin d × Fin d, A p.1 p.2 * B p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p ↦ |A p.1 p.2|) (fun p ↦ |B p.2 p.1|)
  have h1 : |(A * B).trace| ≤ ∑ p : Fin d × Fin d, |A p.1 p.2| * |B p.2 p.1| := by
    rw [htr]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ abs_mul _ _)
  have hA : Real.sqrt (∑ p : Fin d × Fin d, |A p.1 p.2| ^ 2) = ‖A‖ := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs]
  have hB : Real.sqrt (∑ p : Fin d × Fin d, |B p.2 p.1| ^ 2) = ‖B‖ := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs]
  calc
    |(A * B).trace| ≤ ∑ p : Fin d × Fin d, |A p.1 p.2| * |B p.2 p.1| := h1
    _ ≤ Real.sqrt (∑ p : Fin d × Fin d, |A p.1 p.2| ^ 2) *
          Real.sqrt (∑ p : Fin d × Fin d, |B p.2 p.1| ^ 2) := hcs
    _ = ‖A‖ * ‖B‖ := by rw [hA, hB]

private lemma abs_quad_form_le_frobenius {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    open scoped Matrix.Norms.Frobenius in |z ⬝ᵥ Δ *ᵥ z| ≤ ‖Δ‖ * ∑ i : Fin d, z i ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hquad : z ⬝ᵥ Δ *ᵥ z = ∑ p : Fin d × Fin d, Δ p.1 p.2 * (z p.1 * z p.2) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h1 : |z ⬝ᵥ Δ *ᵥ z| ≤ ∑ p : Fin d × Fin d, |Δ p.1 p.2| * |z p.1 * z p.2| := by
    rw [hquad]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ abs_mul _ _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p ↦ |Δ p.1 p.2|) (fun p ↦ |z p.1 * z p.2|)
  have hΔ : Real.sqrt (∑ p : Fin d × Fin d, |Δ p.1 p.2| ^ 2) = ‖Δ‖ := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs]
  have hz : Real.sqrt (∑ p : Fin d × Fin d, |z p.1 * z p.2| ^ 2) = ∑ i : Fin d, z i ^ 2 := by
    have hsum : ∑ p : Fin d × Fin d, |z p.1 * z p.2| ^ 2 = (∑ i : Fin d, z i ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sq_abs, mul_pow]
    rw [hsum, Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    |z ⬝ᵥ Δ *ᵥ z| ≤ ∑ p : Fin d × Fin d, |Δ p.1 p.2| * |z p.1 * z p.2| := h1
    _ ≤ Real.sqrt (∑ p : Fin d × Fin d, |Δ p.1 p.2| ^ 2) *
          Real.sqrt (∑ p : Fin d × Fin d, |z p.1 * z p.2| ^ 2) := hcs
    _ = ‖Δ‖ * ∑ i : Fin d, z i ^ 2 := by rw [hΔ, hz]

private lemma integral_sq_mulVec_inv_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, ((S⁻¹ *ᵥ y.ofLp) i) ^ 2) (multivariateGaussian 0 S) ∧
      ∫ y : EuclideanSpace ℝ (Fin d),
          ∑ i : Fin d, ((S⁻¹ *ᵥ y.ofLp) i) ^ 2 ∂multivariateGaussian 0 S = (S⁻¹).trace := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ :=
    IsGaussian.memLp_two_id
  have hid_int : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ :=
    hmem.integrable one_le_two
  have hmean0 : ∫ y : EuclideanSpace ℝ (Fin d), y ∂μ = 0 :=
    ProbabilityTheory.integral_id_multivariateGaussian
  have hcoord_sq_int (i : Fin d) :
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ((S⁻¹ *ᵥ y.ofLp) i) ^ 2) μ := by
    let φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹)
    have hφ_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ((S⁻¹ *ᵥ y.ofLp) i)) = φ := by
      ext y; simp [φ, Matrix.toEuclideanCLM_apply]
    have hmem_φ : MemLp φ 2 μ := φ.comp_memLp' hmem
    have hsq : Integrable (fun y ↦ φ y * φ y) μ := hmem_φ.integrable_mul hmem_φ
    refine hsq.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy := congrFun hφ_eq y
    dsimp only at hy ⊢
    rw [hy, sq]
  have hcoord_sq_eval (i : Fin d) :
      ∫ y : EuclideanSpace ℝ (Fin d), ((S⁻¹ *ᵥ y.ofLp) i) ^ 2 ∂μ = S⁻¹ i i := by
    let e : EuclideanSpace ℝ (Fin d) := PiLp.single 2 i (1 : ℝ)
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (innerSL ℝ e).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹)
    have hL_eq : ∀ y : EuclideanSpace ℝ (Fin d),
        L y = ⟪e, S⁻¹.toEuclideanLin y⟫_ℝ := fun y ↦ by
      simp [L, Matrix.toEuclideanCLM_apply]
    have hL_val : ∀ y : EuclideanSpace ℝ (Fin d),
        L y = (S⁻¹ *ᵥ y.ofLp) i := fun y ↦ by
      rw [hL_eq]
      have happly : (S⁻¹.toEuclideanLin y).ofLp = S⁻¹ *ᵥ y.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ y
      rw [PiLp.inner_apply, happly]
      simp [e, PiLp.single_apply]
    have hmeanL : ∫ y : EuclideanSpace ℝ (Fin d), L y ∂μ = 0 := by
      have h := L.integral_comp_comm hid_int
      simpa [hmean0] using h
    have hm1 : ∫ z : EuclideanSpace ℝ (Fin d), ⟪e, S⁻¹.toEuclideanLin z⟫_ℝ ∂μ = 0 := by
      simp_rw [← hL_eq]
      exact hmeanL
    have hcov := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) hS.posSemidef S⁻¹ S⁻¹ e e
    have hcov_eq :
        cov[fun z ↦ ⟪e, S⁻¹.toEuclideanLin z⟫_ℝ, fun z ↦ ⟪e, S⁻¹.toEuclideanLin z⟫_ℝ; μ] =
          ∫ y : EuclideanSpace ℝ (Fin d), ((S⁻¹ *ᵥ y.ofLp) i) ^ 2 ∂μ := by
      rw [ProbabilityTheory.covariance]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [hm1, sub_zero, ← hL_eq y, hL_val y, sq]
    have hrhs : e.ofLp ⬝ᵥ (S⁻¹ * S * (S⁻¹)ᵀ).mulVec e.ofLp = S⁻¹ i i := by
      have hsym : (S⁻¹)ᵀ = S⁻¹ := (hS.isHermitian.inv).eq
      have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit
      rw [hinv, Matrix.one_mul, hsym]
      simp [e, dotProduct, Matrix.mulVec, PiLp.single_apply]
    rw [← hcov_eq, hcov, hrhs]
  refine ⟨integrable_finsetSum _ fun i _ ↦ hcoord_sq_int i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hcoord_sq_int i]
  simp_rw [hcoord_sq_eval]
  rfl

end GaussianSensHelpers

/-! ### 2. Segment Calculus and Gaussian Density Sensitivity Bound -/

section GaussianDensitySensitivity

private lemma hasDerivAt_det_segment {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hMt : ((1 - t) • A + t • B).PosDef) :
    HasDerivAt (fun s : ℝ ↦ ((1 - s) • A + s • B).det)
      (((1 - t) • A + t • B).det * (((1 - t) • A + t • B)⁻¹ * (B - A)).trace) t := by
  open scoped Matrix.Norms.Operator in
  have hline : HasDerivAt (fun s : ℝ ↦ (1 - s) • A + s • B) (B - A) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ A + s • (B - A)) (B - A) t :=
      (((hasDerivAt_id t).smul_const (B - A)).const_add A).congr_deriv (one_smul ℝ (B - A))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    ext i j
    simp [Matrix.sub_apply]
    ring
  have hunit : IsUnit ((1 - t) • A + t • B).det := hMt.det_pos.ne'.isUnit
  have hd := (Matrix.hasFDerivAt_det hunit).comp_hasDerivAt t hline
  refine hd.congr_deriv ?_
  simp only [smul_apply, smul_eq_mul]
  rfl

private lemma hasDerivAt_inv_segment_apply {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hMt : ((1 - t) • A + t • B).PosDef) (i j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ ((1 - s) • A + s • B)⁻¹ i j)
      (-(((1 - t) • A + t • B)⁻¹ * (B - A) * ((1 - t) • A + t • B)⁻¹) i j) t := by
  open scoped Matrix.Norms.Frobenius in
  have hline : HasDerivAt (fun s : ℝ ↦ (1 - s) • A + s • B) (B - A) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ A + s • (B - A)) (B - A) t :=
      (((hasDerivAt_id t).smul_const (B - A)).const_add A).congr_deriv (one_smul ℝ (B - A))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    ext i' j'
    simp [Matrix.sub_apply]
    ring
  obtain ⟨u, hu⟩ := hMt.isUnit
  let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply_apply i j }
  have hi_ring := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hline hu
  have hi_ev := ev.hasFDerivAt.comp_hasDerivAt t hi_ring
  have hcont_line : Continuous (fun s : ℝ ↦ (1 - s) • A + s • B) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hev_det : ∀ᶠ s in 𝓝 t, IsUnit (((1 - s) • A + s • B).det) := by
    have hc : Continuous (fun s : ℝ ↦ ((1 - s) • A + s • B).det) :=
      continuous_id.matrix_det.comp hcont_line
    exact (hc.continuousAt.eventually_ne hMt.det_pos.ne').mono fun _ hs ↦ hs.isUnit
  refine (hi_ev.congr_of_eventuallyEq (hev_det.mono fun s hs ↦ ?_)).congr_deriv ?_
  · dsimp only [ev, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Function.comp_apply]
    rw [Matrix.nonsing_inv_eq_ringInverse]
    rfl
  · simp [ev, hu, Matrix.nonsing_inv_eq_ringInverse, ContinuousLinearMap.mulLeftRight_apply]; rfl

private lemma hasDerivAt_gaussianPDFReal_segment {d : ℕ} {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (γ γ' : CovParam d lamMin lamMax)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ (1 - s) • γ.1 + s • γ'.1
    let Δ : Matrix (Fin d) (Fin d) ℝ := γ'.1 - γ.1
    let f : ℝ → ℝ := fun s ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 (M s) y
    HasDerivAt f
      ((1 / 2 : ℝ) * f t *
        (y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp - ((M t)⁻¹ * Δ).trace)) t := by
  intro M Δ f
  have hMt_mem : M t ∈ covParamSet d lamMin lamMax :=
    convex_covParamSet d lamMin lamMax γ.2 γ'.2 (by linarith [ht.2]) ht.1 (by ring)
  have hMt : (M t).PosDef := CovParam.posDef hmin ⟨M t, hMt_mem⟩
  have hdet_pos : 0 < (M t).det := hMt.det_pos
  have hdet_deriv := hasDerivAt_det_segment hMt
  have hpow_deriv : HasDerivAt (fun s : ℝ ↦ ((M s).det) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * ((M t).det) ^ (-(1 / 2 : ℝ) - 1) *
        ((M t).det * ((M t)⁻¹ * Δ).trace)) t :=
    (HasDerivAt.rpow_const hdet_deriv (Or.inl hdet_pos.ne')).congr_deriv (by ring)
  have hpow_simpl : (-(1 / 2 : ℝ)) * ((M t).det) ^ (-(1 / 2 : ℝ) - 1) *
      ((M t).det * ((M t)⁻¹ * Δ).trace) =
      -(1 / 2 : ℝ) * ((M t).det) ^ (-(1 / 2 : ℝ)) * ((M t)⁻¹ * Δ).trace := by
    have hmul : ((M t).det) ^ (-(1 / 2 : ℝ) - 1) * (M t).det = ((M t).det) ^ (-(1 / 2 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one (M t).det]
      rw [← Real.rpow_add hdet_pos]
      ring_nf
    calc
      -(1 / 2 : ℝ) * ((M t).det) ^ (-(1 / 2 : ℝ) - 1) * ((M t).det * ((M t)⁻¹ * Δ).trace)
        = -(1 / 2 : ℝ) * (((M t).det) ^ (-(1 / 2 : ℝ) - 1) * (M t).det) *
            ((M t)⁻¹ * Δ).trace := by ring
      _ = -(1 / 2 : ℝ) * ((M t).det) ^ (-(1 / 2 : ℝ)) * ((M t)⁻¹ * Δ).trace := by rw [hmul]
  have hquad_deriv : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (M s)⁻¹ *ᵥ y.ofLp))
      ((1 / 2 : ℝ) * (y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp)) t := by
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, y.ofLp i * ((M s)⁻¹ i j * y.ofLp j))
        (∑ i : Fin d, ∑ j : Fin d,
          y.ofLp i * (-(((M t)⁻¹ * Δ * (M t)⁻¹) i j) * y.ofLp j)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hasDerivAt_inv_segment_apply hMt i j).mul_const (y.ofLp j)).const_mul (y.ofLp i)
    have hsum_eq :
        (fun s : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, y.ofLp i * ((M s)⁻¹ i j * y.ofLp j)) =
          fun s ↦ y.ofLp ⬝ᵥ (M s)⁻¹ *ᵥ y.ofLp := by
      ext s
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hderiv_eq :
        (∑ i : Fin d, ∑ j : Fin d,
            y.ofLp i * (-(((M t)⁻¹ * Δ * (M t)⁻¹) i j) * y.ofLp j)) =
          -(y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_eq, hderiv_eq] at hsum
    exact (hsum.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have hexp_deriv := hquad_deriv.exp
  have hprod := hpow_deriv.mul hexp_deriv
  have hc_deriv := hprod.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))
  have hf_congr : ∀ s : ℝ,
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (((M s).det) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (M s)⁻¹ *ᵥ y.ofLp))) = f s := by
    intro s
    have happly : ((M s)⁻¹.toEuclideanLin y).ofLp = (M s)⁻¹ *ᵥ y.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) (M s)⁻¹ y
    simp only [f, TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, happly, dotProduct, mul_comm]
    have hq : -(1 / 2 : ℝ) * ∑ x : Fin d, ((M s)⁻¹ *ᵥ y.ofLp) x * y.ofLp x =
        (-∑ x : Fin d, ((M s)⁻¹ *ᵥ y.ofLp) x * y.ofLp x) / 2 := by ring
    have hdet_eq : ((M s).det) ^ (-(1 / 2 : ℝ)) = ((M s).det) ^ (-(1 : ℝ) / 2) := by ring_nf
    have hcard : (-(Fintype.card (Fin d) : ℝ) / 2) = -(d : ℝ) / 2 := by simp
    rw [hq, hdet_eq, hcard]
    ring
  refine (hc_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    (hf_congr s).symm)).congr_deriv ?_
  rw [hpow_simpl, ← hf_congr t]
  ring

private lemma measurable_matrix_inv {d : ℕ} :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹) := by
  have heq : (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹) =
      fun A ↦ Ring.inverse A.det • A.adjugate := by
    ext A i j
    simp [Matrix.inv_def]
  rw [heq]
  have hring_inv : (Ring.inverse : ℝ → ℝ) = fun x ↦ x⁻¹ := funext fun x ↦ Ring.inverse_eq_inv x
  rw [hring_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul
    continuous_id.matrix_adjugate.measurable

private lemma measurable_segMat {d : ℕ} (γ γ' : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun s : ℝ ↦ (1 - s) • γ + s • γ') :=
  (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)).measurable

private lemma measurable_gaussianPDFReal_segment {d : ℕ}
    (γ γ' : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 ((1 - p.1) • γ + p.1 • γ') p.2) := by
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ (1 - s) • γ + s • γ'
  have hM_meas : Measurable M := measurable_segMat γ γ'
  have hMinv_meas : Measurable (fun t ↦ (M t)⁻¹) := measurable_matrix_inv.comp hM_meas
  have heq :
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 (M p.1) p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        ((M p.1).det) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d, ((M p.1)⁻¹ *ᵥ p.2.ofLp) i * p.2.ofLp i) / 2) := by
    ext p
    have happly : ((M p.1)⁻¹.toEuclideanLin p.2).ofLp = (M p.1)⁻¹ *ᵥ p.2.ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) (M p.1)⁻¹ p.2
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, happly]
  rw [heq]
  have hdet_meas : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (M p.1).det :=
    continuous_id.matrix_det.measurable.comp (hM_meas.comp measurable_fst)
  have hq_meas : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, ((M p.1)⁻¹ *ᵥ p.2.ofLp) i * p.2.ofLp i := by
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul ?_ ?_
    · simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
      · exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
          (hMinv_meas.comp measurable_fst)
      · exact (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd
    · exact (EuclideanSpace.proj i).continuous.measurable.comp measurable_snd
  refine (measurable_const.mul (hdet_meas.pow_const _)).mul ?_
  exact Real.continuous_exp.measurable.comp (hq_meas.neg.div_const 2)

private lemma continuousOn_inv_segment {d : ℕ} {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (γ γ' : CovParam d lamMin lamMax) :
    ContinuousOn (fun t : ℝ ↦ ((1 - t) • γ.1 + t • γ'.1)⁻¹) (Icc 0 1) := fun _ ht ↦
  (TauCeti.continuousAt_inv_segment (P := fun _ : ℝ ↦ γ.1) (Q := fun _ : ℝ ↦ γ'.1)
    (t := id) continuousAt_const continuousAt_const continuousAt_id
    (γ.posDef hmin) (γ'.posDef hmin) ht).continuousWithinAt

private lemma continuousOn_finsetSum {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι)
    {f : ι → α → M} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_segment_pdf_and_maj {d : ℕ} {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (γ γ' : CovParam d lamMin lamMax)
    (y : EuclideanSpace ℝ (Fin d)) :
    open scoped Matrix.Norms.Frobenius in
    ContinuousOn (fun t : ℝ ↦
      (1 / 2 : ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 ((1 - t) • γ.1 + t • γ'.1) y *
        (((d : ℝ) / lamMin) * ‖γ'.1 - γ.1‖ +
          ‖γ'.1 - γ.1‖ *
            ∑ i : Fin d, ((((1 - t) • γ.1 + t • γ'.1)⁻¹ *ᵥ y.ofLp) i) ^ 2))
      (Icc 0 1) := by
  open scoped Matrix.Norms.Frobenius in
  have hMinv_cont := continuousOn_inv_segment hmin γ γ'
  have hf_cont : ContinuousOn (fun t : ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 ((1 - t) • γ.1 + t • γ'.1) y)
      (Icc 0 1) := fun t ht ↦
    (hasDerivAt_gaussianPDFReal_segment hmin γ γ' y ht).continuousAt.continuousWithinAt
  refine (continuousOn_const.mul hf_cont).mul (continuousOn_const.add
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ ?_)))
  have hmv : ContinuousOn (fun t : ℝ ↦ (((1 - t) • γ.1 + t • γ'.1)⁻¹ *ᵥ y.ofLp) i) (Icc 0 1) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun j _ ↦
      ((continuous_apply_apply i j).comp_continuousOn hMinv_cont).mul continuousOn_const
  exact hmv.pow 2

private lemma gaussianPDFReal_segment_pt_bound {d : ℕ} {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (γ γ' : CovParam d lamMin lamMax)
    (hsqrt_le_d : Real.sqrt d ≤ d) (y : EuclideanSpace ℝ (Fin d)) :
    open scoped Matrix.Norms.Frobenius in
    |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
        TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y| ≤
      ∫ t in Ioc (0 : ℝ) 1,
        (1 / 2 : ℝ) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 ((1 - t) • γ.1 + t • γ'.1) y *
          (((d : ℝ) / lamMin) * ‖γ'.1 - γ.1‖ +
            ‖γ'.1 - γ.1‖ *
              ∑ i : Fin d, ((((1 - t) • γ.1 + t • γ'.1)⁻¹ *ᵥ y.ofLp) i) ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s ↦ (1 - s) • γ.1 + s • γ'.1
  let Δ : Matrix (Fin d) (Fin d) ℝ := γ'.1 - γ.1
  let f : ℝ → ℝ := fun s ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 (M s) y
  let df : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * f t *
    (y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp - ((M t)⁻¹ * Δ).trace)
  let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * f t *
    (((d : ℝ) / lamMin) * ‖Δ‖ + ‖Δ‖ * ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2)
  have hM_mem : ∀ t ∈ Icc (0 : ℝ) 1, M t ∈ covParamSet d lamMin lamMax := fun t ht ↦
    convex_covParamSet d lamMin lamMax γ.2 γ'.2 (by linarith [ht.2]) ht.1 (by ring)
  have hMinv_cont := continuousOn_inv_segment hmin γ γ'
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t ht ↦
    (hasDerivAt_gaussianPDFReal_segment hmin γ γ' y ht).continuousAt.continuousWithinAt
  have h_quad_cont : ContinuousOn
      (fun t ↦ y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp - ((M t)⁻¹ * Δ).trace)
      (Icc 0 1) := by
    have hmul : ContinuousOn (fun t ↦ (M t)⁻¹ * Δ * (M t)⁻¹) (Icc 0 1) :=
      (hMinv_cont.mul continuousOn_const).mul hMinv_cont
    have htr : ContinuousOn (fun t ↦ ((M t)⁻¹ * Δ).trace) (Icc 0 1) :=
      continuous_id.matrix_trace.comp_continuousOn (hMinv_cont.mul continuousOn_const)
    have hqd : ContinuousOn (fun t ↦ y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp) (Icc 0 1) := by
      simp only [dotProduct, Matrix.mulVec]
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
        (continuousOn_finsetSum _ fun j _ ↦
          ((continuous_apply_apply i j).comp_continuousOn hmul).mul continuousOn_const)
    exact hqd.sub htr
  have hdf_cont : ContinuousOn df (Icc 0 1) := (continuousOn_const.mul hf_cont).mul h_quad_cont
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    continuousOn_segment_pdf_and_maj hmin γ γ' y
  have hftc : f 1 - f 0 = ∫ t in (0 : ℝ)..1, df t := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := df)
      (fun t ht ↦ ?_) (hdf_cont.intervalIntegrable_of_Icc zero_le_one)).symm
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_gaussianPDFReal_segment hmin γ γ' y ht
  have h_df_le_g : ∀ t ∈ Icc (0 : ℝ) 1, |df t| ≤ g t := by
    intro t ht
    let γt : CovParam d lamMin lamMax := ⟨M t, hM_mem t ht⟩
    have hf_nonneg : 0 ≤ f t := TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
    have htrace_bd : |((M t)⁻¹ * Δ).trace| ≤ ((d : ℝ) / lamMin) * ‖Δ‖ := by
      calc
        |((M t)⁻¹ * Δ).trace| ≤ ‖(M t)⁻¹‖ * ‖Δ‖ := abs_trace_mul_le_frobenius (M t)⁻¹ Δ
        _ ≤ (Real.sqrt d / lamMin) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_right (γt.frobenius_norm_inv_le hmin) (norm_nonneg Δ)
        _ ≤ ((d : ℝ) / lamMin) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_le_d hmin.le)
              (norm_nonneg Δ)
    have hquad_eq : y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp =
        ((M t)⁻¹ *ᵥ y.ofLp) ⬝ᵥ Δ *ᵥ ((M t)⁻¹ *ᵥ y.ofLp) := by
      have hsym_inv : ((M t)⁻¹)ᵀ = (M t)⁻¹ := (γt.isHermitian.inv).eq
      calc
        y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp
          = y.ofLp ⬝ᵥ (M t)⁻¹ *ᵥ (Δ *ᵥ ((M t)⁻¹ *ᵥ y.ofLp)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (y.ofLp ᵥ* (M t)⁻¹) ⬝ᵥ (Δ *ᵥ ((M t)⁻¹ *ᵥ y.ofLp)) := by
              rw [Matrix.dotProduct_mulVec]
        _ = (((M t)⁻¹)ᵀ *ᵥ y.ofLp) ⬝ᵥ (Δ *ᵥ ((M t)⁻¹ *ᵥ y.ofLp)) := by
              rw [Matrix.mulVec_transpose]
        _ = ((M t)⁻¹ *ᵥ y.ofLp) ⬝ᵥ Δ *ᵥ ((M t)⁻¹ *ᵥ y.ofLp) := by rw [hsym_inv]
    have hquad_bd : |y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp| ≤
        ‖Δ‖ * ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2 := by
      rw [hquad_eq]
      exact abs_quad_form_le_frobenius Δ ((M t)⁻¹ *ᵥ y.ofLp)
    dsimp only [df, g]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hf_nonneg]
    calc
      (1 / 2 : ℝ) * f t *
          |y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp - ((M t)⁻¹ * Δ).trace|
        ≤ (1 / 2 : ℝ) * f t *
            (|y.ofLp ⬝ᵥ ((M t)⁻¹ * Δ * (M t)⁻¹) *ᵥ y.ofLp| + |((M t)⁻¹ * Δ).trace|) := by
            gcongr; exact abs_sub _ _
      _ ≤ (1 / 2 : ℝ) * f t *
            (‖Δ‖ * ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2 + ((d : ℝ) / lamMin) * ‖Δ‖) := by
            gcongr
      _ = (1 / 2 : ℝ) * f t *
            (((d : ℝ) / lamMin) * ‖Δ‖ + ‖Δ‖ * ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2) := by
            ring
  have h1_eq : f 1 = TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y := by simp [f, M]
  have h0_eq : f 0 = TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y := by simp [f, M]
  rw [← h1_eq, ← h0_eq, hftc]
  have h_abs_int : |∫ t in (0 : ℝ)..1, df t| ≤ ∫ t in (0 : ℝ)..1, |df t| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have h_int_le : ∫ t in (0 : ℝ)..1, |df t| ≤ ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_mono_on zero_le_one
      (hdf_cont.abs.intervalIntegrable_of_Icc zero_le_one)
      (hg_cont.intervalIntegrable_of_Icc zero_le_one) h_df_le_g
  refine (h_abs_int.trans h_int_le).trans_eq ?_
  rw [intervalIntegral.integral_of_le zero_le_one]

open scoped Matrix.Norms.Frobenius in
/-- Centered Gaussian `L¹` density difference bound:
`∫ y, |f_{γ'}(y) - f_γ(y)| ≤ (d / lamMin) * dist γ' γ`. -/
theorem gaussianPDF_sub_abs_integral_le {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ' γ : CovParam d lamMin lamMax) :
    ∫ y : EuclideanSpace ℝ (Fin d),
        |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
          TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y| ≤
      ((d : ℝ) / lamMin) * dist γ' γ := by
  by_cases hd : d = 0
  · subst hd
    have heq : γ' = γ := by ext i; exact isEmptyElim i
    subst heq
    simp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hsqrt_le_d : Real.sqrt d ≤ d := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
    calc
      Real.sqrt d ≤ Real.sqrt (d * d) := Real.sqrt_le_sqrt (le_mul_of_one_le_right hd_pos.le h1)
      _ = d := by rw [← sq, Real.sqrt_sq hd_pos.le]
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (1 - t) • γ.1 + t • γ'.1
  let Δ : Matrix (Fin d) (Fin d) ℝ := γ'.1 - γ.1
  let f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t y ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 (M t) y
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t y ↦ (1 / 2 : ℝ) * f t y *
      (((d : ℝ) / lamMin) * ‖Δ‖ + ‖Δ‖ * ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2)
  have hM_mem : ∀ t ∈ Icc (0 : ℝ) 1, M t ∈ covParamSet d lamMin lamMax := fun t ht ↦
    convex_covParamSet d lamMin lamMax γ.2 γ'.2 (by linarith [ht.2]) ht.1 (by ring)
  have hM_meas : Measurable M := measurable_segMat γ.1 γ'.1
  have hMinv_meas : Measurable (fun t ↦ (M t)⁻¹) := measurable_matrix_inv.comp hM_meas
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_gaussianPDFReal_segment γ.1 γ'.1
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp only [g, Function.uncurry_def]
    refine (measurable_const.mul hf_meas).mul (measurable_const.add (measurable_const.mul ?_))
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.pow_const ?_ 2
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
    · exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
        (hMinv_meas.comp measurable_fst)
    · exact (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd
  have hg_cont : ∀ y, ContinuousOn (fun t ↦ g t y) (Icc 0 1) := fun y ↦
    continuousOn_segment_pdf_and_maj hmin γ γ' y
  have hg_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, 0 ≤ g t y := fun t _ y ↦ by
    have hf_nn : 0 ≤ f t y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
    have hs_nn : 0 ≤ ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [g]
    positivity
  have h_ennreal_bound :
      (∫⁻ y : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
            TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y|) ≤
        ENNReal.ofReal (((d : ℝ) / lamMin) * ‖Δ‖) := by
    have h_step1 :
        (∫⁻ y : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
              TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y|) ≤
          ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g t y) := by
      refine lintegral_mono fun y ↦ ?_
      have hg_int_t : Integrable (fun t ↦ g t y) (volume.restrict (Ioc 0 1)) :=
        (hg_cont y).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hg_nn_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] fun t ↦ g t y :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          hg_nonneg t (Ioc_subset_Icc_self ht) y
      calc
        ENNReal.ofReal |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
            TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y|
          ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, g t y) :=
              ENNReal.ofReal_le_ofReal (gaussianPDFReal_segment_pt_bound hmin γ γ' hsqrt_le_d y)
        _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g t y) :=
              ofReal_integral_eq_lintegral_ofReal hg_int_t hg_nn_ae
    have h_swap :
        (∫⁻ y : EuclideanSpace ℝ (Fin d),
            ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g t y)) =
          ∫⁻ t in Ioc (0 : ℝ) 1,
            ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g t y) := by
      symm
      exact lintegral_lintegral_swap (f := fun t y ↦ ENNReal.ofReal (g t y))
        hg_meas.ennreal_ofReal.aemeasurable
    have h_inner_bound : ∀ t ∈ Ioc (0 : ℝ) 1,
        (∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g t y)) ≤
          ENNReal.ofReal (((d : ℝ) / lamMin) * ‖Δ‖) := by
      intro t ht
      let γt : CovParam d lamMin lamMax := ⟨M t, hM_mem t (Ioc_subset_Icc_self ht)⟩
      have htpos : γt.1.PosDef := γt.posDef hmin
      have hdens_eq : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (M t) =
          volume.withDensity (fun y ↦ ENNReal.ofReal (f t y)) := by
        rw [TauCeti.Probability.multivariateGaussian_eq_withDensity htpos 0]
        congr 1
        ext y
        rw [TauCeti.Probability.multivariateGaussianPDF_def]
      have hf_meas_t : Measurable fun y ↦ ENNReal.ofReal (f t y) :=
        (hf_meas.comp measurable_prodMk_left).ennreal_ofReal
      have hs_meas_t : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2 := by
        refine Finset.measurable_sum _ fun i _ ↦ Measurable.pow_const ?_ 2
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul (EuclideanSpace.proj j).continuous.measurable
      have hterm_eq (y : EuclideanSpace ℝ (Fin d)) :
          ENNReal.ofReal (g t y) =
            ENNReal.ofReal ((1 / 2 : ℝ) * ((d : ℝ) / lamMin) * ‖Δ‖) * ENNReal.ofReal (f t y) +
              ENNReal.ofReal ((1 / 2 : ℝ) * ‖Δ‖) *
                (ENNReal.ofReal (f t y) *
                  ENNReal.ofReal (∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2)) := by
        have h1 : 0 ≤ (1 / 2 : ℝ) * ((d : ℝ) / lamMin) * ‖Δ‖ := by positivity
        have h2 : 0 ≤ (1 / 2 : ℝ) * ‖Δ‖ := by positivity
        have h3 : 0 ≤ f t y := TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
        have h4 : 0 ≤ ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hg_split : g t y =
            ((1 / 2 : ℝ) * ((d : ℝ) / lamMin) * ‖Δ‖) * f t y +
              ((1 / 2 : ℝ) * ‖Δ‖) * (f t y * ∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2) := by
          dsimp only [g]; ring
        rw [hg_split, ENNReal.ofReal_add (mul_nonneg h1 h3) (mul_nonneg h2 (mul_nonneg h3 h4)),
          ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h3]
      simp_rw [hterm_eq]
      rw [lintegral_add_left
        (f := fun y ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ((d : ℝ) / lamMin) * ‖Δ‖) *
          ENNReal.ofReal (f t y))
        (measurable_const.mul hf_meas_t),
        lintegral_const_mul _ hf_meas_t,
        lintegral_const_mul
          (f := fun y ↦ ENNReal.ofReal (f t y) *
            ENNReal.ofReal (∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2))
          _ (hf_meas_t.mul hs_meas_t.ennreal_ofReal)]
      have hmass : (∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (f t y)) = 1 := by
        have h1 : (∫⁻ y, ENNReal.ofReal (f t y) ∂volume) =
            (volume.withDensity (fun y ↦ ENNReal.ofReal (f t y))) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        rw [h1, ← hdens_eq, measure_univ]
      have hsec :
          (∫⁻ y : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (f t y) *
                ENNReal.ofReal (∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2)) ≤
            ENNReal.ofReal ((d : ℝ) / lamMin) := by
        have hw :
            (∫⁻ y : EuclideanSpace ℝ (Fin d),
                ENNReal.ofReal (f t y) *
                  ENNReal.ofReal (∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2)) =
              ∫⁻ y : EuclideanSpace ℝ (Fin d),
                ENNReal.ofReal (∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2)
                ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (M t) := by
          rw [hdens_eq, lintegral_withDensity_eq_lintegral_mul volume hf_meas_t
            hs_meas_t.ennreal_ofReal]
          rfl
        obtain ⟨hint_s, heq_s⟩ := integral_sq_mulVec_inv_multivariateGaussian htpos
        rw [hw, ← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun y ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), heq_s]
        exact ENNReal.ofReal_le_ofReal (γt.trace_inv_le hmin)
      calc
        ENNReal.ofReal ((1 / 2 : ℝ) * ((d : ℝ) / lamMin) * ‖Δ‖) *
              (∫⁻ y, ENNReal.ofReal (f t y)) +
            ENNReal.ofReal ((1 / 2 : ℝ) * ‖Δ‖) *
              ∫⁻ y, ENNReal.ofReal (f t y) *
                ENNReal.ofReal (∑ i : Fin d, (((M t)⁻¹ *ᵥ y.ofLp) i) ^ 2)
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ((d : ℝ) / lamMin) * ‖Δ‖) * 1 +
              ENNReal.ofReal ((1 / 2 : ℝ) * ‖Δ‖) * ENNReal.ofReal ((d : ℝ) / lamMin) := by
              rw [hmass]
              gcongr
        _ = ENNReal.ofReal (((d : ℝ) / lamMin) * ‖Δ‖) := by
              rw [mul_one, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
    calc
      (∫⁻ y : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
            TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y|)
        ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
            ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g t y) :=
            h_step1.trans_eq h_swap
      _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal (((d : ℝ) / lamMin) * ‖Δ‖) :=
            setLIntegral_mono' measurableSet_Ioc h_inner_bound
      _ = ENNReal.ofReal (((d : ℝ) / lamMin) * ‖Δ‖) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have h_abs_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
        TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y| := by
    have h1 := continuous_abs.measurable.comp
      ((hf_meas.comp (measurable_prodMk_left (x := (1 : ℝ)))).sub
        (hf_meas.comp (measurable_prodMk_left (x := (0 : ℝ)))))
    convert h1 using 1
    ext y
    simp [f, M]
  have h_eq_toReal :
      (∫ y : EuclideanSpace ℝ (Fin d),
          |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
            TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y|) =
        (∫⁻ y : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal |TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y -
            TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y|).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      h_abs_meas.aestronglyMeasurable
  rw [h_eq_toReal, dist_covParam_eq_frobenius]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_ennreal_bound
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

end GaussianDensitySensitivity

/-! ### 3. RWM Total-Variation Frobenius Lipschitzness -/

section RWMTVBound

private lemma multivariateGaussian_eq_map_add {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    multivariateGaussian x S = (multivariateGaussian 0 S).map (fun y ↦ x + y) := by
  change (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun ξ ↦ x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ξ) =
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun ξ ↦ 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ξ)).map (fun y ↦ x + y)
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext ξ
  simp

open scoped Matrix.Norms.Frobenius in
/-- **Uniform Frobenius total-variation Lipschitzness for the RWM Markov kernel**:
for any measurable potential `U` and `0 < lamMin`,
`probTVDist (rwmKernel U hU (γ', x)) (rwmKernel U hU (γ, x)) ≤ (d / lamMin) * dist γ' γ`. -/
theorem probTVDist_rwmKernel_le {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Measurable U)
    (γ' γ : CovParam d lamMin lamMax) (x : EuclideanSpace ℝ (Fin d)) :
    probTVDist (rwmKernel U hU (γ', x)) (rwmKernel U hU (γ, x)) ≤
      ((d : ℝ) / lamMin) * dist γ' γ := by
  refine probTVDist_le_of_forall_integral_Icc fun φ hφ_meas hφ_Icc ↦ ?_
  have hφ_bd : ∀ z, |φ z| ≤ 1 := fun z ↦ abs_le.mpr ⟨by linarith [(hφ_Icc z).1], (hφ_Icc z).2⟩
  have hint' : Integrable φ (rwmKernel U hU (γ', x)) :=
    integrable_of_bounded_rwmKernel U hU γ' x hφ_meas hφ_bd
  have hint : Integrable φ (rwmKernel U hU (γ, x)) :=
    integrable_of_bounded_rwmKernel U hU γ x hφ_meas hφ_bd
  rw [integral_rwmKernel_eq_add_multivariateGaussian U hU γ' x hint',
    integral_rwmKernel_eq_add_multivariateGaussian U hU γ x hint]
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (φ (x + y) - φ x) * rwmAcceptProb U x (x + y)
  have hψ_meas : Measurable ψ :=
    ((hφ_meas.comp (measurable_const_add x)).sub measurable_const).mul
      ((Real.continuous_exp.measurable.comp
        (measurable_const.sub (hU.comp (measurable_const_add x)))).min measurable_const)
  have hψ_bd : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
    have hdiff : |φ (x + y) - φ x| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [(hφ_Icc (x + y)).2, (hφ_Icc x).1],
        by linarith [(hφ_Icc (x + y)).1, (hφ_Icc x).2]⟩
    have ha : |rwmAcceptProb U x (x + y)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [rwmAcceptProb_nonneg U x (x + y)], rwmAcceptProb_le_one U x (x + y)⟩
    calc
      |ψ y| = |φ (x + y) - φ x| * |rwmAcceptProb U x (x + y)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hdiff ha (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have htrans (η : CovParam d lamMin lamMax) :
      (∫ y, (φ y - φ x) * rwmAcceptProb U x y ∂multivariateGaussian x η.1) =
        ∫ y, ψ y ∂multivariateGaussian 0 η.1 := by
    have h_meas_g : Measurable fun y ↦ (φ y - φ x) * rwmAcceptProb U x y :=
      (hφ_meas.sub measurable_const).mul
        ((Real.continuous_exp.measurable.comp (measurable_const.sub hU)).min measurable_const)
    rw [multivariateGaussian_eq_map_add x η.1]
    exact integral_map (measurable_const_add x).aemeasurable h_meas_g.aestronglyMeasurable
  rw [htrans γ', htrans γ]
  have hsub_eq :
      (φ x + ∫ y, ψ y ∂multivariateGaussian 0 γ'.1) -
          (φ x + ∫ y, ψ y ∂multivariateGaussian 0 γ.1) =
        ∫ y, ψ y ∂multivariateGaussian 0 γ'.1 - ∫ y, ψ y ∂multivariateGaussian 0 γ.1 := by
    ring
  rw [hsub_eq]
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 γ'.1 y
  let f0 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 γ.1 y
  let n1 : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun y ↦ (f1 y).toNNReal
  let n0 : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun y ↦ (f0 y).toNNReal
  have hf1_meas : Measurable f1 := by
    simp only [f1, TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, mul_comm]
    have hclm : Continuous (γ'.1⁻¹.toEuclideanLin) :=
      LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have hf0_meas : Measurable f0 := by
    simp only [f0, TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, mul_comm]
    have hclm : Continuous (γ.1⁻¹.toEuclideanLin) :=
      LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have hn1_meas : Measurable n1 := continuous_real_toNNReal.measurable.comp hf1_meas
  have hn0_meas : Measurable n0 := continuous_real_toNNReal.measurable.comp hf0_meas
  have hwd1 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) γ'.1 =
      volume.withDensity (fun y ↦ (n1 y : ℝ≥0∞)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (γ'.posDef hmin) 0]
    congr 1
    ext y
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    rfl
  have hwd0 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) γ.1 =
      volume.withDensity (fun y ↦ (n0 y : ℝ≥0∞)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (γ.posDef hmin) 0]
    congr 1
    ext y
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    rfl
  have hn1_eq : ∀ y, ((n1 y : ℝ≥0) : ℝ) = f1 y := fun y ↦
    Real.coe_toNNReal _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
  have hn0_eq : ∀ y, ((n0 y : ℝ≥0) : ℝ) = f0 y := fun y ↦
    Real.coe_toNNReal _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
  have h_int_n1 : Integrable (fun y ↦ f1 y * ψ y) volume := by
    have h1 : Integrable ψ (multivariateGaussian 0 γ'.1) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        simpa [Real.norm_eq_abs] using hψ_bd y)
    rw [hwd1] at h1
    have h1' := (integrable_withDensity_iff_integrable_smul (μ := volume) hn1_meas).mp h1
    refine h1'.congr (ae_of_all _ fun y ↦ ?_)
    simp [NNReal.smul_def, hn1_eq y]
  have h_int_n0 : Integrable (fun y ↦ f0 y * ψ y) volume := by
    have h0 : Integrable ψ (multivariateGaussian 0 γ.1) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        simpa [Real.norm_eq_abs] using hψ_bd y)
    rw [hwd0] at h0
    have h0' := (integrable_withDensity_iff_integrable_smul (μ := volume) hn0_meas).mp h0
    refine h0'.congr (ae_of_all _ fun y ↦ ?_)
    simp [NNReal.smul_def, hn0_eq y]
  have hint1 : (∫ y, ψ y ∂multivariateGaussian 0 γ'.1) = ∫ y, f1 y * ψ y := by
    rw [hwd1, integral_withDensity_eq_integral_smul (μ := volume) hn1_meas]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [NNReal.smul_def, hn1_eq y]
  have hint0 : (∫ y, ψ y ∂multivariateGaussian 0 γ.1) = ∫ y, f0 y * ψ y := by
    rw [hwd0, integral_withDensity_eq_integral_smul (μ := volume) hn0_meas]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [NNReal.smul_def, hn0_eq y]
  rw [hint1, hint0, ← integral_sub h_int_n1 h_int_n0]
  have h_abs_int : Integrable (fun y ↦ |f1 y - f0 y|) volume := by
    have h_f1_int : Integrable f1 volume := by
      have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
          (multivariateGaussian 0 γ'.1) := integrable_const 1
      rw [hwd1] at h1
      have h1' := (integrable_withDensity_iff_integrable_smul (μ := volume) hn1_meas).mp h1
      refine h1'.congr (ae_of_all _ fun y ↦ ?_)
      simp [NNReal.smul_def, hn1_eq y]
    have h_f0_int : Integrable f0 volume := by
      have h0 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
          (multivariateGaussian 0 γ.1) := integrable_const 1
      rw [hwd0] at h0
      have h0' := (integrable_withDensity_iff_integrable_smul (μ := volume) hn0_meas).mp h0
      refine h0'.congr (ae_of_all _ fun y ↦ ?_)
      simp [NNReal.smul_def, hn0_eq y]
    exact (h_f1_int.sub h_f0_int).abs
  have h_norm_le :
      ‖∫ y, f1 y * ψ y - f0 y * ψ y‖ ≤ ∫ y, |f1 y - f0 y| := by
    calc
      ‖∫ y, f1 y * ψ y - f0 y * ψ y‖
        ≤ ∫ y, ‖f1 y * ψ y - f0 y * ψ y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, |f1 y - f0 y| := by
          refine integral_mono (h_int_n1.sub h_int_n0).norm h_abs_int fun y ↦ ?_
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
          calc
            |f1 y - f0 y| * |ψ y| ≤ |f1 y - f0 y| * 1 :=
              mul_le_mul_of_nonneg_left (hψ_bd y) (abs_nonneg _)
            _ = |f1 y - f0 y| := mul_one _
  rw [Real.norm_eq_abs] at h_norm_le
  exact h_norm_le.trans (gaussianPDF_sub_abs_integral_le hmin γ' γ)

end RWMTVBound

/-! ### 4. Simultaneous Local Doeblin Minorization on Closed Balls -/

section LocalMinorization

/-- **Simultaneous local Doeblin minorization** on every closed ball `closedBall 0 R` for the
Gaussian RWM kernel family `rwmKernel U hU`: there exist a uniform parameter `ε ∈ (0, 1)` and a
reference probability measure `ν` on `ℝ^d` (normalized Lebesgue measure on `closedBall 0 (max R 1)`)
such that `IsSmallSetDoeblinMinorized (kernelAt (rwmKernel U hU) γ) (Metric.closedBall 0 R) ε ν`
simultaneously for every `γ : CovParam d lamMin lamMax`. -/
theorem isSmallSetDoeblinMinorized_rwmKernel_closedBall {d : ℕ} {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : Continuous U) (R : ℝ) :
    ∃ (ε : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))),
      ε ∈ Ioo 0 1 ∧ IsProbabilityMeasure ν ∧
        ∀ γ : CovParam d lamMin lamMax,
          IsSmallSetDoeblinMinorized
            (kernelAt (rwmKernel U hU.measurable) γ) (Metric.closedBall 0 R) ε ν := by
  let r₀ : ℝ := max R 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 r₀
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_comp : IsCompact B := isCompact_closedBall 0 r₀
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self hr₀_pos.le⟩
  have hvol_pos : 0 < volume B := Metric.measure_closedBall_pos volume 0 hr₀_pos
  have hvol_lt_top : volume B < ⊤ := MeasureTheory.measure_closedBall_lt_top
  have hvol_ne_zero : volume B ≠ 0 := hvol_pos.ne'
  have hvol_ne_top : volume B ≠ ⊤ := hvol_lt_top.ne
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume B)⁻¹ • volume.restrict B
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel hvol_ne_zero hvol_ne_top
  obtain ⟨x_max, _, hx_max⟩ := hB_comp.exists_isMaxOn hB_ne (hU.abs.continuousOn)
  let M_U : ℝ := |U x_max|
  have hM_U : ∀ x ∈ B, |U x| ≤ M_U := fun x hx ↦ hx_max hx
  have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin hle
  let c₀ : ℝ :=
    Real.exp (-2 * M_U) *
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * lamMax ^ (-(d : ℝ) / 2) *
        Real.exp (-2 * r₀ ^ 2 / lamMin))
  have hc₀_pos : 0 < c₀ := by positivity
  let ε : ℝ := min (1 / 2) (c₀ * (volume B).toReal)
  have hvol_real_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hvol_ne_zero hvol_ne_top
  have hε_mem : ε ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by norm_num) (mul_pos hc₀_pos hvol_real_pos), ?_⟩
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε, ν, hε_mem, hν_prob, fun γ ↦ ?_⟩
  refine isSmallSetDoeblinMinorized_iff.mpr ⟨hε_mem.1.le, hν_prob, fun x hx A hA ↦ ?_⟩
  have hxB : x ∈ B := by
    rw [Metric.mem_closedBall] at hx ⊢
    exact hx.trans (le_max_left R 1)
  have hpos : γ.1.PosDef := γ.posDef hmin
  have hdet_le : γ.1.det ≤ lamMax ^ d := (γ.det_mem_Icc hmin).2
  have hdet_pos : 0 < γ.1.det := hpos.det_pos
  have hgauss_dens : multivariateGaussian x γ.1 =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF x γ.1) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hpos x
  have h_density_lb : ∀ y ∈ B,
      ENNReal.ofReal c₀ ≤
        ENNReal.ofReal (rwmAcceptProb U x y) *
          TauCeti.Probability.multivariateGaussianPDF x γ.1 y := by
    intro y hyB
    have hacc_lb : Real.exp (-2 * M_U) ≤ rwmAcceptProb U x y := by
      have hUdiff : -2 * M_U ≤ U x - U y := by
        have h1 := abs_le.mp (hM_U x hxB)
        have h2 := abs_le.mp (hM_U y hyB)
        linarith
      rw [rwmAcceptProb_def]
      refine le_min (Real.exp_le_exp.mpr hUdiff) ?_
      have hM_nn : 0 ≤ M_U := abs_nonneg _
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hdist_sq : ‖y - x‖ ^ 2 ≤ 4 * r₀ ^ 2 := by
      have hx_le : ‖x‖ ≤ r₀ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
      have hy_le : ‖y‖ ≤ r₀ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hyB
      have hnorm : ‖y - x‖ ≤ 2 * r₀ := by
        calc
          ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ ≤ r₀ + r₀ := add_le_add hy_le hx_le
          _ = 2 * r₀ := by ring
      calc
        ‖y - x‖ ^ 2 ≤ (2 * r₀) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (y - x), hr₀_pos]) hnorm
        _ = 4 * r₀ ^ 2 := by ring
    have hquad_le : (y - x).ofLp ⬝ᵥ γ.1⁻¹ *ᵥ (y - x).ofLp ≤ 4 * r₀ ^ 2 / lamMin := by
      calc
        (y - x).ofLp ⬝ᵥ γ.1⁻¹ *ᵥ (y - x).ofLp
          ≤ lamMin⁻¹ * ‖y - x‖ ^ 2 := γ.inv_quad_le hmin (y - x)
        _ ≤ lamMin⁻¹ * (4 * r₀ ^ 2) := mul_le_mul_of_nonneg_left hdist_sq (inv_nonneg.mpr hmin.le)
        _ = 4 * r₀ ^ 2 / lamMin := by ring
    have hexp_lb : Real.exp (-2 * r₀ ^ 2 / lamMin) ≤
        Real.exp (-⟪y - x, γ.1⁻¹.toEuclideanLin (y - x)⟫_ℝ / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have happly : (γ.1⁻¹.toEuclideanLin (y - x)).ofLp = γ.1⁻¹ *ᵥ (y - x).ofLp := by
        simpa only [Matrix.toLin'_apply] using
          Matrix.ofLp_toLpLin (p := 2) (q := 2) γ.1⁻¹ (y - x)
      have hin : ⟪y - x, γ.1⁻¹.toEuclideanLin (y - x)⟫_ℝ =
          (y - x).ofLp ⬝ᵥ γ.1⁻¹ *ᵥ (y - x).ofLp := by
        rw [PiLp.inner_apply, happly]
        simp [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
      rw [hin]
      have hdiv : -2 * r₀ ^ 2 / lamMin = -(4 * r₀ ^ 2 / lamMin) / 2 := by ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right (neg_le_neg hquad_le) (by norm_num)
    have hdet_lb : lamMax ^ (-(d : ℝ) / 2) ≤ (γ.1.det) ^ (-(1 : ℝ) / 2) := by
      rw [show (-(d : ℝ) / 2 : ℝ) = (d : ℝ) * (-(1 : ℝ) / 2) by ring,
        Real.rpow_mul hmax_pos.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_nonpos hdet_pos hdet_le (by norm_num)
    have hpdf_lb : (2 * Real.pi) ^ (-(d : ℝ) / 2) * lamMax ^ (-(d : ℝ) / 2) *
          Real.exp (-2 * r₀ ^ 2 / lamMin) ≤
        TauCeti.Probability.multivariateGaussianPDFReal x γ.1 y := by
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only
      rw [show -(Fintype.card (Fin d) : ℝ) / 2 = -(d : ℝ) / 2 by simp]
      have hc1 : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_lb hc1) hexp_lb
        (Real.exp_pos _).le (mul_nonneg hc1 (Real.rpow_nonneg hdet_pos.le _))
    have hc0_part : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * lamMax ^ (-(d : ℝ) / 2) *
        Real.exp (-2 * r₀ ^ 2 / lamMin) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hmax_pos.le _)) (Real.exp_pos _).le
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul (rwmAcceptProb_nonneg U x y)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hacc_lb hpdf_lb hc0_part
      (rwmAcceptProb_nonneg U x y))
  have ha_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ rwmAcceptProb U x y :=
    (Real.continuous_exp.measurable.comp (measurable_const.sub hU.measurable)).min measurable_const
  have hpdf_meas : Measurable (TauCeti.Probability.multivariateGaussianPDF x γ.1) := by
    simp only [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hclm : Continuous (γ.1⁻¹.toEuclideanLin) :=
      LinearMap.continuous_of_finiteDimensional _
    exact (measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))).ennreal_ofReal
  have h_wtd_eq :
      (∫⁻ y : EuclideanSpace ℝ (Fin d), A.indicator 1 y *
          (ENNReal.ofReal (rwmAcceptProb U x y) *
            TauCeti.Probability.multivariateGaussianPDF x γ.1 y) ∂volume) =
        ∫⁻ y : EuclideanSpace ℝ (Fin d), A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y)
          ∂multivariateGaussian x γ.1 := by
    rw [hgauss_dens, lintegral_withDensity_eq_lintegral_mul
      (f := TauCeti.Probability.multivariateGaussianPDF x γ.1)
      (g := fun y ↦ A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y))
      volume hpdf_meas ((measurable_const.indicator hA).mul ha_meas.ennreal_ofReal)]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [Pi.mul_apply]; ring
  calc
    ENNReal.ofReal ε * ν A
      ≤ ENNReal.ofReal (c₀ * (volume B).toReal) * ((volume B)⁻¹ * volume (A ∩ B)) := by
          simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
          gcongr
          exact min_le_right _ _
    _ = ENNReal.ofReal c₀ * volume (A ∩ B) := by
          rw [ENNReal.ofReal_mul hc₀_pos.le, ENNReal.ofReal_toReal hvol_ne_top]
          rw [mul_assoc, ← mul_assoc (volume B) (volume B)⁻¹ (volume (A ∩ B)),
            ENNReal.mul_inv_cancel hvol_ne_zero hvol_ne_top, one_mul]
    _ = ∫⁻ y in B, A.indicator 1 y * ENNReal.ofReal c₀ ∂volume := by
          rw [← lintegral_indicator hB_meas]
          have hconst : ∀ y : EuclideanSpace ℝ (Fin d),
              B.indicator (fun y ↦ A.indicator 1 y * ENNReal.ofReal c₀) y =
                (A ∩ B).indicator (fun _ ↦ ENNReal.ofReal c₀) y := fun y ↦ by
            by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hyA, hyB]
          simp_rw [hconst, lintegral_indicator (hA.inter hB_meas), lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ ≤ ∫⁻ y in B, A.indicator 1 y *
          (ENNReal.ofReal (rwmAcceptProb U x y) *
            TauCeti.Probability.multivariateGaussianPDF x γ.1 y) ∂volume := by
          refine setLIntegral_mono' hB_meas fun y hyB ↦ ?_
          gcongr
          exact h_density_lb y hyB
    _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin d), A.indicator 1 y *
          (ENNReal.ofReal (rwmAcceptProb U x y) *
            TauCeti.Probability.multivariateGaussianPDF x γ.1 y) ∂volume :=
          setLIntegral_le_lintegral _ _
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin d), A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y)
          ∂multivariateGaussian x γ.1 := h_wtd_eq
    _ ≤ (kernelAt (rwmKernel U hU.measurable) γ) x A := by
          rw [kernelAt_apply, rwmKernel_apply U hU.measurable γ x hA]
          exact le_self_add

end LocalMinorization

end Papers.arxiv_2411_17084
