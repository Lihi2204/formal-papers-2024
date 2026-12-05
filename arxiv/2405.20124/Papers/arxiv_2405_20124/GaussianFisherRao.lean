module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v1),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ForstnerDistance
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_20124.Divergences
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Gaussian Fisher–Rao Information Metric and Geodesic Distance

This module formalizes the Fisher information Riemannian metric on zero-mean multivariate normal
densities $\mathcal{N}(0, \Sigma)$ (`fisherInfoGaussian`), proves that it equals one half of the
affine-invariant trace metric (`fisherInfoGaussian_eq_half_traceMetric`), defines the Fisher–Rao
geodesic distance `fisherRaoDist` as the infimum of curve lengths over smooth positive definite
paths, and establishes the Atkinson–Mitchell identity
$\mathrm{FR}(\Sigma_1, \Sigma_2)^2 = \frac{1}{2} D_{\mathrm{FR}}(\Sigma_1, \Sigma_2)$
(`lem_FR_Gauss`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_20124.traceMetric_self_eq_frobNormSq`,
  `Papers.arxiv_2405_20124.traceMetric_nonneg`: squared Frobenius-norm representation and
  non-negativity of the trace metric on Hermitian tangent matrices.
- `Papers.arxiv_2405_20124.fisherInfoGaussian`,
  `Papers.arxiv_2405_20124.fisherInfoGaussian_eq_half_traceMetric`: score-integral Fisher
  information bilinear form and identification with $\frac{1}{2} \mathrm{tr}(\Sigma^{-1} H
  \Sigma^{-1} K)$.
- `Papers.arxiv_2405_20124.fisherRaoCurveLength`,
  `Papers.arxiv_2405_20124.fisherRaoDist`,
  `Papers.arxiv_2405_20124.fisherRaoDist_eq_inv_sqrt_two_mul_dist`,
  `Papers.arxiv_2405_20124.lem_FR_Gauss`: Fisher–Rao Riemannian geodesic distance and its
  squared identity with one half of `matrixDiv .fisherRao`.

## Source correspondence

- `main.tex`: Definition "Fisher-Rao distance" (lines 544–546)
  and Lemma `\label{lem:FR-Gauss}` (lines 550–552).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_20124

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace Matrix

noncomputable section

/-! ### 1. Trace Metric Positivity and Congruence Identity -/

section TraceMetricHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma invSqrt_mul_invSqrt (Q : Matrix.PosDefMatrix n) :
    (Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ) = (Q : Matrix n n ℝ)⁻¹ := by
  have hsq : ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) *
      (Q : Matrix n n ℝ) = 1 := by
    calc ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) * (Q : Matrix n n ℝ)
        = ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) *
            ((Q.sqrt : Matrix n n ℝ) * (Q.sqrt : Matrix n n ℝ)) := by
          rw [Matrix.PosDefMatrix.sqrt_mul_sqrt]
      _ = (Q.invSqrt : Matrix n n ℝ) *
            ((Q.invSqrt : Matrix n n ℝ) * (Q.sqrt : Matrix n n ℝ)) *
            (Q.sqrt : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.PosDefMatrix.invSqrt_mul_sqrt, Matrix.mul_one,
          Matrix.PosDefMatrix.invSqrt_mul_sqrt]
  calc (Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)
      = ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) *
          ((Q : Matrix n n ℝ) * (Q : Matrix n n ℝ)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr Q.prop.det_pos.ne'), Matrix.mul_one]
    _ = (((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) * (Q : Matrix n n ℝ)) *
          (Q : Matrix n n ℝ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Q : Matrix n n ℝ)⁻¹ := by rw [hsq, Matrix.one_mul]

/-- The squared Riemannian norm `traceMetric Q X X` of a symmetric tangent matrix `X` equals the
squared Frobenius norm of `Q^(-1/2) * X * Q^(-1/2)`. -/
theorem traceMetric_self_eq_frobNormSq (Q : Matrix.PosDefMatrix n) {X : Matrix n n ℝ}
    (hX : X.IsHermitian) :
    Matrix.PosDefMatrix.traceMetric Q X X =
      Matrix.PosDefMatrix.frobNormSq
        ((Q.invSqrt : Matrix n n ℝ) * X * (Q.invSqrt : Matrix n n ℝ)) := by
  have hI_herm : ((Q.invSqrt : Matrix n n ℝ)).IsHermitian := Q.invSqrt.prop.1
  have hIt : (Q.invSqrt : Matrix n n ℝ)ᵀ = (Q.invSqrt : Matrix n n ℝ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hI_herm.eq
  have hXt : Xᵀ = X := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hX.eq
  have hsym : ((Q.invSqrt : Matrix n n ℝ) * X * (Q.invSqrt : Matrix n n ℝ))ᵀ =
      (Q.invSqrt : Matrix n n ℝ) * X * (Q.invSqrt : Matrix n n ℝ) := by
    simp only [Matrix.transpose_mul, hIt, hXt, Matrix.mul_assoc]
  rw [Matrix.PosDefMatrix.traceMetric_def, Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
    hsym]
  symm
  calc (((Q.invSqrt : Matrix n n ℝ) * X * (Q.invSqrt : Matrix n n ℝ)) *
          ((Q.invSqrt : Matrix n n ℝ) * X * (Q.invSqrt : Matrix n n ℝ))).trace
      = (((Q.invSqrt : Matrix n n ℝ) * X *
            ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) * X) *
          (Q.invSqrt : Matrix n n ℝ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Q.invSqrt : Matrix n n ℝ) *
          ((Q.invSqrt : Matrix n n ℝ) * X *
            ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) * X)).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) * X *
          ((Q.invSqrt : Matrix n n ℝ) * (Q.invSqrt : Matrix n n ℝ)) * X).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Q : Matrix n n ℝ)⁻¹ * X * (Q : Matrix n n ℝ)⁻¹ * X).trace := by
        rw [invSqrt_mul_invSqrt]

/-- Non-negativity of `traceMetric Q X X` for any symmetric tangent matrix `X`. -/
theorem traceMetric_nonneg (Q : Matrix.PosDefMatrix n) {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    0 ≤ Matrix.PosDefMatrix.traceMetric Q X X := by
  rw [traceMetric_self_eq_frobNormSq Q hX]
  exact Matrix.PosDefMatrix.frobNormSq_nonneg _

end TraceMetricHelpers

/-! ### 2. Gaussian Score Function and Fisher Information Metric -/

section FisherInformation

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Fisher information Riemannian inner product on the family of zero-mean non-degenerate
multivariate normal densities $\mathcal{N}(0, \Sigma)$, evaluated on tangent matrices `H` and `K`
via the score integral $\int f_\Sigma(x) \, D_\Sigma \log f_\Sigma(x)[H] \,
D_\Sigma \log f_\Sigma(x)[K] \, \mathrm{d}x$. -/
def fisherInfoGaussian (S₀ : Matrix.PosDefMatrix n) (H K : Matrix n n ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ n,
    TauCeti.Probability.multivariateGaussianPDFReal 0 (S₀ : Matrix n n ℝ) x *
      (fderiv ℝ (fun M ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M x))
        (S₀ : Matrix n n ℝ) H) *
      (fderiv ℝ (fun M ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M x))
        (S₀ : Matrix n n ℝ) K)

theorem fisherInfoGaussian_def (S₀ : Matrix.PosDefMatrix n) (H K : Matrix n n ℝ) :
    fisherInfoGaussian S₀ H K =
      ∫ x : EuclideanSpace ℝ n,
        TauCeti.Probability.multivariateGaussianPDFReal 0 (S₀ : Matrix n n ℝ) x *
          (fderiv ℝ (fun M ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M x))
            (S₀ : Matrix n n ℝ) H) *
          (fderiv ℝ (fun M ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M x))
            (S₀ : Matrix n n ℝ) K) := by rfl

private lemma inner_toEuclideanLin_eq_sum (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin x⟫ = ∑ i, ∑ j, A i j * x i * x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma fderiv_log_multivariateGaussianPDFReal (S₀ : Matrix.PosDefMatrix n)
    (x : EuclideanSpace ℝ n) (H : Matrix n n ℝ) :
    fderiv ℝ (fun M ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M x))
        (S₀ : Matrix n n ℝ) H =
      (1 / 2 : ℝ) * (⟪x, ((S₀ : Matrix n n ℝ)⁻¹ * H * (S₀ : Matrix n n ℝ)⁻¹).toEuclideanLin x⟫ -
        ((S₀ : Matrix n n ℝ)⁻¹ * H).trace) := by
  let S : Matrix n n ℝ := (S₀ : Matrix n n ℝ)
  have hS : S.PosDef := S₀.prop
  have hdet_pos : 0 < S.det := hS.det_pos
  have hu : IsUnit S := hS.isUnit
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  let U : Set (Matrix n n ℝ) := {M : Matrix n n ℝ | 0 < M.det}
  have hU_open : IsOpen U := isOpen_lt continuous_const Matrix.differentiable_det.continuous
  have hSU : S ∈ U := hdet_pos
  let hquad_lm : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ ∑ i, ∑ j, (x i * x j) * A i j
      map_add' := fun A B ↦ by
        simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
  let hquad_clm : Matrix n n ℝ →L[ℝ] ℝ := hquad_lm.toContinuousLinearMap
  have hquad_apply (A : Matrix n n ℝ) : hquad_clm A = ⟪x, A.toEuclideanLin x⟫ := by
    change (∑ i, ∑ j, (x i * x j) * A i j) = _
    rw [inner_toEuclideanLin_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let g : Matrix n n ℝ → ℝ :=
    ((fun _ ↦ Real.log c) + (-(1 / 2 : ℝ)) • fun M ↦ Real.log M.det) +
      (-(1 / 2 : ℝ)) • fun M ↦ hquad_clm M⁻¹
  have heq : (fun M ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M x)) =ᶠ[𝓝 S]
      g := by
    filter_upwards [hU_open.mem_nhds hSU] with M hM
    have hM_rpow : 0 < M.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
    have hM_exp : 0 < Real.exp (-⟪x - 0, M⁻¹.toEuclideanLin (x - 0)⟫ / 2) := Real.exp_pos _
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [g]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.log_mul (mul_pos hc_pos hM_rpow).ne' hM_exp.ne', Real.log_exp,
      Real.log_mul hc_pos.ne' hM_rpow.ne', Real.log_rpow hM, sub_zero, hquad_apply]
    ring
  have hdet_fd : HasFDerivAt (fun M : Matrix n n ℝ ↦ M.det)
      (fderiv ℝ Matrix.det S) S := (Matrix.differentiable_det S).hasFDerivAt
  have hlogdet_fd : HasFDerivAt (fun M : Matrix n n ℝ ↦ Real.log M.det)
      ((S.det)⁻¹ • fderiv ℝ Matrix.det S) S := hdet_fd.log hdet_pos.ne'
  have hinv_fd : HasFDerivAt (fun M ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) S⁻¹ S⁻¹) S := by
    have hri := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
    have hinv_u : (↑(hu.unit⁻¹) : Matrix n n ℝ) = S⁻¹ := by
      rw [← Ring.inverse_unit, hu.unit_spec, ← Matrix.nonsing_inv_eq_ringInverse]
    simpa only [funext Matrix.nonsing_inv_eq_ringInverse, hu.unit_spec, hinv_u] using hri
  have hquad_inv_fd : HasFDerivAt (fun M : Matrix n n ℝ ↦ hquad_clm M⁻¹)
      (hquad_clm.comp (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) S⁻¹ S⁻¹)) S :=
    hquad_clm.hasFDerivAt.comp S hinv_fd
  have hg_fd := ((hasFDerivAt_const (Real.log c) S).add
    (hlogdet_fd.const_smul (-(1 / 2 : ℝ)))).add (hquad_inv_fd.const_smul (-(1 / 2 : ℝ)))
  rw [heq.fderiv_eq]
  have hjac := Matrix.fderiv_det_apply (isUnit_iff_ne_zero.mpr hdet_pos.ne') H
  have hcancel : S.det⁻¹ * (S.det * (S⁻¹ * H).trace) = (S⁻¹ * H).trace := by
    field_simp [hdet_pos.ne']
  refine (congrArg (fun L ↦ L H) hg_fd.fderiv).trans ?_
  change (0 + -(1 / 2 : ℝ) * (S.det⁻¹ * fderiv ℝ Matrix.det S H)) +
      -(1 / 2 : ℝ) * hquad_clm (-(S⁻¹ * H * S⁻¹)) = _
  rw [zero_add, map_neg, hjac, hquad_apply, hcancel]
  ring

private lemma isHermitian_inv_mul_mul_inv (S₀ : Matrix.PosDefMatrix n) {H : Matrix n n ℝ}
    (hH : H.IsHermitian) :
    ((S₀ : Matrix n n ℝ)⁻¹ * H * (S₀ : Matrix n n ℝ)⁻¹).IsHermitian := by
  have hSt : ((S₀ : Matrix n n ℝ)⁻¹)ᵀ = (S₀ : Matrix n n ℝ)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact S₀.prop.inv.1.eq
  have hHt : Hᵀ = H := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH.eq
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, hSt, hHt, Matrix.mul_assoc]

omit [DecidableEq n] in
private lemma sum_mul_symm_eq_trace {A S : Matrix n n ℝ} (hA : A.IsHermitian) :
    (∑ i, ∑ j, A i j * S i j) = (A * S).trace := by
  dsimp only [Matrix.trace, Matrix.diag]
  simp only [Matrix.mul_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A i j = A j i := by
    have := congrFun (congrFun hA.eq j) i
    simpa only [Matrix.conjTranspose_apply, star_trivial] using this
  rw [hij]

private lemma integral_quad_mul_quad_gaussian {S A B : Matrix n n ℝ}
    (hS : S.PosDef) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∫ x : EuclideanSpace ℝ n,
        ⟪x, A.toEuclideanLin x⟫ * ⟪x, B.toEuclideanLin x⟫ ∂multivariateGaussian 0 S) =
      (A * S).trace * (B * S).trace + 2 * (A * S * B * S).trace := by
  let μ : Measure (EuclideanSpace ℝ n) := multivariateGaussian 0 S
  have hint (i j k l : n) : Integrable (fun x : EuclideanSpace ℝ n ↦ x i * x j * x k * x l) μ := by
    let L : Fin 4 → StrongDual ℝ (EuclideanSpace ℝ n) :=
      ![EuclideanSpace.proj i, EuclideanSpace.proj j,
        EuclideanSpace.proj k, EuclideanSpace.proj l]
    have h := IsGaussian.integrable_prod_clm μ (Finset.univ : Finset (Fin 4)) L (fun _ ↦ 0)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Fin.prod_univ_four, L, mul_assoc]
  have heq : (fun x : EuclideanSpace ℝ n ↦ ⟪x, A.toEuclideanLin x⟫ * ⟪x, B.toEuclideanLin x⟫) =
      fun x ↦ ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
        (A i j * B k l) * (x i * x j * x k * x l) := by
    funext x
    rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  have hint_l (i j k : n) (l : n) :
      Integrable (fun x : EuclideanSpace ℝ n ↦ (A i j * B k l) * (x i * x j * x k * x l)) μ :=
    (hint i j k l).const_mul _
  have hint_k (i j : n) (k : n) :
      Integrable (fun x : EuclideanSpace ℝ n ↦
        ∑ l : n, (A i j * B k l) * (x i * x j * x k * x l)) μ :=
    integrable_finsetSum _ fun l _ ↦ hint_l i j k l
  have hint_j (i : n) (j : n) :
      Integrable (fun x : EuclideanSpace ℝ n ↦
        ∑ k : n, ∑ l : n, (A i j * B k l) * (x i * x j * x k * x l)) μ :=
    integrable_finsetSum _ fun k _ ↦ hint_k i j k
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_j i j]
  have step1 : (∑ i : n, ∫ x : EuclideanSpace ℝ n,
      ∑ j : n, ∑ k : n, ∑ l : n, (A i j * B k l) * (x i * x j * x k * x l) ∂μ) =
      ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
        (A i j * B k l) * (S i j * S k l + S i k * S j l + S i l * S j k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_j i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_k i j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint_l i j k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul,
      TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hS.posSemidef i j k l]
  rw [step1]
  have hS_sym (a b : n) : S a b = S b a := by
    have := congrFun (congrFun hS.1.eq b) a
    simpa only [Matrix.conjTranspose_apply, star_trivial] using this
  have hA_sym (a b : n) : A a b = A b a := by
    have := congrFun (congrFun hA.eq b) a
    simpa only [Matrix.conjTranspose_apply, star_trivial] using this
  have hB_sym (a b : n) : B a b = B b a := by
    have := congrFun (congrFun hB.eq b) a
    simpa only [Matrix.conjTranspose_apply, star_trivial] using this
  have hsplit : (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
        (A i j * B k l) * (S i j * S k l + S i k * S j l + S i l * S j k)) =
      (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, (A i j * S i j) * (B k l * S k l)) +
      (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, A i j * S i k * B k l * S j l) +
      (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, A i j * S i l * B k l * S j k) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hterm1 : (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, (A i j * S i j) * (B k l * S k l)) =
      (A * S).trace * (B * S).trace := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_mul_symm_eq_trace hA,
      sum_mul_symm_eq_trace hB]
  have hterm2 : (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, A i j * S i k * B k l * S j l) =
      (A * S * B * S).trace := by
    dsimp only [Matrix.trace, Matrix.diag]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA_sym i j, hS_sym j l]
  have hterm3 : (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, A i j * S i l * B k l * S j k) =
      (A * S * B * S).trace := by
    dsimp only [Matrix.trace, Matrix.diag]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA_sym i j, hB_sym k l, hS_sym j k]
  rw [hsplit, hterm1, hterm2, hterm3]
  ring

/-- **Fisher information equals one half of the trace Riemannian metric**: for symmetric tangent
matrices `H, K` at `S₀ ∈ PosDefMatrix n`,
`fisherInfoGaussian S₀ H K = (1 / 2) * Matrix.PosDefMatrix.traceMetric S₀ H K`. -/
theorem fisherInfoGaussian_eq_half_traceMetric (S₀ : Matrix.PosDefMatrix n)
    {H K : Matrix n n ℝ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    fisherInfoGaussian S₀ H K = (1 / 2 : ℝ) * Matrix.PosDefMatrix.traceMetric S₀ H K := by
  let S : Matrix n n ℝ := (S₀ : Matrix n n ℝ)
  have hS : S.PosDef := S₀.prop
  let A : Matrix n n ℝ := S⁻¹ * H * S⁻¹
  let B : Matrix n n ℝ := S⁻¹ * K * S⁻¹
  have hA : A.IsHermitian := isHermitian_inv_mul_mul_inv S₀ hH
  have hB : B.IsHermitian := isHermitian_inv_mul_mul_inv S₀ hK
  have hSinvS : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hSSinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hAS : A * S = S⁻¹ * H := by
    dsimp only [A]; rw [Matrix.mul_assoc, Matrix.mul_assoc, hSinvS, Matrix.mul_one]
  have hBS : B * S = S⁻¹ * K := by
    dsimp only [B]; rw [Matrix.mul_assoc, Matrix.mul_assoc, hSinvS, Matrix.mul_one]
  have hintegrand : (fun x : EuclideanSpace ℝ n ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S x *
        (fderiv ℝ (fun M ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M x)) S H) *
        (fderiv ℝ (fun M ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M x)) S K)) =
      fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S x •
        ((1 / 4 : ℝ) * ((⟪x, A.toEuclideanLin x⟫ - (A * S).trace) *
          (⟪x, B.toEuclideanLin x⟫ - (B * S).trace))) := by
    funext x
    rw [fderiv_log_multivariateGaussianPDFReal S₀ x H,
      fderiv_log_multivariateGaussianPDFReal S₀ x K, smul_eq_mul, hAS, hBS]
    change _ = TauCeti.Probability.multivariateGaussianPDFReal 0 S x *
      ((1 / 4 : ℝ) * ((⟪x, (S⁻¹ * H * S⁻¹).toEuclideanLin x⟫ - (S⁻¹ * H).trace) *
        (⟪x, (S⁻¹ * K * S⁻¹).toEuclideanLin x⟫ - (S⁻¹ * K).trace)))
    ring
  rw [fisherInfoGaussian_def, hintegrand,
    ← TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S)),
    ← TauCeti.Probability.multivariateGaussianPDF_def,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
  let μ : Measure (EuclideanSpace ℝ n) := multivariateGaussian 0 S
  have hint2 (M : Matrix n n ℝ) : Integrable (fun x : EuclideanSpace ℝ n ↦ ⟪x, M.toEuclideanLin x⟫)
      μ := by
    have heq : (fun x : EuclideanSpace ℝ n ↦ ⟪x, M.toEuclideanLin x⟫) =
        fun x ↦ ∑ i : n, ∑ j : n, M i j * (x i * x j) := by
      funext x; rw [inner_toEuclideanLin_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    let L : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ n) :=
      ![EuclideanSpace.proj i, EuclideanSpace.proj j]
    have h := (IsGaussian.integrable_prod_clm μ (Finset.univ : Finset (Fin 2)) L
      (fun _ ↦ 0)).const_mul (M i j)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Fin.prod_univ_two, L]
  have hint4 : Integrable
      (fun x : EuclideanSpace ℝ n ↦ ⟪x, A.toEuclideanLin x⟫ * ⟪x, B.toEuclideanLin x⟫) μ := by
    have heq : (fun x : EuclideanSpace ℝ n ↦ ⟪x, A.toEuclideanLin x⟫ * ⟪x, B.toEuclideanLin x⟫) =
        fun x ↦ ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
          (A i j * B k l) * (x i * x j * x k * x l) := by
      funext x
      rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
    let L : Fin 4 → StrongDual ℝ (EuclideanSpace ℝ n) :=
      ![EuclideanSpace.proj i, EuclideanSpace.proj j,
        EuclideanSpace.proj k, EuclideanSpace.proj l]
    have h := (IsGaussian.integrable_prod_clm μ (Finset.univ : Finset (Fin 4)) L
      (fun _ ↦ 0)).const_mul (A i j * B k l)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Fin.prod_univ_four, L, mul_assoc]
  have hmean_zero : ∫ y : EuclideanSpace ℝ n, y ∂μ = 0 := by
    ext i
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (IsGaussian.integrable_id (μ := μ))
    dsimp only [id_def] at hcomp
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ y : EuclideanSpace ℝ n, y ∂μ) = 0
    rw [← hcomp]
    exact TauCeti.Probability.integral_eval_multivariateGaussian 0 S i
  have hqA : ∫ x : EuclideanSpace ℝ n, ⟪x, A.toEuclideanLin x⟫ ∂μ = (A * S).trace := by
    have h := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ
      IsGaussian.memLp_two_id A
    rw [hmean_zero, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef] at h
    simp_rw [sub_zero, real_inner_comm] at h
    exact h
  have hqB : ∫ x : EuclideanSpace ℝ n, ⟪x, B.toEuclideanLin x⟫ ∂μ = (B * S).trace := by
    have h := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ
      IsGaussian.memLp_two_id B
    rw [hmean_zero, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef] at h
    simp_rw [sub_zero, real_inner_comm] at h
    exact h
  let f1 : EuclideanSpace ℝ n → ℝ := fun x ↦ ⟪x, A.toEuclideanLin x⟫ * ⟪x, B.toEuclideanLin x⟫
  let f2 : EuclideanSpace ℝ n → ℝ := fun x ↦ (B * S).trace * ⟪x, A.toEuclideanLin x⟫
  let f3 : EuclideanSpace ℝ n → ℝ := fun x ↦ (A * S).trace * ⟪x, B.toEuclideanLin x⟫
  let f4 : EuclideanSpace ℝ n → ℝ := fun _ ↦ (A * S).trace * (B * S).trace
  have hexpand : (fun x : EuclideanSpace ℝ n ↦
      (⟪x, A.toEuclideanLin x⟫ - (A * S).trace) * (⟪x, B.toEuclideanLin x⟫ - (B * S).trace)) =
      fun x ↦ f1 x - f2 x - f3 x + f4 x := by
    funext x; dsimp only [f1, f2, f3, f4]; ring
  have hint12 : Integrable (fun x ↦ f1 x - f2 x) μ :=
    hint4.sub ((hint2 A).const_mul _)
  have hint123 : Integrable (fun x ↦ f1 x - f2 x - f3 x) μ :=
    hint12.sub ((hint2 B).const_mul _)
  rw [integral_const_mul, hexpand,
    integral_add (f := fun x ↦ f1 x - f2 x - f3 x) (g := f4) hint123 (integrable_const _),
    integral_sub (f := fun x ↦ f1 x - f2 x) (g := f3) hint12 ((hint2 B).const_mul _),
    integral_sub (f := f1) (g := f2) hint4 ((hint2 A).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  dsimp only [f1, f2, f3, f4]
  rw [hqA, hqB, integral_quad_mul_quad_gaussian hS hA hB]
  rw [Matrix.PosDefMatrix.traceMetric_def, show (S₀ : Matrix n n ℝ) = S from rfl, hAS, hBS,
    Matrix.mul_assoc (S⁻¹ * H) B S, hBS]
  have htr : (S⁻¹ * H * (S⁻¹ * K)).trace = (S⁻¹ * H * S⁻¹ * K).trace := by
    simp only [Matrix.mul_assoc]
  rw [← htr]
  ring

end FisherInformation

/-! ### 3. Fisher–Rao Geodesic Distance and Atkinson–Mitchell Identity -/

section FisherRaoDistance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Riemannian length of a path `γ : ℝ → Matrix.PosDefMatrix n` over `[0, 1]` induced by the
Gaussian Fisher information metric `fisherInfoGaussian`. -/
def fisherRaoCurveLength (γ : ℝ → Matrix.PosDefMatrix n) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt (fisherInfoGaussian (γ t)
      (deriv (fun s ↦ (γ s : Matrix n n ℝ)) t)
      (deriv (fun s ↦ (γ s : Matrix n n ℝ)) t))

theorem fisherRaoCurveLength_def (γ : ℝ → Matrix.PosDefMatrix n) :
    fisherRaoCurveLength γ =
      ∫ t in (0 : ℝ)..1,
        Real.sqrt (fisherInfoGaussian (γ t)
          (deriv (fun s ↦ (γ s : Matrix n n ℝ)) t)
          (deriv (fun s ↦ (γ s : Matrix n n ℝ)) t)) := by rfl

/-- The Fisher–Rao geodesic distance between zero-mean multivariate normal distributions
$\mathcal{N}(0, P)$ and $\mathcal{N}(0, Q)$ on `Matrix.PosDefMatrix n`, defined as the infimum of
Fisher-information curve lengths over $C^1$ positive definite paths joining `P` to `Q`. -/
def fisherRaoDist (P Q : Matrix.PosDefMatrix n) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → Matrix.PosDefMatrix n,
    ContDiff ℝ 1 (fun t i j ↦ (γ t : Matrix n n ℝ) i j) ∧
      γ 0 = P ∧ γ 1 = Q ∧ L = fisherRaoCurveLength γ}

theorem fisherRaoDist_def (P Q : Matrix.PosDefMatrix n) :
    fisherRaoDist P Q =
      sInf {L : ℝ | ∃ γ : ℝ → Matrix.PosDefMatrix n,
        ContDiff ℝ 1 (fun t i j ↦ (γ t : Matrix n n ℝ) i j) ∧
          γ 0 = P ∧ γ 1 = Q ∧ L = fisherRaoCurveLength γ} := by rfl

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_deriv_posDefMatrix [Finite n] (γ : ℝ → Matrix.PosDefMatrix n)
    (t : ℝ) : (deriv (fun s ↦ (γ s : Matrix n n ℝ)) t).IsHermitian := by
  let := Fintype.ofFinite n
  let f : ℝ → n → n → ℝ := fun s ↦ (γ s : Matrix n n ℝ)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.transpose_apply]
  change deriv f t j i = deriv f t i j
  by_cases hdiff : DifferentiableAt ℝ f t
  · have hcomp (a b : n) : HasDerivAt (fun s ↦ f s a b) (deriv f t a b) t :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℝ) a)).hasFDerivAt.comp_hasDerivAt
        t hdiff.hasDerivAt)
    rw [← (hcomp j i).deriv, ← (hcomp i j).deriv]
    congr 1; funext s
    have hsym := (γ s).prop.1.eq
    simpa [Matrix.conjTranspose_apply, star_trivial, f] using
      (congrFun (congrFun hsym j) i).symm
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    rfl

omit [DecidableEq n] in
private lemma continuous_deriv_coe_posDefMatrix {γ : ℝ → Matrix.PosDefMatrix n}
    (hγ : ContDiff ℝ 1 (fun t i j ↦ (γ t : Matrix n n ℝ) i j)) :
    Continuous (fun t ↦ deriv (fun s ↦ (γ s : Matrix n n ℝ)) t) := by
  let f : ℝ → n → n → ℝ := fun s ↦ (γ s : Matrix n n ℝ)
  have hf_cont : Continuous (fun t ↦ fderiv ℝ f t) := hγ.continuous_fderiv one_ne_zero
  have heq : (fun t ↦ deriv f t) = fun t ↦ fderiv ℝ f t 1 := by
    funext t; rfl
  change Continuous (fun t ↦ deriv f t)
  rw [heq]
  exact hf_cont.clm_apply continuous_const

private lemma continuous_speed_posDefMatrix {γ : ℝ → Matrix.PosDefMatrix n}
    (hγ : ContDiff ℝ 1 (fun t i j ↦ (γ t : Matrix n n ℝ) i j)) :
    Continuous (fun t ↦
      Matrix.PosDefMatrix.frobNorm
        (((γ t).invSqrt : Matrix n n ℝ) * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t *
          ((γ t).invSqrt : Matrix n n ℝ))) := by
  have hγ_cont : Continuous γ :=
    (Matrix.PosDefMatrix.isEmbedding_coe (n := n)).continuous_iff.mpr hγ.continuous
  have hinv_cont : Continuous (fun t ↦ ((γ t).invSqrt : Matrix n n ℝ)) :=
    (Matrix.PosDefMatrix.isEmbedding_coe (n := n)).continuous_iff.mp
      (Matrix.PosDefMatrix.continuous_invSqrt.comp hγ_cont)
  have hd_cont := continuous_deriv_coe_posDefMatrix hγ
  have hprod_cont : Continuous (fun t ↦ ((γ t).invSqrt : Matrix n n ℝ) *
      deriv (fun s ↦ (γ s : Matrix n n ℝ)) t * ((γ t).invSqrt : Matrix n n ℝ)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.mul_apply]
      refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ ?_
      · refine continuous_finsetSum _ fun l _ ↦ Continuous.mul ?_ ?_
        · exact ((continuous_apply l).comp (continuous_apply i)).comp hinv_cont
        · exact ((continuous_apply k).comp (continuous_apply l)).comp hd_cont
      · exact ((continuous_apply j).comp (continuous_apply k)).comp hinv_cont
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ?_)
  exact (((continuous_apply j).comp (continuous_apply i)).comp hprod_cont).pow 2

omit [Fintype n] [DecidableEq n] in
private lemma abs_log_le_abs_sub_one_div {x η : ℝ} (hx : 0 < x) (hη_lt : η < 1)
    (hxη : |x - 1| ≤ η) : |Real.log x| ≤ |x - 1| / (1 - η) := by
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt
  have h1η_le : 1 - η ≤ x := by linarith [(abs_le.mp hxη).1]
  rcases le_or_gt 1 x with hge | hlt
  · rw [abs_of_nonneg (Real.log_nonneg hge), abs_of_nonneg (sub_nonneg.mpr hge)]
    have hlog := Real.log_le_sub_one_of_pos hx
    have hdiv : x - 1 ≤ (x - 1) / (1 - η) := by
      rw [le_div_iff₀ h1η_pos]
      nlinarith [sub_nonneg.mpr hge, show 0 ≤ η by exact (abs_nonneg _).trans hxη]
    exact hlog.trans hdiv
  · have hlog_nonpos : Real.log x ≤ 0 := (Real.log_nonpos_iff hx.le).mpr hlt.le
    rw [abs_of_nonpos hlog_nonpos, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hinv
    have hfrac : x⁻¹ - 1 = (1 - x) / x := by field_simp [hx.ne']
    rw [hfrac] at hinv
    exact hinv.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hlt.le) h1η_pos h1η_le)

private lemma dist_one_right_le_inv_one_sub_mul_frobNorm (M : Matrix.PosDefMatrix n)
    {η : ℝ} (hη_lt : η < 1) (hM : Matrix.PosDefMatrix.frobNorm ((M : Matrix n n ℝ) - 1) ≤ η) :
    dist M 1 ≤ (1 - η)⁻¹ * Matrix.PosDefMatrix.frobNorm ((M : Matrix n n ℝ) - 1) := by
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt
  let B : Matrix n n ℝ := (M : Matrix n n ℝ)
  have hB : B.PosDef := M.prop
  have hcfc_sub : cfc (fun x : ℝ ↦ x - 1) B = B - 1 := by
    have hB_sa : IsSelfAdjoint B := Matrix.isHermitian_iff_isSelfAdjoint.mp hB.1
    rw [show (fun x : ℝ ↦ x - 1) = (fun x ↦ id x - (1 : ℝ)) from rfl,
      cfc_sub id (fun _ ↦ (1 : ℝ)) B (B.finite_real_spectrum.continuousOn _)
        (B.finite_real_spectrum.continuousOn _),
      cfc_id ℝ B hB_sa, cfc_const_one ℝ B hB_sa]
  have hfrob_eig : Matrix.PosDefMatrix.frobNormSq (B - 1) =
      ∑ i : n, (hB.1.eigenvalues i - 1) ^ 2 := by
    rw [← hcfc_sub]
    have hc : (cfc (fun x : ℝ ↦ x - 1) B).IsHermitian := cfc_predicate _ B
    have hsq : (cfc (fun x : ℝ ↦ x - 1) B)ᵀ * cfc (fun x : ℝ ↦ x - 1) B =
        cfc (fun x : ℝ ↦ (x - 1) ^ 2) B := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hc.eq,
        ← cfc_mul (fun x : ℝ ↦ x - 1) (fun x : ℝ ↦ x - 1) B
          (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _)]
      exact cfc_congr fun x _ ↦ (sq (x - 1)).symm
    rw [Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hsq,
      Matrix.IsHermitian.trace_cfc hB.1]
    simp
  have heig_le : ∀ i : n, |hB.1.eigenvalues i - 1| ≤ η := fun i ↦ by
    have hsq : (hB.1.eigenvalues i - 1) ^ 2 ≤ η ^ 2 := by
      calc (hB.1.eigenvalues i - 1) ^ 2
          ≤ ∑ j : n, (hB.1.eigenvalues j - 1) ^ 2 :=
            Finset.single_le_sum (f := fun j : n ↦ (hB.1.eigenvalues j - 1) ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = Matrix.PosDefMatrix.frobNormSq (B - 1) := hfrob_eig.symm
        _ = Matrix.PosDefMatrix.frobNorm (B - 1) ^ 2 :=
            (Matrix.PosDefMatrix.frobNorm_sq _).symm
        _ ≤ η ^ 2 := pow_le_pow_left₀ (Matrix.PosDefMatrix.frobNorm_nonneg _) hM 2
    rw [← sq_abs] at hsq
    exact le_of_sq_le_sq hsq (by linarith [Matrix.PosDefMatrix.frobNorm_nonneg (B - 1)])
  have hlog_sum : ∑ i : n, Real.log (hB.1.eigenvalues i) ^ 2 ≤
      ((1 - η)⁻¹ * Matrix.PosDefMatrix.frobNorm (B - 1)) ^ 2 := by
    calc ∑ i : n, Real.log (hB.1.eigenvalues i) ^ 2
        ≤ ∑ i : n, (|hB.1.eigenvalues i - 1| / (1 - η)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (Real.log (hB.1.eigenvalues i))]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_log_le_abs_sub_one_div (hB.eigenvalues_pos i) hη_lt (heig_le i)) 2
      _ = (1 - η)⁻¹ ^ 2 * ∑ i : n, (hB.1.eigenvalues i - 1) ^ 2 := by
          simp_rw [div_pow, sq_abs, ← Finset.sum_div, div_eq_inv_mul, inv_pow]
      _ = ((1 - η)⁻¹ * Matrix.PosDefMatrix.frobNorm (B - 1)) ^ 2 := by
          rw [← hfrob_eig, ← Matrix.PosDefMatrix.frobNorm_sq, mul_pow]
  rw [Matrix.PosDefMatrix.dist_one_right]
  exact Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (inv_nonneg.mpr h1η_pos.le) (Matrix.PosDefMatrix.frobNorm_nonneg _), hlog_sum⟩

omit [DecidableEq n] in
private lemma frobNorm_add_le (A B : Matrix n n ℝ) :
    Matrix.PosDefMatrix.frobNorm (A + B) ≤
      Matrix.PosDefMatrix.frobNorm A + Matrix.PosDefMatrix.frobNorm B := by
  rw [Matrix.PosDefMatrix.frobNorm_def, Real.sqrt_le_iff]
  refine ⟨add_nonneg (Matrix.PosDefMatrix.frobNorm_nonneg _)
    (Matrix.PosDefMatrix.frobNorm_nonneg _), ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
    (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hcross_sq : (∑ i : n, ∑ j : n, A i j * B i j) ^ 2 ≤
      (Matrix.PosDefMatrix.frobNorm A * Matrix.PosDefMatrix.frobNorm B) ^ 2 := by
    rw [mul_pow, Matrix.PosDefMatrix.frobNorm_sq, Matrix.PosDefMatrix.frobNorm_sq,
      Matrix.PosDefMatrix.frobNormSq_def, Matrix.PosDefMatrix.frobNormSq_def]
    exact hcs
  have hcross : ∑ i : n, ∑ j : n, A i j * B i j ≤
      Matrix.PosDefMatrix.frobNorm A * Matrix.PosDefMatrix.frobNorm B :=
    le_of_sq_le_sq hcross_sq
      (mul_nonneg (Matrix.PosDefMatrix.frobNorm_nonneg _) (Matrix.PosDefMatrix.frobNorm_nonneg _))
  rw [Matrix.PosDefMatrix.frobNormSq_def]
  have hexp : ∑ i : n, ∑ j : n, (A + B) i j ^ 2 =
      Matrix.PosDefMatrix.frobNormSq A + 2 * (∑ i : n, ∑ j : n, A i j * B i j) +
        Matrix.PosDefMatrix.frobNormSq B := by
    simp only [Matrix.add_apply, Matrix.PosDefMatrix.frobNormSq_def]
    calc ∑ i : n, ∑ j : n, (A i j + B i j) ^ 2
        = ∑ i : n, ∑ j : n, (A i j ^ 2 + 2 * (A i j * B i j) + B i j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, ← Matrix.PosDefMatrix.frobNorm_sq A, ← Matrix.PosDefMatrix.frobNorm_sq B]
  nlinarith

omit [DecidableEq n] in
private lemma frobNorm_smul (c : ℝ) (A : Matrix n n ℝ) :
    Matrix.PosDefMatrix.frobNorm (c • A) = |c| * Matrix.PosDefMatrix.frobNorm A := by
  rw [Matrix.PosDefMatrix.frobNorm_def, Matrix.PosDefMatrix.frobNormSq_def]
  simp_rw [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    Matrix.PosDefMatrix.frobNorm_def, Matrix.PosDefMatrix.frobNormSq_def]

omit [DecidableEq n] in
private lemma frobNorm_le_card_mul_piNorm (M : n → n → ℝ) :
    Matrix.PosDefMatrix.frobNorm (Matrix.of M) ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  have hle : ∀ i j : n, M i j ^ 2 ≤ ‖M‖ ^ 2 := fun i j ↦ by
    rw [← sq_abs (M i j), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm (M i : n → ℝ) j).trans (norm_le_pi_norm M i)) 2
  have hsum : Matrix.PosDefMatrix.frobNormSq (Matrix.of M) ≤
      ((Fintype.card n : ℝ) * ‖M‖) ^ 2 := by
    rw [Matrix.PosDefMatrix.frobNormSq_def]
    calc ∑ i : n, ∑ j : n, (Matrix.of M) i j ^ 2
        ≤ ∑ _i : n, ∑ _j : n, ‖M‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
      _ = ((Fintype.card n : ℝ) * ‖M‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [Matrix.PosDefMatrix.frobNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _), hsum⟩

private lemma dist_le_curveLength_aux {γ : ℝ → Matrix.PosDefMatrix n}
    (hγ : ContDiff ℝ 1 (fun t i j ↦ (γ t : Matrix n n ℝ) i j)) :
    dist (γ 0) (γ 1) ≤
      ∫ t in (0 : ℝ)..1,
        Matrix.PosDefMatrix.frobNorm
          (((γ t).invSqrt : Matrix n n ℝ) * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t *
            ((γ t).invSqrt : Matrix n n ℝ)) := by
  let v : ℝ → ℝ := fun t ↦
    Matrix.PosDefMatrix.frobNorm
      (((γ t).invSqrt : Matrix n n ℝ) * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t *
        ((γ t).invSqrt : Matrix n n ℝ))
  have hv_cont : Continuous v := continuous_speed_posDefMatrix hγ
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, v s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (v t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
      (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt
  have hγ_cont : Continuous γ :=
    (Matrix.PosDefMatrix.isEmbedding_coe (n := n)).continuous_iff.mpr hγ.continuous
  have hle_delta : ∀ δ : ℝ, 0 < δ → dist (γ 0) (γ 1) ≤ F 1 + δ := by
    intro δ hδ
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | dist (γ 0) (γ t) ≤ F t + δ * t}
    have h0S : (0 : ℝ) ∈ S := by simp [S, F]
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    have hS_closed : IsClosed S := by
      refine isClosed_Icc.inter (isClosed_le (continuous_const.dist hγ_cont) ?_)
      exact (continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt).add
        (continuous_const.mul continuous_id)
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have ht₀_eq : t₀ = 1 := by
      by_contra hne
      have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 hne
      let Q₀ : Matrix.PosDefMatrix n := γ t₀
      let I₀ : Matrix n n ℝ := (Q₀.invSqrt : Matrix n n ℝ)
      have hI₀t : I₀ᵀ = I₀ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact Q₀.invSqrt.prop.1.eq
      let N : ℝ → Matrix.PosDefMatrix n := fun t ↦
        Matrix.PosDefMatrix.congr I₀ Q₀.invSqrt.prop.isUnit (γ t)
      have hN_t₀ : N t₀ = 1 := Matrix.PosDefMatrix.congr_invSqrt_self Q₀
      have hN_coe (t : ℝ) : (N t : Matrix n n ℝ) = I₀ * (γ t : Matrix n n ℝ) * I₀ := by
        rw [Matrix.PosDefMatrix.coe_congr, hI₀t]
      have hγ_entry (l k : n) : Continuous (fun t ↦ (γ t : Matrix n n ℝ) l k) :=
        (continuous_apply k : Continuous fun r : n → ℝ ↦ r k).comp
          ((continuous_apply l : Continuous fun M : n → n → ℝ ↦ M l).comp hγ.continuous)
      have hN_cont : Continuous (fun t ↦ (N t : Matrix n n ℝ) - 1) := by
        simp_rw [hN_coe]
        refine Continuous.sub ?_ continuous_const
        exact continuous_pi fun i ↦ continuous_pi fun j ↦ by
          simp only [Matrix.mul_apply]
          exact continuous_finsetSum _ fun k _ ↦ Continuous.mul
            (continuous_finsetSum _ fun l _ ↦ Continuous.mul continuous_const (hγ_entry l k))
            continuous_const
      let η : ℝ := min (1 / 2 : ℝ) (δ / (8 * (v t₀ + 1)))
      have hη_pos : 0 < η := lt_min (by norm_num) (by
        have : 0 ≤ v t₀ := Matrix.PosDefMatrix.frobNorm_nonneg _
        positivity)
      have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
      have hη_lt_one : η < 1 := lt_of_le_of_lt hη_le_half (by norm_num)
      have h1_ball : ∀ᶠ t in 𝓝 t₀,
          Matrix.PosDefMatrix.frobNorm ((N t : Matrix n n ℝ) - 1) ≤ η := by
        have htend :
            Tendsto (fun t ↦ Matrix.PosDefMatrix.frobNorm ((N t : Matrix n n ℝ) - 1))
              (𝓝 t₀) (𝓝 0) := by
          have h0 : Matrix.PosDefMatrix.frobNorm ((N t₀ : Matrix n n ℝ) - 1) = 0 := by
            simp [hN_t₀, Matrix.PosDefMatrix.coe_one]
          rw [← h0]
          have hfc : Continuous
              (fun t ↦ Matrix.PosDefMatrix.frobNorm ((N t : Matrix n n ℝ) - 1)) := by
            refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
              continuous_finsetSum _ fun j _ ↦ ?_)
            exact (((continuous_apply j).comp (continuous_apply i)).comp hN_cont).pow 2
          exact hfc.tendsto t₀
        exact htend.eventually (Iic_mem_nhds hη_pos)
      have h2_deriv : ∀ᶠ t in 𝓝 t₀,
          Matrix.PosDefMatrix.frobNorm
            (((N t : Matrix n n ℝ) - 1) -
              (t - t₀) • (I₀ * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t₀ * I₀)) ≤
            (δ / 8) * |t - t₀| := by
        let g : ℝ → (n → n → ℝ) := fun s ↦ (γ s : Matrix n n ℝ)
        have hg_d : HasDerivAt g (deriv g t₀) t₀ :=
          (hγ.differentiable (by simp) t₀).hasDerivAt
        let L_conj : (n → n → ℝ) →L[ℝ] (n → n → ℝ) :=
          { toLinearMap :=
              { toFun := fun M i j ↦ (I₀ * Matrix.of M * I₀) i j
                map_add' := fun A B ↦ by
                  ext i j
                  change (I₀ * (Matrix.of A + Matrix.of B) * I₀) i j = _
                  rw [Matrix.mul_add, Matrix.add_mul]
                  rfl
                map_smul' := fun r A ↦ by
                  ext i j
                  change (I₀ * (r • Matrix.of A) * I₀) i j = _
                  rw [Matrix.mul_smul, Matrix.smul_mul]
                  rfl }
            cont := by
              refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
              simp only [Matrix.mul_apply]
              refine continuous_finsetSum _ fun k _ ↦ Continuous.mul
                (continuous_finsetSum _ fun l _ ↦ Continuous.mul continuous_const
                  ((continuous_apply k).comp (continuous_apply l)))
                continuous_const }
        let Nf : ℝ → n → n → ℝ := fun t i j ↦ (N t : Matrix n n ℝ) i j
        have hN_d : HasDerivAt Nf (L_conj (deriv g t₀)) t₀ := by
          have hcomp := L_conj.hasFDerivAt.comp_hasDerivAt t₀ hg_d
          have hfun : (L_conj ∘ g) = Nf := by
            funext t i j; exact (congrFun (congrFun (hN_coe t) i) j).symm
          rw [hfun] at hcomp
          exact hcomp
        have h_lim := (hasDerivAt_iff_isLittleO_nhds_zero.mp hN_d).bound
          (by positivity : 0 < δ / (8 * ((Fintype.card n : ℝ) + 1)))
        have ht_tend : Tendsto (fun t ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
          simpa only [sub_self] using (continuous_sub_right t₀).tendsto t₀
        filter_upwards [ht_tend.eventually h_lim] with t ht
        simp only [add_sub_cancel, Real.norm_eq_abs] at ht
        have hf := (frobNorm_le_card_mul_piNorm _).trans
          (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
        have hmat_eq : Matrix.of (Nf t - Nf t₀ - (t - t₀) • L_conj (deriv g t₀)) =
            ((N t : Matrix n n ℝ) - 1) -
              (t - t₀) • (I₀ * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t₀ * I₀) := by
          ext i j
          simp only [Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nf,
            hN_t₀, Matrix.PosDefMatrix.coe_one, Matrix.sub_apply, Matrix.smul_apply]
          rfl
        rw [hmat_eq] at hf
        have hc : (Fintype.card n : ℝ) * (δ / (8 * ((Fintype.card n : ℝ) + 1)) * |t - t₀|) ≤
            (δ / 8) * |t - t₀| := by
          have hcard : (Fintype.card n : ℝ) / ((Fintype.card n : ℝ) + 1) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith)
          calc (Fintype.card n : ℝ) * (δ / (8 * ((Fintype.card n : ℝ) + 1)) * |t - t₀|)
              = ((Fintype.card n : ℝ) / ((Fintype.card n : ℝ) + 1)) * ((δ / 8) * |t - t₀|) := by
                field_simp
            _ ≤ 1 * ((δ / 8) * |t - t₀|) := by
                exact mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = (δ / 8) * |t - t₀| := one_mul _
        exact hf.trans hc
      have h3_F : ∀ᶠ t in 𝓝 t₀, |F t - F t₀ - (t - t₀) * v t₀| ≤ (δ / 4) * |t - t₀| := by
        have h_lim := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hF_deriv t₀)).bound
          (by positivity : 0 < δ / 4)
        have ht_tend : Tendsto (fun t ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
          simpa only [sub_self] using (continuous_sub_right t₀).tendsto t₀
        filter_upwards [ht_tend.eventually h_lim] with t ht
        simpa only [add_sub_cancel, Real.norm_eq_abs, smul_eq_mul] using ht
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.nhds_basis_ball.eventually_iff.mp
        ((h1_ball.and h2_deriv).and h3_F)
      let t₁ : ℝ := min 1 (t₀ + r / 2)
      have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith)
      have ht₁_mem_ball : t₁ ∈ Metric.ball t₀ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_t₁)]
        linarith [min_le_right 1 (t₀ + r / 2)]
      obtain ⟨⟨h1_t₁, h2_t₁⟩, h3_t₁⟩ := hr_ball ht₁_mem_ball
      have ht_nn : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht₀_lt_t₁.le
      have hfrob_t₁ : Matrix.PosDefMatrix.frobNorm ((N t₁ : Matrix n n ℝ) - 1) ≤
          (t₁ - t₀) * v t₀ + (δ / 8) * (t₁ - t₀) := by
        let D₀ := I₀ * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t₀ * I₀
        have heq : (N t₁ : Matrix n n ℝ) - 1 =
            ((t₁ - t₀) • D₀) + (((N t₁ : Matrix n n ℝ) - 1) - (t₁ - t₀) • D₀) := by
          abel
        have htri : Matrix.PosDefMatrix.frobNorm ((N t₁ : Matrix n n ℝ) - 1) ≤
            Matrix.PosDefMatrix.frobNorm ((t₁ - t₀) • D₀) +
              Matrix.PosDefMatrix.frobNorm (((N t₁ : Matrix n n ℝ) - 1) - (t₁ - t₀) • D₀) := by
          calc Matrix.PosDefMatrix.frobNorm ((N t₁ : Matrix n n ℝ) - 1)
              = Matrix.PosDefMatrix.frobNorm
                  (((t₁ - t₀) • D₀) + (((N t₁ : Matrix n n ℝ) - 1) - (t₁ - t₀) • D₀)) := by
                conv_lhs => rw [heq]
            _ ≤ _ := frobNorm_add_le _ _
        rw [frobNorm_smul, abs_of_nonneg ht_nn] at htri
        rw [abs_of_nonneg ht_nn] at h2_t₁
        have hv_eq : Matrix.PosDefMatrix.frobNorm D₀ = v t₀ := rfl
        linarith
      have hdist_step : dist Q₀ (γ t₁) ≤ (F t₁ - F t₀) + δ * (t₁ - t₀) := by
        have hcongr : dist Q₀ (γ t₁) = dist (N t₁) 1 := by
          rw [← hN_t₀, dist_comm]
          exact (Matrix.PosDefMatrix.dist_congr I₀ Q₀.invSqrt.prop.isUnit (γ t₁) Q₀).symm
        have hbound := dist_one_right_le_inv_one_sub_mul_frobNorm (N t₁) hη_lt_one h1_t₁
        have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt_one
        have hinv_le : (1 - η)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀' h1η_pos]
          linarith
        have hinv_sub : ((1 - η)⁻¹ - 1) * v t₀ ≤ δ / 4 := by
          have hsub_eq : (1 - η)⁻¹ - 1 = η * (1 - η)⁻¹ := by
            field_simp [h1η_pos.ne']; ring
          have hv_nn : 0 ≤ v t₀ := Matrix.PosDefMatrix.frobNorm_nonneg _
          have hη_bound : η ≤ δ / (8 * (v t₀ + 1)) := min_le_right _ _
          calc ((1 - η)⁻¹ - 1) * v t₀
              = η * (1 - η)⁻¹ * v t₀ := by rw [hsub_eq]
            _ ≤ (δ / (8 * (v t₀ + 1))) * 2 * v t₀ := by gcongr
            _ = (δ / 4) * (v t₀ / (v t₀ + 1)) := by field_simp; ring
            _ ≤ (δ / 4) * 1 := by
                gcongr
                exact (div_le_one (by linarith)).mpr (by linarith)
            _ = δ / 4 := mul_one _
        have hF_step : (t₁ - t₀) * v t₀ ≤ (F t₁ - F t₀) + (δ / 4) * (t₁ - t₀) := by
          rw [abs_of_nonneg ht_nn] at h3_t₁
          linarith [(abs_le.mp h3_t₁).1]
        calc dist Q₀ (γ t₁) = dist (N t₁) 1 := hcongr
          _ ≤ (1 - η)⁻¹ * Matrix.PosDefMatrix.frobNorm ((N t₁ : Matrix n n ℝ) - 1) := hbound
          _ ≤ (1 - η)⁻¹ * ((t₁ - t₀) * v t₀ + (δ / 8) * (t₁ - t₀)) := by gcongr
          _ = (t₁ - t₀) * v t₀ + (((1 - η)⁻¹ - 1) * v t₀) * (t₁ - t₀) +
                ((1 - η)⁻¹ * (δ / 8)) * (t₁ - t₀) := by ring
          _ ≤ ((F t₁ - F t₀) + (δ / 4) * (t₁ - t₀)) + (δ / 4) * (t₁ - t₀) +
                (2 * (δ / 8)) * (t₁ - t₀) := by gcongr
          _ = (F t₁ - F t₀) + (3 / 4 : ℝ) * (δ * (t₁ - t₀)) := by ring
          _ ≤ (F t₁ - F t₀) + 1 * (δ * (t₁ - t₀)) := by
              have hδt : 0 ≤ δ * (t₁ - t₀) := mul_nonneg hδ.le ht_nn
              gcongr; norm_num
          _ = (F t₁ - F t₀) + δ * (t₁ - t₀) := by ring
      have ht₁_S : t₁ ∈ S := by
        refine ⟨⟨le_trans ht₀_mem.1.1 ht₀_lt_t₁.le, min_le_left _ _⟩, ?_⟩
        calc dist (γ 0) (γ t₁)
            ≤ dist (γ 0) Q₀ + dist Q₀ (γ t₁) := dist_triangle _ _ _
          _ ≤ (F t₀ + δ * t₀) + ((F t₁ - F t₀) + δ * (t₁ - t₀)) := add_le_add ht₀_mem.2 hdist_step
          _ = F t₁ + δ * t₁ := by ring
      have hle_sup := le_csSup hS_bdd ht₁_S
      exact not_lt_of_ge hle_sup ht₀_lt_t₁
    have h1S : (1 : ℝ) ∈ S := ht₀_eq ▸ ht₀_mem
    simpa only [mul_one] using h1S.2
  by_contra! hlt
  change F 1 < dist (γ 0) (γ 1) at hlt
  let δ : ℝ := (dist (γ 0) (γ 1) - F 1) / 2
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) two_pos
  have hle := hle_delta δ hδ_pos
  dsimp only [δ] at hle
  linarith

open scoped Matrix.Norms.L2Operator MatrixOrder in
private lemma geodesic_contDiff (P Q : Matrix.PosDefMatrix n) :
    ContDiff ℝ 1 (fun t i j ↦ (Matrix.PosDefMatrix.geodesic P Q t : Matrix n n ℝ) i j) := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let A : Matrix n n ℝ := (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)
  let H : Matrix n n ℝ := cfc Real.log
    ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
      (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  let g : ℝ → Matrix n n ℝ := fun t ↦ (Matrix.PosDefMatrix.geodesic P Q t : Matrix n n ℝ)
  have hg_eq : g = fun t ↦ A * NormedSpace.exp (t • H) * A := by
    funext t; exact Matrix.PosDefMatrix.coe_geodesic P Q t
  have hg_deriv (t : ℝ) : HasDerivAt g (A * (NormedSpace.exp (t • H) * H) * A) t := by
    rw [hg_eq]
    exact ((hasDerivAt_exp_smul_const H t).const_mul A).mul_const A
  have hg_cd : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hg_deriv t).differentiableAt, ?_⟩
    have hderiv_eq : deriv g = fun t ↦ A * (NormedSpace.exp (t • H) * H) * A := by
      funext t; exact (hg_deriv t).deriv
    rw [hderiv_eq]
    have hexp_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • H)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const H t).continuousAt
    exact (continuous_const.mul (hexp_cont.mul continuous_const)).mul continuous_const
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  let E : Matrix n n ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact E.contDiff.comp hg_cd

/-- The Fisher–Rao distance equals `1 / √2` times the affine-invariant metric distance on
`Matrix.PosDefMatrix n`. -/
theorem fisherRaoDist_eq_inv_sqrt_two_mul_dist (P Q : Matrix.PosDefMatrix n) :
    fisherRaoDist P Q = (Real.sqrt 2)⁻¹ * dist P Q := by
  let S_len : Set ℝ := {L : ℝ | ∃ γ : ℝ → Matrix.PosDefMatrix n,
    ContDiff ℝ 1 (fun t i j ↦ (γ t : Matrix n n ℝ) i j) ∧
      γ 0 = P ∧ γ 1 = Q ∧ L = fisherRaoCurveLength γ}
  have hlen_eq (γ : ℝ → Matrix.PosDefMatrix n) :
      fisherRaoCurveLength γ =
        (Real.sqrt 2)⁻¹ * ∫ t in (0 : ℝ)..1,
          Matrix.PosDefMatrix.frobNorm
            (((γ t).invSqrt : Matrix n n ℝ) * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t *
              ((γ t).invSqrt : Matrix n n ℝ)) := by
    rw [fisherRaoCurveLength_def]
    have hpoint (t : ℝ) :
        Real.sqrt (fisherInfoGaussian (γ t) (deriv (fun s ↦ (γ s : Matrix n n ℝ)) t)
          (deriv (fun s ↦ (γ s : Matrix n n ℝ)) t)) =
          (Real.sqrt 2)⁻¹ * Matrix.PosDefMatrix.frobNorm
            (((γ t).invSqrt : Matrix n n ℝ) * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t *
              ((γ t).invSqrt : Matrix n n ℝ)) := by
      have hHerm := isHermitian_deriv_posDefMatrix γ t
      rw [fisherInfoGaussian_eq_half_traceMetric (γ t) hHerm hHerm,
        traceMetric_self_eq_frobNormSq (γ t) hHerm,
        ← Matrix.PosDefMatrix.frobNorm_sq, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (Matrix.PosDefMatrix.frobNorm_nonneg _), one_div, Real.sqrt_inv]
    simp_rw [hpoint, intervalIntegral.integral_const_mul]
  let γ₀ : ℝ → Matrix.PosDefMatrix n := Matrix.PosDefMatrix.geodesic P Q
  have hγ₀_cd : ContDiff ℝ 1 (fun t i j ↦ (γ₀ t : Matrix n n ℝ) i j) :=
    geodesic_contDiff P Q
  have hγ₀_len : fisherRaoCurveLength γ₀ = (Real.sqrt 2)⁻¹ * dist P Q := by
    rw [fisherRaoCurveLength_def]
    have hpoint (t : ℝ) :
        Real.sqrt (fisherInfoGaussian (γ₀ t) (deriv (fun s ↦ (γ₀ s : Matrix n n ℝ)) t)
          (deriv (fun s ↦ (γ₀ s : Matrix n n ℝ)) t)) = (Real.sqrt 2)⁻¹ * dist P Q := by
      have hHerm := isHermitian_deriv_posDefMatrix γ₀ t
      rw [fisherInfoGaussian_eq_half_traceMetric (γ₀ t) hHerm hHerm,
        Matrix.PosDefMatrix.geodesic_speed, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq dist_nonneg, one_div, Real.sqrt_inv]
    simp_rw [hpoint, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hγ₀_mem : (Real.sqrt 2)⁻¹ * dist P Q ∈ S_len :=
    ⟨γ₀, hγ₀_cd, Matrix.PosDefMatrix.geodesic_zero P Q, Matrix.PosDefMatrix.geodesic_one P Q,
      hγ₀_len.symm⟩
  have h_lb : ∀ L ∈ S_len, (Real.sqrt 2)⁻¹ * dist P Q ≤ L := by
    rintro L ⟨γ, hγ_cd, hγ0, hγ1, rfl⟩
    rw [hlen_eq γ]
    have hdist := dist_le_curveLength_aux hγ_cd
    rw [hγ0, hγ1] at hdist
    exact mul_le_mul_of_nonneg_left hdist (by positivity)
  rw [fisherRaoDist_def]
  exact le_antisymm (csInf_le ⟨0, fun L hL ↦ le_trans (by positivity) (h_lb L hL)⟩ hγ₀_mem)
    (le_csInf ⟨_, hγ₀_mem⟩ h_lb)

open scoped MatrixOrder in
private lemma forstnerDistSq_eq_dist_sq {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    Matrix.forstnerDistSq Q P = dist (⟨P, hP⟩ : Matrix.PosDefMatrix n) ⟨Q, hQ⟩ ^ 2 := by
  let Q₀ : Matrix.PosDefMatrix n := ⟨Q, hQ⟩
  let P₀ : Matrix.PosDefMatrix n := ⟨P, hP⟩
  have hQ_inv_sqrt : (CFC.sqrt Q)⁻¹ = Q ^ (-(1 / 2 : ℝ)) := by
    have h1 : CFC.sqrt Q = (Q₀.sqrt : Matrix n n ℝ) := by
      rw [CFC.sqrt_eq_rpow, Matrix.PosDefMatrix.coe_sqrt, Matrix.PosDefMatrix.coe_mk]
    rw [h1]
    have hinv : (Q₀.sqrt : Matrix n n ℝ)⁻¹ = (Q₀.invSqrt : Matrix n n ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      exact Q₀.sqrt_mul_invSqrt
    rw [hinv, Matrix.PosDefMatrix.coe_invSqrt, Matrix.PosDefMatrix.coe_mk]
  have hmid : Matrix.forstnerMiddle Q P = Q ^ (-(1 / 2 : ℝ)) * P * Q ^ (-(1 / 2 : ℝ)) := by
    rw [Matrix.forstnerMiddle_def, hQ_inv_sqrt]
  set Z := Matrix.forstnerMiddle Q P
  have hc_herm : (cfc Real.log Z).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Z)
  have hcfc_sq : (cfc Real.log Z)ᵀ * cfc Real.log Z = cfc (fun t : ℝ ↦ Real.log t ^ 2) Z := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hc_herm.eq,
      ← cfc_mul Real.log Real.log Z (Z.finite_real_spectrum.continuousOn _)
        (Z.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun t _ ↦ (sq (Real.log t)).symm
  rw [dist_comm, Matrix.PosDefMatrix.dist_def, Matrix.PosDefMatrix.coe_mk,
    Matrix.PosDefMatrix.coe_mk, ← hmid, Matrix.PosDefMatrix.frobNorm_sq,
    Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hcfc_sq,
    Matrix.forstnerDistSq_def, RCLike.re_to_real]

/-- **Lemma**: for positive definite `P, Q : Matrix (Fin p) (Fin p) ℝ`,
the squared Gaussian Fisher–Rao distance equals one half of the Fisher–Rao matrix divergence:
`fisherRaoDist ⟨P, hP⟩ ⟨Q, hQ⟩ ^ 2 = (1 / 2) * (matrixDiv .fisherRao P Q).untopD 0`. -/
theorem lem_FR_Gauss {p : ℕ} {P Q : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    fisherRaoDist ⟨P, hP⟩ ⟨Q, hQ⟩ ^ 2 = (1 / 2 : ℝ) * (matrixDiv .fisherRao P Q).untopD 0 := by
  rw [fisherRaoDist_eq_inv_sqrt_two_mul_dist, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num), one_div,
    matrixDiv_fisherRao hP hQ, WithTop.untopD_coe, forstnerDistSq_eq_dist_sq hP hQ]

end FisherRaoDistance

end

end Papers.arxiv_2405_20124
