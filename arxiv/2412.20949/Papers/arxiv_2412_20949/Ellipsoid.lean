module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "A Vector Bernstein
   Inequality for Self-Normalized Martingales", arXiv:2412.20949 (v1, 2024-12-30),
   https://arxiv.org/abs/2412.20949v1. Original paper copyright (c) 2024 Ingvar Ziemann, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2412_20949.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ellipsoidal Distributions, Covariance, KL Volume Ratio, and Ellipsoid Inclusion

This file develops the geometry and Lebesgue conditional uniform distributions (`volume[|·]`) on
centered and shifted ellipsoids in $\mathbb{R}^d$ (for all $d \in \mathbb{N}$, including $d = 0$),
proves the ellipsoid covariance formula, the Kullback-Leibler volume-ratio identity for nested
ellipsoids, the expectation of the regularized self-normalized quadratic form, and the posterior-in-
prior ellipsoid inclusion governed by the weight $\alpha$ under standard Lean axioms for
arXiv:2412.20949v1.

Note that Mathlib's `ProbabilityTheory.uniformOn` conditions counting measure (`Measure.count[|s]`),
whereas continuous uniform distributions with respect to Lebesgue measure on $\mathbb{R}^d$ are
represented canonically by `volume[|s]` (`ProbabilityTheory.cond volume s`, paired with
`MeasureTheory.pdf.IsUniform`).

## Main declarations

* `Papers.arxiv_2412_20949.ellipsoid`, `Papers.arxiv_2412_20949.shiftedEllipsoid`: centered
  ellipsoid $\{x \in \mathbb{R}^d : x^\top S^{-1} x \le 1\}$ and shifted ellipsoid
  $\{x \in \mathbb{R}^d : (x - c)^\top S^{-1} (x - c) \le 1\}$.
* `Papers.arxiv_2412_20949.ellipsoid_eq_image_closedBall`,
  `Papers.arxiv_2412_20949.volume_ellipsoid`,
  `Papers.arxiv_2412_20949.volume_shiftedEllipsoid`: representation of `ellipsoid S` as
  $S^{1/2}(B_1)$, volume scaling by $\sqrt{\det S}$, and probability-measure properties of
  `volume[|ellipsoid S]` and `volume[|shiftedEllipsoid c S]`.
* `Papers.arxiv_2412_20949.covariance_cond_closedBall_one`,
  `Papers.arxiv_2412_20949.covariance_cond_ellipsoid`,
  `Papers.arxiv_2412_20949.integral_vecOuter_of_hasLaw_cond_ellipsoid`,
  `Papers.arxiv_2412_20949.integral_vecOuter_of_isUniform_ellipsoid`: second-moment identity
  $\mathbb{E}[U U^\top] = (d + 2)^{-1} S$ for $U$ uniformly distributed over `ellipsoid S`.
* `Papers.arxiv_2412_20949.integral_mahalanobisSq_sub_cond_shiftedEllipsoid`,
  `Papers.arxiv_2412_20949.integral_selfNormQuadForm_cond_shiftedEllipsoid`: expectation of
  general quadratic forms and of the regularized self-normalized quadratic process under the
  shifted-ellipsoid uniform posterior.
* `Papers.arxiv_2412_20949.toReal_klDiv_cond_shiftedEllipsoid`,
  `Papers.arxiv_2412_20949.toReal_klDiv_cond_ellipsoid`: exact Kullback-Leibler divergence
  $\frac{1}{2} \log(\det S_\pi / \det S_\rho)$ between uniform distributions on nested ellipsoids.
* `Papers.arxiv_2412_20949.bernsteinAlpha`,
  `Papers.arxiv_2412_20949.shiftedEllipsoid_subset_ellipsoid_of_bernsteinAlpha`,
  `Papers.arxiv_2412_20949.mahalanobisSq_le_sq_of_mem_ellipsoid_prior`,
  `Papers.arxiv_2412_20949.trace_add_log_det_prior_posterior_le`: the adaptive weight $\alpha$,
  posterior-in-prior ellipsoid inclusion, Bernstein domain containment for the prior ellipsoid, and
  trace-determinant cancellation.

## Source correspondence

* Ellipsoidal prior $\pi$, shifted ellipsoidal posterior $\rho$, KL divergence on the inclusion
  event, quadratic expectation, and trace-determinant cancellation: Section 2.2.
* Definition of $\alpha$ and ellipsoid inclusion via Mahalanobis triangle / Young optimization:
  Section 1.1 and Section 2.2.
* Covariance of the uniform distribution on an ellipsoid: Section 3.
* Kullback-Leibler divergence between uniform distributions on nested ellipsoids: Section 3.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace ENNReal Pointwise

namespace Papers.arxiv_2412_20949

/-! ### 1. Ellipsoids, volumes, and Lebesgue conditional uniform distributions -/

section EllipsoidGeometry

/-- Centered ellipsoid $\{x \in \mathbb{R}^d : x^\top \Sigma^{-1} x \le 1\}$. -/
def ellipsoid {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | mahalanobisSq S⁻¹ x ≤ 1}

/-- Shifted ellipsoid $\{x \in \mathbb{R}^d : (x - c)^\top \Sigma^{-1} (x - c) \le 1\}$ centered at
$c \in \mathbb{R}^d$. -/
def shiftedEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | mahalanobisSq S⁻¹ (x - c) ≤ 1}

lemma ellipsoid_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    ellipsoid S = {x | mahalanobisSq S⁻¹ x ≤ 1} := rfl

lemma shiftedEllipsoid_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    shiftedEllipsoid c S = {x | mahalanobisSq S⁻¹ (x - c) ≤ 1} := rfl

@[simp, grind =]
lemma mem_ellipsoid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ ellipsoid S ↔ mahalanobisSq S⁻¹ x ≤ 1 := Iff.rfl

@[simp, grind =]
lemma mem_shiftedEllipsoid {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ shiftedEllipsoid c S ↔ mahalanobisSq S⁻¹ (x - c) ≤ 1 := Iff.rfl

lemma zero_mem_ellipsoid {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ ellipsoid S := by simp

lemma center_mem_shiftedEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : c ∈ shiftedEllipsoid c S := by simp

@[simp]
lemma shiftedEllipsoid_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    shiftedEllipsoid 0 S = ellipsoid S := by ext x; simp

/-- The shifted ellipsoid is the translation $c + \mathrm{ellipsoid}(S)$. -/
lemma shiftedEllipsoid_eq_vadd {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    shiftedEllipsoid c S = c +ᵥ ellipsoid S := by
  ext x
  simp only [mem_shiftedEllipsoid, Set.mem_vadd_set, mem_ellipsoid, vadd_eq_add]
  exact ⟨fun hx ↦ ⟨x - c, hx, add_sub_cancel c x⟩,
    fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, add_sub_cancel_left]⟩

/-- Image representation of `shiftedEllipsoid c S` under $y \mapsto c + y$. -/
lemma shiftedEllipsoid_eq_image_add {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    shiftedEllipsoid c S = (fun y ↦ c + y) '' ellipsoid S := by
  rw [shiftedEllipsoid_eq_vadd]; rfl

private lemma continuous_mahalanobisSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (mahalanobisSq M) := by
  have heq : mahalanobisSq M = fun x ↦ ⟪x, M.toEuclideanLin x⟫ := funext (mahalanobisSq_def M)
  rw [heq]
  exact continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional

/-- Every centered ellipsoid is closed in $\mathbb{R}^d$. -/
theorem isClosed_ellipsoid {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : IsClosed (ellipsoid S) :=
  isClosed_le (continuous_mahalanobisSq S⁻¹) continuous_const

/-- Every shifted ellipsoid is closed in $\mathbb{R}^d$. -/
theorem isClosed_shiftedEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : IsClosed (shiftedEllipsoid c S) :=
  isClosed_le ((continuous_mahalanobisSq S⁻¹).comp (continuous_id.sub continuous_const))
    continuous_const

/-- Every centered ellipsoid is Borel measurable in $\mathbb{R}^d$. -/
theorem measurableSet_ellipsoid {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    MeasurableSet (ellipsoid S) :=
  (isClosed_ellipsoid S).measurableSet

/-- Every shifted ellipsoid is Borel measurable in $\mathbb{R}^d$. -/
theorem measurableSet_shiftedEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : MeasurableSet (shiftedEllipsoid c S) :=
  (isClosed_shiftedEllipsoid c S).measurableSet

private lemma det_sqrt_eq_sqrt_det {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).det = √S.det := by
  rw [hS.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hS.posSemidef.det_nonneg]; simp

private lemma isUnit_det_sqrt_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det := by
  rw [det_sqrt_eq_sqrt_det hS]
  exact (Real.sqrt_pos.mpr (det_pos_of_posDef hS)).ne'.isUnit

private lemma sqrt_mul_inv_mul_sqrt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * S⁻¹ * CFC.sqrt S = 1 := by
  let A := CFC.sqrt S
  have hA_sq : A * A = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hA_unit : IsUnit A.det := isUnit_det_sqrt_of_posDef hS
  have hS_inv : S⁻¹ = A⁻¹ * A⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc S * (A⁻¹ * A⁻¹) = A * (A * A⁻¹) * A⁻¹ := by rw [← hA_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [A.mul_nonsing_inv hA_unit, Matrix.mul_one, A.mul_nonsing_inv hA_unit]
  calc A * S⁻¹ * A = (A * A⁻¹) * (A⁻¹ * A) := by rw [hS_inv]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [A.mul_nonsing_inv hA_unit, A.nonsing_inv_mul hA_unit, Matrix.mul_one]

private lemma det_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det M.toEuclideanLin = M.det := by
  rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- For positive definite $S$, `ellipsoid S` is the image of the closed Euclidean unit ball under
the symmetric square root $S^{1/2}$. -/
theorem ellipsoid_eq_image_closedBall {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ellipsoid S = (CFC.sqrt S).toEuclideanLin ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  let A := CFC.sqrt S
  have hA_symm : A.IsSymm := isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg S).posSemidef.isHermitian
  have hA_unit : IsUnit A.det := isUnit_det_sqrt_of_posDef hS
  have hnorm_sq : ∀ y : EuclideanSpace ℝ (Fin d),
      mahalanobisSq S⁻¹ (A.toEuclideanLin y) = ‖y‖ ^ 2 := fun y ↦ by
    rw [mahalanobisSq_toEuclideanLin_symm hA_symm, sqrt_mul_inv_mul_sqrt hS, mahalanobisSq_one]
  have hAAinv : ∀ v : EuclideanSpace ℝ (Fin d), A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
    intro v
    have hmul : (A * A⁻¹).toEuclideanLin v = A.toEuclideanLin (A⁻¹.toEuclideanLin v) := by
      ext i; simp [Matrix.ofLp_toLpLin, Matrix.mulVec_mulVec]
    rw [← hmul, A.mul_nonsing_inv hA_unit]; ext i; simp
  ext x
  simp only [mem_ellipsoid, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun hx ↦ ⟨A⁻¹.toEuclideanLin x, ?_, hAAinv x⟩, ?_⟩
  · have hsq : ‖A⁻¹.toEuclideanLin x‖ ^ 2 ≤ 1 := by rwa [← hnorm_sq, hAAinv x]
    nlinarith [norm_nonneg (A⁻¹.toEuclideanLin x)]
  · rintro ⟨y, hy, rfl⟩; rw [hnorm_sq]; nlinarith [norm_nonneg y]

/-- For positive definite $S$, `ellipsoid S` is compact in $\mathbb{R}^d$. -/
theorem isCompact_ellipsoid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsCompact (ellipsoid S) := by
  rw [ellipsoid_eq_image_closedBall hS]
  exact (isCompact_closedBall 0 1).image (CFC.sqrt S).toEuclideanLin.continuous_of_finiteDimensional

/-- For positive definite $S$, `shiftedEllipsoid c S` is compact in $\mathbb{R}^d$. -/
theorem isCompact_shiftedEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsCompact (shiftedEllipsoid c S) := by
  rw [shiftedEllipsoid_eq_image_add]
  exact (isCompact_ellipsoid hS).image (continuous_const.add continuous_id)

/-- Volume of `ellipsoid S` for positive definite $S$:
$\mathrm{vol}(\mathrm{ellipsoid}(S)) = \sqrt{\det S} \cdot \mathrm{vol}(B_1)$. -/
theorem volume_ellipsoid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    volume (ellipsoid S) =
      ENNReal.ofReal (√S.det) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [ellipsoid_eq_image_closedBall hS, Measure.addHaar_image_linearMap, det_toEuclideanLin,
    det_sqrt_eq_sqrt_det hS, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Translation invariance of volume for `shiftedEllipsoid c S`. -/
theorem volume_shiftedEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    volume (shiftedEllipsoid c S) = volume (ellipsoid S) := by
  rw [shiftedEllipsoid_eq_image_add, image_add_left, measure_preimage_add]

private lemma volume_closedBall_one_pos (d : ℕ) :
    0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
    (measure_mono Metric.ball_subset_closedBall)

private lemma volume_closedBall_one_ne_top (d : ℕ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne

/-- Positive Lebesgue volume of `ellipsoid S` for positive definite $S$ in every dimension
$d \in \mathbb{N}$ (including $d = 0$). -/
theorem volume_ellipsoid_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    0 < volume (ellipsoid S) := by
  rw [volume_ellipsoid hS]
  exact ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (det_pos_of_posDef hS))).ne'
    (volume_closedBall_one_pos d).ne'

/-- Finite Lebesgue volume of `ellipsoid S` for positive definite $S$ in every dimension
$d \in \mathbb{N}$. -/
theorem volume_ellipsoid_ne_top {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    volume (ellipsoid S) ≠ ⊤ :=
  (isCompact_ellipsoid hS).measure_lt_top.ne

/-- Positive Lebesgue volume of `shiftedEllipsoid c S` for positive definite $S$ in every
dimension $d \in \mathbb{N}$ (including $d = 0$). -/
theorem volume_shiftedEllipsoid_pos {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    0 < volume (shiftedEllipsoid c S) := by
  rw [volume_shiftedEllipsoid]; exact volume_ellipsoid_pos hS

/-- Finite Lebesgue volume of `shiftedEllipsoid c S` for positive definite $S$ in every
dimension $d \in \mathbb{N}$. -/
theorem volume_shiftedEllipsoid_ne_top {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    volume (shiftedEllipsoid c S) ≠ ⊤ := by
  rw [volume_shiftedEllipsoid]; exact volume_ellipsoid_ne_top hS

private lemma isProbabilityMeasure_cond_closedBall_one (d : ℕ) :
    IsProbabilityMeasure (volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) :=
  cond_isProbabilityMeasure_of_finite (volume_closedBall_one_pos d).ne'
    (volume_closedBall_one_ne_top d)

/-- For positive definite $S$, the Lebesgue conditional measure `volume[|ellipsoid S]` is a
probability measure on $\mathbb{R}^d$ (for all $d \in \mathbb{N}$, including $d = 0$). -/
theorem isProbabilityMeasure_cond_ellipsoid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    IsProbabilityMeasure (volume[|ellipsoid S]) :=
  cond_isProbabilityMeasure_of_finite (volume_ellipsoid_pos hS).ne' (volume_ellipsoid_ne_top hS)

/-- For positive definite $S$, the Lebesgue conditional measure `volume[|shiftedEllipsoid c S]` is
a probability measure on $\mathbb{R}^d$ (for all $d \in \mathbb{N}$, including $d = 0$). -/
theorem isProbabilityMeasure_cond_shiftedEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsProbabilityMeasure (volume[|shiftedEllipsoid c S]) :=
  cond_isProbabilityMeasure_of_finite (volume_shiftedEllipsoid_pos c hS).ne'
    (volume_shiftedEllipsoid_ne_top c hS)

/-- The Lebesgue uniform measure `volume[|ellipsoid S]` assigns zero mass to `(ellipsoid S)ᶜ`. -/
@[simp]
theorem cond_ellipsoid_compl_eq_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (volume[|ellipsoid S]) (ellipsoid S)ᶜ = 0 := by
  rw [cond_apply (measurableSet_ellipsoid S), Set.inter_compl_self, measure_empty, mul_zero]

/-- The Lebesgue uniform measure `volume[|shiftedEllipsoid c S]` assigns zero mass to
`(shiftedEllipsoid c S)ᶜ`. -/
@[simp]
theorem cond_shiftedEllipsoid_compl_eq_zero {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    (volume[|shiftedEllipsoid c S]) (shiftedEllipsoid c S)ᶜ = 0 := by
  rw [cond_apply (measurableSet_shiftedEllipsoid c S), Set.inter_compl_self, measure_empty,
    mul_zero]

end EllipsoidGeometry

/-! ### 2. Covariance and quadratic moments on ellipsoids -/

section EllipsoidMoments

private lemma integrable_of_continuous_cond_compact {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : Continuous g) :
    Integrable g (volume[|K]) := by
  by_cases h0 : volume K = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0]; exact integrable_zero_measure
  · exact (hg.continuousOn.integrableOn_compact hK).integrable.smul_measure
      (ENNReal.inv_ne_top.mpr h0)

private lemma measurePreserving_linearIsometryEquiv_cond_closedBall {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving e
      (volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1])
      (volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) := by
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hB₁ : MeasurableSet B₁ := measurableSet_closedBall
  have hpre : e ⁻¹' B₁ = B₁ := by ext x; simp [B₁, Metric.mem_closedBall, dist_zero_right]
  refine ⟨e.continuous.measurable, Measure.ext fun T hT ↦ ?_⟩
  rw [Measure.map_apply e.continuous.measurable hT, cond_apply hB₁, cond_apply hB₁]
  congr 1
  calc volume (B₁ ∩ e ⁻¹' T) = volume (e ⁻¹' (B₁ ∩ T)) := by rw [Set.preimage_inter, hpre]
    _ = volume (B₁ ∩ T) :=
        e.measurePreserving.measure_preimage (hB₁.inter hT).nullMeasurableSet

private lemma integral_comp_linearIsometryEquiv_cond_closedBall {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y, g (e y) ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) =
      ∫ y, g y ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) :=
  (measurePreserving_linearIsometryEquiv_cond_closedBall e).integral_comp'
    (f := e.toMeasurableEquiv) g

private lemma integral_id_cond_closedBall_one (d : ℕ) :
    ∫ y, y ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) = 0 := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
  have h := integral_comp_linearIsometryEquiv_cond_closedBall e (fun y ↦ y)
  have hneg : ∫ y, e y ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) =
      - ∫ y, y ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) := by
    simpa [e] using integral_neg (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
  rw [hneg] at h
  ext i
  have hi := congr_fun (congr_arg WithLp.ofLp h) i
  simp at hi ⊢
  linarith

private noncomputable def coordSignFlip {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 (Function.update y.ofLp i (-y.ofLp i))
  invFun y := WithLp.toLp 2 (Function.update y.ofLp i (-y.ofLp i))
  map_add' x y := by
    ext k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  map_smul' c x := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [mul_neg]
    · simp [hk]
  left_inv y := by ext k; by_cases hk : k = i <;> simp [hk]
  right_inv y := by ext k; by_cases hk : k = i <;> simp [hk]
  norm_map' y := by
    simp only [PiLp.norm_eq_of_L2]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = i <;> simp [hk]

private noncomputable def coordSwap {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private lemma integral_mul_coord_cond_closedBall_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∫ y, y.ofLp i * y.ofLp j
      ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) = 0 := by
  have h := integral_comp_linearIsometryEquiv_cond_closedBall (coordSignFlip i)
    (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i * y.ofLp j)
  have hflip : ∀ y : EuclideanSpace ℝ (Fin d),
      (coordSignFlip i y).ofLp i * (coordSignFlip i y).ofLp j = -(y.ofLp i * y.ofLp j) :=
    fun y ↦ by simp [coordSignFlip, Function.update_of_ne hij.symm]
  simp_rw [hflip, integral_neg] at h
  linarith

private lemma integral_sq_coord_cond_closedBall_eq {d : ℕ} (i j : Fin d) :
    ∫ y, (y.ofLp i) ^ 2 ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) =
      ∫ y, (y.ofLp j) ^ 2 ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) := by
  have h := integral_comp_linearIsometryEquiv_cond_closedBall (coordSwap i j)
    (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp j) ^ 2)
  have hswap : ∀ y : EuclideanSpace ℝ (Fin d), (coordSwap i j y).ofLp j = y.ofLp i :=
    fun y ↦ by simp [coordSwap]
  simpa [hswap] using h

private lemma integral_norm_sq_cond_closedBall_one (d : ℕ) :
    ∫ y, ‖y‖ ^ 2 ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) =
      (d : ℝ) / ((d : ℝ) + 2) := by
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  let μ₁ := volume[|B₁]
  have _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_cond_closedBall_one d
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; simp [Real.volume_Ioc]⟩
  let P : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | ‖p.1‖ < √p.2}
  have hP_meas : MeasurableSet P :=
    measurableSet_lt (continuous_norm.measurable.comp measurable_fst)
      (Real.continuous_sqrt.measurable.comp measurable_snd)
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := P.indicator fun _ ↦ (1 : ℝ)
  have hF_int : Integrable F (μ₁.prod ν) := (integrable_const (1 : ℝ)).indicator hP_meas
  have hfub : ∫ y, (∫ t, F (y, t) ∂ν) ∂μ₁ = ∫ t, (∫ y, F (y, t) ∂μ₁) ∂ν :=
    (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
  have hlhs_ae : (fun y ↦ ∫ t, F (y, t) ∂ν) =ᵐ[μ₁] fun y ↦ 1 - ‖y‖ ^ 2 := by
    filter_upwards [ae_cond_mem (μ := volume) (s := B₁) measurableSet_closedBall] with y hy
    have hy_norm : ‖y‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hy
    have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hmeas_y : MeasurableSet {t : ℝ | ‖y‖ < √t} :=
      measurableSet_lt measurable_const Real.continuous_sqrt.measurable
    have hset : {t : ℝ | ‖y‖ < √t} ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (‖y‖ ^ 2) 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
      exact ⟨fun ⟨hlt, _, ht1⟩ ↦ ⟨(Real.lt_sqrt (norm_nonneg y)).mp hlt, ht1⟩,
        fun ⟨hsq, ht1⟩ ↦ ⟨(Real.lt_sqrt (norm_nonneg y)).mpr hsq,
          lt_of_le_of_lt (sq_nonneg ‖y‖) hsq, ht1⟩⟩
    have hF_y : (fun t ↦ F (y, t)) = {t : ℝ | ‖y‖ < √t}.indicator fun _ ↦ (1 : ℝ) := rfl
    rw [hF_y, integral_indicator hmeas_y, integral_const,
      measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      measureReal_restrict_apply hmeas_y, hset, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  have hint_norm_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) μ₁ :=
    integrable_of_continuous_cond_compact (isCompact_closedBall 0 1) (continuous_norm.pow 2)
  have hlhs : ∫ y, (∫ t, F (y, t) ∂ν) ∂μ₁ = 1 - ∫ y, ‖y‖ ^ 2 ∂μ₁ := by
    rw [integral_congr_ae hlhs_ae, integral_sub (integrable_const 1) hint_norm_sq, integral_const,
      probReal_univ, one_smul]
  have hrhs_ae : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∫ y, F (y, t) ∂μ₁ = t ^ ((d : ℝ) / 2) := by
    intro t ht; rw [Set.mem_Ioc] at ht
    have hrt_pos : 0 < √t := Real.sqrt_pos.mpr ht.1
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) √t ⊆ B₁ :=
      (Metric.ball_subset_ball (Real.sqrt_le_one.mpr ht.2)).trans Metric.ball_subset_closedBall
    have hvol_ball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) √t) =
        ENNReal.ofReal ((√t) ^ d) * volume B₁ := by
      rw [Measure.addHaar_ball_of_pos volume 0 hrt_pos, finrank_euclideanSpace_fin,
        ← Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]
    have hprob_ball : μ₁ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) √t) =
        ENNReal.ofReal ((√t) ^ d) := by
      rw [cond_apply measurableSet_closedBall, Set.inter_eq_right.mpr hball_sub, hvol_ball,
        mul_comm (ENNReal.ofReal _), ← mul_assoc,
        ENNReal.inv_mul_cancel (volume_closedBall_one_pos d).ne'
          (volume_closedBall_one_ne_top d), one_mul]
    have hpow_eq : (√t) ^ d = t ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, one_div_mul_eq_div]
    have hF_t : (fun y ↦ F (y, t)) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) √t).indicator fun _ ↦ (1 : ℝ) := by
      ext y
      by_cases hy : ‖y‖ < √t <;> simp [F, P, Set.indicator, hy, Metric.mem_ball, dist_zero_right]
    rw [hF_t, integral_indicator Metric.isOpen_ball.measurableSet, integral_const,
      measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul, mul_one,
      measureReal_def, hprob_ball, ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg t) d),
      hpow_eq]
  have hrhs : ∫ t, (∫ y, F (y, t) ∂μ₁) ∂ν = 2 / ((d : ℝ) + 2) := by
    have hd_gt : (-1 : ℝ) < (d : ℝ) / 2 := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
      linarith
    rw [setIntegral_congr_fun measurableSet_Ioc hrhs_ae,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hd_gt)]
    have hpos : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
    rw [Real.one_rpow, Real.zero_rpow hpos.ne', sub_zero]
    field_simp
  rw [hlhs, hrhs] at hfub; field_simp at hfub ⊢; linarith

private lemma integral_sq_coord_cond_closedBall (d : ℕ) (i : Fin d) :
    ∫ y, (y.ofLp i) ^ 2 ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) =
      ((d : ℝ) + 2)⁻¹ := by
  let μ₁ := volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]
  have hd_pos : 0 < d := Fin.pos i
  have hint : ∀ j : Fin d, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp j) ^ 2) μ₁ :=
    fun j ↦ integrable_of_continuous_cond_compact (isCompact_closedBall 0 1)
      (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).pow 2)
  have hsum : ∫ y, ‖y‖ ^ 2 ∂μ₁ = ∑ j : Fin d, ∫ y, (y.ofLp j) ^ 2 ∂μ₁ := by
    have hnorm : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 = ∑ j : Fin d, (y.ofLp j) ^ 2 := fun y ↦ by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    exact integral_finsetSum Finset.univ fun j _ ↦ hint j
  have heq : ∑ j : Fin d, ∫ y, (y.ofLp j) ^ 2 ∂μ₁ = (d : ℝ) * ∫ y, (y.ofLp i) ^ 2 ∂μ₁ := by
    calc ∑ j : Fin d, ∫ y, (y.ofLp j) ^ 2 ∂μ₁
        = ∑ _j : Fin d, ∫ y, (y.ofLp i) ^ 2 ∂μ₁ :=
            Finset.sum_congr rfl fun j _ ↦ integral_sq_coord_cond_closedBall_eq j i
      _ = (d : ℝ) * ∫ y, (y.ofLp i) ^ 2 ∂μ₁ := by simp
  rw [integral_norm_sq_cond_closedBall_one d, heq] at hsum
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  field_simp at hsum ⊢; linarith

private lemma continuous_vecOuter' {d : ℕ} :
    Continuous (vecOuter : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) := by
  have heq : (vecOuter : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) =
      fun x ↦ Matrix.of fun i j ↦ x.ofLp i * x.ofLp j := funext vecOuter_def
  rw [heq]
  exact continuous_matrix fun i j ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

private lemma integral_matrix_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {f : Ω → Matrix (Fin d) (Fin d) ℝ} (hf : Integrable f μ) (i j : Fin d) :
    (∫ ω, f ω ∂μ) i j = ∫ ω, f ω i j ∂μ := by
  let Lₗ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := ⟨Lₗ, Lₗ.continuous_of_finiteDimensional⟩
  exact (L.integral_comp_comm hf).symm

/-- Covariance of the uniform distribution on the closed Euclidean unit ball in $\mathbb{R}^d$
(valid for all $d \in \mathbb{N}$, including $d = 0$):
$\int_{B_1} y y^\top\,\mathrm{d}\mu_1(y) = (d + 2)^{-1} I_d$. -/
theorem covariance_cond_closedBall_one (d : ℕ) :
    ∫ y, vecOuter y ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) =
      ((d : ℝ) + 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let μ₁ := volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]
  have hint : Integrable (vecOuter : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) μ₁ :=
    integrable_of_continuous_cond_compact (isCompact_closedBall 0 1) continuous_vecOuter'
  ext i j
  rw [integral_matrix_apply hint i j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [vecOuter_apply]
  by_cases hij : i = j
  · subst hij; simp_rw [← sq, ite_true, mul_one]; exact integral_sq_coord_cond_closedBall d i
  · rw [ite_eq_right hij, mul_zero]; exact integral_mul_coord_cond_closedBall_eq_zero hij

private lemma map_sqrt_cond_closedBall_eq_cond_ellipsoid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    (volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]).map
      (CFC.sqrt S).toEuclideanLin = volume[|ellipsoid S] := by
  let A := CFC.sqrt S
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hA_meas : Measurable A.toEuclideanLin :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  refine Measure.ext fun T hT ↦ ?_
  rw [Measure.map_apply hA_meas hT, cond_apply measurableSet_closedBall,
    cond_apply (measurableSet_ellipsoid S)]
  have himg_inter : ellipsoid S ∩ T = A.toEuclideanLin '' (B₁ ∩ A.toEuclideanLin ⁻¹' T) := by
    rw [ellipsoid_eq_image_closedBall hS]; ext z
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, hzT⟩; exact ⟨y, ⟨hy, hzT⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyT⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hyT⟩
  have hvol_inter : volume (ellipsoid S ∩ T) =
      ENNReal.ofReal (√S.det) * volume (B₁ ∩ A.toEuclideanLin ⁻¹' T) := by
    rw [himg_inter, Measure.addHaar_image_linearMap, det_toEuclideanLin,
      det_sqrt_eq_sqrt_det hS, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hc_ne_zero : ENNReal.ofReal (√S.det) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (det_pos_of_posDef hS))).ne'
  rw [volume_ellipsoid hS, hvol_inter, ENNReal.mul_inv (Or.inl hc_ne_zero)
    (Or.inl ENNReal.ofReal_ne_top), mul_comm (ENNReal.ofReal (√S.det))⁻¹, mul_assoc]
  congr 1
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne_zero ENNReal.ofReal_ne_top, one_mul]

private lemma map_add_cond_ellipsoid_eq_cond_shiftedEllipsoid {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    (volume[|ellipsoid S]).map (fun u ↦ c + u) = volume[|shiftedEllipsoid c S] := by
  refine Measure.ext fun T hT ↦ ?_
  rw [Measure.map_apply (measurable_const_add c) hT, cond_apply (measurableSet_ellipsoid S),
    cond_apply (measurableSet_shiftedEllipsoid c S), volume_shiftedEllipsoid]
  congr 1
  have himg : shiftedEllipsoid c S ∩ T =
      (fun u ↦ c + u) '' (ellipsoid S ∩ (fun u ↦ c + u) ⁻¹' T) := by
    rw [shiftedEllipsoid_eq_image_add]; ext z
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, hu, rfl⟩, hzT⟩; exact ⟨u, ⟨hu, hzT⟩, rfl⟩
    · rintro ⟨u, ⟨hu, huT⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, huT⟩
  rw [himg, image_add_left, measure_preimage_add]

/-- Expectation of the identity on `ellipsoid S` vanishes for positive definite $S$. -/
theorem integral_id_cond_ellipsoid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∫ x, x ∂(volume[|ellipsoid S]) = 0 := by
  let A := CFC.sqrt S
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ⟨A.toEuclideanLin, A.toEuclideanLin.continuous_of_finiteDimensional⟩
  rw [← map_sqrt_cond_closedBall_eq_cond_ellipsoid hS,
    integral_map A.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
      continuous_id'.aestronglyMeasurable]
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
      (volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) :=
    integrable_of_continuous_cond_compact (isCompact_closedBall 0 1) continuous_id
  change ∫ y, L y ∂(volume[|Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1]) = 0
  rw [L.integral_comp_comm hint, integral_id_cond_closedBall_one d, map_zero]

/-- Expectation of the identity on `shiftedEllipsoid c S` equals the center $c$ for positive
definite $S$. -/
theorem integral_id_cond_shiftedEllipsoid {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∫ x, x ∂(volume[|shiftedEllipsoid c S]) = c := by
  have _ : IsProbabilityMeasure (volume[|ellipsoid S]) := isProbabilityMeasure_cond_ellipsoid hS
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u) (volume[|ellipsoid S]) :=
    integrable_of_continuous_cond_compact (isCompact_ellipsoid hS) continuous_id
  rw [← map_add_cond_ellipsoid_eq_cond_shiftedEllipsoid c S,
    integral_map (measurable_const_add c).aemeasurable continuous_id'.aestronglyMeasurable,
    integral_add (integrable_const c) hint, integral_const, probReal_univ, one_smul,
    integral_id_cond_ellipsoid hS, add_zero]

private lemma vecOuter_toEuclideanLin_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (y : EuclideanSpace ℝ (Fin d)) :
    vecOuter (A.toEuclideanLin y) = A * vecOuter y * A := by
  ext i j
  simp only [vecOuter_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]
  calc (∑ k, A i k * y.ofLp k) * ∑ l, A j l * y.ofLp l
      = ∑ k, ∑ l, A i k * (y.ofLp k * y.ofLp l) * A l j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hA.apply j l]; ring
    _ = ∑ l, (∑ k, A i k * (y.ofLp k * y.ofLp l)) * A l j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm

/-- Covariance of the Lebesgue uniform distribution on `ellipsoid S`: for positive definite
$S \in \mathbb{R}^{d \times d}$ (including $d = 0$),
$\int_{\mathrm{ellipsoid}(S)} x x^\top\,\mathrm{d}\mathrm{Unif}(x) = (d + 2)^{-1} S$. -/
theorem covariance_cond_ellipsoid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∫ x, vecOuter x ∂(volume[|ellipsoid S]) = ((d : ℝ) + 2)⁻¹ • S := by
  let A := CFC.sqrt S
  have hA_symm : A.IsSymm := isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg S).posSemidef.isHermitian
  have hA_sq : A * A = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hint_B₁ : Integrable (vecOuter : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (volume[|B₁]) :=
    integrable_of_continuous_cond_compact (isCompact_closedBall 0 1) continuous_vecOuter'
  let Tₗ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun M ↦ A * M * A
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M ↦ by simp }
  let T : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ⟨Tₗ, Tₗ.continuous_of_finiteDimensional⟩
  rw [← map_sqrt_cond_closedBall_eq_cond_ellipsoid hS,
    integral_map A.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
      continuous_vecOuter'.aestronglyMeasurable]
  have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦ vecOuter (A.toEuclideanLin y)) =
      fun y ↦ T (vecOuter y) := funext (vecOuter_toEuclideanLin_symm hA_symm)
  rw [hcongr, T.integral_comp_comm hint_B₁, covariance_cond_closedBall_one d]
  change A * (((d : ℝ) + 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) * A = ((d : ℝ) + 2)⁻¹ • S
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hA_sq]

/-- Random-variable `HasLaw` form of the ellipsoid covariance identity: if $U$ has law
`volume[|ellipsoid S]` under $\mu$ for positive definite $S$, then
$\mathbb{E}[U U^\top] = (d + 2)^{-1} S$. -/
theorem integral_vecOuter_of_hasLaw_cond_ellipsoid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU : HasLaw U (volume[|ellipsoid S]) μ) :
    ∫ ω, vecOuter (U ω) ∂μ = ((d : ℝ) + 2)⁻¹ • S := by
  rw [← integral_map hU.aemeasurable continuous_vecOuter'.aestronglyMeasurable, hU.map_eq,
    covariance_cond_ellipsoid hS]

/-- `MeasureTheory.pdf.IsUniform` form of the ellipsoid covariance identity: if $U$ is uniformly
distributed over `ellipsoid S` under $\mu$ for positive definite $S$, then
$\mathbb{E}[U U^\top] = (d + 2)^{-1} S$. -/
theorem integral_vecOuter_of_isUniform_ellipsoid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU : pdf.IsUniform U (ellipsoid S) μ) :
    ∫ ω, vecOuter (U ω) ∂μ = ((d : ℝ) + 2)⁻¹ • S :=
  integral_vecOuter_of_hasLaw_cond_ellipsoid hS hU

private lemma trace_mul_vecOuter {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (B * vecOuter u).trace = mahalanobisSq B u := by
  rw [mahalanobisSq_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlhs : (B * vecOuter u).diag i = ∑ j : Fin d, B i j * (u.ofLp j * u.ofLp i) := by
    simp [Matrix.mul_apply]
  have hrhs : (B.toEuclideanLin u).ofLp i * u.ofLp i =
      (∑ j : Fin d, B i j * u.ofLp j) * u.ofLp i := by
    simp [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct]
  rw [hlhs, Finset.sum_congr rfl fun j _ ↦ (by ring : B i j * (u.ofLp j * u.ofLp i) =
    B i j * u.ofLp j * u.ofLp i), ← Finset.sum_mul]
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using hrhs.symm

/-- Expectation of a shifted Mahalanobis quadratic form under `volume[|shiftedEllipsoid c S]`:
for positive definite $S$, any matrix $B \in \mathbb{R}^{d \times d}$, and centers
$c, m \in \mathbb{R}^d$,
$\int (x - m)^\top B (x - m)\,\mathrm{d}\mathrm{Unif}(x) =
(d + 2)^{-1} \mathrm{tr}(B S) + (c - m)^\top B (c - m)$. -/
theorem integral_mahalanobisSq_sub_cond_shiftedEllipsoid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (B : Matrix (Fin d) (Fin d) ℝ) (c m : EuclideanSpace ℝ (Fin d)) :
    ∫ x, mahalanobisSq B (x - m) ∂(volume[|shiftedEllipsoid c S]) =
      ((d : ℝ) + 2)⁻¹ * (B * S).trace + mahalanobisSq B (c - m) := by
  let μ₀ := volume[|ellipsoid S]
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_cond_ellipsoid hS
  have hK : IsCompact (ellipsoid S) := isCompact_ellipsoid hS
  have hcont_sub : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ mahalanobisSq B (x - m)) :=
    (continuous_mahalanobisSq B).comp (continuous_id.sub continuous_const)
  rw [← map_add_cond_ellipsoid_eq_cond_shiftedEllipsoid c S,
    integral_map (measurable_const_add c).aemeasurable hcont_sub.aestronglyMeasurable]
  let w := c - m
  let Lₗ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ⟪u, B.toEuclideanLin w⟫ + ⟪w, B.toEuclideanLin u⟫
      map_add' := fun _ _ ↦ by simp only [map_add, inner_add_left, inner_add_right]; ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right, RingHom.id_apply]; ring }
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ⟨Lₗ, Lₗ.continuous_of_finiteDimensional⟩
  have hexp : ∀ u : EuclideanSpace ℝ (Fin d),
      mahalanobisSq B (c + u - m) = mahalanobisSq B u + L u + mahalanobisSq B w := fun u ↦ by
    have hcu : c + u - m = u + w := by dsimp [w]; abel
    rw [hcu, mahalanobisSq_def, mahalanobisSq_def, mahalanobisSq_def, map_add, inner_add_left,
      inner_add_right, inner_add_right]
    change _ = _ + (⟪u, B.toEuclideanLin w⟫ + ⟪w, B.toEuclideanLin u⟫) + _; ring
  simp_rw [hexp]
  have hint_quad : Integrable (mahalanobisSq B) μ₀ :=
    integrable_of_continuous_cond_compact hK (continuous_mahalanobisSq B)
  have hint_id : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u) μ₀ :=
    integrable_of_continuous_cond_compact hK continuous_id
  have hint_L : Integrable (fun u ↦ L u) μ₀ := L.integrable_comp hint_id
  have hint_qL : Integrable (fun u ↦ mahalanobisSq B u + L u) μ₀ := hint_quad.add hint_L
  rw [integral_add hint_qL (integrable_const _), integral_add hint_quad hint_L,
    L.integral_comp_comm hint_id, integral_id_cond_ellipsoid hS, map_zero, add_zero,
    integral_const, probReal_univ, one_smul]
  congr 1
  let Tₗ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (B * M).trace
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun _ _ ↦ by simp }
  let T : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := ⟨Tₗ, Tₗ.continuous_of_finiteDimensional⟩
  have hint_outer : Integrable (vecOuter : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      μ₀ := integrable_of_continuous_cond_compact hK continuous_vecOuter'
  have htr : mahalanobisSq B = fun u ↦ T (vecOuter u) :=
    funext fun u ↦ (trace_mul_vecOuter B u).symm
  rw [htr, T.integral_comp_comm hint_outer, covariance_cond_ellipsoid hS]
  change (B * (((d : ℝ) + 2)⁻¹ • S)).trace = ((d : ℝ) + 2)⁻¹ * (B * S).trace
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Integrability of `selfNormQuadForm s V_τ` under `volume[|shiftedEllipsoid c S_ρ]` for positive
definite $S_\rho$. -/
theorem integrable_selfNormQuadForm_cond_shiftedEllipsoid {d : ℕ}
    (s c : EuclideanSpace ℝ (Fin d)) (V_τ : Matrix (Fin d) (Fin d) ℝ)
    {S_ρ : Matrix (Fin d) (Fin d) ℝ} (hSρ : S_ρ.PosDef) :
    Integrable (selfNormQuadForm s V_τ) (volume[|shiftedEllipsoid c S_ρ]) := by
  have heq : selfNormQuadForm s V_τ = fun lam ↦ ⟪lam, s⟫ - 2⁻¹ * mahalanobisSq V_τ lam :=
    funext (selfNormQuadForm_def s V_τ)
  refine integrable_of_continuous_cond_compact (isCompact_shiftedEllipsoid c hSρ) ?_
  rw [heq]
  exact (continuous_id.inner continuous_const).sub
    (continuous_const.mul (continuous_mahalanobisSq V_τ))

/-- Expectation of the self-normalized quadratic form `selfNormQuadForm s V_τ` under the shifted
ellipsoidal uniform distribution `volume[|shiftedEllipsoid c S_ρ]` centered at
$c = (1 + \alpha)^{-1} (V_\tau + \Gamma)^{-1} s$. -/
theorem integral_selfNormQuadForm_cond_shiftedEllipsoid {d : ℕ}
    {V_τ Γ S_ρ : Matrix (Fin d) (Fin d) ℝ} (hVτ : V_τ.PosSemidef) (hΓ : Γ.PosSemidef)
    (hVΓ : (V_τ + Γ).PosDef) (hSρ : S_ρ.PosDef) {α : ℝ} (hα : 0 ≤ α)
    (s : EuclideanSpace ℝ (Fin d)) :
    let c := (1 + α)⁻¹ • (V_τ + Γ)⁻¹.toEuclideanLin s
    ∫ lam, selfNormQuadForm s V_τ lam ∂(volume[|shiftedEllipsoid c S_ρ]) =
      2⁻¹ * ((1 + 2 * α) / (1 + α) ^ 2 * mahalanobisSq (V_τ + Γ)⁻¹ s -
        ((d : ℝ) + 2)⁻¹ * (V_τ * S_ρ).trace +
        (1 + α)⁻¹ ^ 2 * mahalanobisSq ((V_τ + Γ)⁻¹ * Γ * (V_τ + Γ)⁻¹) s) := by
  intro c
  let m := (V_τ + Γ)⁻¹.toEuclideanLin s
  let μ := volume[|shiftedEllipsoid c S_ρ]
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_cond_shiftedEllipsoid c hSρ
  have hK : IsCompact (shiftedEllipsoid c S_ρ) := isCompact_shiftedEllipsoid c hSρ
  have hreg : selfNormQuadForm s V_τ = fun lam ↦
      2⁻¹ * (mahalanobisSq (V_τ + Γ)⁻¹ s - mahalanobisSq (V_τ + Γ) (lam - m) +
        mahalanobisSq Γ (lam - 0)) := by
    ext lam
    simpa [m] using selfNormQuadForm_eq_reg s (isHermitian_iff_isSymm.mp hVτ.isHermitian)
      (isHermitian_iff_isSymm.mp hΓ.isHermitian) hVΓ lam
  have hint1 : Integrable (fun lam ↦ mahalanobisSq (V_τ + Γ) (lam - m)) μ :=
    integrable_of_continuous_cond_compact hK
      ((continuous_mahalanobisSq (V_τ + Γ)).comp (continuous_id.sub continuous_const))
  have hint2 : Integrable (fun lam ↦ mahalanobisSq Γ (lam - 0)) μ :=
    integrable_of_continuous_cond_compact hK
      ((continuous_mahalanobisSq Γ).comp (continuous_id.sub continuous_const))
  have hint_sub : Integrable (fun lam ↦ mahalanobisSq (V_τ + Γ)⁻¹ s -
      mahalanobisSq (V_τ + Γ) (lam - m)) μ := (integrable_const _).sub hint1
  rw [hreg, integral_const_mul, integral_add hint_sub hint2,
    integral_sub (integrable_const _) hint1, integral_const, probReal_univ, one_smul,
    integral_mahalanobisSq_sub_cond_shiftedEllipsoid hSρ (V_τ + Γ) c m,
    integral_mahalanobisSq_sub_cond_shiftedEllipsoid hSρ Γ c 0]
  have h1α_pos : 0 < 1 + α := by linarith
  have hcm : c - m = (-α / (1 + α)) • m := by
    calc c - m = (1 + α)⁻¹ • m - (1 : ℝ) • m := by dsimp [c, m]; rw [one_smul]
      _ = ((1 + α)⁻¹ - 1) • m := (sub_smul _ _ _).symm
      _ = (-α / (1 + α)) • m := by congr 1; field_simp; ring
  have hquad_cm : mahalanobisSq (V_τ + Γ) (c - m) =
      (α ^ 2 / (1 + α) ^ 2) * mahalanobisSq (V_τ + Γ)⁻¹ s := by
    rw [hcm, mahalanobisSq_smul_right, mahalanobisSq_inv_mul_self hVΓ s, div_pow, neg_sq]
  have hquad_c0 : mahalanobisSq Γ (c - 0) =
      (1 + α)⁻¹ ^ 2 * mahalanobisSq ((V_τ + Γ)⁻¹ * Γ * (V_τ + Γ)⁻¹) s := by
    rw [sub_zero, mahalanobisSq_smul_right,
      mahalanobisSq_toEuclideanLin_symm (isHermitian_iff_isSymm.mp hVΓ.inv.isHermitian)]
  have htr : ((V_τ + Γ) * S_ρ).trace - (Γ * S_ρ).trace = (V_τ * S_ρ).trace := by
    rw [Matrix.add_mul, Matrix.trace_add, add_sub_cancel_right]
  have hcoef : 1 - α ^ 2 / (1 + α) ^ 2 = (1 + 2 * α) / (1 + α) ^ 2 := by field_simp; ring
  rw [hquad_cm, hquad_c0]; congr 1
  calc mahalanobisSq (V_τ + Γ)⁻¹ s -
          (((d : ℝ) + 2)⁻¹ * ((V_τ + Γ) * S_ρ).trace +
            α ^ 2 / (1 + α) ^ 2 * mahalanobisSq (V_τ + Γ)⁻¹ s) +
          (((d : ℝ) + 2)⁻¹ * (Γ * S_ρ).trace +
            (1 + α)⁻¹ ^ 2 * mahalanobisSq ((V_τ + Γ)⁻¹ * Γ * (V_τ + Γ)⁻¹) s)
      = (1 - α ^ 2 / (1 + α) ^ 2) * mahalanobisSq (V_τ + Γ)⁻¹ s -
          ((d : ℝ) + 2)⁻¹ * (((V_τ + Γ) * S_ρ).trace - (Γ * S_ρ).trace) +
          (1 + α)⁻¹ ^ 2 * mahalanobisSq ((V_τ + Γ)⁻¹ * Γ * (V_τ + Γ)⁻¹) s := by ring
    _ = _ := by rw [hcoef, htr]

end EllipsoidMoments

/-! ### 3. KL divergence between uniform distributions on nested sets and ellipsoids -/

section KLDivergenceVolumeRatio

private lemma cond_volume_eq_withDensity_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U₁ U₂ : Set α} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hsub : U₁ ⊆ U₂)
    (hpos₁ : 0 < μ U₁) (htop₂ : μ U₂ ≠ ⊤) :
    μ[|U₁] = (μ[|U₂]).withDensity (U₁.indicator fun _ ↦ μ U₂ / μ U₁) := by
  have hne₂ : μ U₂ ≠ 0 := (hpos₁.trans_le (measure_mono hsub)).ne'
  refine Measure.ext fun T hT ↦ ?_
  rw [withDensity_apply _ hT, setLIntegral_indicator hU₁, lintegral_const,
    Measure.restrict_apply_univ, cond_apply hU₂, cond_apply hU₁]
  have hinter : U₂ ∩ (U₁ ∩ T) = U₁ ∩ T :=
    Set.inter_eq_right.mpr (Set.inter_subset_left.trans hsub)
  simp only [hinter, ENNReal.div_eq_inv_mul]
  symm
  calc (μ U₁)⁻¹ * μ U₂ * ((μ U₂)⁻¹ * μ (U₁ ∩ T))
      = (μ U₁)⁻¹ * (μ U₂ * (μ U₂)⁻¹) * μ (U₁ ∩ T) := by ring
    _ = (μ U₁)⁻¹ * μ (U₁ ∩ T) := by rw [ENNReal.mul_inv_cancel hne₂ htop₂, mul_one]

private lemma ac_cond_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U₁ U₂ : Set α} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hsub : U₁ ⊆ U₂)
    (hpos₁ : 0 < μ U₁) (htop₂ : μ U₂ ≠ ⊤) :
    μ[|U₁] ≪ μ[|U₂] := by
  rw [cond_volume_eq_withDensity_of_subset hU₁ hU₂ hsub hpos₁ htop₂]
  exact withDensity_absolutelyContinuous _ _

private lemma llr_cond_ae_eq_log_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U₁ U₂ : Set α} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hsub : U₁ ⊆ U₂)
    (hpos₁ : 0 < μ U₁) (htop₂ : μ U₂ ≠ ⊤) :
    llr μ[|U₁] μ[|U₂] =ᵐ[μ[|U₁]] fun _ ↦ Real.log ((μ U₂).toReal / (μ U₁).toReal) := by
  have htop₁ : μ U₁ ≠ ⊤ := ne_top_of_le_ne_top htop₂ (measure_mono hsub)
  have hne₂ : μ U₂ ≠ 0 := (hpos₁.trans_le (measure_mono hsub)).ne'
  have _ : IsProbabilityMeasure μ[|U₁] := cond_isProbabilityMeasure_of_finite hpos₁.ne' htop₁
  have _ : IsProbabilityMeasure μ[|U₂] := cond_isProbabilityMeasure_of_finite hne₂ htop₂
  have hac := ac_cond_of_subset hU₁ hU₂ hsub hpos₁ htop₂
  let g : α → ℝ≥0∞ := U₁.indicator fun _ ↦ μ U₂ / μ U₁
  have hrn : (μ[|U₁]).rnDeriv μ[|U₂] =ᵐ[μ[|U₂]] g := by
    conv_lhs => rw [cond_volume_eq_withDensity_of_subset hU₁ hU₂ hsub hpos₁ htop₂]
    exact Measure.rnDeriv_withDensity μ[|U₂] (measurable_const.indicator hU₁)
  filter_upwards [hac.ae_le hrn, ae_cond_mem (μ := μ) hU₁] with x hx_rn hx_mem
  simp [llr, hx_rn, g, Set.indicator_of_mem hx_mem, ENNReal.toReal_div]

private lemma klDiv_cond_subset_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U₁ U₂ : Set α} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hsub : U₁ ⊆ U₂)
    (hpos₁ : 0 < μ U₁) (htop₂ : μ U₂ ≠ ⊤) :
    klDiv μ[|U₁] μ[|U₂] ≠ ⊤ := by
  have htop₁ : μ U₁ ≠ ⊤ := ne_top_of_le_ne_top htop₂ (measure_mono hsub)
  have _ : IsProbabilityMeasure μ[|U₁] := cond_isProbabilityMeasure_of_finite hpos₁.ne' htop₁
  exact klDiv_ne_top (ac_cond_of_subset hU₁ hU₂ hsub hpos₁ htop₂)
    ((integrable_congr (llr_cond_ae_eq_log_div hU₁ hU₂ hsub hpos₁ htop₂)).mpr
      (integrable_const _))

private lemma toReal_klDiv_cond_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U₁ U₂ : Set α} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hsub : U₁ ⊆ U₂)
    (hpos₁ : 0 < μ U₁) (htop₂ : μ U₂ ≠ ⊤) :
    (klDiv μ[|U₁] μ[|U₂]).toReal = Real.log ((μ U₂).toReal / (μ U₁).toReal) := by
  have htop₁ : μ U₁ ≠ ⊤ := ne_top_of_le_ne_top htop₂ (measure_mono hsub)
  have hne₂ : μ U₂ ≠ 0 := (hpos₁.trans_le (measure_mono hsub)).ne'
  have _ : IsProbabilityMeasure μ[|U₁] := cond_isProbabilityMeasure_of_finite hpos₁.ne' htop₁
  have _ : IsProbabilityMeasure μ[|U₂] := cond_isProbabilityMeasure_of_finite hne₂ htop₂
  rw [toReal_klDiv_of_measure_eq (ac_cond_of_subset hU₁ hU₂ hsub hpos₁ htop₂) (by simp),
    integral_congr_ae (llr_cond_ae_eq_log_div hU₁ hU₂ hsub hpos₁ htop₂),
    integral_const, probReal_univ, one_smul]

private lemma klDiv_cond_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U₁ U₂ : Set α} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hsub : U₁ ⊆ U₂)
    (hpos₁ : 0 < μ U₁) (htop₂ : μ U₂ ≠ ⊤) :
    klDiv μ[|U₁] μ[|U₂] = ENNReal.ofReal (Real.log ((μ U₂).toReal / (μ U₁).toReal)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_cond_subset_ne_top hU₁ hU₂ hsub hpos₁ htop₂),
    toReal_klDiv_cond_subset hU₁ hU₂ hsub hpos₁ htop₂]

/-- Finiteness of KL divergence between uniform distributions on a shifted ellipsoid contained in a
centered ellipsoid. -/
theorem klDiv_cond_shiftedEllipsoid_ne_top {d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {S_π S_ρ : Matrix (Fin d) (Fin d) ℝ} (hSπ : S_π.PosDef) (hSρ : S_ρ.PosDef)
    (hsub : shiftedEllipsoid c S_ρ ⊆ ellipsoid S_π) :
    klDiv (volume[|shiftedEllipsoid c S_ρ]) (volume[|ellipsoid S_π]) ≠ ⊤ :=
  klDiv_cond_subset_ne_top (measurableSet_shiftedEllipsoid c S_ρ) (measurableSet_ellipsoid S_π)
    hsub (volume_shiftedEllipsoid_pos c hSρ) (volume_ellipsoid_ne_top hSπ)

/-- Real-valued KL divergence between uniform distributions on a shifted ellipsoid
`shiftedEllipsoid c S_ρ` contained in `ellipsoid S_π`:
$\mathrm{d}_{\mathrm{KL}}(\rho, \pi) = \frac{1}{2} \log \frac{\det S_\pi}{\det S_\rho}$. -/
theorem toReal_klDiv_cond_shiftedEllipsoid {d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {S_π S_ρ : Matrix (Fin d) (Fin d) ℝ} (hSπ : S_π.PosDef) (hSρ : S_ρ.PosDef)
    (hsub : shiftedEllipsoid c S_ρ ⊆ ellipsoid S_π) :
    (klDiv (volume[|shiftedEllipsoid c S_ρ]) (volume[|ellipsoid S_π])).toReal =
      2⁻¹ * Real.log (S_π.det / S_ρ.det) := by
  rw [toReal_klDiv_cond_subset (measurableSet_shiftedEllipsoid c S_ρ)
    (measurableSet_ellipsoid S_π) hsub (volume_shiftedEllipsoid_pos c hSρ)
    (volume_ellipsoid_ne_top hSπ)]
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hB₁_real_pos : 0 < (volume B₁).toReal :=
    ENNReal.toReal_pos (volume_closedBall_one_pos d).ne' (volume_closedBall_one_ne_top d)
  have hdπ : 0 < S_π.det := det_pos_of_posDef hSπ
  have hdρ : 0 < S_ρ.det := det_pos_of_posDef hSρ
  rw [volume_shiftedEllipsoid, volume_ellipsoid hSπ, volume_ellipsoid hSρ,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    mul_div_mul_right _ _ hB₁_real_pos.ne', ← Real.sqrt_div hdπ.le,
    Real.log_sqrt (div_nonneg hdπ.le hdρ.le)]
  ring

/-- Extended-nonnegative KL divergence between uniform distributions on a shifted ellipsoid
`shiftedEllipsoid c S_ρ` contained in `ellipsoid S_π`. -/
theorem klDiv_cond_shiftedEllipsoid {d : ℕ} {c : EuclideanSpace ℝ (Fin d)}
    {S_π S_ρ : Matrix (Fin d) (Fin d) ℝ} (hSπ : S_π.PosDef) (hSρ : S_ρ.PosDef)
    (hsub : shiftedEllipsoid c S_ρ ⊆ ellipsoid S_π) :
    klDiv (volume[|shiftedEllipsoid c S_ρ]) (volume[|ellipsoid S_π]) =
      ENNReal.ofReal (2⁻¹ * Real.log (S_π.det / S_ρ.det)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_cond_shiftedEllipsoid_ne_top hSπ hSρ hsub),
    toReal_klDiv_cond_shiftedEllipsoid hSπ hSρ hsub]

/-- Finiteness of KL divergence between uniform distributions on nested centered ellipsoids
`ellipsoid S_ρ ⊆ ellipsoid S_π`. -/
theorem klDiv_cond_ellipsoid_ne_top {d : ℕ} {S_π S_ρ : Matrix (Fin d) (Fin d) ℝ}
    (hSπ : S_π.PosDef) (hSρ : S_ρ.PosDef) (hsub : ellipsoid S_ρ ⊆ ellipsoid S_π) :
    klDiv (volume[|ellipsoid S_ρ]) (volume[|ellipsoid S_π]) ≠ ⊤ := by
  simpa using klDiv_cond_shiftedEllipsoid_ne_top (c := 0) hSπ hSρ (by simpa using hsub)

/-- Real-valued KL divergence between uniform distributions on nested centered ellipsoids
`ellipsoid S_ρ ⊆ ellipsoid S_π` (valid for all $d \in \mathbb{N}$, including $d = 0$):
$\mathrm{d}_{\mathrm{KL}}(\rho, \pi) = \frac{1}{2} \log \frac{\det S_\pi}{\det S_\rho}$. -/
theorem toReal_klDiv_cond_ellipsoid {d : ℕ} {S_π S_ρ : Matrix (Fin d) (Fin d) ℝ}
    (hSπ : S_π.PosDef) (hSρ : S_ρ.PosDef) (hsub : ellipsoid S_ρ ⊆ ellipsoid S_π) :
    (klDiv (volume[|ellipsoid S_ρ]) (volume[|ellipsoid S_π])).toReal =
      2⁻¹ * Real.log (S_π.det / S_ρ.det) := by
  simpa using toReal_klDiv_cond_shiftedEllipsoid (c := 0) hSπ hSρ (by simpa using hsub)

/-- Extended-nonnegative KL divergence between uniform distributions on nested centered ellipsoids
`ellipsoid S_ρ ⊆ ellipsoid S_π`. -/
theorem klDiv_cond_ellipsoid {d : ℕ} {S_π S_ρ : Matrix (Fin d) (Fin d) ℝ}
    (hSπ : S_π.PosDef) (hSρ : S_ρ.PosDef) (hsub : ellipsoid S_ρ ⊆ ellipsoid S_π) :
    klDiv (volume[|ellipsoid S_ρ]) (volume[|ellipsoid S_π]) =
      ENNReal.ofReal (2⁻¹ * Real.log (S_π.det / S_ρ.det)) := by
  simpa using klDiv_cond_shiftedEllipsoid (c := 0) hSπ hSρ (by simpa using hsub)

end KLDivergenceVolumeRatio

/-! ### 4. Bernstein weight `bernsteinAlpha`, ellipsoid inclusion, and prior domain bound -/

section BernsteinInclusion

/-- Adaptive weight factor
$\alpha = \max\!\left(\frac{\sqrt{e}(1 + \nu)\|s\|_{M^{-1} V M^{-1}}}{\nu \sqrt{d + 2}} - 1,
0\right)$ ensuring containment of the shifted posterior ellipsoid in the prior ellipsoid. -/
noncomputable def bernsteinAlpha {d : ℕ} (ν : ℝ) (M V : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (√(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s /
    (ν * √((d : ℝ) + 2)) - 1) 0

lemma bernsteinAlpha_def {d : ℕ} (ν : ℝ) (M V : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    bernsteinAlpha ν M V s =
      max (√(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s /
        (ν * √((d : ℝ) + 2)) - 1) 0 := rfl

/-- Nonnegativity $\alpha \ge 0$ of `bernsteinAlpha`. -/
lemma bernsteinAlpha_nonneg {d : ℕ} (ν : ℝ) (M V : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : 0 ≤ bernsteinAlpha ν M V s :=
  le_max_right _ _

@[simp]
lemma bernsteinAlpha_zero_right {d : ℕ} (ν : ℝ) (M V : Matrix (Fin d) (Fin d) ℝ) :
    bernsteinAlpha ν M V 0 = 0 := by simp [bernsteinAlpha]

private lemma inv_smul_inv_of_posDef {d : ℕ} {c : ℝ} (hc : c ≠ 0) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : (c • A⁻¹)⁻¹ = c⁻¹ • A := by
  refine Matrix.inv_eq_right_inv ?_
  have hunit : IsUnit A.det := (det_pos_of_posDef hA).ne'.isUnit
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    A.nonsing_inv_mul hunit]

/-- Posterior-in-prior ellipsoid inclusion: if $\nu > 0$, $V \succ 0$, and
$e(1 + \nu)^2 V \preceq M$, then for $\alpha = \mathrm{bernsteinAlpha}(\nu, M, V, s)$,
$S_\rho = (d + 2) M^{-1}$, $S_\pi = e^{-1}(d + 2) V^{-1}$, and
$c = (1 + \alpha)^{-1} M^{-1} s$, both $S_\rho$ and $S_\pi$ are positive definite and
`shiftedEllipsoid c S_ρ ⊆ ellipsoid S_π`. -/
theorem shiftedEllipsoid_subset_ellipsoid_of_bernsteinAlpha {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    {M V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (hM_ge : (Real.exp 1 * (1 + ν) ^ 2) • V ≤ M) (s : EuclideanSpace ℝ (Fin d)) :
    let α := bernsteinAlpha ν M V s
    let S_ρ := ((d : ℝ) + 2) • M⁻¹
    let S_π := (Real.exp (-1) * ((d : ℝ) + 2)) • V⁻¹
    let c := (1 + α)⁻¹ • M⁻¹.toEuclideanLin s
    S_ρ.PosDef ∧ S_π.PosDef ∧ shiftedEllipsoid c S_ρ ⊆ ellipsoid S_π := by
  intro α S_ρ S_π c
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_neg1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h1ν : 0 < 1 + ν := by linarith
  have hM : M.PosDef := posDef_of_posDef_le (hV.smul (by positivity)) hM_ge
  have hSρ : S_ρ.PosDef := hM.inv.smul hd2
  have hSπ : S_π.PosDef := hV.inv.smul (mul_pos hexp_neg1 hd2)
  refine ⟨hSρ, hSπ, fun lam hlam ↦ ?_⟩
  rw [mem_shiftedEllipsoid, inv_smul_inv_of_posDef hd2.ne' hM, mahalanobisSq_smul_left] at hlam
  rw [mem_ellipsoid, inv_smul_inv_of_posDef (mul_pos hexp_neg1 hd2).ne' hV,
    mahalanobisSq_smul_left]
  let x := lam - c
  have hMx : mahalanobisSq M x ≤ (d : ℝ) + 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlam hd2.le
    rwa [← mul_assoc, mul_inv_cancel₀ hd2.ne', one_mul, mul_one] at hmul
  have hV_le_M : V ≤ (Real.exp 1 * (1 + ν) ^ 2)⁻¹ • M := by
    rw [Matrix.le_iff] at hM_ge ⊢
    have heq : (Real.exp 1 * (1 + ν) ^ 2)⁻¹ • M - V =
        (Real.exp 1 * (1 + ν) ^ 2)⁻¹ • (M - (Real.exp 1 * (1 + ν) ^ 2) • V) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [heq]
    exact hM_ge.smul (by positivity)
  have hVx_sq : mahalanobisSq V x ≤ (√((d : ℝ) + 2) / (√(Real.exp 1) * (1 + ν))) ^ 2 := by
    calc mahalanobisSq V x
        ≤ mahalanobisSq ((Real.exp 1 * (1 + ν) ^ 2)⁻¹ • M) x := mahalanobisSq_mono hV_le_M x
      _ ≤ (Real.exp 1 * (1 + ν) ^ 2)⁻¹ * ((d : ℝ) + 2) := by
          rw [mahalanobisSq_smul_left]; exact mul_le_mul_of_nonneg_left hMx (by positivity)
      _ = (√((d : ℝ) + 2) / (√(Real.exp 1) * (1 + ν))) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hd2.le, Real.sq_sqrt hexp1.le, inv_mul_eq_div]
  have hVx_norm : mahalanobisNorm V x ≤ √((d : ℝ) + 2) / (√(Real.exp 1) * (1 + ν)) := by
    rw [mahalanobisNorm_def]
    exact (Real.sqrt_le_sqrt hVx_sq).trans_eq (Real.sqrt_sq (by positivity))
  have h1α_pos : 0 < 1 + α := by linarith [bernsteinAlpha_nonneg ν M V s]
  have hVc_eq : mahalanobisNorm V c = (1 + α)⁻¹ * mahalanobisNorm (M⁻¹ * V * M⁻¹) s := by
    rw [mahalanobisNorm_smul_right_of_nonneg V (inv_nonneg.mpr h1α_pos.le), mahalanobisNorm_def,
      mahalanobisNorm_def,
      mahalanobisSq_toEuclideanLin_symm (isHermitian_iff_isSymm.mp hM.inv.isHermitian)]
  have hVc_norm : mahalanobisNorm V c ≤ ν * √((d : ℝ) + 2) / (√(Real.exp 1) * (1 + ν)) := by
    rw [hVc_eq]
    have hmax : √(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s /
        (ν * √((d : ℝ) + 2)) - 1 ≤ α := le_max_left _ _
    have hα_ge : √(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s /
        (ν * √((d : ℝ) + 2)) ≤ 1 + α := by linarith
    rw [div_le_iff₀ (by positivity)] at hα_ge
    rw [le_div_iff₀ (by positivity)]
    calc (1 + α)⁻¹ * mahalanobisNorm (M⁻¹ * V * M⁻¹) s * (√(Real.exp 1) * (1 + ν))
        = (1 + α)⁻¹ * (√(Real.exp 1) * (1 + ν) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s) := by ring
      _ ≤ (1 + α)⁻¹ * ((1 + α) * (ν * √((d : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hα_ge (inv_nonneg.mpr h1α_pos.le)
      _ = ν * √((d : ℝ) + 2) := by rw [← mul_assoc, inv_mul_cancel₀ h1α_pos.ne', one_mul]
  have hsum_norm : mahalanobisNorm V c + mahalanobisNorm V x ≤
      √((d : ℝ) + 2) / √(Real.exp 1) := by
    calc mahalanobisNorm V c + mahalanobisNorm V x
        ≤ ν * √((d : ℝ) + 2) / (√(Real.exp 1) * (1 + ν)) +
            √((d : ℝ) + 2) / (√(Real.exp 1) * (1 + ν)) := add_le_add hVc_norm hVx_norm
      _ = (1 + ν) * √((d : ℝ) + 2) / (√(Real.exp 1) * (1 + ν)) := by ring
      _ = √((d : ℝ) + 2) / √(Real.exp 1) := by
            rw [mul_comm (√(Real.exp 1)) (1 + ν), mul_div_mul_left _ _ h1ν.ne']
  have hlam_eq : lam = c + x := by dsimp [x]; abel
  have hV_lam : mahalanobisSq V lam ≤ Real.exp (-1) * ((d : ℝ) + 2) := by
    rw [hlam_eq]
    calc mahalanobisSq V (c + x)
        ≤ (mahalanobisNorm V c + mahalanobisNorm V x) ^ 2 :=
            mahalanobisSq_add_le_sq_add_mahalanobisNorm hV.posSemidef c x
      _ ≤ (√((d : ℝ) + 2) / √(Real.exp 1)) ^ 2 := pow_le_pow_left₀
            (add_nonneg (mahalanobisNorm_nonneg V c) (mahalanobisNorm_nonneg V x)) hsum_norm 2
      _ = Real.exp (-1) * ((d : ℝ) + 2) := by
            rw [div_pow, Real.sq_sqrt hd2.le, Real.sq_sqrt hexp1.le, Real.exp_neg, inv_mul_eq_div]
  have hpos_coef : 0 < Real.exp (-1) * ((d : ℝ) + 2) := mul_pos hexp_neg1 hd2
  calc (Real.exp (-1) * ((d : ℝ) + 2))⁻¹ * mahalanobisSq V lam
      ≤ (Real.exp (-1) * ((d : ℝ) + 2))⁻¹ * (Real.exp (-1) * ((d : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hV_lam (inv_nonneg.mpr hpos_coef.le)
    _ = 1 := inv_mul_cancel₀ hpos_coef.ne'

/-- Prior-ellipsoid Bernstein domain bound: if $V \succ 0$, $\varepsilon > 0$, and
$(e^{-1}(d + 2) / \varepsilon^2) B_M \preceq V$, then every element $\lambda$ in the prior
ellipsoid `ellipsoid ((Real.exp (-1) * (d + 2)) • V⁻¹)` satisfies
$\|\lambda\|_{B_M}^2 \le \varepsilon^2$. -/
theorem mahalanobisSq_le_sq_of_mem_ellipsoid_prior {d : ℕ} {V B_M : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) {ε : ℝ} (hε : 0 < ε)
    (hBM_le : (Real.exp (-1) * ((d : ℝ) + 2) / ε ^ 2) • B_M ≤ V)
    {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ ellipsoid ((Real.exp (-1) * ((d : ℝ) + 2)) • V⁻¹)) :
    mahalanobisSq B_M lam ≤ ε ^ 2 := by
  have hpos_c : 0 < Real.exp (-1) * ((d : ℝ) + 2) := by positivity
  rw [mem_ellipsoid, inv_smul_inv_of_posDef hpos_c.ne' hV, mahalanobisSq_smul_left] at hlam
  have hV_le : mahalanobisSq V lam ≤ Real.exp (-1) * ((d : ℝ) + 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlam hpos_c.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos_c.ne', one_mul, mul_one] at hmul
  have hBM_V := mahalanobisSq_mono hBM_le lam
  rw [mahalanobisSq_smul_left] at hBM_V
  have hcomb := hBM_V.trans hV_le
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hε)] at hcomb
  exact le_of_mul_le_mul_left hcomb hpos_c

/-- Trace-and-log-determinant simplification for the specific posterior and prior ellipsoids
$S_\rho = (d + 2)(V_\tau + \Gamma)^{-1}$ and $S_\pi = e^{-1}(d + 2) V^{-1}$ (valid for all
$d \in \mathbb{N}$, including $d = 0$): when $\Gamma \succeq 0$, $V_\tau + \Gamma \succ 0$, and
$V \succ 0$,
$(d + 2)^{-1} \mathrm{tr}(V_\tau S_\rho) + \log(\det S_\pi / \det S_\rho) \le
\log(\det(V_\tau + \Gamma) / \det V)$. -/
theorem trace_add_log_det_prior_posterior_le {d : ℕ} {V_τ Γ V : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : Γ.PosSemidef) (hVΓ : (V_τ + Γ).PosDef) (hV : V.PosDef) :
    let S_ρ := ((d : ℝ) + 2) • (V_τ + Γ)⁻¹
    let S_π := (Real.exp (-1) * ((d : ℝ) + 2)) • V⁻¹
    ((d : ℝ) + 2)⁻¹ * (V_τ * S_ρ).trace + Real.log (S_π.det / S_ρ.det) ≤
      Real.log ((V_τ + Γ).det / V.det) := by
  intro S_ρ S_π
  let M := V_τ + Γ
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hM_det : 0 < M.det := det_pos_of_posDef hVΓ
  have hV_det : 0 < V.det := det_pos_of_posDef hV
  have hdet_π : S_π.det = (Real.exp (-1) * ((d : ℝ) + 2)) ^ d * V.det⁻¹ := by
    simp [S_π, Fintype.card_fin]
  have hdet_ρ : S_ρ.det = ((d : ℝ) + 2) ^ d * M.det⁻¹ := by
    simp [S_ρ, M, Fintype.card_fin]
  have hdet_ratio : S_π.det / S_ρ.det = Real.exp (-(d : ℝ)) * (M.det / V.det) := by
    rw [hdet_π, hdet_ρ, mul_pow]
    have hd2_pow : (((d : ℝ) + 2) ^ d) ≠ 0 := pow_ne_zero d hd2.ne'
    have hexp_pow : Real.exp (-1) ^ d = Real.exp (-(d : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow]; field_simp [hM_det.ne', hV_det.ne', hd2_pow]
  have hlog_ratio : Real.log (S_π.det / S_ρ.det) = -(d : ℝ) + Real.log (M.det / V.det) := by
    rw [hdet_ratio, Real.log_mul (Real.exp_pos _).ne' (div_pos hM_det hV_det).ne', Real.log_exp]
  have htr_eq : ((d : ℝ) + 2)⁻¹ * (V_τ * S_ρ).trace = (d : ℝ) - (Γ * M⁻¹).trace := by
    have hVτ_eq : V_τ = M - Γ := by dsimp [M]; abel
    have htr_sub : (V_τ * S_ρ).trace = ((d : ℝ) + 2) * ((d : ℝ) - (Γ * M⁻¹).trace) := by
      rw [hVτ_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul,
        M.mul_nonsing_inv hM_det.ne'.isUnit, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    rw [htr_sub, ← mul_assoc, inv_mul_cancel₀ hd2.ne', one_mul]
  have htr_nonneg : 0 ≤ (Γ * M⁻¹).trace := by
    let Q := CFC.sqrt M⁻¹
    have hQ_sq : Q * Q = M⁻¹ := CFC.sqrt_mul_sqrt_self M⁻¹ hVΓ.inv.posSemidef.nonneg
    have hQ_herm : Q.IsHermitian := (CFC.sqrt_nonneg M⁻¹).posSemidef.isHermitian
    have htr_cyc : (Γ * M⁻¹).trace = (Q * Γ * Qᴴ).trace := by
      rw [hQ_herm.eq, ← hQ_sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Γ * Q) Q,
        ← Matrix.mul_assoc]
    rw [htr_cyc]
    exact (hΓ.mul_mul_conjTranspose_same Q).trace_nonneg
  rw [hlog_ratio, htr_eq]; linarith

end BernsteinInclusion

end Papers.arxiv_2412_20949
