module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Homogeneous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2408_01884.DiffHardy

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.BilinearMap

/-!
# Optimal Power-Weighted Differential Hardy Inequality on Multi-Dimensional Annuli

This module formalizes the multi-dimensional annulus domain, spherical polar integration and
radial-tangential gradient decomposition, and Theorem 4.1 (`\lb{t4.1}`, eqs. `\lb{1.6}`--`\lb{1.8}`
and `\lb{4.1}`--`\lb{4.5}`) of Fritz Gesztesy and Michael M. H. Pang, *Optimal Power-Weighted
Birman--Hardy--Rellich-type Inequalities on Finite Intervals and Annuli* (`arXiv:2408.01884`),
under standard Lean axioms.

Integrating in spherical coordinates on `A_n(r_1, r_2)` and decomposing `|∇f|^2` into radial and
tangential parts reduces the multi-dimensional power-weighted Hardy inequality with exponent `α`
to the one-dimensional differential Hardy inequality on `(r_1, r_2)` with shifted exponent
`α + n - 1`, which then extends by density to real and complex `W_0^{1,2}(A_n(r_1, r_2))`.

## Main declarations

* `Papers.«arxiv-2408.01884».annulusSet`, `Papers.«arxiv-2408.01884».annulusOpen`:
  the open spherical shell `{x ∈ ℝ^n | r₁ < ‖x‖ < r₂}` as a `Set` and in `TopologicalSpace.Opens`.
* `Papers.«arxiv-2408.01884».setIntegral_annulusSet_eq_integral_toSphere_integral_Ioo`,
  `Papers.«arxiv-2408.01884».setIntegral_annulusSet_eq_integral_Ioo_integral_toSphere`:
  polar-coordinate integration formulas on `annulusSet n r₁ r₂` in both integration orders.
* `Papers.«arxiv-2408.01884».norm_gradient_sq_polar_decomp`,
  `Papers.«arxiv-2408.01884».deriv_ray_sq_le_norm_gradient_sq`:
  radial-tangential decomposition of `‖∇f(r • θ)‖^2` on the unit sphere.
* `Papers.«arxiv-2408.01884».annulusHardyConst`,
  `Papers.«arxiv-2408.01884».annulusHardyExtremal`:
  the optimal constant `(2 - α - n)^2 / 4 + (π / log (r₂ / r₁))^2` and radial extremal function.
* `Papers.«arxiv-2408.01884».annulusHardy_ineq_smooth`,
  `Papers.«arxiv-2408.01884».annulusHardy_ineq_smooth_rclike`,
  `Papers.«arxiv-2408.01884».annulusHardy_ineq_w1p0`,
  `Papers.«arxiv-2408.01884».annulusHardy_ineq_w12ZeroComplex`:
  power-weighted Hardy inequalities on `C_0^1(A_n(r_1, r_2))` and `W_0^{1,2}(A_n(r_1, r_2))`.
* `Papers.«arxiv-2408.01884».exists_w1p0_annulusHardyExtremal`,
  `Papers.«arxiv-2408.01884».annulusHardy_equality_extremal`,
  `Papers.«arxiv-2408.01884».annulusHardy_extremal_rhs_pos`,
  `Papers.«arxiv-2408.01884».annulusHardyConst_optimal`:
  membership of `annulusHardyExtremal` in `W_0^{1,2}(A_n(r_1, r_2))`, attainment of equality,
  strict positivity of the weighted `L^2` integral, and optimality of `annulusHardyConst`.

## Source correspondence

Formalizes Section 4.1 (Theorem 4.1, `\lb{t4.1}`) of `main.tex`
(compiled text strictly before `\end{document}`):
* `\lb{1.6}`, `\lb{4.1}`: `annulusSet`, `annulusOpen`.
* `\lb{4.2}`: `norm_gradient_sq_polar_decomp`, `deriv_ray_sq_le_norm_gradient_sq`.
* `\lb{1.7}`, `\lb{1.8}`, `\lb{t4.1}`, `\lb{4.3}`--`\lb{4.5}`:
  `annulusHardyConst`, `annulusHardyExtremal`, `annulusHardy_ineq_smooth`,
  `annulusHardy_ineq_smooth_rclike`, `annulusHardy_ineq_w1p0`, `annulusHardy_ineq_w12ZeroComplex`,
  `exists_w1p0_annulusHardyExtremal`, `annulusHardy_equality_extremal`,
  `annulusHardy_extremal_rhs_pos`, `annulusHardyConst_optimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01884

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-! ### Open multi-dimensional annulus -/

/-- The open spherical shell `{x ∈ ℝ^n | r₁ < ‖x‖ < r₂}` in `EuclideanSpace ℝ (Fin n)`. -/
def annulusSet (n : ℕ) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

/-- Definitional unfolding lemma for `annulusSet`. -/
theorem annulusSet_def (n : ℕ) (r₁ r₂ : ℝ) :
    annulusSet n r₁ r₂ = {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂} := by
  rfl

/-- Membership characterization for `annulusSet`. -/
@[simp]
theorem mem_annulusSet {n : ℕ} {r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ annulusSet n r₁ r₂ ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  rfl

/-- The open annulus `annulusSet n r₁ r₂` equals the open ball of radius `r₂` minus the closed ball
of radius `r₁` centered at the origin. -/
theorem annulusSet_eq_ball_diff_closedBall (n : ℕ) (r₁ r₂ : ℝ) :
    annulusSet n r₁ r₂ = Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ := by
  ext x
  simp [annulusSet_def, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le, and_comm]

/-- The spherical shell `annulusSet n r₁ r₂` is an open subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_annulusSet (n : ℕ) (r₁ r₂ : ℝ) : IsOpen (annulusSet n r₁ r₂) := by
  rw [annulusSet_eq_ball_diff_closedBall]
  exact Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

/-- The open annulus `annulusSet n r₁ r₂` bundled in `TopologicalSpace.Opens`. -/
@[expose] def annulusOpen (n : ℕ) (r₁ r₂ : ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨annulusSet n r₁ r₂, isOpen_annulusSet n r₁ r₂⟩

/-- Definitional unfolding lemma for `annulusOpen`. -/
theorem annulusOpen_def (n : ℕ) (r₁ r₂ : ℝ) :
    annulusOpen n r₁ r₂ = ⟨annulusSet n r₁ r₂, isOpen_annulusSet n r₁ r₂⟩ := by
  rfl

/-- Coercion of `annulusOpen n r₁ r₂` to a `Set` recovers `annulusSet n r₁ r₂`. -/
@[simp]
theorem coe_annulusOpen (n : ℕ) (r₁ r₂ : ℝ) :
    ((annulusOpen n r₁ r₂ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = annulusSet n r₁ r₂ := by
  rfl

/-! ### Polar integration on `annulusSet` and radial-tangential gradient decomposition -/

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  infer_instance

private lemma norm_smul_sphere_of_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr]

private lemma smul_sphere_mem_annulusSet_iff {n : ℕ} {r r₁ r₂ : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    r • (θ : EuclideanSpace ℝ (Fin n)) ∈ annulusSet n r₁ r₂ ↔ r ∈ Set.Ioo r₁ r₂ := by
  rw [mem_annulusSet, norm_smul_sphere_of_nonneg hr.le θ, Set.mem_Ioo]

private lemma setIntegral_Ioi_annulusIndicator_eq_Ioo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (f : EuclideanSpace ℝ (Fin n) → F)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ r in Set.Ioi (0 : ℝ),
        r ^ (n - 1) • (annulusSet n r₁ r₂).indicator f (r • (θ : EuclideanSpace ℝ (Fin n))) =
      ∫ r in Set.Ioo r₁ r₂, r ^ (n - 1) • f (r • (θ : EuclideanSpace ℝ (Fin n))) := by
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ (n - 1) • (annulusSet n r₁ r₂).indicator f (r • (θ : EuclideanSpace ℝ (Fin n))) =
        (Set.Ioo r₁ r₂).indicator (fun r ↦ r ^ (n - 1) • f (r • ↑θ)) r := by
    intro r hr
    by_cases hmem : r ∈ Set.Ioo r₁ r₂
    · rw [Set.indicator_of_mem hmem,
        Set.indicator_of_mem ((smul_sphere_mem_annulusSet_iff hr θ).mpr hmem)]
    · rw [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (mt (smul_sphere_mem_annulusSet_iff hr θ).mp hmem), smul_zero]
  have hsub : Set.Ioo r₁ r₂ ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hr₁.trans_lt hr.1
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr hsub]

private lemma integrable_toSphere_setIntegral_Ioo_of_integrableOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : IntegrableOn f (annulusSet n r₁ r₂) volume) :
    Integrable
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∫ r in Set.Ioo r₁ r₂, r ^ (n - 1) • f (r • (θ : EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have := nontrivial_euclideanSpace_of_one_le hn
  have hint : Integrable ((annulusSet n r₁ r₂).indicator f) volume :=
    hf.integrable_indicator (isOpen_annulusSet n r₁ r₂).measurableSet
  obtain ⟨hprod, -⟩ :=
    TauCeti.integrable_and_integral_eq_integral_prod_toSphere ((annulusSet n r₁ r₂).indicator f)
      hint
  refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [TauCeti.integral_volumeIoiPow
      (h := fun r : ℝ ↦ (annulusSet n r₁ r₂).indicator f (r • (θ : EuclideanSpace ℝ (Fin n)))),
    finrank_euclideanSpace_fin, setIntegral_Ioi_annulusIndicator_eq_Ioo hr₁ f θ]

/-- Integration in spherical coordinates over `annulusSet n r₁ r₂` (`1 ≤ n`, `0 ≤ r₁`), with the
unit-sphere integral outermost and the radial integral over `(r₁, r₂)` innermost. -/
theorem setIntegral_annulusSet_eq_integral_toSphere_integral_Ioo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : IntegrableOn f (annulusSet n r₁ r₂) volume) :
    ∫ x in annulusSet n r₁ r₂, f x =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Set.Ioo r₁ r₂, r ^ (n - 1) • f (r • (θ : EuclideanSpace ℝ (Fin n))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have := nontrivial_euclideanSpace_of_one_le hn
  have hint : Integrable ((annulusSet n r₁ r₂).indicator f) volume :=
    hf.integrable_indicator (isOpen_annulusSet n r₁ r₂).measurableSet
  rw [← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ r₂).measurableSet,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint, finrank_euclideanSpace_fin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦
    setIntegral_Ioi_annulusIndicator_eq_Ioo hr₁ f θ)

/-- Integration in spherical coordinates over `annulusSet n r₁ r₂` (`1 ≤ n`, `0 ≤ r₁`), with the
radial integral over `(r₁, r₂)` outermost and the unit-sphere integral innermost. -/
theorem setIntegral_annulusSet_eq_integral_Ioo_integral_toSphere {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : IntegrableOn f (annulusSet n r₁ r₂) volume) :
    ∫ x in annulusSet n r₁ r₂, f x =
      ∫ r in Set.Ioo r₁ r₂, r ^ (n - 1) •
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f (r • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have := nontrivial_euclideanSpace_of_one_le hn
  have hint : Integrable ((annulusSet n r₁ r₂).indicator f) volume :=
    hf.integrable_indicator (isOpen_annulusSet n r₁ r₂).measurableSet
  rw [← MeasureTheory.integral_indicator (isOpen_annulusSet n r₁ r₂).measurableSet,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      r ^ (n - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (annulusSet n r₁ r₂).indicator f (r • ↑θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        (Set.Ioo r₁ r₂).indicator (fun r ↦ r ^ (n - 1) •
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (r • ↑θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) r := by
    intro r hr
    by_cases hmem : r ∈ Set.Ioo r₁ r₂
    · rw [Set.indicator_of_mem hmem]
      simp_rw [Set.indicator_of_mem ((smul_sphere_mem_annulusSet_iff hr _).mpr hmem)]
    · rw [Set.indicator_of_notMem hmem]
      simp_rw [Set.indicator_of_notMem (mt (smul_sphere_mem_annulusSet_iff hr _).mp hmem)]
      simp
  have hsub : Set.Ioo r₁ r₂ ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hr₁.trans_lt hr.1
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr hsub]

/-- Spherical-coordinate decomposition of `‖∇f(r • θ)‖^2` (`0 < r`, `‖θ‖ = 1`) into the squared
radial derivative and `r^(-2)` times the squared norm of the unit-sphere tangential gradient. -/
theorem norm_gradient_sq_polar_decomp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hr : 0 < r) {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hf : DifferentiableAt ℝ f (r • (θ : EuclideanSpace ℝ (Fin n)))) :
    ‖gradient f (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
      (deriv (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r) ^ 2 +
        r ^ (-2 : ℝ) *
          ‖InnerProductSpace.tangentialGrad (fun y ↦ f (r • y))
            (θ : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  set u : EuclideanSpace ℝ (Fin n) := (θ : EuclideanSpace ℝ (Fin n))
  have hu : ‖u‖ = 1 := norm_eq_of_mem_sphere θ
  have hgrad_scale : gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ f (r • y)) u =
      r • gradient f (r • u) := by
    have hsmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ r • y)
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u :=
      (hasFDerivAt_id u).const_smul r
    have hcomp := hf.hasGradientAt.hasFDerivAt.comp u hsmul
    have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f (r • y))
        (r • gradient f (r • u)) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hcomp.congr_fderiv ?_
      ext v
      simp
    exact hgrad.gradient
  have hray : deriv (fun s : ℝ ↦ f (s • u)) r = ⟪gradient f (r • u), u⟫_ℝ := by
    have hs : HasDerivAt (fun s : ℝ ↦ s • u) u r := by
      simpa using (hasDerivAt_id r).smul_const u
    exact (hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt r hs).deriv.trans (by simp)
  have hpyth := InnerProductSpace.norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq
    (fun y : EuclideanSpace ℝ (Fin n) ↦ f (r • y)) hu
  rw [hgrad_scale, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, real_inner_smul_left, mul_pow,
    ← hray] at hpyth
  have hrpow : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le]
    norm_cast
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [hrpow]
  apply mul_left_cancel₀ hr2
  calc
    r ^ 2 * ‖gradient f (r • u)‖ ^ 2
        = r ^ 2 * (deriv (fun s : ℝ ↦ f (s • u)) r) ^ 2 +
            ‖InnerProductSpace.tangentialGrad (fun y ↦ f (r • y)) u‖ ^ 2 := hpyth
    _ = r ^ 2 * ((deriv (fun s : ℝ ↦ f (s • u)) r) ^ 2 +
          (r ^ 2)⁻¹ * ‖InnerProductSpace.tangentialGrad (fun y ↦ f (r • y)) u‖ ^ 2) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hr2, one_mul]

/-- Pointwise radial lower bound `|(∂f/∂r)(r • θ)|^2 ≤ ‖∇f(r • θ)‖^2` for `0 < r` and `θ` on the
unit sphere. -/
theorem deriv_ray_sq_le_norm_gradient_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hr : 0 < r) {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hf : DifferentiableAt ℝ f (r • (θ : EuclideanSpace ℝ (Fin n)))) :
    (deriv (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r) ^ 2 ≤
      ‖gradient f (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
  rw [norm_gradient_sq_polar_decomp hr hf]
  linarith [mul_nonneg (Real.rpow_nonneg hr.le (-2 : ℝ))
    (sq_nonneg ‖InnerProductSpace.tangentialGrad (fun y ↦ f (r • y))
      (θ : EuclideanSpace ℝ (Fin n))‖)]

/-! ### Optimal annulus Hardy constant and radial extremal function -/

/-- The optimal constant `(2 - α - n)^2 / 4 + (π / log (r₂ / r₁))^2` in the power-weighted
differential Hardy inequality on `annulusSet n r₁ r₂`. -/
noncomputable def annulusHardyConst (n : ℕ) (α r₁ r₂ : ℝ) : ℝ :=
  (2 - α - (n : ℝ)) ^ 2 / 4 + (Real.pi / Real.log (r₂ / r₁)) ^ 2

/-- Definitional unfolding lemma for `annulusHardyConst`. -/
theorem annulusHardyConst_def (n : ℕ) (α r₁ r₂ : ℝ) :
    annulusHardyConst n α r₁ r₂ =
      (2 - α - (n : ℝ)) ^ 2 / 4 + (Real.pi / Real.log (r₂ / r₁)) ^ 2 := by
  rfl

/-- The multi-dimensional constant `annulusHardyConst n α r₁ r₂` coincides with the one-dimensional
constant `diffHardyConst (α + n - 1) r₁ r₂`. -/
theorem annulusHardyConst_eq_diffHardyConst (n : ℕ) (α r₁ r₂ : ℝ) :
    annulusHardyConst n α r₁ r₂ = diffHardyConst (α + (n : ℝ) - 1) r₁ r₂ := by
  rw [annulusHardyConst_def, diffHardyConst_def]
  ring

/-- For `0 < r₁ < r₂`, the optimal constant `annulusHardyConst n α r₁ r₂` is strictly positive. -/
theorem annulusHardyConst_pos {n : ℕ} {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    0 < annulusHardyConst n α r₁ r₂ := by
  rw [annulusHardyConst_eq_diffHardyConst]
  exact diffHardyConst_pos hr₁ hr

/-- The radial extremal function
`x ↦ ‖x‖ ^ ((2 - α - n) / 2) * sin (π * log (‖x‖ / r₁) / log (r₂ / r₁))` for the power-weighted
differential Hardy inequality on `annulusSet n r₁ r₂`. -/
noncomputable def annulusHardyExtremal (n : ℕ) (α r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ ((2 - α - (n : ℝ)) / 2) *
    Real.sin (Real.pi * Real.log (‖x‖ / r₁) / Real.log (r₂ / r₁))

/-- Definitional unfolding lemma for `annulusHardyExtremal`. -/
theorem annulusHardyExtremal_def (n : ℕ) (α r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    annulusHardyExtremal n α r₁ r₂ x =
      ‖x‖ ^ ((2 - α - (n : ℝ)) / 2) *
        Real.sin (Real.pi * Real.log (‖x‖ / r₁) / Real.log (r₂ / r₁)) := by
  rfl

/-- Evaluating `annulusHardyExtremal n α r₁ r₂` at `x` equals evaluating the one-dimensional
extremal `diffHardyExtremal (α + n - 1) r₁ r₂` at `‖x‖`. -/
theorem annulusHardyExtremal_eq_diffHardyExtremal (n : ℕ) (α r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    annulusHardyExtremal n α r₁ r₂ x = diffHardyExtremal (α + (n : ℝ) - 1) r₁ r₂ ‖x‖ := by
  rw [annulusHardyExtremal_def, diffHardyExtremal_def]
  congr 2
  ring

/-- For `0 < r₁`, `annulusHardyExtremal n α r₁ r₂` is smooth (`ContDiffOn ℝ m`) on the punctured
space `{x | x ≠ 0}` for every smoothness order `m`. -/
theorem contDiffOn_annulusHardyExtremal {n : ℕ} {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (annulusHardyExtremal n α r₁ r₂)
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := by
  have heq : annulusHardyExtremal n α r₁ r₂ =
      (diffHardyExtremal (α + (n : ℝ) - 1) r₁ r₂) ∘ norm :=
    funext (annulusHardyExtremal_eq_diffHardyExtremal n α r₁ r₂)
  rw [heq]
  exact (contDiffOn_diffHardyExtremal (α := α + (n : ℝ) - 1) (b := r₂) hr₁).comp
    (contDiffOn_id.norm ℝ fun _ hx ↦ hx) fun _ hx ↦ norm_pos_iff.mpr hx

/-! ### Compact shell estimates and smooth power-weighted Hardy inequality -/

private noncomputable def closedAnnulusSet (n : ℕ) (r₁ r₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 r₂ \ Metric.ball 0 r₁

private lemma isCompact_closedAnnulusSet (n : ℕ) (r₁ r₂ : ℝ) :
    IsCompact (closedAnnulusSet n r₁ r₂) :=
  (isCompact_closedBall 0 r₂).diff Metric.isOpen_ball

private lemma isClosed_closedAnnulusSet (n : ℕ) (r₁ r₂ : ℝ) :
    IsClosed (closedAnnulusSet n r₁ r₂) :=
  Metric.isClosed_closedBall.sdiff Metric.isOpen_ball

private lemma annulusSet_subset_closedAnnulusSet (n : ℕ) (r₁ r₂ : ℝ) :
    annulusSet n r₁ r₂ ⊆ closedAnnulusSet n r₁ r₂ := fun _ hx ↦
  ⟨by simp [Metric.mem_closedBall, dist_zero_right, hx.2.le],
    by simp [Metric.mem_ball, dist_zero_right, hx.1.le]⟩

private lemma le_norm_of_mem_closedAnnulusSet {n : ℕ} {r₁ r₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedAnnulusSet n r₁ r₂) :
    r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂ := by
  rcases hx with ⟨hx₂, hx₁⟩
  simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hx₁ hx₂
  exact ⟨hx₁, hx₂⟩

private lemma continuousOn_norm_rpow_closedAnnulusSet {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (β : ℝ) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ β) (closedAnnulusSet n r₁ r₂) :=
  continuous_norm.continuousOn.rpow_const fun _ hx ↦
    Or.inl (hr₁.trans_le (le_norm_of_mem_closedAnnulusSet hx).1).ne'

private lemma integrableOn_norm_rpow_mul_annulusSet {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (β : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContinuousOn g (closedAnnulusSet n r₁ r₂)) :
    IntegrableOn (fun x ↦ ‖x‖ ^ β * g x) (annulusSet n r₁ r₂) volume :=
  (((continuousOn_norm_rpow_closedAnnulusSet hr₁ β).mul hg).integrableOn_compact
    (isCompact_closedAnnulusSet n r₁ r₂)).mono_set (annulusSet_subset_closedAnnulusSet n r₁ r₂)

private noncomputable def raySlice {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) : ℝ :=
  if 0 < r then f (r • (θ : EuclideanSpace ℝ (Fin n))) else 0

private lemma contDiff_raySlice {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hts : tsupport f ⊆ annulusSet n r₁ r₂)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContDiff ℝ 1 (raySlice f θ) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr0 : 0 < r
  · have hray : ContDiff ℝ 1 (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) :=
      hf.comp (contDiff_id.smul (contDiff_const (c := (θ : EuclideanSpace ℝ (Fin n)))))
    refine hray.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr0] with s hs
    exact ite_eq_left hs
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds (lt_of_le_of_lt (not_lt.mp hr0) hr₁)] with s hs
    simp only [raySlice]
    split_ifs with hs0
    · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      exact not_lt_of_ge ((norm_smul_sphere_of_nonneg hs0.le θ).symm ▸ hs.le) (hts hmem).1
    · rfl

private lemma tsupport_raySlice_subset_Ioo {n : ℕ} {r₁ r₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hts : tsupport f ⊆ annulusSet n r₁ r₂)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tsupport (raySlice f θ) ⊆ Set.Ioo r₁ r₂ := by
  let S : Set ℝ := (fun r : ℝ ↦ r • (θ : EuclideanSpace ℝ (Fin n))) ⁻¹' (tsupport f) ∩ Set.Ici 0
  have hS_closed : IsClosed S :=
    ((isClosed_tsupport f).preimage (continuous_id.smul continuous_const)).inter isClosed_Ici
  have hsupp_S : Function.support (raySlice f θ) ⊆ S := by
    intro r hr
    simp only [Function.mem_support, raySlice] at hr
    by_cases hr0 : 0 < r
    · rw [ite_eq_left hr0] at hr
      exact ⟨subset_tsupport f hr, hr0.le⟩
    · rw [ite_eq_right hr0] at hr
      exact absurd rfl hr
  have hS_Ioo : S ⊆ Set.Ioo r₁ r₂ := by
    rintro r ⟨hrf, hr0⟩
    have hann := hts hrf
    rwa [mem_annulusSet, norm_smul_sphere_of_nonneg hr0 θ] at hann
  exact (closure_minimal hsupp_S hS_closed).trans hS_Ioo

private lemma hasCompactSupport_raySlice {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : HasCompactSupport f) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasCompactSupport (raySlice f θ) := by
  have hisom : Isometry (fun r : ℝ ↦ r • (θ : EuclideanSpace ℝ (Fin n))) :=
    Isometry.of_dist_eq fun r s ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.dist_eq,
        Real.norm_eq_abs]
  refine (hsupp.comp_isClosedEmbedding hisom.isClosedEmbedding).mono fun r hr ↦ ?_
  simp only [Function.mem_support, Function.comp_apply, raySlice] at hr ⊢
  by_cases hr0 : 0 < r
  · rwa [ite_eq_left hr0] at hr
  · rw [ite_eq_right hr0] at hr
    exact absurd rfl hr

private lemma deriv_raySlice_eq_of_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : 0 < r) :
    deriv (raySlice f θ) r =
      deriv (fun s : ℝ ↦ f (s • (θ : EuclideanSpace ℝ (Fin n)))) r := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
  exact ite_eq_left hs

private lemma pow_pred_mul_rpow {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (β : ℝ) :
    r ^ (n - 1) * r ^ β = r ^ (β + (n : ℝ) - 1) := by
  rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hr]
  congr 1
  ring

/-- Power-weighted differential Hardy inequality on the open annulus `annulusSet n r₁ r₂` (`2 ≤ n`,
`0 < r₁ < r₂`) for compactly supported real-valued `C^1` functions. -/
theorem annulusHardy_ineq_smooth {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    annulusHardyConst n α r₁ r₂ *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * (f x) ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖gradient f x‖ ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hint_lhs : IntegrableOn (fun x ↦ ‖x‖ ^ (α - 2) * (f x) ^ 2) (annulusSet n r₁ r₂) volume :=
    integrableOn_norm_rpow_mul_annulusSet (r₂ := r₂) hr₁ (α - 2)
      (g := fun x ↦ (f x) ^ 2) (hf.continuous.continuousOn.pow 2)
  have hint_rhs :
      IntegrableOn (fun x ↦ ‖x‖ ^ α * ‖gradient f x‖ ^ 2) (annulusSet n r₁ r₂) volume :=
    integrableOn_norm_rpow_mul_annulusSet (r₂ := r₂) hr₁ α
      (g := fun x ↦ ‖gradient f x‖ ^ 2)
      (((hf.continuous_gradient one_ne_zero).norm.pow 2).continuousOn)
  rw [setIntegral_annulusSet_eq_integral_toSphere_integral_Ioo hn1 hr₁.le hint_lhs,
    setIntegral_annulusSet_eq_integral_toSphere_integral_Ioo hn1 hr₁.le hint_rhs,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono
    ((integrable_toSphere_setIntegral_Ioo_of_integrableOn hn1 hr₁.le hint_lhs).const_mul _)
    (integrable_toSphere_setIntegral_Ioo_of_integrableOn hn1 hr₁.le hint_rhs) fun θ ↦ ?_
  dsimp only
  let φ : ℝ → ℝ := raySlice f θ
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_raySlice hr₁ hf hts θ
  have h1d := diffHardy_ineq_smooth_setIntegral (α := α + (n : ℝ) - 1) hr₁ hr hφ_cd
    (hasCompactSupport_raySlice hsupp θ) (tsupport_raySlice_subset_Ioo hts θ)
  have hlhs_ray :
      ∫ r in Set.Ioo r₁ r₂,
          r ^ (n - 1) •
            (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (α - 2) *
              (f (r • (θ : EuclideanSpace ℝ (Fin n)))) ^ 2) =
        ∫ r in Set.Ioo r₁ r₂, r ^ ((α + (n : ℝ) - 1) - 2) * ‖φ r‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
    have hr0 : 0 < r := hr₁.trans hr_mem.1
    have hφr : φ r = f (r • (θ : EuclideanSpace ℝ (Fin n))) := ite_eq_left hr0
    rw [smul_eq_mul, norm_smul_sphere_of_nonneg hr0.le θ, ← mul_assoc,
      pow_pred_mul_rpow hn1 hr0 (α - 2), hφr, Real.norm_eq_abs, sq_abs]
    congr 2
    ring
  have hrhs_le :
      ∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 1) * ‖deriv φ r‖ ^ 2 ≤
        ∫ r in Set.Ioo r₁ r₂,
          r ^ (n - 1) •
            (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ α *
              ‖gradient f (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2) := by
    have hrpow_cont : ContinuousOn (fun r : ℝ ↦ r ^ (α + (n : ℝ) - 1)) (Set.Icc r₁ r₂) :=
      continuousOn_id.rpow_const fun _ hr_mem ↦ Or.inl (hr₁.trans_le hr_mem.1).ne'
    have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (α + (n : ℝ) - 1) * ‖deriv φ r‖ ^ 2)
        (Set.Ioo r₁ r₂) volume :=
      ((hrpow_cont.mul ((hφ_cd.continuous_deriv le_rfl).norm.pow 2).continuousOn
        ).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hcont2 : ContinuousOn
        (fun r : ℝ ↦
          r ^ (n - 1) •
            (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ α *
              ‖gradient f (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2))
        (Set.Icc r₁ r₂) := by
      have hgrad_ray :
          Continuous (fun r : ℝ ↦ ‖gradient f (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2) :=
        (((hf.continuous_gradient one_ne_zero).comp
          (continuous_id.smul (continuous_const (y := (θ : EuclideanSpace ℝ (Fin n)))))).norm.pow 2)
      refine (hrpow_cont.mul hgrad_ray.continuousOn).congr fun r hr_mem ↦ ?_
      have hr0 : 0 < r := hr₁.trans_le hr_mem.1
      rw [smul_eq_mul, norm_smul_sphere_of_nonneg hr0.le θ, ← mul_assoc,
        pow_pred_mul_rpow hn1 hr0 α]
      rfl
    refine setIntegral_mono_on hint1 (hcont2.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      measurableSet_Ioo fun r hr_mem ↦ ?_
    have hr0 : 0 < r := hr₁.trans hr_mem.1
    rw [smul_eq_mul, norm_smul_sphere_of_nonneg hr0.le θ, ← mul_assoc,
      pow_pred_mul_rpow hn1 hr0 α, deriv_raySlice_eq_of_pos f θ hr0, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (deriv_ray_sq_le_norm_gradient_sq hr0 (hf.differentiable one_ne_zero _))
      (Real.rpow_nonneg hr0.le _)
  rw [annulusHardyConst_eq_diffHardyConst, hlhs_ray]
  exact h1d.trans hrhs_le

/-- Power-weighted differential Hardy inequality on `annulusSet n r₁ r₂` (`2 ≤ n`, `0 < r₁ < r₂`)
for compactly supported `C^1` functions taking values in any `[RCLike 𝕜]`. -/
theorem annulusHardy_ineq_smooth_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) {f : EuclideanSpace ℝ (Fin n) → 𝕜}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    annulusHardyConst n α r₁ r₂ *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * ‖f x‖ ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α * ∑ i : Fin n, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 := by
  let fre : EuclideanSpace ℝ (Fin n) → ℝ := RCLike.reCLM (K := 𝕜) ∘ f
  let fim : EuclideanSpace ℝ (Fin n) → ℝ := RCLike.imCLM (K := 𝕜) ∘ f
  have hfre : ContDiff ℝ 1 fre := RCLike.reCLM.contDiff.comp hf
  have hfim : ContDiff ℝ 1 fim := RCLike.imCLM.contDiff.comp hf
  have h1 := annulusHardy_ineq_smooth (α := α) hn hr₁ hr hfre
    (hsupp.comp_left (map_zero RCLike.reCLM))
    ((tsupport_comp_subset (map_zero RCLike.reCLM) f).trans hts)
  have h2 := annulusHardy_ineq_smooth (α := α) hn hr₁ hr hfim
    (hsupp.comp_left (map_zero RCLike.imCLM))
    ((tsupport_comp_subset (map_zero RCLike.imCLM) f).trans hts)
  have hint_v (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ContDiff ℝ 1 g) :
      IntegrableOn (fun x ↦ ‖x‖ ^ (α - 2) * (g x) ^ 2) (annulusSet n r₁ r₂) volume :=
    integrableOn_norm_rpow_mul_annulusSet (r₂ := r₂) hr₁ (α - 2)
      (g := fun x ↦ (g x) ^ 2) (hg.continuous.continuousOn.pow 2)
  have hint_g (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ContDiff ℝ 1 g) :
      IntegrableOn (fun x ↦ ‖x‖ ^ α * ‖gradient g x‖ ^ 2) (annulusSet n r₁ r₂) volume :=
    integrableOn_norm_rpow_mul_annulusSet (r₂ := r₂) hr₁ α
      (g := fun x ↦ ‖gradient g x‖ ^ 2)
      (((hg.continuous_gradient one_ne_zero).norm.pow 2).continuousOn)
  have hgrad_coord (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ContDiff ℝ 1 g)
      (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      gradient g x i = fderiv ℝ g x (EuclideanSpace.single i 1) := by
    rw [(hg.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  have hsplit_v :
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * ‖f x‖ ^ 2 =
        (∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * (fre x) ^ 2) +
          ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * (fim x) ^ 2 := by
    rw [← integral_add (hint_v fre hfre) (hint_v fim hfim)]
    refine setIntegral_congr_fun (isOpen_annulusSet n r₁ r₂).measurableSet fun x _ ↦ ?_
    simp only [fre, fim, Function.comp_apply, RCLike.reCLM_apply, RCLike.imCLM_apply]
    rw [RCLike.norm_sq_eq_def, sq, sq, mul_add]
  have hsplit_g :
      ∫ x in annulusSet n r₁ r₂,
          ‖x‖ ^ α * ∑ i : Fin n, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2 =
        (∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖gradient fre x‖ ^ 2) +
          ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖gradient fim x‖ ^ 2 := by
    rw [← integral_add (hint_g fre hfre) (hint_g fim hfim)]
    refine setIntegral_congr_fun (isOpen_annulusSet n r₁ r₂).measurableSet fun x _ ↦ ?_
    rw [← mul_add, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre_fd : fderiv ℝ fre x (EuclideanSpace.single i 1) =
        RCLike.re (fderiv ℝ f x (EuclideanSpace.single i 1)) := by
      have hc := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp x
        (hf.differentiable one_ne_zero x).hasFDerivAt
      simpa [fre] using DFunLike.congr_fun hc.fderiv (EuclideanSpace.single i 1)
    have him_fd : fderiv ℝ fim x (EuclideanSpace.single i 1) =
        RCLike.im (fderiv ℝ f x (EuclideanSpace.single i 1)) := by
      have hc := (RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp x
        (hf.differentiable one_ne_zero x).hasFDerivAt
      simpa [fim] using DFunLike.congr_fun hc.fderiv (EuclideanSpace.single i 1)
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, hgrad_coord fre hfre x i,
      hgrad_coord fim hfim x i, hre_fd, him_fd, RCLike.norm_sq_eq_def, sq, sq]
  rw [hsplit_v, hsplit_g, mul_add]
  exact add_le_add h1 h2

/-! ### Continuity of weighted `L^2` forms and zero-boundary Sobolev inequalities -/

private lemma memLp_top_norm_rpow_innerSL {J : Type*} [NormedAddCommGroup J]
    [InnerProductSpace ℝ J] {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (β : ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ β) • innerSL ℝ (E := J)) ⊤
      (volume.restrict (annulusSet n r₁ r₂)) :=
  ((continuousOn_norm_rpow_closedAnnulusSet (r₂ := r₂) hr₁ β).smul
    continuousOn_const).memLp_restrict_of_subset_isCompact
    (isCompact_closedAnnulusSet n r₁ r₂) (isOpen_annulusSet n r₁ r₂).measurableSet
    (annulusSet_subset_closedAnnulusSet n r₁ r₂) ⊤

private lemma integrable_weighted_norm_sq {J : Type*} [NormedAddCommGroup J]
    [InnerProductSpace ℝ J] {n : ℕ} {r₁ r₂ β : ℝ} (hr₁ : 0 < r₁)
    (u : Lp J 2 (volume.restrict (annulusOpen n r₁ r₂))) :
    IntegrableOn (fun x ↦ ‖x‖ ^ β * ‖u x‖ ^ 2) (annulusSet n r₁ r₂) volume := by
  have h := (memLp_top_norm_rpow_innerSL (J := J) (n := n) (r₂ := r₂) hr₁ β
    ).integrable_bilinear_apply (Lp.memLp u) (Lp.memLp u)
  exact h.congr (Filter.Eventually.of_forall fun x ↦ by
    simp only [smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq])

private lemma continuous_weighted_norm_sq_integral {J : Type*} [NormedAddCommGroup J]
    [InnerProductSpace ℝ J] {n : ℕ} {r₁ r₂ β : ℝ} (hr₁ : 0 < r₁)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : s = annulusSet n r₁ r₂) :
    Continuous (fun u : Lp J 2 (volume.restrict s) ↦
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ β * ‖u x‖ ^ 2) := by
  subst hs
  let μ := volume.restrict (annulusSet n r₁ r₂)
  have hB := memLp_top_norm_rpow_innerSL (J := J) (n := n) (r₂ := r₂) hr₁ β
  let B := hB.toLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ β) • innerSL ℝ (E := J))
  have hcont : Continuous (fun u : Lp J 2 μ ↦ TauCeti.lpBilinearMap μ B u u) :=
    (TauCeti.lpBilinearMap μ B).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
  refine hcont.congr fun u ↦ ?_
  rw [TauCeti.lpBilinearMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [hB.coeFn_toLp] with x hx
  rw [hx]
  simp only [smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

/-- Power-weighted differential Hardy inequality on the real zero-boundary Sobolev space
`W_0^{1,2}(A_n(r_1, r_2))` (`2 ≤ n`, `0 < r₁ < r₂`). -/
theorem annulusHardy_ineq_w1p0 {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (f : TauCeti.W1p0 volume (annulusOpen n r₁ r₂) 2) :
    annulusHardyConst n α r₁ r₂ *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * (TauCeti.W1p.value f.1 x) ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖TauCeti.W1p.gradient f.1 x‖ ^ 2 := by
  have hL : Continuous (fun u : TauCeti.W1p volume (annulusOpen n r₁ r₂) 2 ↦
      annulusHardyConst n α r₁ r₂ *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * (TauCeti.W1p.value u x) ^ 2) := by
    have h := (continuous_weighted_norm_sq_integral (J := ℝ) (n := n) (r₂ := r₂) (β := α - 2)
      hr₁ (coe_annulusOpen n r₁ r₂)).comp TauCeti.W1p.valueL.continuous
    refine continuous_const.mul (h.congr fun u ↦ ?_)
    simp only [Function.comp_apply, TauCeti.W1p.valueL_apply, Real.norm_eq_abs, sq_abs]
  have hR : Continuous (fun u : TauCeti.W1p volume (annulusOpen n r₁ r₂) 2 ↦
      ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖TauCeti.W1p.gradient u x‖ ^ 2) := by
    have h := (continuous_weighted_norm_sq_integral (J := EuclideanSpace ℝ (Fin n)) (n := n)
      (r₂ := r₂) (β := α) hr₁ (coe_annulusOpen n r₁ r₂)).comp TauCeti.W1p.gradientL.continuous
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using h
  have hsub := TauCeti.w1p0Submodule_subset_of_isClosed (mu := volume)
    (Omega := annulusOpen n r₁ r₂) (p := 2) (isClosed_le hL hR) fun φ ↦ ?_
  · exact hsub f.2
  · have hval := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
      (Omega := annulusOpen n r₁ r₂) (p := 2) φ
    have hgrad : TauCeti.W1p.gradient
        (TauCeti.W1p.ofTestFunctionₗ volume (annulusOpen n r₁ r₂) 2 φ)
        =ᵐ[volume.restrict (annulusSet n r₁ r₂)]
          gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := annulusOpen n r₁ r₂) 2 φ
    have hlhs : ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ (α - 2) * (TauCeti.W1p.value
          (TauCeti.W1p.ofTestFunctionₗ volume (annulusOpen n r₁ r₂) 2 φ) x) ^ 2 =
        ∫ x in annulusSet n r₁ r₂,
          ‖x‖ ^ (α - 2) * ((φ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hval] with x hx
      rw [hx]
    have hrhs : ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α * ‖TauCeti.W1p.gradient
          (TauCeti.W1p.ofTestFunctionₗ volume (annulusOpen n r₁ r₂) 2 φ) x‖ ^ 2 =
        ∫ x in annulusSet n r₁ r₂,
          ‖x‖ ^ α * ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad] with x hx
      rw [hx]
    change annulusHardyConst n α r₁ r₂ * _ ≤ _
    rw [hlhs, hrhs]
    exact annulusHardy_ineq_smooth hn hr₁ hr (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport φ.tsupport_subset

/-- Power-weighted differential Hardy inequality on the complex zero-boundary Sobolev space
`W_0^{1,2}(A_n(r_1, r_2); ℂ)` (`2 ≤ n`, `0 < r₁ < r₂`). -/
theorem annulusHardy_ineq_w12ZeroComplex {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (f : TauCeti.W12Complex volume (annulusOpen n r₁ r₂))
    (hf : f ∈ TauCeti.w12ZeroSubmodule volume (annulusOpen n r₁ r₂)) :
    annulusHardyConst n α r₁ r₂ *
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * ‖TauCeti.W12Complex.value f x‖ ^ 2 ≤
      ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α * (‖TauCeti.W12Complex.gradRe f x‖ ^ 2 +
          ‖TauCeti.W12Complex.gradIm f x‖ ^ 2) := by
  obtain ⟨hre, him⟩ := (TauCeti.mem_w12ZeroSubmodule_iff f).mp hf
  have h1 := annulusHardy_ineq_w1p0 (α := α) hn hr₁ hr ⟨f.re, hre⟩
  have h2 := annulusHardy_ineq_w1p0 (α := α) hn hr₁ hr ⟨f.im, him⟩
  have hint_v (u : TauCeti.W1p volume (annulusOpen n r₁ r₂) 2) :
      IntegrableOn (fun x ↦ ‖x‖ ^ (α - 2) * (TauCeti.W1p.value u x) ^ 2)
        (annulusSet n r₁ r₂) volume :=
    (integrable_weighted_norm_sq (r₂ := r₂) (β := α - 2) hr₁ (TauCeti.W1p.value u)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hval : ∫ x in annulusSet n r₁ r₂,
      ‖x‖ ^ (α - 2) * ‖TauCeti.W12Complex.value f x‖ ^ 2 =
      (∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * (TauCeti.W1p.value f.re x) ^ 2) +
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ (α - 2) * (TauCeti.W1p.value f.im x) ^ 2 := by
    rw [← integral_add (hint_v f.re) (hint_v f.im)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W12Complex.value_apply_ae f] with x hx
    rw [hx, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    ring
  have hgrad : ∫ x in annulusSet n r₁ r₂,
      ‖x‖ ^ α * (‖TauCeti.W12Complex.gradRe f x‖ ^ 2 +
        ‖TauCeti.W12Complex.gradIm f x‖ ^ 2) =
      (∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖TauCeti.W1p.gradient f.re x‖ ^ 2) +
        ∫ x in annulusSet n r₁ r₂, ‖x‖ ^ α * ‖TauCeti.W1p.gradient f.im x‖ ^ 2 := by
    rw [← integral_add
      (integrable_weighted_norm_sq (r₂ := r₂) (β := α) hr₁ (TauCeti.W1p.gradient f.re))
      (integrable_weighted_norm_sq (r₂ := r₂) (β := α) hr₁ (TauCeti.W1p.gradient f.im))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def, mul_add]
  rw [hval, hgrad, mul_add]
  exact add_le_add h1 h2

/-! ### Extremal function in `W_0^{1,2}`, attainment of equality, and optimality -/

private lemma norm_gradient_annulusHardyExtremal_sq {n : ℕ} {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < ‖x‖) :
    ‖gradient (annulusHardyExtremal n α r₁ r₂) x‖ ^ 2 =
      (deriv (diffHardyExtremal (α + (n : ℝ) - 1) r₁ r₂) ‖x‖) ^ 2 := by
  set φ : ℝ → ℝ := diffHardyExtremal (α + (n : ℝ) - 1) r₁ r₂
  have hnorm_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    have hsq := TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x
    simp only [sub_zero] at hsq
    have hsqrt : HasGradientAt ((fun t : ℝ ↦ √t) ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
        ((1 / (2 * √(‖x‖ ^ 2))) • ((2 : ℝ) • x)) x :=
      HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
        (Real.hasDerivAt_sqrt (sq_pos_of_pos hx).ne') hsq
    have hfn : ((fun t : ℝ ↦ √t) ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
        fun y ↦ ‖y‖ := funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    have hvec : (1 / (2 * √(‖x‖ ^ 2))) • ((2 : ℝ) • x) = ‖x‖⁻¹ • x := by
      rw [Real.sqrt_sq (norm_nonneg x), smul_smul]
      congr 1
      field_simp [hx.ne']
    rwa [hfn, hvec] at hsqrt
  have hφ_deriv : HasDerivAt φ (deriv φ ‖x‖) ‖x‖ :=
    (((contDiffOn_diffHardyExtremal (α := α + (n : ℝ) - 1) (b := r₂) hr₁ (n := 1)
      ).differentiableOn one_ne_zero ‖x‖ hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hext_grad : HasGradientAt (annulusHardyExtremal n α r₁ r₂)
      (deriv φ ‖x‖ • (‖x‖⁻¹ • x)) x := by
    have heq : annulusHardyExtremal n α r₁ r₂ = φ ∘ norm :=
      funext (annulusHardyExtremal_eq_diffHardyExtremal n α r₁ r₂)
    rw [heq]
    exact HasDerivAt.comp_hasGradientAt (g := (norm : EuclideanSpace ℝ (Fin n) → ℝ))
      hφ_deriv hnorm_grad
  rw [hext_grad.gradient, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
    inv_pow]
  field_simp [hx.ne']

/-- For `2 ≤ n` and `0 < r₁ < r₂`, the weighted `L^2` integral of `annulusHardyExtremal n α r₁ r₂`
over `annulusSet n r₁ r₂` is strictly positive. -/
theorem annulusHardy_extremal_rhs_pos {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) :
    0 < ∫ x in annulusSet n r₁ r₂,
      ‖x‖ ^ (α - 2) * (annulusHardyExtremal n α r₁ r₂ x) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euclideanSpace_of_one_le hn1
  have hKU : closedAnnulusSet n r₁ r₂ ⊆ {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := fun _ hx ↦
    norm_pos_iff.mp (hr₁.trans_le (le_norm_of_mem_closedAnnulusSet hx).1)
  have hint : IntegrableOn (fun x ↦ ‖x‖ ^ (α - 2) * (annulusHardyExtremal n α r₁ r₂ x) ^ 2)
      (annulusSet n r₁ r₂) volume :=
    integrableOn_norm_rpow_mul_annulusSet (r₂ := r₂) hr₁ (α - 2)
      (g := fun x ↦ (annulusHardyExtremal n α r₁ r₂ x) ^ 2)
      (((contDiffOn_annulusHardyExtremal (n := n) (α := α) (r₂ := r₂) hr₁ (m := 1)
        ).continuousOn.mono hKU).pow 2)
  rw [setIntegral_annulusSet_eq_integral_toSphere_integral_Ioo hn1 hr₁.le hint]
  let I : ℝ := ∫ r in Set.Ioo r₁ r₂,
    r ^ ((α + (n : ℝ) - 1) - 2) * (diffHardyExtremal (α + (n : ℝ) - 1) r₁ r₂ r) ^ 2
  have hcongr : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ r in Set.Ioo r₁ r₂, r ^ (n - 1) •
        (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (α - 2) *
          (annulusHardyExtremal n α r₁ r₂ (r • (θ : EuclideanSpace ℝ (Fin n)))) ^ 2)) = I := by
    intro θ
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
    have hr0 : 0 < r := hr₁.trans hr_mem.1
    rw [smul_eq_mul, annulusHardyExtremal_eq_diffHardyExtremal,
      norm_smul_sphere_of_nonneg hr0.le θ, ← mul_assoc, pow_pred_mul_rpow hn1 hr0 (α - 2)]
    congr 2
    ring
  simp_rw [hcongr]
  rw [MeasureTheory.integral_const, smul_eq_mul]
  have hμ_ne := Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have huniv_ne : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≠ 0 :=
    fun h0 ↦ hμ_ne (Measure.measure_univ_eq_zero.mp h0)
  exact mul_pos (ENNReal.toReal_pos huniv_ne (measure_ne_top _ _))
    (diffHardy_extremal_rhs_pos (α := α + (n : ℝ) - 1) hr₁ hr)

/-- Equality holds in the power-weighted differential Hardy inequality on `annulusSet n r₁ r₂` for
the radial extremal function `annulusHardyExtremal n α r₁ r₂`. -/
theorem annulusHardy_equality_extremal {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) :
    ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α * ‖gradient (annulusHardyExtremal n α r₁ r₂) x‖ ^ 2 =
      annulusHardyConst n α r₁ r₂ *
        ∫ x in annulusSet n r₁ r₂,
          ‖x‖ ^ (α - 2) * (annulusHardyExtremal n α r₁ r₂ x) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hKU : closedAnnulusSet n r₁ r₂ ⊆ {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := fun _ hx ↦
    norm_pos_iff.mp (hr₁.trans_le (le_norm_of_mem_closedAnnulusSet hx).1)
  have hdφ_cont : ContinuousOn (deriv (diffHardyExtremal (α + (n : ℝ) - 1) r₁ r₂))
      (Set.Icc r₁ r₂) :=
    ((contDiffOn_diffHardyExtremal (α := α + (n : ℝ) - 1) (b := r₂) hr₁ (n := 1)
      ).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono fun _ hr_mem ↦ hr₁.trans_le hr_mem.1
  have hgrad_cont_K : ContinuousOn
      (fun x ↦ ‖gradient (annulusHardyExtremal n α r₁ r₂) x‖ ^ 2)
      (closedAnnulusSet n r₁ r₂) :=
    ((hdφ_cont.comp continuous_norm.continuousOn fun _ hx ↦
      le_norm_of_mem_closedAnnulusSet hx).pow 2).congr fun _ hx ↦
      norm_gradient_annulusHardyExtremal_sq hr₁
        (hr₁.trans_le (le_norm_of_mem_closedAnnulusSet hx).1)
  have hint_lhs := integrableOn_norm_rpow_mul_annulusSet (r₂ := r₂) hr₁ α hgrad_cont_K
  have hint_rhs : IntegrableOn (fun x ↦ ‖x‖ ^ (α - 2) * (annulusHardyExtremal n α r₁ r₂ x) ^ 2)
      (annulusSet n r₁ r₂) volume :=
    integrableOn_norm_rpow_mul_annulusSet (r₂ := r₂) hr₁ (α - 2)
      (g := fun x ↦ (annulusHardyExtremal n α r₁ r₂ x) ^ 2)
      (((contDiffOn_annulusHardyExtremal (n := n) (α := α) (r₂ := r₂) hr₁ (m := 1)
        ).continuousOn.mono hKU).pow 2)
  rw [setIntegral_annulusSet_eq_integral_toSphere_integral_Ioo hn1 hr₁.le hint_lhs,
    setIntegral_annulusSet_eq_integral_toSphere_integral_Ioo hn1 hr₁.le hint_rhs,
    ← MeasureTheory.integral_const_mul, annulusHardyConst_eq_diffHardyConst]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hlhs_ray :
      ∫ r in Set.Ioo r₁ r₂, r ^ (n - 1) •
          (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ α *
            ‖gradient (annulusHardyExtremal n α r₁ r₂)
              (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2) =
        ∫ r in Set.Ioo r₁ r₂,
          r ^ (α + (n : ℝ) - 1) *
            (deriv (diffHardyExtremal (α + (n : ℝ) - 1) r₁ r₂) r) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
    have hr0 : 0 < r := hr₁.trans hr_mem.1
    have hnorm := norm_smul_sphere_of_nonneg hr0.le θ
    rw [smul_eq_mul, norm_gradient_annulusHardyExtremal_sq hr₁ (hnorm.symm ▸ hr0), hnorm,
      ← mul_assoc, pow_pred_mul_rpow hn1 hr0 α]
  have hrhs_ray :
      ∫ r in Set.Ioo r₁ r₂, r ^ (n - 1) •
          (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (α - 2) *
            (annulusHardyExtremal n α r₁ r₂ (r • (θ : EuclideanSpace ℝ (Fin n)))) ^ 2) =
        ∫ r in Set.Ioo r₁ r₂,
          r ^ ((α + (n : ℝ) - 1) - 2) *
            (diffHardyExtremal (α + (n : ℝ) - 1) r₁ r₂ r) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
    have hr0 : 0 < r := hr₁.trans hr_mem.1
    rw [smul_eq_mul, annulusHardyExtremal_eq_diffHardyExtremal,
      norm_smul_sphere_of_nonneg hr0.le θ, ← mul_assoc, pow_pred_mul_rpow hn1 hr0 (α - 2)]
    congr 2
    ring
  rw [hlhs_ray, hrhs_ray, diffHardy_equality_extremal hr₁ hr]

/-- For `2 ≤ n` and `0 < r₁ < r₂`, `annulusHardyExtremal n α r₁ r₂` defines a nonzero element of
`W_0^{1,2}(A_n(r_1, r_2))` whose value and weak gradient agree almost everywhere with
`annulusHardyExtremal n α r₁ r₂` and its classical gradient. -/
theorem exists_w1p0_annulusHardyExtremal {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∃ u : TauCeti.W1p0 volume (annulusOpen n r₁ r₂) 2,
      TauCeti.W1p.value u.1 ≠ 0 ∧
        TauCeti.W1p.value u.1 =ᵐ[volume.restrict (annulusSet n r₁ r₂)]
          annulusHardyExtremal n α r₁ r₂ ∧
        TauCeti.W1p.gradient u.1 =ᵐ[volume.restrict (annulusSet n r₁ r₂)]
          gradient (annulusHardyExtremal n α r₁ r₂) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | x ≠ 0}
  have hKU : closedAnnulusSet n r₁ r₂ ⊆ U := fun _ hx ↦
    norm_pos_iff.mp (hr₁.trans_le (le_norm_of_mem_closedAnnulusSet hx).1)
  have hφ1 : ContDiffOn ℝ 1 (annulusHardyExtremal n α r₁ r₂) U :=
    contDiffOn_annulusHardyExtremal hr₁
  obtain ⟨u₀, hval, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := annulusOpen n r₁ r₂) (p := 2) isOpen_ne hφ1
      (isCompact_closedAnnulusSet n r₁ r₂) (annulusSet_subset_closedAnnulusSet n r₁ r₂) hKU
  have hclos_sub : closure (annulusSet n r₁ r₂) ⊆ closedAnnulusSet n r₁ r₂ :=
    closure_minimal (annulusSet_subset_closedAnnulusSet n r₁ r₂)
      (isClosed_closedAnnulusSet n r₁ r₂)
  have hbdd : Bornology.IsBounded
      (annulusOpen n r₁ r₂ : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := r₂)).subset fun x hx ↦ by
      rw [coe_annulusOpen, mem_annulusSet] at hx
      simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have hcont_cl : ContinuousOn (annulusHardyExtremal n α r₁ r₂)
      (closure (annulusOpen n r₁ r₂ : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [coe_annulusOpen]
    exact hφ1.continuousOn.mono (hclos_sub.trans hKU)
  have hfront : ∀ x ∈ frontier (annulusOpen n r₁ r₂ : Set (EuclideanSpace ℝ (Fin n))),
      annulusHardyExtremal n α r₁ r₂ x = 0 := by
    intro x hx
    rw [coe_annulusOpen, frontier, (isOpen_annulusSet n r₁ r₂).interior_eq] at hx
    rcases hx with ⟨hx_cl, hx_not⟩
    obtain ⟨h1, h2⟩ := le_norm_of_mem_closedAnnulusSet (hclos_sub hx_cl)
    rw [mem_annulusSet, not_and_or, not_lt, not_lt] at hx_not
    rw [annulusHardyExtremal_eq_diffHardyExtremal]
    rcases hx_not with hle₁ | hge₂
    · rw [le_antisymm hle₁ h1]
      exact diffHardyExtremal_left hr₁
    · rw [le_antisymm h2 hge₂]
      exact diffHardyExtremal_right hr₁ hr
  have hp2 : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  have hu₀_mem : u₀ ∈ TauCeti.w1p0Submodule volume (annulusOpen n r₁ r₂) 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure hp2 hbdd hcont_cl hfront hval
  have hne : TauCeti.W1p.value u₀ ≠ 0 := by
    intro hzero
    have hae0 : annulusHardyExtremal n α r₁ r₂ =ᵐ[volume.restrict (annulusSet n r₁ r₂)] 0 :=
      hval.symm.trans (hzero ▸ Lp.coeFn_zero ℝ 2 _)
    have hint0 : ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ (α - 2) * (annulusHardyExtremal n α r₁ r₂ x) ^ 2 = 0 := by
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (MeasureTheory.integral_zero _ _)
      filter_upwards [hae0] with x hx
      simp [hx]
    exact (annulusHardy_extremal_rhs_pos hn hr₁ hr).ne' hint0
  exact ⟨⟨u₀, hu₀_mem⟩, hne, hval, hgrad⟩

/-- The constant `annulusHardyConst n α r₁ r₂` is optimal in the power-weighted differential Hardy
inequality on `W_0^{1,2}(A_n(r_1, r_2))` (`2 ≤ n`, `0 < r₁ < r₂`). -/
theorem annulusHardyConst_optimal {n : ℕ} (hn : 2 ≤ n) {α r₁ r₂ C : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hC : ∀ f : TauCeti.W1p0 volume (annulusOpen n r₁ r₂) 2,
      C * ∫ x in annulusSet n r₁ r₂,
          ‖x‖ ^ (α - 2) * (TauCeti.W1p.value f.1 x) ^ 2 ≤
        ∫ x in annulusSet n r₁ r₂,
          ‖x‖ ^ α * ‖TauCeti.W1p.gradient f.1 x‖ ^ 2) :
    C ≤ annulusHardyConst n α r₁ r₂ := by
  obtain ⟨u, -, hv, hg⟩ := exists_w1p0_annulusHardyExtremal (α := α) hn hr₁ hr
  have hu := hC u
  have hlhs : ∫ x in annulusSet n r₁ r₂,
      ‖x‖ ^ (α - 2) * (TauCeti.W1p.value u.1 x) ^ 2 =
      ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ (α - 2) * (annulusHardyExtremal n α r₁ r₂ x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx]
  have hrhs : ∫ x in annulusSet n r₁ r₂,
      ‖x‖ ^ α * ‖TauCeti.W1p.gradient u.1 x‖ ^ 2 =
      ∫ x in annulusSet n r₁ r₂,
        ‖x‖ ^ α * ‖gradient (annulusHardyExtremal n α r₁ r₂) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [hlhs, hrhs, annulusHardy_equality_extremal hn hr₁ hr] at hu
  exact le_of_mul_le_mul_right hu (annulusHardy_extremal_rhs_pos hn hr₁ hr)

end Papers.arxiv_2408_01884
