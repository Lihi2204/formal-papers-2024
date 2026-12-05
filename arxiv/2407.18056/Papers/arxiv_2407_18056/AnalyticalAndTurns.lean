module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Piccioli, "Computing an Aircraft's
   Gliding Range and Minimal Return Altitude in Presence of Obstacles and Wind",
   arXiv:2407.18056 (v1), https://arxiv.org/abs/2407.18056v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Gauge
public import Papers.arxiv_2407_18056.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytical Uniform-Wind HJB Solutions and Turn Altitude Loss Bounds

Analytical uniform-wind solutions of GRRP and MRAP together with turn-plus-straight altitude loss
discrepancy bounds from `arXiv:2407.18056v1` by Giovanni Piccioli.

## Main declarations
- `uniformWindGauge`, `uniformWindGRRP`, `uniformWindMRAP`, `hasGradientAt_uniformWindGauge`,
  `gradient_uniformWindGRRP`, `gradient_uniformWindGRRP_apply`,
  `inner_gradient_uniformWindGRRP_rHat`
- `eqB3_spurious_norm_counterexample`, `uniformWindGRRP_nonconvex_counterexample`
- `uniformWindGRRP_solves_hjb_iff_convex`, `uniformWindGRRP_isGRRPHJBSolution`,
  `uniformWindMRAP_solves_hjb_of_convex`
- `constAirspeedGlideRatio`, `uniformWindGauge_constAirspeed_eq_gauge`,
  `convexOn_uniformWindGauge_constAirspeed`
- `straightGlideLoss`, `turnStraightGlideLoss`, `turnStraightGlideLoss_sub_le`,
  `turnStraightGlideLoss_le_conservative_of_large_dist`, `conservative_breakdown_at_origin`

## Source correspondence
`apssamp.tex` Appendix B (`app:analytic_grrp_mrap`, `eq:HJB_S1_unif_wind`,
`eq:constraints_HJB_S1_no_terrain`), Sections II.B/IV.A/Appendix G (`sec:GRRP_theory`,
`app:error_algo`), and Appendix D (`app:altitude_loss_turns`, `fig:concat_traj`).

## Formalization Notes
See `README.md#formalization-notes` for Appendix B discrepancies witnessed by
`eqB3_spurious_norm_counterexample` and `uniformWindGRRP_nonconvex_counterexample`.
-/

public section
namespace Papers.arxiv_2407_18056
open Filter InnerProductSpace Metric Set
open scoped RealInnerProductSpace Topology

/-! ### Uniform-Wind Gauge, GRRP Ansatz, and MRAP Ansatz -/

/-- Positively $1$-homogeneous uniform-wind gauge $Q(\bm r) = \|\bm r\| / g(\bm r / \|\bm r\|)$. -/
noncomputable def uniformWindGauge (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ := if r = 0 then 0 else ‖r‖ / g (‖r‖⁻¹ • r)
/-- Explicit `if`-expression unfolding `uniformWindGauge`. -/
theorem uniformWindGauge_def (g : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    uniformWindGauge g r = if r = 0 then 0 else ‖r‖ / g (‖r‖⁻¹ • r) := by rfl
/-- The uniform-wind gauge vanishes at the origin. -/
@[simp] theorem uniformWindGauge_zero (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    uniformWindGauge g 0 = 0 := by simp [uniformWindGauge]
/-- Evaluation of `uniformWindGauge` at any nonzero vector $\bm r \ne \bm 0$. -/
theorem uniformWindGauge_of_ne_zero (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0) :
    uniformWindGauge g r = ‖r‖ / g (‖r‖⁻¹ • r) := by simp [uniformWindGauge, hr]
/-- Positive $1$-homogeneity of `uniformWindGauge` for scalars $c \ge 0$. -/
theorem uniformWindGauge_smul_nonneg (g : EuclideanSpace ℝ (Fin 2) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (r : EuclideanSpace ℝ (Fin 2)) : uniformWindGauge g (c • r) = c * uniformWindGauge g r := by
  rcases hc.eq_or_lt with rfl | hc_pos; · simp
  by_cases hr : r = 0; · simp [hr]
  have hnorm : ‖c • r‖ = c * ‖r‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  rw [uniformWindGauge_of_ne_zero g (smul_ne_zero hc_pos.ne' hr), uniformWindGauge_of_ne_zero g hr,
    hnorm, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one, mul_div_assoc]

/-- Uniform-wind GRRP ansatz $U(\bm y) = \|\bm y - \bm x_0\| / g((\bm y - \bm x_0) /
\|\bm y - \bm x_0\|)$. -/
noncomputable def uniformWindGRRP (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin 2)) : ℝ := uniformWindGauge g (y - x₀)
/-- Unfolding identity for `uniformWindGRRP`. -/
theorem uniformWindGRRP_def (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    uniformWindGRRP g x₀ y = uniformWindGauge g (y - x₀) := by rfl
/-- Boundary condition $U(\bm x_0) = 0$. -/
@[simp] theorem uniformWindGRRP_self (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : uniformWindGRRP g x₀ x₀ = 0 := by simp [uniformWindGRRP]

/-- Uniform-wind MRAP ansatz $V(\bm y) = h_a + \|\bm y - \bm x_a\| / g((\bm x_a - \bm y) /
\|\bm y - \bm x_a\|)$. -/
noncomputable def uniformWindMRAP (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2)) (h_a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  h_a + uniformWindGauge g (x_a - y)
/-- Unfolding identity for `uniformWindMRAP`. -/
theorem uniformWindMRAP_def (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2)) (h_a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    uniformWindMRAP g x_a h_a y = h_a + uniformWindGauge g (x_a - y) := by rfl
/-- Boundary condition $V(\bm x_a) = h_a$ at the airfield. -/
@[simp] theorem uniformWindMRAP_self (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2)) (h_a : ℝ) :
    uniformWindMRAP g x_a h_a x_a = h_a := by simp [uniformWindMRAP]
/-- Quotient form of `uniformWindMRAP` when $h_a = 0$ and $\bm y \ne \bm x_a$. -/
theorem uniformWindMRAP_zero_of_ne (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x_a y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ x_a) :
    uniformWindMRAP g x_a 0 y = ‖y - x_a‖ / g (‖y - x_a‖⁻¹ • (x_a - y)) := by
  rw [uniformWindMRAP, zero_add, uniformWindGauge_of_ne_zero g (sub_ne_zero.mpr hy.symm),
    norm_sub_rev]

private lemma unit_smul_mem_unitCircle {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0) :
    ‖r‖⁻¹ • r ∈ unitCircle := by
  rw [mem_unitCircle_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hr)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
private lemma uniformWindGauge_nonneg {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_pos : ∀ u ∈ unitCircle, 0 < g u) (r : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ uniformWindGauge g r := by
  by_cases hr : r = 0; · simp [hr]
  exact uniformWindGauge_of_ne_zero g hr ▸
    div_nonneg (norm_nonneg r) (hg_pos _ (unit_smul_mem_unitCircle hr)).le
private lemma uniformWindGauge_pos {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_pos : ∀ u ∈ unitCircle, 0 < g u) {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0) :
    0 < uniformWindGauge g r :=
  uniformWindGauge_of_ne_zero g hr ▸
    div_pos (norm_pos_iff.mpr hr) (hg_pos _ (unit_smul_mem_unitCircle hr))

/-! ### Exact $0$-Homogeneous Gradient Formula and Euler Identity -/

private lemma hasFDerivAt_norm_euclidean {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) (innerSL ℝ (‖r‖⁻¹ • r)) r := by
  have h1 := (hasStrictFDerivAt_norm_sq r).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr))
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ √(‖z‖ ^ 2)) = fun z ↦ ‖z‖ from
    funext fun z ↦ Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq (norm_nonneg r)] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]; field_simp

private lemma hasFDerivAt_unitVec {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖⁻¹ • z)
      (‖r‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (‖r‖ ^ 2)⁻¹ • (innerSL ℝ (‖r‖⁻¹ • r)).smulRight r) r :=
  (((hasDerivAt_inv (norm_ne_zero_iff.mpr hr)).comp_hasFDerivAt r
    (hasFDerivAt_norm_euclidean hr)).smul (hasFDerivAt_id r)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [sub_eq_add_neg]; module)

/-- Exact $0$-homogeneous gradient of `uniformWindGauge g` at $\bm r \ne \bm 0$. -/
theorem hasGradientAt_uniformWindGauge {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0)
    (hg : DifferentiableAt ℝ g (‖r‖⁻¹ • r)) (hgz : g (‖r‖⁻¹ • r) ≠ 0) :
    HasGradientAt (uniformWindGauge g)
      ((g (‖r‖⁻¹ • r))⁻¹ • (‖r‖⁻¹ • r) - (g (‖r‖⁻¹ • r) ^ 2)⁻¹ •
        (gradient g (‖r‖⁻¹ • r) - ⟪gradient g (‖r‖⁻¹ • r), ‖r‖⁻¹ • r⟫ • (‖r‖⁻¹ • r))) r := by
  set rHat : EuclideanSpace ℝ (Fin 2) := ‖r‖⁻¹ • r
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hgInv := (hasDerivAt_inv hgz).comp_hasFDerivAt r
    (hg.hasGradientAt.hasFDerivAt.comp r (hasFDerivAt_unitVec hr))
  have hEq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ * (g (‖z‖⁻¹ • z))⁻¹) =ᶠ[𝓝 r]
      uniformWindGauge g := by
    filter_upwards [isOpen_ne.mem_nhds hr] with z hz
    rw [uniformWindGauge_of_ne_zero g hz, div_eq_mul_inv]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_norm_euclidean hr).mul hgInv).congr_of_eventuallyEq hEq.symm).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    toDual_apply_apply, smul_eq_mul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  have hr_in : ⟪gradient g rHat, r⟫ = ‖r‖ * ⟪gradient g rHat, rHat⟫ := by
    rw [show rHat = ‖r‖⁻¹ • r from rfl, real_inner_smul_right]
    exact (mul_inv_cancel_left₀ hnorm _).symm
  rw [show g (‖r‖⁻¹ • r) = g rHat from rfl, hr_in,
    show ⟪rHat, v⟫ = ‖r‖⁻¹ * ⟪r, v⟫ by rw [show rHat = ‖r‖⁻¹ • r from rfl, real_inner_smul_left]]
  calc ‖r‖ * (-(g rHat ^ 2)⁻¹ * (‖r‖⁻¹ * ⟪gradient g rHat, v⟫ -
          (‖r‖ ^ 2)⁻¹ * ((‖r‖⁻¹ * ⟪r, v⟫) * (‖r‖ * ⟪gradient g rHat, rHat⟫)))) +
        (g rHat)⁻¹ * (‖r‖⁻¹ * ⟪r, v⟫)
      = (g rHat)⁻¹ * (‖r‖⁻¹ * ⟪r, v⟫) - (g rHat ^ 2)⁻¹ *
          ((‖r‖ * ‖r‖⁻¹) * ⟪gradient g rHat, v⟫ -
            (‖r‖ ^ 2 * (‖r‖ ^ 2)⁻¹) * ⟪gradient g rHat, rHat⟫ * (‖r‖⁻¹ * ⟪r, v⟫)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hnorm, mul_inv_cancel₀ (pow_ne_zero 2 hnorm), one_mul, one_mul]

private lemma hasGradientAt_shift_uniformWindGauge {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin 2)}
    (hQ_diff : DifferentiableAt ℝ (uniformWindGauge g) (y - x₀)) :
    HasGradientAt (uniformWindGRRP g x₀) (gradient (uniformWindGauge g) (y - x₀)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hSub : HasFDerivAt (fun z ↦ z - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).fun_sub (hasFDerivAt_const x₀ y)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  exact (hQ_diff.hasGradientAt.hasFDerivAt.comp y hSub).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

/-- Differentiability of `uniformWindGRRP g x₀` away from $\bm x_0$. -/
theorem differentiableAt_uniformWindGRRP {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ x₀)
    (hg : DifferentiableAt ℝ g (‖y - x₀‖⁻¹ • (y - x₀))) (hgz : g (‖y - x₀‖⁻¹ • (y - x₀)) ≠ 0) :
    DifferentiableAt ℝ (uniformWindGRRP g x₀) y :=
  (hasGradientAt_shift_uniformWindGauge
    (hasGradientAt_uniformWindGauge (sub_ne_zero.mpr hy) hg hgz).differentiableAt).differentiableAt

/-- Exact $0$-homogeneous vector gradient formula for `uniformWindGRRP g x₀`. -/
theorem gradient_uniformWindGRRP {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ x₀)
    (hg : DifferentiableAt ℝ g (‖y - x₀‖⁻¹ • (y - x₀))) (hgz : g (‖y - x₀‖⁻¹ • (y - x₀)) ≠ 0) :
    let rHat := ‖y - x₀‖⁻¹ • (y - x₀)
    gradient (uniformWindGRRP g x₀) y =
      (g rHat)⁻¹ • rHat - (g rHat ^ 2)⁻¹ • (gradient g rHat - ⟪gradient g rHat, rHat⟫ • rHat) := by
  intro rHat; have hGauge := hasGradientAt_uniformWindGauge (sub_ne_zero.mpr hy) hg hgz
  rw [(hasGradientAt_shift_uniformWindGauge hGauge.differentiableAt).gradient, hGauge.gradient]

/-- Coordinate form of `gradient_uniformWindGRRP` without any $1 / \|\bm r\|$ factor. -/
theorem gradient_uniformWindGRRP_apply {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ x₀)
    (hg : DifferentiableAt ℝ g (‖y - x₀‖⁻¹ • (y - x₀)))
    (hgz : g (‖y - x₀‖⁻¹ • (y - x₀)) ≠ 0) (j : Fin 2) :
    let rHat := ‖y - x₀‖⁻¹ • (y - x₀)
    gradient (uniformWindGRRP g x₀) y j = rHat j / g rHat - (1 / g rHat ^ 2) *
      ∑ i : Fin 2, gradient g rHat i * ((if i = j then 1 else 0) - rHat i * rHat j) := by
  intro rHat; rw [gradient_uniformWindGRRP hy hg hgz]; dsimp only [rHat]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real, Fin.sum_univ_two]
  fin_cases j <;> simp <;> ring

private lemma hasFDerivAt_coord0 (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (vec2 1 0)) u := by
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) = fun z ↦ ⟪vec2 1 0, z⟫ from
    funext fun z ↦ by rw [eq_vec2 z, inner_vec2]; simp]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (vec2 1 0)).hasFDerivAt

/-- Counterexample to the spurious $1 / \|\bm r\|$ factor in the printed coordinate gradient
formula: for $g(\bm u) = 2 + u_0 > 0$ on $S^1$, $\bm x_0 = \bm 0$, and $\bm y = (0, 2)$,
$(\nabla U)_0(\bm y) = -1/4$, whereas the formula with $1 / (g(\hat{\bm r})^2 \|\bm y\|)$ gives
$-1/8 \ne -1/4$. -/
theorem eqB3_spurious_norm_counterexample :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 2 + u 0
    let y : EuclideanSpace ℝ (Fin 2) := vec2 0 2
    let rHat : EuclideanSpace ℝ (Fin 2) := ‖y‖⁻¹ • y
    let printedB3 : ℝ := rHat 0 / g rHat - (1 / (g rHat ^ 2 * ‖y‖)) *
      ∑ i : Fin 2, gradient g rHat i * ((if i = (0 : Fin 2) then 1 else 0) - rHat i * rHat 0)
    Differentiable ℝ g ∧ (∀ u ∈ unitCircle, 0 < g u) ∧ y ≠ 0 ∧ ‖y‖ = 2 ∧ rHat = vec2 0 1 ∧
      gradient (uniformWindGRRP g 0) y 0 = -1 / 4 ∧ printedB3 = -1 / 8 ∧
      gradient (uniformWindGRRP g 0) y 0 ≠ printedB3 := by
  intro g y rHat printedB3
  have hg_grad : ∀ u, HasGradientAt g (vec2 1 0) u := fun u ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((hasFDerivAt_const (𝕜 := ℝ) (2 : ℝ) u).fun_add (hasFDerivAt_coord0 u)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hg_diff : Differentiable ℝ g := fun u ↦ (hg_grad u).differentiableAt
  have hg_pos : ∀ u ∈ unitCircle, 0 < g u := fun u hu ↦ by
    have hsq := norm_sq_vec2 (u 0) (u 1)
    rw [← eq_vec2 u, (mem_unitCircle_iff u).mp hu] at hsq; change 0 < 2 + u 0; nlinarith
  have hy_norm : ‖y‖ = 2 := by
    rw [show y = vec2 0 2 from rfl, norm_vec2, show (0 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have hrHat_eq : rHat = vec2 0 1 := by
    change ‖y‖⁻¹ • y = vec2 0 1; rw [hy_norm, show y = vec2 0 2 from rfl, vec2_smul]; norm_num
  have hgrHat : g rHat = 2 := by rw [hrHat_eq]; simp [g]
  have hgrad_g : gradient g rHat = vec2 1 0 := (hg_grad rHat).gradient
  have htrue : gradient (uniformWindGRRP g 0) y 0 = -1 / 4 := by
    have h1 := gradient_uniformWindGRRP_apply (x₀ := 0) hy_ne
      (by simpa [sub_zero] using hg_diff rHat)
      (by rw [sub_zero]; exact (hg_pos rHat (unit_smul_mem_unitCircle hy_ne)).ne') 0
    dsimp only at h1; simp only [sub_zero] at h1
    change gradient (uniformWindGRRP g 0) y 0 = rHat 0 / g rHat - (1 / g rHat ^ 2) *
      ∑ i : Fin 2, gradient g rHat i * ((if i = 0 then 1 else 0) - rHat i * rHat 0) at h1
    rw [h1, hgrad_g, hgrHat, hrHat_eq, Fin.sum_univ_two]; norm_num
  have hprinted : printedB3 = -1 / 8 := by
    dsimp only [printedB3]; rw [hgrad_g, hgrHat, hrHat_eq, hy_norm, Fin.sum_univ_two]; norm_num
  exact ⟨hg_diff, hg_pos, hy_ne, hy_norm, hrHat_eq, htrue, hprinted, by linarith⟩

/-- Euler's radial directional identity at $\hat{\bm r} = (\bm y - \bm x_0) / \|\bm y - \bm x_0\|$:
$\langle \nabla U(\bm y), \hat{\bm r}\rangle = g(\hat{\bm r})^{-1}$ and
$\langle \nabla U(\bm y), \hat{\bm r}\rangle g(\hat{\bm r}) = 1$. -/
theorem inner_gradient_uniformWindGRRP_rHat {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ x₀)
    (hg : DifferentiableAt ℝ g (‖y - x₀‖⁻¹ • (y - x₀))) (hgz : g (‖y - x₀‖⁻¹ • (y - x₀)) ≠ 0) :
    let rHat := ‖y - x₀‖⁻¹ • (y - x₀)
    ⟪gradient (uniformWindGRRP g x₀) y, rHat⟫ = (g rHat)⁻¹ ∧
      ⟪gradient (uniformWindGRRP g x₀) y, rHat⟫ * g rHat = 1 := by
  intro rHat
  have hrHat_norm : ⟪rHat, rHat⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,
      (mem_unitCircle_iff _).mp (unit_smul_mem_unitCircle (sub_ne_zero.mpr hy)), one_pow]
  have hinner : ⟪gradient (uniformWindGRRP g x₀) y, rHat⟫ = (g rHat)⁻¹ := by
    have hgrad := gradient_uniformWindGRRP hy hg hgz; dsimp only at hgrad
    change gradient (uniformWindGRRP g x₀) y =
      (g rHat)⁻¹ • rHat - (g rHat ^ 2)⁻¹ • (gradient g rHat - ⟪gradient g rHat, rHat⟫ • rHat)
      at hgrad
    rw [hgrad, inner_sub_left, real_inner_smul_left, hrHat_norm, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, hrHat_norm]; ring
  exact ⟨hinner, by rw [hinner, inv_mul_cancel₀ hgz]⟩

/-! ### Non-Convex Counterexample and Sharp Convexity Characterization -/

/-- Counterexample showing that smoothness and strict positivity of $g$ do not suffice for
`uniformWindGRRP g 0` to satisfy the directional HJB supremum equation: for
$g(\bm u) = (1 + 2 u_0^2)^{-1} > 0$, at $\bm y = (1, 0)$ and $\hat{\bm a} = (1/\sqrt{2},
1/\sqrt{2}) \in S^1$, $\langle \nabla U(\bm y), \hat{\bm a}\rangle g(\hat{\bm a}) = 3/(2\sqrt{2})
> 1$. -/
theorem uniformWindGRRP_nonconvex_counterexample :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 + 2 * u 0 ^ 2)⁻¹
    let y : EuclideanSpace ℝ (Fin 2) := vec2 1 0
    let aHat : EuclideanSpace ℝ (Fin 2) := vec2 (1 / √2) (1 / √2)
    Differentiable ℝ g ∧ (∀ u, 0 < g u) ∧ aHat ∈ unitCircle ∧
      gradient (uniformWindGRRP g 0) y = vec2 3 0 ∧
      ⟪gradient (uniformWindGRRP g 0) y, aHat⟫ * g aHat = 3 / (2 * √2) ∧
      1 < ⟪gradient (uniformWindGRRP g 0) y, aHat⟫ * g aHat ∧
      (⨆ u : unitCircle,
        ⟪gradient (uniformWindGRRP g 0) y, (u : EuclideanSpace ℝ (Fin 2))⟫ * g u) ≠ 1 := by
  intro g y aHat
  have hden_pos : ∀ u : EuclideanSpace ℝ (Fin 2), 0 < 1 + 2 * u 0 ^ 2 := fun _ ↦ by positivity
  have hden_grad : ∀ u : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + 2 * z 0 ^ 2) (vec2 (4 * u 0) 0) u := by
    intro u
    have hsq := (((hasFDerivAt_coord0 u).fun_mul (hasFDerivAt_coord0 u)).const_mul
      (2 : ℝ)).const_add (1 : ℝ)
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + 2 * (z 0 * z 0)) =
      fun z ↦ 1 + 2 * z 0 ^ 2 from funext fun _ ↦ by ring] at hsq
    exact hasGradientAt_iff_hasFDerivAt.mpr (hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      rw [eq_vec2 u, eq_vec2 v]; simp [inner_vec2]; ring))
  have hg_diff : Differentiable ℝ g := fun u ↦
    ((hasDerivAt_inv (hden_pos u).ne').comp_hasFDerivAt u
      (hden_grad u).hasFDerivAt).differentiableAt
  have hg_pos : ∀ u, 0 < g u := fun u ↦ inv_pos.mpr (hden_pos u)
  have haHat_mem : aHat ∈ unitCircle := by
    rw [mem_unitCircle_iff, show aHat = vec2 (1 / √2) (1 / √2) from rfl, norm_vec2,
      show (1 / √2 : ℝ) ^ 2 + (1 / √2) ^ 2 = 1 by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_one]
  have hy_norm : ‖y‖ = 1 := by rw [show y = vec2 1 0 from rfl, norm_vec2]; norm_num
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have hrHat : ‖y - 0‖⁻¹ • (y - 0) = y := by simp [hy_norm]
  have hgradU : gradient (uniformWindGRRP g 0) y = vec2 3 0 := by
    have h := gradient_uniformWindGRRP (x₀ := 0) hy_ne
      (by rw [hrHat]; exact hg_diff y) (by rw [hrHat]; exact (hg_pos y).ne')
    dsimp only at h; rw [hrHat] at h
    have hu : HasGradientAt g _ y :=
      ((hasDerivAt_inv (hden_pos y).ne').comp_hasFDerivAt y (hden_grad y).hasFDerivAt).hasGradientAt
    have hgrad_gy : gradient g y = vec2 (-4 / 9) 0 := by
      rw [hu.gradient]; ext i; fin_cases i <;> simp [y]; norm_num
    rw [h, hgrad_gy, show g y = 1 / 3 by simp [g, y]; norm_num, show y = vec2 1 0 from rfl,
      inner_vec2]; ext i; fin_cases i <;> simp
  have hval : ⟪gradient (uniformWindGRRP g 0) y, aHat⟫ * g aHat = 3 / (2 * √2) := by
    have hga : g aHat = 1 / 2 := by
      simp only [g, aHat, vec2_apply_zero]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hgradU, hga, show aHat = vec2 (1 / √2) (1 / √2) from rfl, inner_vec2]; ring
  have hgt1 : 1 < ⟪gradient (uniformWindGRRP g 0) y, aHat⟫ * g aHat := by
    rw [hval, one_lt_div (by positivity)]
    nlinarith [Real.sqrt_nonneg 2, show (2 * √2) ^ 2 < (3 : ℝ) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  have : CompactSpace unitCircle := by
    rw [unitCircle_def]; exact isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hbdd : BddAbove (range fun u : unitCircle ↦
      ⟪gradient (uniformWindGRRP g 0) y, (u : EuclideanSpace ℝ (Fin 2))⟫ * g u) :=
    (isCompact_range ((continuous_const.inner continuous_subtype_val).mul
      (hg_diff.continuous.comp continuous_subtype_val))).bddAbove
  exact ⟨hg_diff, hg_pos, haHat_mem, hgradU, hval, hgt1,
    by linarith [le_ciSup hbdd ⟨aHat, haHat_mem⟩]⟩

private lemma euler_uniformWindGauge {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hdiff : DifferentiableAt ℝ (uniformWindGauge g) r) :
    ⟪gradient (uniformWindGauge g) r, r⟫ = uniformWindGauge g r := by
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • r) r 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const r
  have h1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hsmul (one_smul ℝ r).symm
  rw [← inner_gradient_left] at h1
  have hlin : HasDerivAt (fun t : ℝ ↦ t * uniformWindGauge g r) (uniformWindGauge g r) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (uniformWindGauge g r)
  refine h1.unique (hlin.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds one_pos] with t ht using uniformWindGauge_smul_nonneg g ht.le r

private lemma hjb_eq_one_of_convexOn_uniformWindGauge {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_pos : ∀ u ∈ unitCircle, 0 < g u)
    (hQ_diff : ∀ r ≠ (0 : EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ (uniformWindGauge g) r)
    (hConv : ConvexOn ℝ univ (uniformWindGauge g))
    {x₀ y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ x₀) :
    (⨆ aHat : unitCircle,
      ⟪gradient (uniformWindGRRP g x₀) y, (aHat : EuclideanSpace ℝ (Fin 2))⟫ * g aHat) = 1 := by
  set r := y - x₀; have hr : r ≠ 0 := sub_ne_zero.mpr hy
  rw [(hasGradientAt_shift_uniformWindGauge (hQ_diff r hr)).gradient]
  have hEuler := euler_uniformWindGauge (hQ_diff r hr)
  have hsubgrad : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪gradient (uniformWindGauge g) r, v⟫ ≤ uniformWindGauge g v := fun v ↦ by
    let φ : ℝ → ℝ := fun t ↦ uniformWindGauge g ((1 - t) • r + t • v)
    have hφ_conv : ConvexOn ℝ univ φ := ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
      have hlin : (1 - (a • s + b • t)) • r + (a • s + b • t) • v =
          a • ((1 - s) • r + s • v) + b • ((1 - t) • r + t • v) := by
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -r i * hab
      dsimp only [φ]; rw [hlin]; exact hConv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have hline : HasDerivAt (fun t : ℝ ↦ (1 - t) • r + t • v) (v - r) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0)).smul_const r).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    have hcomp := (hQ_diff r hr).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [← inner_gradient_left] at hcomp
    have hslope := hφ_conv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hcomp
    simp only [φ, slope_def_field, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add,
      div_one, inner_sub_right, hEuler] at hslope
    linarith
  have hle_one : ∀ a : unitCircle,
      ⟪gradient (uniformWindGauge g) r, (a : EuclideanSpace ℝ (Fin 2))⟫ * g a ≤ 1 := fun a ↦ by
    have ha_pos : 0 < g a := hg_pos a a.2
    have ha_norm : ‖(a : EuclideanSpace ℝ (Fin 2))‖ = 1 := (mem_unitCircle_iff _).mp a.2
    have ha_ne : (a : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at ha_norm; exact zero_ne_one ha_norm
    have h := hsubgrad (g a • (a : EuclideanSpace ℝ (Fin 2)))
    rwa [real_inner_smul_right, uniformWindGauge_smul_nonneg g ha_pos.le,
      uniformWindGauge_of_ne_zero g ha_ne, ha_norm, inv_one, one_smul, mul_one_div,
      div_self ha_pos.ne', mul_comm] at h
  set rHat : EuclideanSpace ℝ (Fin 2) := ‖r‖⁻¹ • r
  have hrHat_mem : rHat ∈ unitCircle := unit_smul_mem_unitCircle hr
  have hrHat_eq : ⟪gradient (uniformWindGauge g) r, rHat⟫ * g rHat = 1 := by
    rw [show rHat = ‖r‖⁻¹ • r from rfl, real_inner_smul_right, hEuler,
      uniformWindGauge_of_ne_zero g hr]
    change ‖r‖⁻¹ * (‖r‖ / g rHat) * g rHat = 1
    calc ‖r‖⁻¹ * (‖r‖ / g rHat) * g rHat = (‖r‖⁻¹ * ‖r‖) * (g rHat / g rHat) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr),
        div_self (hg_pos rHat hrHat_mem).ne', mul_one]
  have : Nonempty unitCircle := ⟨⟨rHat, hrHat_mem⟩⟩
  refine le_antisymm (ciSup_le hle_one) (le_of_eq_of_le hrHat_eq.symm ?_)
  exact le_ciSup (f := fun a : unitCircle ↦
      ⟪gradient (uniformWindGauge g) r, (a : EuclideanSpace ℝ (Fin 2))⟫ * g a)
    ⟨1, by rintro _ ⟨a, rfl⟩; exact hle_one a⟩ ⟨rHat, hrHat_mem⟩

/-- Sharp convexity characterization: for continuous $g > 0$ on $S^1$ with `uniformWindGauge g`
differentiable away from $\bm 0$, `uniformWindGRRP g x₀` solves the directional HJB equation on
$\mathbb{R}^2 \setminus \{\bm x_0\}$ if and only if `uniformWindGauge g` is convex on
$\mathbb{R}^2$. -/
theorem uniformWindGRRP_solves_hjb_iff_convex {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : ContinuousOn g unitCircle) (hg_pos : ∀ u ∈ unitCircle, 0 < g u)
    (hQ_diff : ∀ r ≠ (0 : EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ (uniformWindGauge g) r)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∀ y ≠ x₀, (⨆ aHat : unitCircle,
      ⟪gradient (uniformWindGRRP g x₀) y, (aHat : EuclideanSpace ℝ (Fin 2))⟫ * g aHat) = 1) ↔
      ConvexOn ℝ univ (uniformWindGauge g) := by
  refine ⟨fun hHJB ↦ ?_,
    fun hConv _ hy ↦ hjb_eq_one_of_convexOn_uniformWindGauge hg_pos hQ_diff hConv hy⟩
  have : CompactSpace unitCircle := by
    rw [unitCircle_def]; exact isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hsubgrad : ∀ {r : EuclideanSpace ℝ (Fin 2)}, r ≠ 0 → ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪gradient (uniformWindGauge g) r, v⟫ ≤ uniformWindGauge g v := fun {r} hr v ↦ by
    by_cases hv : v = 0; · simp [hv]
    have hgrad_eq : gradient (uniformWindGRRP g x₀) (x₀ + r) = gradient (uniformWindGauge g) r := by
      simpa using (hasGradientAt_shift_uniformWindGauge (x₀ := x₀) (y := x₀ + r)
        (by simpa using hQ_diff r hr)).gradient
    have hbdd : BddAbove (range fun aHat : unitCircle ↦
        ⟪gradient (uniformWindGauge g) r, (aHat : EuclideanSpace ℝ (Fin 2))⟫ * g aHat) :=
      (isCompact_range ((continuous_const.inner continuous_subtype_val).mul
        (hg_cont.comp_continuous continuous_subtype_val fun aHat ↦ aHat.2))).bddAbove
    set vHat : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have hvHat_mem : vHat ∈ unitCircle := unit_smul_mem_unitCircle hv
    have hvHat_le : ⟪gradient (uniformWindGauge g) r, vHat⟫ * g vHat ≤ 1 := by
      have hsup := hHJB (x₀ + r) (by simp [hr]); rw [hgrad_eq] at hsup
      exact hsup ▸ le_ciSup hbdd ⟨vHat, hvHat_mem⟩
    have hmul := mul_le_mul_of_nonneg_left hvHat_le (uniformWindGauge_nonneg hg_pos v)
    have hlhs : uniformWindGauge g v * (⟪gradient (uniformWindGauge g) r, vHat⟫ * g vHat) =
        ⟪gradient (uniformWindGauge g) r, v⟫ := by
      rw [uniformWindGauge_of_ne_zero g hv, show vHat = ‖v‖⁻¹ • v from rfl, real_inner_smul_right]
      calc (‖v‖ / g vHat) * (‖v‖⁻¹ * ⟪gradient (uniformWindGauge g) r, v⟫ * g vHat)
          = (‖v‖ / g vHat * g vHat) * (‖v‖⁻¹ * ⟪gradient (uniformWindGauge g) r, v⟫) := by ring
        _ = ⟪gradient (uniformWindGauge g) r, v⟫ := by
            rw [div_mul_cancel₀ _ (hg_pos vHat hvHat_mem).ne',
              mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hv)]
    linarith
  have hsubadd : ∀ u w : EuclideanSpace ℝ (Fin 2),
      uniformWindGauge g (u + w) ≤ uniformWindGauge g u + uniformWindGauge g w := fun u w ↦ by
    by_cases huw : u + w = 0
    · rw [huw, uniformWindGauge_zero]
      exact add_nonneg (uniformWindGauge_nonneg hg_pos u) (uniformWindGauge_nonneg hg_pos w)
    · calc uniformWindGauge g (u + w)
          = ⟪gradient (uniformWindGauge g) (u + w), u + w⟫ :=
            (euler_uniformWindGauge (hQ_diff (u + w) huw)).symm
        _ = ⟪gradient (uniformWindGauge g) (u + w), u⟫ +
              ⟪gradient (uniformWindGauge g) (u + w), w⟫ := inner_add_right _ _ _
        _ ≤ uniformWindGauge g u + uniformWindGauge g w :=
            add_le_add (hsubgrad huw u) (hsubgrad huw w)
  refine ⟨convex_univ, fun u _ w _ a b ha hb _ ↦ (hsubadd (a • u) (b • w)).trans_eq ?_⟩
  rw [uniformWindGauge_smul_nonneg g ha u, uniformWindGauge_smul_nonneg g hb w, smul_eq_mul,
    smul_eq_mul]

/-- Under convexity of `uniformWindGauge g`, `uniformWindGRRP g x₀` satisfies `IsGRRPHJBSolution`
on any domain $\Omega$ with $h_{\min}(\bm y) \le z_0 - U(\bm y)$. -/
theorem uniformWindGRRP_isGRRPHJBSolution {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_pos : ∀ u ∈ unitCircle, 0 < g u)
    (hQ_diff : ∀ r ≠ (0 : EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ (uniformWindGauge g) r)
    (hConv : ConvexOn ℝ univ (uniformWindGauge g))
    {hMin : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hObs : ∀ y ∈ Ω, hMin y ≤ z₀ - uniformWindGRRP g x₀ y) :
    IsGRRPHJBSolution (fun _ _ aHat ↦ g aHat) hMin x₀ z₀ Ω (uniformWindGRRP g x₀) := by
  rw [isGRRPHJBSolution_def]; refine ⟨uniformWindGRRP_self g x₀, hObs, fun y hy_mem ↦ ?_⟩
  have hy : y ≠ x₀ := by simpa using hy_mem.2
  exact ⟨(hasGradientAt_shift_uniformWindGauge (hQ_diff _ (sub_ne_zero.mpr hy))).differentiableAt,
    hjb_eq_one_of_convexOn_uniformWindGauge hg_pos hQ_diff hConv hy⟩

/-- Dual uniform-wind MRAP HJB solution on flat terrain $h_{\min} \equiv h_a$. -/
theorem uniformWindMRAP_solves_hjb_of_convex {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_pos : ∀ u ∈ unitCircle, 0 < g u)
    (hQ_diff : ∀ r ≠ (0 : EuclideanSpace ℝ (Fin 2)), DifferentiableAt ℝ (uniformWindGauge g) r)
    (hConv : ConvexOn ℝ univ (uniformWindGauge g))
    (x_a : EuclideanSpace ℝ (Fin 2)) (h_a : ℝ) :
    IsMRAPHJBSolution (fun _ _ aHat ↦ g aHat) (fun _ ↦ h_a) x_a univ
      (uniformWindMRAP g x_a h_a) := by
  rw [isMRAPHJBSolution_def]; refine ⟨uniformWindMRAP_self g x_a h_a,
    fun y _ ↦ le_add_of_nonneg_right (uniformWindGauge_nonneg hg_pos (x_a - y)), fun y hy_mem ↦ ?_⟩
  have hr : x_a - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hy_mem.2))
  have hV_grad : HasGradientAt (uniformWindMRAP g x_a h_a)
      (-gradient (uniformWindGauge g) (x_a - y)) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hSub : HasFDerivAt (fun z ↦ x_a - z)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
      ((hasFDerivAt_const (𝕜 := ℝ) x_a y).fun_sub (hasFDerivAt_id (𝕜 := ℝ) y)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    exact ((hasFDerivAt_const (𝕜 := ℝ) h_a y).fun_add
      ((hQ_diff (x_a - y) hr).hasGradientAt.hasFDerivAt.comp y hSub)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  refine ⟨hV_grad.differentiableAt,
    fun hEq ↦ absurd hEq (lt_add_of_pos_right h_a (uniformWindGauge_pos hg_pos hr)).ne', fun _ ↦ ?_⟩
  rw [hV_grad.gradient]
  let negCircle : unitCircle ≃ unitCircle :=
    { toFun := fun u ↦ ⟨-u.1, by rw [mem_unitCircle_iff, norm_neg, (mem_unitCircle_iff _).mp u.2]⟩
      invFun := fun u ↦ ⟨-u.1, by rw [mem_unitCircle_iff, norm_neg, (mem_unitCircle_iff _).mp u.2]⟩
      left_inv := fun u ↦ Subtype.ext (neg_neg _)
      right_inv := fun u ↦ Subtype.ext (neg_neg _) }
  have hsup_eq : (⨆ aHat : unitCircle,
      ⟪-gradient (uniformWindGauge g) (x_a - y), (aHat : EuclideanSpace ℝ (Fin 2))⟫ *
        g (-(aHat : EuclideanSpace ℝ (Fin 2)))) =
      (⨆ bHat : unitCircle,
        ⟪gradient (uniformWindGauge g) (x_a - y), (bHat : EuclideanSpace ℝ (Fin 2))⟫ * g bHat) :=
    negCircle.iSup_congr fun _ ↦ by simp [negCircle, inner_neg_left, inner_neg_right]
  have hgrad0 : gradient (uniformWindGRRP g 0) (x_a - y) =
      gradient (uniformWindGauge g) (x_a - y) := by
    simpa using (hasGradientAt_shift_uniformWindGauge (x₀ := 0) (y := x_a - y)
      (by simpa using hQ_diff (x_a - y) hr)).gradient
  rw [hsup_eq, ← hgrad0]
  exact hjb_eq_one_of_convexOn_uniformWindGauge hg_pos hQ_diff hConv (by simpa using hr)

/-! ### Constant-Airspeed Sub-Airspeed Uniform-Wind Convexity via Minkowski Gauge -/

/-- Directional glide ratio at horizontal airspeed $v > 0$ and sink rate $s_v$ in uniform wind. -/
noncomputable def constAirspeedGlideRatio (w₀ : EuclideanSpace ℝ (Fin 2)) (v s_v : ℝ)
    (aHat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (⟪w₀, aHat⟫ + √(⟪w₀, aHat⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2)) / |s_v|
/-- Unfolding identity for `constAirspeedGlideRatio`. -/
theorem constAirspeedGlideRatio_def (w₀ : EuclideanSpace ℝ (Fin 2)) (v s_v : ℝ)
    (aHat : EuclideanSpace ℝ (Fin 2)) : constAirspeedGlideRatio w₀ v s_v aHat =
      (⟪w₀, aHat⟫ + √(⟪w₀, aHat⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2)) / |s_v| := by rfl

private lemma constAirspeed_speed_pos {w₀ : EuclideanSpace ℝ (Fin 2)} {v : ℝ}
    (hv : 0 < v) (hw : ‖w₀‖ < v) (u : EuclideanSpace ℝ (Fin 2)) :
    0 < ⟪w₀, u⟫ + √(⟪w₀, u⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2) := by
  have hdiff : 0 < v ^ 2 - ‖w₀‖ ^ 2 :=
    sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg w₀), abs_of_pos hv]))
  have hlt : |⟪w₀, u⟫| < √(⟪w₀, u⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_abs_le ⟪w₀, u⟫]

/-- Wind-triangle identity connecting `constAirspeedGlideRatio` to `glideRatio`. -/
theorem constAirspeedGlideRatio_eq_glideRatio {s : ℝ → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin 2)} (v : ℝ) (hv : 0 < v) (hw : ‖w₀‖ < v)
    {aHat : EuclideanSpace ℝ (Fin 2)} (ha : aHat ∈ unitCircle)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    let ρ := ⟪w₀, aHat⟫ + √(⟪w₀, aHat⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2)
    0 < ρ ∧ ‖ρ • aHat - w₀‖ = v ∧
      constAirspeedGlideRatio w₀ v (s v) aHat = glideRatio s (fun _ ↦ w₀) x z (ρ • aHat) := by
  intro ρ; have hρ_pos : 0 < ρ := constAirspeed_speed_pos hv hw aHat
  have ha_norm : ‖aHat‖ = 1 := (mem_unitCircle_iff _).mp ha
  have hdisc : 0 ≤ ⟪w₀, aHat⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2 := by
    have := sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg w₀), abs_of_pos hv] : |‖w₀‖| < |v|)
    linarith [sq_nonneg ⟪w₀, aHat⟫]
  have hairspeed_sq : ‖ρ • aHat - w₀‖ ^ 2 = v ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, ha_norm, mul_one,
      real_inner_smul_left, real_inner_comm w₀ aHat]
    have hρ_sub : (ρ - ⟪w₀, aHat⟫) ^ 2 = ⟪w₀, aHat⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2 := by
      dsimp only [ρ]; rw [add_sub_cancel_left, Real.sq_sqrt hdisc]
    linarith
  have hairspeed : ‖ρ • aHat - w₀‖ = v := by
    rw [← Real.sqrt_sq (norm_nonneg _), hairspeed_sq, Real.sqrt_sq hv.le]
  refine ⟨hρ_pos, hairspeed, ?_⟩
  rw [glideRatio_def, hairspeed, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, ha_norm, mul_one,
    constAirspeedGlideRatio_def]

/-- Exact identification of `uniformWindGauge (constAirspeedGlideRatio w₀ v s_v)` with $|s_v|$ times
`gauge (Metric.closedBall w₀ v)` for $v > 0$, $s_v < 0$, and $\|\bm w_0\| < v$. -/
theorem uniformWindGauge_constAirspeed_eq_gauge (w₀ : EuclideanSpace ℝ (Fin 2)) (v s_v : ℝ)
    (hv : 0 < v) (hs : s_v < 0) (hw : ‖w₀‖ < v) :
    uniformWindGauge (constAirspeedGlideRatio w₀ v s_v) =
      |s_v| • gauge (Metric.closedBall w₀ v) := by
  ext r; rw [Pi.smul_apply, smul_eq_mul]; by_cases hr : r = 0; · simp [hr]
  set rHat : EuclideanSpace ℝ (Fin 2) := ‖r‖⁻¹ • r
  have hrHat_mem : rHat ∈ unitCircle := unit_smul_mem_unitCircle hr
  have hrHat_norm : ‖rHat‖ = 1 := (mem_unitCircle_iff _).mp hrHat_mem
  set ρ : ℝ := ⟪w₀, rHat⟫ + √(⟪w₀, rHat⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2)
  have htri := constAirspeedGlideRatio_eq_glideRatio (s := fun _ ↦ s_v) v hv hw hrHat_mem 0 0
  have hρ_pos : 0 < ρ := htri.1; have hu_norm : ‖ρ • rHat - w₀‖ = v := htri.2.1
  have hs_pos : 0 < |s_v| := abs_pos.mpr hs.ne
  have hnorm_sq (c : ℝ) (hc : 0 < c) :
      ‖c • rHat - w₀‖ ^ 2 = c ^ 2 - 2 * (c * ⟪w₀, rHat⟫) + ‖w₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hrHat_norm, mul_one,
      real_inner_smul_left, real_inner_comm w₀ rHat]
  have hgauge_unit : gauge (Metric.closedBall w₀ v) (ρ • rHat) = 1 := by
    have hu_mem : ρ • rHat ∈ Metric.closedBall w₀ v := by
      rw [Metric.mem_closedBall, dist_eq_norm, hu_norm]
    refine le_antisymm (gauge_le_one_of_mem hu_mem) ?_; rw [gauge_def']
    refine le_csInf ⟨1, one_pos, by simpa using hu_mem⟩ fun t ⟨ht_pos, ht_mem⟩ ↦ ?_
    by_contra! ht_lt; rw [Metric.mem_closedBall, dist_eq_norm, smul_smul] at ht_mem
    have hsq_le : ‖(t⁻¹ * ρ) • rHat - w₀‖ ^ 2 ≤ v ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hv])
    have hsq_eq : ρ ^ 2 - 2 * (ρ * ⟪w₀, rHat⟫) + ‖w₀‖ ^ 2 = v ^ 2 := by
      rw [← hnorm_sq _ hρ_pos, hu_norm]
    rw [hnorm_sq _ (mul_pos (inv_pos.mpr ht_pos) hρ_pos)] at hsq_le
    have hsqrt_pos : 0 < √(⟪w₀, rHat⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2) := Real.sqrt_pos.mpr (by
      have := sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg w₀), abs_of_pos hv] : |‖w₀‖| < |v|)
      linarith [sq_nonneg ⟪w₀, rHat⟫])
    have hρ_def : ρ - ⟪w₀, rHat⟫ = √(⟪w₀, rHat⟫ ^ 2 + v ^ 2 - ‖w₀‖ ^ 2) := by dsimp only [ρ]; ring
    have hgt : ρ < t⁻¹ * ρ := by nlinarith [(one_lt_inv₀ ht_pos).mpr ht_lt]
    nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < t⁻¹ * ρ + ρ - 2 * ⟪w₀, rHat⟫ by linarith)]
  have hr_decomp : r = (‖r‖ / ρ) • (ρ • rHat) := by
    rw [smul_smul, div_mul_cancel₀ _ hρ_pos.ne']
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hr) r).symm
  have hgauge_r : gauge (Metric.closedBall w₀ v) r = ‖r‖ / ρ := by
    conv_lhs => rw [hr_decomp]
    rw [gauge_smul_of_nonneg (div_nonneg (norm_nonneg r) hρ_pos.le), smul_eq_mul, hgauge_unit,
      mul_one]
  rw [uniformWindGauge_of_ne_zero _ hr, show constAirspeedGlideRatio w₀ v s_v rHat = ρ / |s_v|
    from rfl, hgauge_r]; field_simp

/-- Convexity of `uniformWindGauge (constAirspeedGlideRatio w₀ v s_v)` on $\mathbb{R}^2$. -/
theorem convexOn_uniformWindGauge_constAirspeed (w₀ : EuclideanSpace ℝ (Fin 2)) (v s_v : ℝ)
    (hv : 0 < v) (hs : s_v < 0) (hw : ‖w₀‖ < v) :
    ConvexOn ℝ univ (uniformWindGauge (constAirspeedGlideRatio w₀ v s_v)) := by
  rw [uniformWindGauge_constAirspeed_eq_gauge w₀ v s_v hv hs hw]
  have h0_ball : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball w₀ v := by
    rw [Metric.mem_ball, dist_zero_left]; exact hw
  have habs : Absorbent ℝ (Metric.closedBall w₀ v) := absorbent_nhds_zero
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds h0_ball) Metric.ball_subset_closedBall)
  have hGauge : ConvexOn ℝ univ (gauge (Metric.closedBall w₀ v)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa [gauge_smul_of_nonneg ha x, gauge_smul_of_nonneg hb y] using
        gauge_add_le (convex_closedBall w₀ v) habs (a • x) (b • y)⟩
  exact hGauge.smul (abs_nonneg s_v)

/-! ### Altitude Loss in Turns and Conservative Glide-Ratio Analysis -/

/-- Straight-line altitude loss $\Delta H = \|\bm x - \bm x_0\| / g_\infty$. -/
noncomputable def straightGlideLoss (gInf : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - x₀‖ / gInf
/-- Unfolding identity for `straightGlideLoss`. -/
theorem straightGlideLoss_def (gInf : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    straightGlideLoss gInf x₀ x = ‖x - x₀‖ / gInf := by rfl
/-- Zero straight-line altitude loss when $\bm x = \bm x_0$. -/
@[simp] theorem straightGlideLoss_self (gInf : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    straightGlideLoss gInf x₀ x₀ = 0 := by simp [straightGlideLoss]

/-- Concatenated turn-plus-straight altitude loss $\Delta H_t = R \phi / g_R + \|\bm x - \bm p\| /
g_\infty$. -/
noncomputable def turnStraightGlideLoss (R phi gR gInf : ℝ) (p x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  R * phi / gR + ‖x - p‖ / gInf
/-- Unfolding identity for `turnStraightGlideLoss`. -/
theorem turnStraightGlideLoss_def (R phi gR gInf : ℝ) (p x : EuclideanSpace ℝ (Fin 2)) :
    turnStraightGlideLoss R phi gR gInf p x = R * phi / gR + ‖x - p‖ / gInf := by rfl

/-- Exact difference $\Delta H_t - \Delta H = (\|\bm x - \bm p\| - \|\bm x - \bm x_0\|) / g_\infty
+ R \phi / g_R$. -/
theorem turnStraightGlideLoss_sub_straightGlideLoss (R phi gR gInf : ℝ)
    (x₀ p x : EuclideanSpace ℝ (Fin 2)) :
    turnStraightGlideLoss R phi gR gInf p x - straightGlideLoss gInf x₀ x =
      (‖x - p‖ - ‖x - x₀‖) / gInf + R * phi / gR := by
  rw [turnStraightGlideLoss_def, straightGlideLoss_def]; ring

/-- Chord bound $\|\bm p - \bm x_0\| \le 2 R$ on a circle of center $\bm c$ and radius $R$. -/
theorem turn_chord_le_two_mul_radius {x₀ p c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hx₀ : ‖x₀ - c‖ = R) (hp : ‖p - c‖ = R) : ‖p - x₀‖ ≤ 2 * R :=
  calc ‖p - x₀‖ = ‖(p - c) - (x₀ - c)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖p - c‖ + ‖x₀ - c‖ := norm_sub_le _ _
    _ = 2 * R := by rw [hp, hx₀]; ring

/-- Reverse-triangle inequalities for $\bm x_0, \bm p$ on a turn circle of radius $R$. -/
theorem turn_segment_norm_diff_le {x₀ p c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hx₀ : ‖x₀ - c‖ = R) (hp : ‖p - c‖ = R) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - x₀‖ - ‖x - p‖ ≤ 2 * R ∧ ‖x - p‖ - ‖x - x₀‖ ≤ 2 * R := by
  have hchord := turn_chord_le_two_mul_radius hx₀ hp
  exact ⟨(norm_sub_norm_le _ _).trans (by rw [sub_sub_sub_cancel_left]; exact hchord),
    (norm_sub_norm_le _ _).trans (by rw [sub_sub_sub_cancel_left, norm_sub_rev x₀ p]; exact hchord)⟩

/-- Two-sided discrepancy bounds between turn-plus-straight and straight-line altitude loss. -/
theorem turnStraightGlideLoss_sub_le {R gInf : ℝ} (phi gR : ℝ) (hgInf : 0 < gInf)
    {x₀ p c : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀ - c‖ = R) (hp : ‖p - c‖ = R)
    (x : EuclideanSpace ℝ (Fin 2)) :
    R * (phi / gR - 2 / gInf) ≤
        turnStraightGlideLoss R phi gR gInf p x - straightGlideLoss gInf x₀ x ∧
      turnStraightGlideLoss R phi gR gInf p x - straightGlideLoss gInf x₀ x ≤
        R * (phi / gR + 2 / gInf) := by
  obtain ⟨h1, h2⟩ := turn_segment_norm_diff_le hx₀ hp x
  rw [turnStraightGlideLoss_sub_straightGlideLoss]
  have hlow : -(2 * R) / gInf ≤ (‖x - p‖ - ‖x - x₀‖) / gInf :=
    div_le_div_of_nonneg_right (by linarith) hgInf.le
  have hhigh : (‖x - p‖ - ‖x - x₀‖) / gInf ≤ 2 * R / gInf :=
    div_le_div_of_nonneg_right h2 hgInf.le
  constructor <;> linarith [show R * (phi / gR - 2 / gInf) = -(2 * R) / gInf + R * phi / gR by ring,
    show R * (phi / gR + 2 / gInf) = 2 * R / gInf + R * phi / gR by ring]

/-- Difference between turn-plus-straight altitude loss and conservative straight-glide loss. -/
theorem turnStraightGlideLoss_sub_conservative (R phi gR gInf gTildeInf : ℝ)
    (x₀ p x : EuclideanSpace ℝ (Fin 2)) :
    turnStraightGlideLoss R phi gR gInf p x - straightGlideLoss gTildeInf x₀ x =
      ‖x - p‖ / gInf - ‖x - x₀‖ / gTildeInf + R * phi / gR := by
  rw [turnStraightGlideLoss_def, straightGlideLoss_def]; ring

/-- Large-distance safety of conservative glide-ratio compensation ($0 < \tilde g_\infty <
g_\infty$). -/
theorem turnStraightGlideLoss_le_conservative_of_large_dist {R phi gR gInf gTildeInf : ℝ}
    (hgTilde : 0 < gTildeInf) (hlt : gTildeInf < gInf)
    {x₀ p c x : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀ - c‖ = R) (hp : ‖p - c‖ = R)
    (hdist : R * (phi / gR + 2 / gInf) / (1 / gTildeInf - 1 / gInf) ≤ ‖x - x₀‖) :
    turnStraightGlideLoss R phi gR gInf p x - straightGlideLoss gTildeInf x₀ x ≤ 0 := by
  have hgInf : 0 < gInf := hgTilde.trans hlt
  have hmul := (div_le_iff₀ (sub_pos.mpr (one_div_lt_one_div_of_lt hgTilde hlt))).mp hdist
  have hupper := (turnStraightGlideLoss_sub_le phi gR hgInf hx₀ hp x).2
  have hsplit : turnStraightGlideLoss R phi gR gInf p x - straightGlideLoss gTildeInf x₀ x =
      (turnStraightGlideLoss R phi gR gInf p x - straightGlideLoss gInf x₀ x) -
        ‖x - x₀‖ * (1 / gTildeInf - 1 / gInf) := by
    rw [straightGlideLoss_def, straightGlideLoss_def]; ring
  linarith

/-- Small-distance breakdown of conservative glide-ratio compensation when $\|\bm x - \bm x_0\| <
(R \phi / g_R) \tilde g_\infty$. -/
theorem conservative_breakdown_small_dist {R phi gR gInf gTildeInf : ℝ}
    (hgInf : 0 < gInf) (hgTilde : 0 < gTildeInf) {x₀ p x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - x₀‖ < R * phi / gR * gTildeInf) :
    0 < turnStraightGlideLoss R phi gR gInf p x - straightGlideLoss gTildeInf x₀ x := by
  rw [turnStraightGlideLoss_sub_conservative]
  linarith [(div_lt_iff₀ hgTilde).mpr hx, div_nonneg (norm_nonneg (x - p)) hgInf.le]

/-- At $\bm x = \bm x_0$ with $R, \phi, g_R, g_\infty > 0$, any $\tilde g_\infty > 0$ strictly
underestimates the turn-plus-straight altitude loss. -/
theorem conservative_breakdown_at_origin {R phi gR gInf gTildeInf : ℝ}
    (hR : 0 < R) (hphi : 0 < phi) (hgR : 0 < gR) (hgInf : 0 < gInf) (hgTilde : 0 < gTildeInf)
    (x₀ p : EuclideanSpace ℝ (Fin 2)) :
    0 < turnStraightGlideLoss R phi gR gInf p x₀ - straightGlideLoss gTildeInf x₀ x₀ := by
  refine conservative_breakdown_small_dist hgInf hgTilde ?_; rw [sub_self, norm_zero]; positivity

end Papers.arxiv_2407_18056
