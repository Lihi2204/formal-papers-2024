module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Nikita Doikov, Martin
   Jaggi, "Improving Stochastic Cubic Newton with Momentum", arXiv:2410.19644,
   https://arxiv.org/abs/2410.19644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19644.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.MeanInequalities

/-!
# Cubic Newton Optimality, One-Step Progress, and Affine Momentum Equivalence

Global optimality conditions for the cubic-regularized quadratic subproblem (Nesterov–Polyak),
inexact one-step progress bounds for both nonconvex and composite convex objectives, subgradient
diameter inequalities, and the affine equivalence of SOM, MVR, and IT momentums from Chayti,
Doikov, and Jaggi, *Improving Stochastic Cubic Newton with Momentum* (`arXiv:2410.19644`). All
proofs use standard Lean axioms only.

## Main declarations

* Global cubic subproblem optimality: `hasFDerivAt_cubicModel`, `IsCubicStep.first_order_opt`,
  `IsCubicStep.second_order_opt`, `IsCubicStep.neg_half_mul_norm_le_lambdaMin`,
  `IsCubicStep.cubicModel_le_neg_div_twelve`.
* Nonconvex one-step progress: `one_step_cubic_newton_progress`.
* Composite convex step & bounds: `IsCompositeCubicStep.exists_subgradient_opt`,
  `inner_hessianMatrix_nonneg_of_convexOn`, `one_step_composite_convex_progress`,
  `IsCompositeCubicStep.exists_subgradient_progress`, `convex_inner_gradient_le`,
  `convex_composite_subgrad_bound`, `convex_grad_bound`.
* Affine momentum equivalence: `affine_momentum_equiv`, `affine_empirical_avg_eq_momentum`.

## Source correspondence

From `arXiv:2410.19644`:
* Section 2 (`\eqref{lemma1}`) & Appendix B (`\eqref{ThOneStep}`):
  `IsCubicStep.{first_order_opt, second_order_opt, cubicModel_le_neg_div_twelve}`,
  `one_step_cubic_newton_progress`.
* Section 3.3 (`\eqref{ConvexityBound}`) & Appendix C.4 (`\eqref{xx+cv}`):
  `IsCompositeCubicStep.{exists_subgradient_opt, exists_subgradient_progress}`,
  `one_step_composite_convex_progress`, `convex_composite_subgrad_bound`, `convex_grad_bound`.
* Section 2.2 & Appendix C.1 (affine equivalence of SOM, MVR, IT):
  `affine_momentum_equiv`, `affine_empirical_avg_eq_momentum`.

## Formalization Notes

None for the results proved in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### Shared Private Helpers -/

section Helpers

variable {d : ℕ}

private lemma tendsto_inv_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma tendsto_inv_add_one_within :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_add_one
    (Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity))

private lemma slope_tendsto_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w x u : EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f (innerSL ℝ w) x) :
    Tendsto (fun n : ℕ ↦ (f (x + ((n : ℝ) + 1)⁻¹ • u) - f x) / ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 ⟪w, u⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have hf0 : HasFDerivAt f (innerSL ℝ w) (x + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hf
  have hφ : HasDerivAt (fun t : ℝ ↦ f (x + t • u)) ⟪w, u⟫_ℝ 0 := by
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hline
    simpa only [Function.comp_def, innerSL_apply_apply] using hcomp
  simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] using
    hφ.tendsto_slope_zero_right.comp tendsto_inv_add_one_within

private lemma toEuclideanLin_sub_apply (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  simp only [map_sub, LinearMap.sub_apply]

private lemma hessianOperator_apply_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hessianOperator f x v = (hessianMatrix f x).toEuclideanLin v := by
  rw [toEuclideanLin_hessianMatrix]; rfl

end Helpers

/-! ### 1. Global Optimality Conditions for the Cubic Subproblem -/

section CubicOptimality

variable {d : ℕ}

private lemma isSymmetric_toEuclideanLin_of_isSymm {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) : H.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH)

private lemma hasFDerivAt_quadForm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪H.toEuclideanLin z, z⟫_ℝ)
      (innerSL ℝ (H.toEuclideanLin u)) u := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have h1 : HasFDerivAt (fun z ↦ ⟪T z, z⟫_ℝ)
      ((fderivInnerCLM ℝ (T u, u)).comp (T.prod (ContinuousLinearMap.id ℝ _))) u :=
    (T.hasFDerivAt).inner ℝ (hasFDerivAt_id u)
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have hfun : (fun z ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ) =
      fun z ↦ (1 / 2 : ℝ) * ⟪H.toEuclideanLin z, z⟫_ℝ := by
    ext z; simp only [T, Matrix.toEuclideanCLM_apply]
  rw [hfun] at h2
  refine h2.congr_fderiv ?_
  have hsymm := isSymmetric_toEuclideanLin_of_isSymm hH
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, T,
    Matrix.toEuclideanCLM_apply]
  have hcomm : ⟪H.toEuclideanLin v, u⟫_ℝ = ⟪H.toEuclideanLin u, v⟫_ℝ := by
    rw [hsymm v u, real_inner_comm]
  rw [hcomm]; ring

private lemma hasFDerivAt_norm_cube (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (3 : ℕ))
      ((3 * ‖u‖) • innerSL ℝ u) u := by
  have h := hasFDerivAt_norm_rpow u (by norm_num : (1 : ℝ) < 3)
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (3 : ℝ)) =
      fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (3 : ℕ) := by
    ext z; exact Real.rpow_natCast ‖z‖ 3
  rw [hfun, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at h
  exact h

/-- The cubic model `y ↦ cubicModel M g H x y` is Fréchet differentiable everywhere with gradient
`g + H (y - x) + (M / 2) ‖y - x‖ (y - x)` whenever `H` is symmetric. -/
theorem hasFDerivAt_cubicModel {M : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (cubicModel M g H x)
      (innerSL ℝ (g + H.toEuclideanLin (y - x) + ((M / 2) * ‖y - x‖) • (y - x))) y := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x)
      (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const x
  have hlin : HasFDerivAt (fun z ↦ ⟪g, z - x⟫_ℝ) (innerSL ℝ g) y := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, innerSL_apply_apply] using
      ((innerSL ℝ g).hasFDerivAt (x := y - x)).comp y hsub
  have hquad : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪H.toEuclideanLin (z - x), z - x⟫_ℝ)
      (innerSL ℝ (H.toEuclideanLin (y - x))) y := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_quadForm hH (y - x)).comp y hsub
  have hcub : HasFDerivAt (fun z ↦ (M / 6) * ‖z - x‖ ^ (3 : ℕ))
      (innerSL ℝ (((M / 2) * ‖y - x‖) • (y - x))) y := by
    have h1 := ((hasFDerivAt_norm_cube (y - x)).comp y hsub).const_mul (M / 6)
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  have hsum := (hlin.fun_add hquad).fun_add hcub
  have hfun : (fun z ↦ ⟪g, z - x⟫_ℝ + (1 / 2) * ⟪H.toEuclideanLin (z - x), z - x⟫_ℝ +
      (M / 6) * ‖z - x‖ ^ (3 : ℕ)) = cubicModel M g H x := by
    ext z; exact (cubicModel_def M g H x z).symm
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, innerSL_apply_apply, inner_add_left]

/-- First-order optimality condition for an unconstrained global minimizer of the cubic model
(Nesterov–Polyak): `g + H (xNext - x) + (M / 2) ‖xNext - x‖ (xNext - x) = 0`. -/
theorem IsCubicStep.first_order_opt {M : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) {x xNext : EuclideanSpace ℝ (Fin d)}
    (hstep : IsCubicStep M g H x xNext) :
    g + H.toEuclideanLin (xNext - x) + ((M / 2) * ‖xNext - x‖) • (xNext - x) = 0 := by
  have hmin : IsLocalMin (cubicModel M g H x) xNext :=
    ((isCubicStep_iff M g H x xNext).mp hstep).isLocalMin Filter.univ_mem
  have hf0 := hmin.hasFDerivAt_eq_zero (hasFDerivAt_cubicModel hH x xNext)
  set w := g + H.toEuclideanLin (xNext - x) + ((M / 2) * ‖xNext - x‖) • (xNext - x)
  exact inner_self_eq_zero.mp <| by
    simpa only [innerSL_apply_apply, zero_apply] using DFunLike.congr_fun hf0 w

private lemma second_order_opt_of_inner_ne_zero {M : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) {x xNext v : EuclideanSpace ℝ (Fin d)}
    (hstep : IsCubicStep M g H x xNext) (hinner : ⟪xNext - x, v⟫_ℝ ≠ 0) :
    0 ≤ ⟪H.toEuclideanLin v, v⟫_ℝ + (M / 2) * ‖xNext - x‖ * ‖v‖ ^ 2 := by
  set h := xNext - x
  have hv_ne : v ≠ 0 := fun hv ↦ hinner (by simp [hv])
  have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  set α : ℝ := -2 * ⟪h, v⟫_ℝ / ‖v‖ ^ 2
  have hα_ne : α ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hinner) hv2_pos.ne'
  have hα_eq : α * ‖v‖ ^ 2 = -2 * ⟪h, v⟫_ℝ := div_mul_cancel₀ _ hv2_pos.ne'
  set s := h + α • v
  have hnorm_eq : ‖s‖ = ‖h‖ := by
    have hsq : ‖s‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [show s = h + α • v from rfl, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hα2 : α ^ 2 * ‖v‖ ^ 2 = -2 * α * ⟪h, v⟫_ℝ := by linear_combination α * hα_eq
      linarith
    nlinarith [norm_nonneg s, norm_nonneg h]
  have hle : cubicModel M g H x xNext ≤ cubicModel M g H x (x + s) := hstep.le (x + s)
  rw [cubicModel_def, cubicModel_def, add_sub_cancel_left] at hle
  have hdiff : 0 ≤ α * ⟪g, v⟫_ℝ + (1 / 2) * (⟪H.toEuclideanLin s, s⟫_ℝ -
      ⟪H.toEuclideanLin h, h⟫_ℝ) := by
    rw [hnorm_eq, show s = h + α • v from rfl, inner_add_right, real_inner_smul_right] at hle
    linarith
  have hsymm := isSymmetric_toEuclideanLin_of_isSymm hH
  have hquad : ⟪H.toEuclideanLin s, s⟫_ℝ - ⟪H.toEuclideanLin h, h⟫_ℝ =
      2 * (α * ⟪H.toEuclideanLin h, v⟫_ℝ) + α ^ 2 * ⟪H.toEuclideanLin v, v⟫_ℝ := by
    have hHs : H.toEuclideanLin s = H.toEuclideanLin h + α • H.toEuclideanLin v := by
      simp only [s, map_add, map_smul]
    rw [hHs, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    have hcomm : ⟪H.toEuclideanLin v, h⟫_ℝ = ⟪H.toEuclideanLin h, v⟫_ℝ := by
      rw [hsymm v h, real_inner_comm]
    rw [hcomm]; ring
  have hgH : α * ⟪g, v⟫_ℝ + α * ⟪H.toEuclideanLin h, v⟫_ℝ =
      -((M / 2) * ‖h‖) * (α * ⟪h, v⟫_ℝ) := by
    have h0 : ⟪g + H.toEuclideanLin h + ((M / 2) * ‖h‖) • h, α • v⟫_ℝ = 0 := by
      rw [show h = xNext - x from rfl, hstep.first_order_opt hH, inner_zero_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right] at h0
    linarith
  have hneg : -(α * ⟪h, v⟫_ℝ) = (α ^ 2 / 2) * ‖v‖ ^ 2 := by linear_combination -(α / 2) * hα_eq
  have hfinal : 0 ≤ (α ^ 2 / 2) * (⟪H.toEuclideanLin v, v⟫_ℝ + (M / 2) * ‖h‖ * ‖v‖ ^ 2) := by
    rw [hquad] at hdiff
    have hsub : -((M / 2) * ‖h‖) * (α * ⟪h, v⟫_ℝ) = (α ^ 2 / 2) * ((M / 2) * ‖h‖ * ‖v‖ ^ 2) := by
      linear_combination (M / 2 * ‖h‖) * hneg
    linarith
  exact nonneg_of_mul_nonneg_right hfinal (div_pos (sq_pos_of_ne_zero hα_ne) (by norm_num))

/-- Global second-order optimality condition for an unconstrained cubic step (Nesterov–Polyak):
`H + (M / 2) ‖xNext - x‖ I ≽ 0`. -/
theorem IsCubicStep.second_order_opt {M : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) {x xNext : EuclideanSpace ℝ (Fin d)}
    (hstep : IsCubicStep M g H x xNext) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪H.toEuclideanLin v, v⟫_ℝ + (M / 2) * ‖xNext - x‖ * ‖v‖ ^ 2 := by
  set h := xNext - x
  by_cases hh : h = 0
  · have hg : g = 0 := by
      simpa only [show xNext - x = h from rfl, hh, map_zero, norm_zero, mul_zero, zero_smul,
        add_zero] using hstep.first_order_opt hH
    have hseq : ∀ n : ℕ, 0 ≤ (1 / 2) * ⟪H.toEuclideanLin v, v⟫_ℝ +
        (M / 6) * ((n : ℝ) + 1)⁻¹ * ‖v‖ ^ 3 := by
      intro n
      set t : ℝ := ((n : ℝ) + 1)⁻¹
      have ht : 0 < t := inv_pos.mpr (by positivity)
      have hle := hstep.le (x + t • v)
      rw [sub_eq_zero.mp hh, cubicModel_self, cubicModel_def, add_sub_cancel_left, hg,
        inner_zero_left, zero_add, map_smul, real_inner_smul_left, real_inner_smul_right,
        norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hle
      exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos ht)
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2) * ⟪H.toEuclideanLin v, v⟫_ℝ +
        (M / 6) * ((n : ℝ) + 1)⁻¹ * ‖v‖ ^ 3) atTop (𝓝 ((1 / 2) * ⟪H.toEuclideanLin v, v⟫_ℝ)) := by
      simpa only [mul_zero, zero_mul, add_zero] using
        ((tendsto_inv_add_one.const_mul (M / 6)).mul_const (‖v‖ ^ 3)).const_add
          ((1 / 2) * ⟪H.toEuclideanLin v, v⟫_ℝ)
    have hhalf : 0 ≤ (1 / 2) * ⟪H.toEuclideanLin v, v⟫_ℝ := ge_of_tendsto' htend hseq
    rw [hh, norm_zero]; linarith
  · by_cases hinner : ⟪h, v⟫_ℝ ≠ 0
    · exact second_order_opt_of_inner_ne_zero hH hstep hinner
    · push Not at hinner
      have hseq : ∀ n : ℕ, 0 ≤ ⟪H.toEuclideanLin (v + ((n : ℝ) + 1)⁻¹ • h),
          v + ((n : ℝ) + 1)⁻¹ • h⟫_ℝ + (M / 2) * ‖h‖ * ‖v + ((n : ℝ) + 1)⁻¹ • h‖ ^ 2 := by
        intro n
        refine second_order_opt_of_inner_ne_zero hH hstep ?_
        rw [show xNext - x = h from rfl, inner_add_right, hinner, zero_add,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        exact (mul_pos (inv_pos.mpr (by positivity)) (sq_pos_of_pos (norm_pos_iff.mpr hh))).ne'
      have hvn : Tendsto (fun n : ℕ ↦ v + ((n : ℝ) + 1)⁻¹ • h) atTop (𝓝 v) := by
        simpa only [zero_smul, add_zero] using (tendsto_inv_add_one.smul_const h).const_add v
      let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun u ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H u, u⟫_ℝ + (M / 2) * ‖h‖ * ‖u‖ ^ 2
      have hcont : Continuous φ := by unfold φ; fun_prop
      exact ge_of_tendsto' ((hcont.tendsto v).comp hvn) hseq

/-- Spectral form of `IsCubicStep.second_order_opt` on positive dimension `0 < d`:
`-(M / 2) * ‖xNext - x‖ ≤ H.lambdaMin`. -/
theorem IsCubicStep.neg_half_mul_norm_le_lambdaMin (hd : 0 < d) {M : ℝ}
    {g : EuclideanSpace ℝ (Fin d)} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    {x xNext : EuclideanSpace ℝ (Fin d)} (hstep : IsCubicStep M g H x xNext) :
    -(M / 2) * ‖xNext - x‖ ≤ H.lambdaMin :=
  le_lambdaMin_of_forall_le_inner hd hH fun v ↦ by linarith [hstep.second_order_opt hH v]

/-- Cubic model decrease bound: `cubicModel M g H x xNext ≤ -(M / 12) * ‖xNext - x‖ ^ 3`. -/
theorem IsCubicStep.cubicModel_le_neg_div_twelve {M : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) {x xNext : EuclideanSpace ℝ (Fin d)}
    (hstep : IsCubicStep M g H x xNext) :
    cubicModel M g H x xNext ≤ -(M / 12) * ‖xNext - x‖ ^ 3 := by
  set h := xNext - x
  have hgh : ⟪g, h⟫_ℝ = -⟪H.toEuclideanLin h, h⟫_ℝ - (M / 2) * ‖h‖ ^ 3 := by
    have h0 : ⟪g + H.toEuclideanLin h + ((M / 2) * ‖h‖) • h, h⟫_ℝ = 0 := by
      rw [show h = xNext - x from rfl, hstep.first_order_opt hH, inner_zero_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
    linarith [show ‖h‖ * ‖h‖ ^ 2 = ‖h‖ ^ 3 by ring]
  have h2 := hstep.second_order_opt hH h
  rw [cubicModel_def]
  linarith [show ‖h‖ * ‖h‖ ^ 2 = ‖h‖ ^ 3 by ring]

end CubicOptimality

/-! ### 2. One-Step Progress of Inexact Cubic Newton -/

section OneStepProgress

variable {d : ℕ}

private lemma young_three_halves {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ (2 / 3 : ℝ) * a ^ ((3 : ℝ) / 2) + (1 / 3 : ℝ) * b ^ (3 : ℕ) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 / 3) (w₂ := 1 / 3)
    (p₁ := a ^ ((3 : ℝ) / 2)) (p₂ := b ^ (3 : ℕ)) (by norm_num) (by norm_num)
    (Real.rpow_nonneg ha _) (pow_nonneg hb 3) (by norm_num)
  have ha' : (a ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = a := by rw [← Real.rpow_mul ha]; norm_num
  have hb' : (b ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  rwa [ha', hb'] at h

private lemma young_grad_error {M e r : ℝ} (hM : 0 < M) (he : 0 ≤ e) (hr : 0 ≤ r) :
    e * r ≤ (4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M + (M / 36) * r ^ 3 := by
  set c₁ : ℝ := (M / 12) ^ ((1 : ℝ) / 3)
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  have hy := young_three_halves (div_nonneg he hc₁.le) (mul_nonneg hc₁.le hr)
  have hprod : (e / c₁) * (c₁ * r) = e * r := by field_simp [hc₁.ne']
  have hc₁_3 : c₁ ^ (3 : ℕ) = M / 12 := by
    rw [show c₁ = (M / 12) ^ ((1 : ℝ) / 3) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]; norm_num
  have hc₁_32 : c₁ ^ ((3 : ℝ) / 2) = Real.sqrt M / (2 * Real.sqrt 3) := by
    rw [show c₁ = (M / 12) ^ ((1 : ℝ) / 3) from rfl, ← Real.rpow_mul (by positivity),
      show (1 : ℝ) / 3 * (3 / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div hM.le,
      show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hprod, Real.div_rpow he hc₁.le _, hc₁_32, mul_pow, hc₁_3] at hy
  have hcoef : (2 / 3 : ℝ) * (e ^ ((3 : ℝ) / 2) / (Real.sqrt M / (2 * Real.sqrt 3))) =
      (4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M := by
    field_simp [(Real.sqrt_pos.mpr hM).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    ring
  linarith

private lemma young_hess_error {M s r : ℝ} (hM : 0 < M) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (1 / 2 : ℝ) * s * r ^ 2 ≤ 24 * s ^ 3 / M ^ 2 + (M / 36) * r ^ 3 := by
  set c₂ : ℝ := (M / 24) ^ ((2 : ℝ) / 3)
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos (by positivity) _
  have hy := young_three_halves (mul_nonneg hc₂.le (sq_nonneg r))
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hs) hc₂.le)
  have hprod : (c₂ * r ^ 2) * ((1 / 2) * s / c₂) = (1 / 2) * s * r ^ 2 := by
    field_simp [hc₂.ne']
  have hc₂_32 : c₂ ^ ((3 : ℝ) / 2) = M / 24 := by
    rw [show c₂ = (M / 24) ^ ((2 : ℝ) / 3) from rfl, ← Real.rpow_mul (by positivity)]; norm_num
  have hc₂_3 : c₂ ^ (3 : ℕ) = (M / 24) ^ 2 := by
    rw [show c₂ = (M / 24) ^ ((2 : ℝ) / 3) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]; norm_num
  have h1 : (c₂ * r ^ 2) ^ ((3 : ℝ) / 2) = (M / 24) * r ^ 3 := by
    rw [Real.mul_rpow hc₂.le (sq_nonneg r), hc₂_32, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr, ← Real.rpow_natCast r 3]
    norm_num
  have h2 : (1 / 3 : ℝ) * ((1 / 2) * s / c₂) ^ (3 : ℕ) = 24 * s ^ 3 / M ^ 2 := by
    rw [div_pow, hc₂_3]; field_simp [hM.ne']; ring
  rw [hprod, h1, h2] at hy
  linarith

private lemma add_add_rpow_three_halves_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ ((3 : ℝ) / 2) ≤
      Real.sqrt 3 * (a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2) + c ^ ((3 : ℝ) / 2)) := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ ((3 : ℝ) / 2)) :=
    convexOn_rpow (by norm_num)
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let p : Fin 3 → ℝ
    | 0 => a
    | 1 => b
    | 2 => c
  have hjen := hconv.map_sum_le (t := Finset.univ) (w := w) (p := p)
    (fun _ _ ↦ by norm_num [w]) (by norm_num [w])
    (fun i _ ↦ by fin_cases i <;> simp [p, ha, hb, hc])
  simp only [Fin.sum_univ_three, w, p, smul_eq_mul] at hjen
  rw [show (1 / 3 : ℝ) * a + (1 / 3) * b + (1 / 3) * c = (a + b + c) / 3 by ring,
    Real.div_rpow (by linarith) (by norm_num)] at hjen
  have h3pow : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h3pow, div_le_iff₀ (by positivity)] at hjen
  linarith

private lemma scaled_grad_rpow_bound {L M : ℝ} (hM : 0 < M) (hLM : L ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    {g : EuclideanSpace ℝ (Fin d)} {H : Matrix (Fin d) (Fin d) ℝ}
    {x xNext v : EuclideanSpace ℝ (Fin d)}
    (hopt : g + H.toEuclideanLin (xNext - x) + ((M / 2) * ‖xNext - x‖) • (xNext - x) + v = 0) :
    (1 / (1008 * Real.sqrt M)) * ‖gradient f xNext + v‖ ^ ((3 : ℝ) / 2) ≤
      (M / 72) * ‖xNext - x‖ ^ 3 +
        (4 - 4 * Real.sqrt 3 / 3) * ‖gradient f x - g‖ ^ ((3 : ℝ) / 2) / Real.sqrt M +
        25 * ‖hessianMatrix f x - H‖ ^ (3 : ℕ) / M ^ (2 : ℕ) := by
  set h := xNext - x
  set r := ‖h‖
  set e := ‖gradient f x - g‖
  set s := ‖hessianMatrix f x - H‖
  have hr : 0 ≤ r := norm_nonneg h
  have he : 0 ≤ e := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hM32 : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
  have hdecomp : gradient f xNext + v =
      (gradTaylorRem f xNext x - ((M / 2) * r) • h) + (gradient f x - g) +
        (hessianMatrix f x - H).toEuclideanLin h := by
    rw [gradTaylorRem_def, toEuclideanLin_sub_apply, eq_neg_of_add_eq_zero_right hopt]
    abel
  have hnorm : ‖gradient f xNext + v‖ ≤ M * r ^ 2 + e + s * r := by
    have htri1 := norm_add_le ((gradTaylorRem f xNext x - ((M / 2) * r) • h) + (gradient f x - g))
      ((hessianMatrix f x - H).toEuclideanLin h)
    have htri2 := norm_add_le (gradTaylorRem f xNext x - ((M / 2) * r) • h) (gradient f x - g)
    have hsub := norm_sub_le (gradTaylorRem f xNext x) (((M / 2) * r) • h)
    have hrem := norm_gradTaylorRem_le hf xNext x
    have hlin := norm_toEuclideanLin_apply_le (hessianMatrix f x - H) h
    have hcub : ‖((M / 2) * r) • h‖ = (M / 2) * r ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    rw [hdecomp]
    nlinarith [sq_nonneg r]
  have hpow : ‖gradient f xNext + v‖ ^ ((3 : ℝ) / 2) ≤ (M * r ^ 2 + e + s * r) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
  have hsplit := add_add_rpow_three_halves_le (a := M * r ^ 2) (b := e) (c := s * r)
    (by positivity) he (by positivity)
  have hMr : (M * r ^ 2) ^ ((3 : ℝ) / 2) = M ^ ((3 : ℝ) / 2) * r ^ 3 := by
    rw [Real.mul_rpow hM.le (sq_nonneg r), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr, ← Real.rpow_natCast r 3]
    norm_num
  have hamgm : Real.sqrt 3 * (s ^ ((3 : ℝ) / 2) * r ^ ((3 : ℝ) / 2)) ≤
      (3 / 2) * s ^ 3 / M ^ ((3 : ℝ) / 2) + (1 / 2) * M ^ ((3 : ℝ) / 2) * r ^ 3 := by
    set u := Real.sqrt 3 * s ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 4)
    set w := M ^ ((3 : ℝ) / 4) * r ^ ((3 : ℝ) / 2)
    have hsq : u * w ≤ (u ^ 2 + w ^ 2) / 2 := by nlinarith [sq_nonneg (u - w)]
    have huw : u * w = Real.sqrt 3 * (s ^ ((3 : ℝ) / 2) * r ^ ((3 : ℝ) / 2)) := by
      have hMp : M ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
      simp only [u, w]; field_simp [hMp]
    have hM34 : (M ^ ((3 : ℝ) / 4)) ^ (2 : ℕ) = M ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
    have hs3 : (s ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = s ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs, ← Real.rpow_natCast s 3]
      norm_num
    have hr3 : (r ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = r ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_natCast r 3]
      norm_num
    have hu2 : u ^ 2 = 3 * s ^ 3 / M ^ ((3 : ℝ) / 2) := by
      simp only [u, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hs3, hM34]
    have hw2 : w ^ 2 = M ^ ((3 : ℝ) / 2) * r ^ 3 := by simp only [w, mul_pow, hM34, hr3]
    rw [huw, hu2, hw2] at hsq
    linarith [show (3 * s ^ 3 / M ^ ((3 : ℝ) / 2) + M ^ ((3 : ℝ) / 2) * r ^ 3) / 2 =
      (3 / 2) * s ^ 3 / M ^ ((3 : ℝ) / 2) + (1 / 2) * M ^ ((3 : ℝ) / 2) * r ^ 3 by ring]
  rw [hMr, Real.mul_rpow hs hr] at hsplit
  have hg32 : ‖gradient f xNext + v‖ ^ ((3 : ℝ) / 2) ≤
      (Real.sqrt 3 + 1 / 2) * M ^ ((3 : ℝ) / 2) * r ^ 3 +
        Real.sqrt 3 * e ^ ((3 : ℝ) / 2) + (3 / 2) * s ^ 3 / M ^ ((3 : ℝ) / 2) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hg32 (show 0 ≤ 1 / (1008 * Real.sqrt M) by positivity)
  have hM32_div : M ^ ((3 : ℝ) / 2) / Real.sqrt M = M := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hM]; norm_num
  have hM2_eq : Real.sqrt M * M ^ ((3 : ℝ) / 2) = M ^ (2 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM, ← Real.rpow_natCast M 2]; norm_num
  have h1 : (1 / (1008 * Real.sqrt M)) * ((Real.sqrt 3 + 1 / 2) * M ^ ((3 : ℝ) / 2) * r ^ 3) =
      ((Real.sqrt 3 + 1 / 2) / 1008) * (M * r ^ 3) := by
    calc (1 / (1008 * Real.sqrt M)) * ((Real.sqrt 3 + 1 / 2) * M ^ ((3 : ℝ) / 2) * r ^ 3)
        = ((Real.sqrt 3 + 1 / 2) / 1008) * ((M ^ ((3 : ℝ) / 2) / Real.sqrt M) * r ^ 3) := by ring
      _ = ((Real.sqrt 3 + 1 / 2) / 1008) * (M * r ^ 3) := by rw [hM32_div]
  have h2 : (1 / (1008 * Real.sqrt M)) * (Real.sqrt 3 * e ^ ((3 : ℝ) / 2)) =
      (Real.sqrt 3 / 1008) * (e ^ ((3 : ℝ) / 2) / Real.sqrt M) := by ring
  have h3 : (1 / (1008 * Real.sqrt M)) * ((3 / 2) * s ^ 3 / M ^ ((3 : ℝ) / 2)) =
      (3 / 2016) * (s ^ 3 / M ^ 2) := by
    rw [← hM2_eq]; field_simp [hsqrtM.ne', hM32.ne']; ring
  have hsqrt3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hnn_r : 0 ≤ M * r ^ 3 := by positivity
  have hnn_e : 0 ≤ e ^ ((3 : ℝ) / 2) / Real.sqrt M :=
    div_nonneg (Real.rpow_nonneg he _) hsqrtM.le
  have hnn_s : 0 ≤ s ^ 3 / M ^ 2 := div_nonneg (pow_nonneg hs 3) (sq_nonneg M)
  have hc1 : ((Real.sqrt 3 + 1 / 2) / 1008) * (M * r ^ 3) ≤ (1 / 72) * (M * r ^ 3) :=
    mul_le_mul_of_nonneg_right (by linarith) hnn_r
  have hc2 : (Real.sqrt 3 / 1008) * (e ^ ((3 : ℝ) / 2) / Real.sqrt M) ≤
      (4 - 4 * Real.sqrt 3 / 3) * (e ^ ((3 : ℝ) / 2) / Real.sqrt M) :=
    mul_le_mul_of_nonneg_right (by linarith) hnn_e
  have hc3 : (3 / 2016 : ℝ) * (s ^ 3 / M ^ 2) ≤ 25 * (s ^ 3 / M ^ 2) :=
    mul_le_mul_of_nonneg_right (by norm_num) hnn_s
  linarith [show (4 - 4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M =
      (4 - 4 * Real.sqrt 3 / 3) * (e ^ ((3 : ℝ) / 2) / Real.sqrt M) by ring,
    show (25 : ℝ) * s ^ 3 / M ^ 2 = 25 * (s ^ 3 / M ^ 2) by ring]

/-- **One-step progress of inexact Cubic Newton** (Chayti–Doikov–Jaggi, Lemma 1 / Theorem B.1):
for `0 < M`, `L ≤ M`, an `L`-Lipschitz-Hessian objective `f`, symmetric `H`, and an exact cubic
step `xNext` of `cubicModel M g H x`,
```
f x - f xNext ≥ (1 / (1008 √M)) * μ_M(xNext) + (M / 72) * ‖x - xNext‖^3
                - (4 / √M) * ‖∇f(x) - g‖^(3/2) - (73 / M^2) * ‖∇²f(x) - H‖^3.
``` -/
theorem one_step_cubic_newton_progress {L M : ℝ} (hM : 0 < M) (hLM : L ≤ M)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    {g : EuclideanSpace ℝ (Fin d)} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    {x xNext : EuclideanSpace ℝ (Fin d)} (hstep : IsCubicStep M g H x xNext) :
    (1 / (1008 * Real.sqrt M)) * accuracyMeasure f M xNext + M * ‖x - xNext‖ ^ 3 / 72 -
        4 * ‖gradient f x - g‖ ^ ((3 : ℝ) / 2) / Real.sqrt M -
        73 * ‖hessianMatrix f x - H‖ ^ (3 : ℕ) / M ^ (2 : ℕ) ≤
      f x - f xNext := by
  set h := xNext - x
  set r := ‖h‖
  set e := ‖gradient f x - g‖
  set s := ‖hessianMatrix f x - H‖
  have hr : 0 ≤ r := norm_nonneg h
  have he : 0 ≤ e := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hM32 : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
  have hM2_eq : Real.sqrt M * M ^ ((3 : ℝ) / 2) = M ^ (2 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM, ← Real.rpow_natCast M 2]; norm_num
  have hdesc : (M / 12) * r ^ 3 - e * r - (1 / 2) * s * r ^ 2 ≤ f x - f xNext := by
    have htaylor := hf.apply_le_add_inner_add_half_hessian_add_cubic x xNext
    have hcm := hstep.cubicModel_le_neg_div_twelve hH
    rw [cubicModel_def] at hcm
    have hg_err : ⟪gradient f x, h⟫_ℝ - ⟪g, h⟫_ℝ ≤ e * r := by
      rw [← inner_sub_left]; exact real_inner_le_norm _ _
    have hH_err : ⟪TauCeti.hessianOperator f x h, h⟫_ℝ - ⟪H.toEuclideanLin h, h⟫_ℝ ≤ s * r ^ 2 := by
      rw [hessianOperator_apply_eq, ← inner_sub_left, ← toEuclideanLin_sub_apply]
      exact (le_abs_self _).trans (abs_inner_toEuclideanLin_le (hessianMatrix f x - H) h)
    have hL_le : L / 6 * r ^ 3 ≤ M / 6 * r ^ 3 := by gcongr
    linarith
  have hy1 := young_grad_error hM he hr
  have hy2 := young_hess_error hM hs hr
  have hsqrt3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hnn_e : 0 ≤ (4 - 4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M :=
    div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)) hsqrtM.le
  have hnn_s : 0 ≤ s ^ 3 / M ^ 2 := div_nonneg (pow_nonneg (norm_nonneg _) 3) (sq_nonneg M)
  have hmu : (1 / (1008 * Real.sqrt M)) * accuracyMeasure f M xNext ≤
      (M / 72) * r ^ 3 + (4 - 4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M +
        25 * s ^ 3 / M ^ 2 := by
    rw [accuracyMeasure_def, mul_max_of_nonneg _ _ (by positivity), max_le_iff]
    refine ⟨?_, ?_⟩
    · have hopt0 : g + H.toEuclideanLin h + ((M / 2) * r) • h + 0 = 0 := by
        rw [add_zero]; exact hstep.first_order_opt hH
      simpa only [add_zero] using scaled_grad_rpow_bound hM hLM hf hopt0
    · by_cases hlam : 0 ≤ (hessianMatrix f xNext).lambdaMin
      · have hneg_nonpos : (-(hessianMatrix f xNext).lambdaMin) ^ (3 : ℕ) ≤ 0 := by
          have : -(hessianMatrix f xNext).lambdaMin ≤ 0 := by linarith
          nlinarith [sq_nonneg (-(hessianMatrix f xNext).lambdaMin)]
        have hlhs : (1 / (1008 * Real.sqrt M)) *
            ((-(hessianMatrix f xNext).lambdaMin) ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (div_nonpos_of_nonpos_of_nonneg hneg_nonpos hM32.le)
        have hnn_r : 0 ≤ (M / 72) * r ^ 3 := by positivity
        linarith [show (25 : ℝ) * s ^ 3 / M ^ 2 = 25 * (s ^ 3 / M ^ 2) by ring]
      · push Not at hlam
        have hd : 0 < d := by
          by_contra hd0
          have h0 : d = 0 := Nat.eq_zero_of_not_pos hd0
          subst h0; rw [Matrix.lambdaMin_empty] at hlam; exact lt_irrefl 0 hlam
        have hlb : -(3 * M / 2) * r - s ≤ (hessianMatrix f xNext).lambdaMin := by
          refine le_lambdaMin_of_forall_le_inner hd
            (isSymm_hessianMatrix_of_hasLipschitzHessian hf xNext) fun v ↦ ?_
          have h2 := hstep.second_order_opt hH v
          have hd1 := (abs_le.mp (abs_inner_toEuclideanLin_le
            (hessianMatrix f xNext - hessianMatrix f x) v)).1
          have hd2 := (abs_le.mp (abs_inner_toEuclideanLin_le (hessianMatrix f x - H) v)).1
          have hlip : ‖hessianMatrix f xNext - hessianMatrix f x‖ ≤ M * r :=
            (norm_hessianMatrix_sub_le_of_hasLipschitzHessian hf xNext x).trans
              (mul_le_mul_of_nonneg_right hLM (norm_nonneg h))
          have hsplit : ⟪(hessianMatrix f xNext).toEuclideanLin v, v⟫_ℝ =
              ⟪H.toEuclideanLin v, v⟫_ℝ +
                ⟪(hessianMatrix f xNext - hessianMatrix f x).toEuclideanLin v, v⟫_ℝ +
                ⟪(hessianMatrix f x - H).toEuclideanLin v, v⟫_ℝ := by
            simp only [toEuclideanLin_sub_apply, inner_sub_left]; ring
          nlinarith [sq_nonneg ‖v‖]
        have hcube : (-(hessianMatrix f xNext).lambdaMin) ^ (3 : ℕ) ≤
            (27 / 2) * M ^ 3 * r ^ 3 + 4 * s ^ 3 := by
          have h1 : (-(hessianMatrix f xNext).lambdaMin) ^ (3 : ℕ) ≤ ((3 * M / 2) * r + s) ^ 3 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 3
          have h2 : ((3 * M / 2) * r + s) ^ 3 ≤ 4 * (((3 * M / 2) * r) ^ 3 + s ^ 3) := by
            have ha : 0 ≤ (3 * M / 2) * r := by positivity
            have hb : 0 ≤ s := norm_nonneg _
            nlinarith [sq_nonneg ((3 * M / 2) * r - s)]
          linarith [show 4 * (((3 * M / 2) * r) ^ 3 + s ^ 3) =
            (27 / 2) * M ^ 3 * r ^ 3 + 4 * s ^ 3 by ring]
        have hdiv : (1 / (1008 * Real.sqrt M)) *
            ((-(hessianMatrix f xNext).lambdaMin) ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) ≤
            (27 / 2016) * (M * r ^ 3) + (4 / 1008) * (s ^ 3 / M ^ 2) := by
          have hstep1 := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hcube hM32.le)
            (show 0 ≤ 1 / (1008 * Real.sqrt M) by positivity)
          have heq : (1 / (1008 * Real.sqrt M)) *
              (((27 / 2) * M ^ 3 * r ^ 3 + 4 * s ^ 3) / M ^ ((3 : ℝ) / 2)) =
              (27 / 2016) * (M * r ^ 3) + (4 / 1008) * (s ^ 3 / M ^ 2) := by
            rw [← hM2_eq]; field_simp [hsqrtM.ne', hM32.ne']
            rw [show M ^ (3 : ℕ) = M * (Real.sqrt M * M ^ ((3 : ℝ) / 2)) by rw [hM2_eq]; ring]
            ring
          linarith
        have hnn_r : 0 ≤ M * r ^ 3 := by positivity
        linarith [show (25 : ℝ) * s ^ 3 / M ^ 2 = 25 * (s ^ 3 / M ^ 2) by ring]
  rw [norm_sub_rev x xNext]
  linarith [show (4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M +
      (4 - 4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M =
      4 * e ^ ((3 : ℝ) / 2) / Real.sqrt M by ring,
    show (24 : ℝ) * s ^ 3 / M ^ 2 + 25 * s ^ 3 / M ^ 2 = 49 * (s ^ 3 / M ^ 2) by ring,
    show (73 : ℝ) * s ^ 3 / M ^ 2 = 73 * (s ^ 3 / M ^ 2) by ring]

end OneStepProgress

/-! ### 3. Composite Convex One-Step Progress and Subgradient Bounds -/

section CompositeConvex

variable {d : ℕ}

/-- First-order subgradient optimality condition for a composite cubic step `xNext` minimizing
`y ↦ cubicModel M g H x y + ψ y` when `ψ` is convex and `H` is symmetric. -/
theorem IsCompositeCubicStep.exists_subgradient_opt {M : ℝ} {g : EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {x xNext : EuclideanSpace ℝ (Fin d)}
    (hstep : IsCompositeCubicStep M g H ψ x xNext) :
    ∃ vψ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun y ↦ (ψ y : EReal)) xNext,
      g + H.toEuclideanLin (xNext - x) + ((M / 2) * ‖xNext - x‖) • (xNext - x) + vψ = 0 := by
  set w := g + H.toEuclideanLin (xNext - x) + ((M / 2) * ‖xNext - x‖) • (xNext - x)
  refine ⟨-w, ?_, add_neg_cancel w⟩
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin d))) ψ]
  intro y
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  set u := y - xNext
  have hslope := slope_tendsto_of_hasFDerivAt (u := u)
    (hasFDerivAt_cubicModel (M := M) (g := g) hH x xNext)
  have hbound : ∀ n : ℕ, -((cubicModel M g H x (xNext + ((n : ℝ) + 1)⁻¹ • u) -
      cubicModel M g H x xNext) / ((n : ℝ) + 1)⁻¹) ≤ ψ y - ψ xNext := by
    intro n
    set t : ℝ := ((n : ℝ) + 1)⁻¹
    have ht0 : 0 < t := inv_pos.mpr (by positivity)
    have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hz_eq : xNext + t • u = (1 - t) • xNext + t • y := by
      simp only [u, smul_sub, sub_smul, one_smul]; abel
    have hmin := hstep.le (xNext + t • u)
    have hconv := hψ.2 (Set.mem_univ xNext) (Set.mem_univ y) (sub_nonneg.mpr ht1) ht0.le
      (sub_add_cancel 1 t)
    rw [← hz_eq, smul_eq_mul, smul_eq_mul] at hconv
    rw [← neg_div]
    exact (div_le_iff₀ ht0).mpr (by linarith)
  have hlim : -⟪w, u⟫_ℝ ≤ ψ y - ψ xNext := le_of_tendsto hslope.neg (Eventually.of_forall hbound)
  linarith

/-- Positive semidefiniteness of `hessianMatrix f x` for a convex `L`-Lipschitz-Hessian
function. -/
theorem inner_hessianMatrix_nonneg_of_convexOn {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hconv : ConvexOn ℝ Set.univ f)
    (x v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪(hessianMatrix f x).toEuclideanLin v, v⟫_ℝ := by
  have hseq : ∀ n : ℕ, 0 ≤ ⟪(hessianMatrix f x).toEuclideanLin v, v⟫_ℝ +
      (L / 3) * ((n : ℝ) + 1)⁻¹ * ‖v‖ ^ 3 := by
    intro n
    set t : ℝ := ((n : ℝ) + 1)⁻¹
    have ht : 0 < t := inv_pos.mpr (by positivity)
    have hmid : (1 / 2 : ℝ) • (x + t • v) + (1 / 2 : ℝ) • (x - t • v) = x := by module
    have hc := hconv.2 (Set.mem_univ (x + t • v)) (Set.mem_univ (x - t • v))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hc
    have hp := hf.apply_le_add_inner_add_half_hessian_add_cubic x (x + t • v)
    have hm := hf.apply_le_add_inner_add_half_hessian_add_cubic x (x - t • v)
    rw [add_sub_cancel_left, map_smul, inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hp
    rw [sub_sub_cancel_left, map_neg, map_smul, inner_neg_right, inner_smul_right,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left, real_inner_smul_right,
      norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hm
    have hdiv := nonneg_of_mul_nonneg_right (a := t ^ 2)
      (b := ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + (L / 3) * t * ‖v‖ ^ 3)
      (by linarith) (sq_pos_of_pos ht)
    rwa [hessianOperator_apply_eq] at hdiv
  have htend : Tendsto (fun n : ℕ ↦ ⟪(hessianMatrix f x).toEuclideanLin v, v⟫_ℝ +
      (L / 3) * ((n : ℝ) + 1)⁻¹ * ‖v‖ ^ 3) atTop
      (𝓝 ⟪(hessianMatrix f x).toEuclideanLin v, v⟫_ℝ) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((tendsto_inv_add_one.const_mul (L / 3)).mul_const (‖v‖ ^ 3)).const_add
        ⟪(hessianMatrix f x).toEuclideanLin v, v⟫_ℝ
  exact ge_of_tendsto' htend hseq

/-- **Composite convex one-step progress** (Appendix C.4): for a convex `L`-Lipschitz-Hessian
smooth part `fTilde`, nonsmooth part `ψ`, and subgradient `vψ ∈ ∂ψ(xNext)` satisfying the composite
cubic optimality equation,
```
(fTilde x + ψ x) - (fTilde xNext + ψ xNext) ≥
  (1 / (1008 √M)) * ‖∇fTilde(xNext) + vψ‖^(3/2) + (M / 72) * ‖x - xNext‖^3
  - (4 / √M) * ‖∇fTilde(x) - g‖^(3/2) - (73 / M^2) * ‖∇²fTilde(x) - H‖^3.
``` -/
theorem one_step_composite_convex_progress {L M : ℝ} (hM : 0 < M) (hLM : L ≤ M)
    {fTilde ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hfTilde : TauCeti.HasLipschitzHessian L fTilde)
    (hfTilde_conv : ConvexOn ℝ Set.univ fTilde) {g : EuclideanSpace ℝ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℝ} {x xNext vψ : EuclideanSpace ℝ (Fin d)}
    (hvψ_mem : vψ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ (ψ y : EReal)) xNext)
    (hvψ_opt : g + H.toEuclideanLin (xNext - x) +
      ((M / 2) * ‖xNext - x‖) • (xNext - x) + vψ = 0) :
    (1 / (1008 * Real.sqrt M)) * ‖gradient fTilde xNext + vψ‖ ^ ((3 : ℝ) / 2) +
        M * ‖x - xNext‖ ^ 3 / 72 -
        4 * ‖gradient fTilde x - g‖ ^ ((3 : ℝ) / 2) / Real.sqrt M -
        73 * ‖hessianMatrix fTilde x - H‖ ^ (3 : ℕ) / M ^ (2 : ℕ) ≤
      (fTilde x + ψ x) - (fTilde xNext + ψ xNext) := by
  set h := xNext - x
  set r := ‖h‖
  set e := ‖gradient fTilde x - g‖
  set s := ‖hessianMatrix fTilde x - H‖
  have hr : 0 ≤ r := norm_nonneg h
  have he : 0 ≤ e := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have hψ_lb : ⟪g, h⟫_ℝ + ⟪H.toEuclideanLin h, h⟫_ℝ + (M / 2) * r ^ 3 ≤ ψ x - ψ xNext := by
    have hsub := (TauCeti.mem_subdifferential_coe_iff
      (innerₗ (EuclideanSpace ℝ (Fin d))) ψ).mp hvψ_mem x
    rw [innerₗ_apply_apply, show x - xNext = -h by dsimp only [h]; abel, inner_neg_left,
      real_inner_comm] at hsub
    have hv_eq : -vψ = g + H.toEuclideanLin h + ((M / 2) * r) • h := by
      rw [eq_neg_of_add_eq_zero_right hvψ_opt, neg_neg]
    have hinner : -⟪vψ, h⟫_ℝ = ⟪g, h⟫_ℝ + ⟪H.toEuclideanLin h, h⟫_ℝ + (M / 2) * r ^ 3 := by
      rw [← inner_neg_left, hv_eq, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
    linarith
  have hdesc :
      (M / 3) * r ^ 3 - e * r - s * r ^ 2 ≤ (fTilde x + ψ x) - (fTilde xNext + ψ xNext) := by
    have htaylor := hfTilde.apply_le_add_inner_add_half_hessian_add_cubic x xNext
    rw [hessianOperator_apply_eq] at htaylor
    have hpsd := inner_hessianMatrix_nonneg_of_convexOn hfTilde hfTilde_conv x h
    have hL_le : L / 6 * r ^ 3 ≤ M / 6 * r ^ 3 := by gcongr
    have hg_err : ⟪gradient fTilde x, h⟫_ℝ - ⟪g, h⟫_ℝ ≤ e * r := by
      rw [← inner_sub_left]; exact real_inner_le_norm _ _
    have hH_err : ⟪(hessianMatrix fTilde x).toEuclideanLin h, h⟫_ℝ - ⟪H.toEuclideanLin h, h⟫_ℝ ≤
        s * r ^ 2 := by
      rw [← inner_sub_left, ← toEuclideanLin_sub_apply]
      exact (le_abs_self _).trans (abs_inner_toEuclideanLin_le (hessianMatrix fTilde x - H) h)
    linarith
  have hy1 := young_grad_error hM he hr
  have hy2 := young_hess_error hM hs hr
  have hgrad := scaled_grad_rpow_bound hM hLM hfTilde hvψ_opt
  have hM_nn : 0 ≤ M * r ^ 3 := by positivity
  rw [norm_sub_rev x xNext]
  linarith [show (4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M +
      (4 - 4 * Real.sqrt 3 / 3) * e ^ ((3 : ℝ) / 2) / Real.sqrt M =
      4 * e ^ ((3 : ℝ) / 2) / Real.sqrt M by ring,
    show 2 * (24 * s ^ 3 / M ^ 2) + 25 * s ^ 3 / M ^ 2 = 73 * s ^ 3 / M ^ 2 by ring]

/-- Bundled existential form combining `IsCompositeCubicStep.exists_subgradient_opt` and
`one_step_composite_convex_progress`. -/
theorem IsCompositeCubicStep.exists_subgradient_progress {L M : ℝ} (hM : 0 < M) (hLM : L ≤ M)
    {fTilde ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hfTilde : TauCeti.HasLipschitzHessian L fTilde)
    (hfTilde_conv : ConvexOn ℝ Set.univ fTilde) (hψ : ConvexOn ℝ Set.univ ψ)
    {g : EuclideanSpace ℝ (Fin d)} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    {x xNext : EuclideanSpace ℝ (Fin d)} (hstep : IsCompositeCubicStep M g H ψ x xNext) :
    ∃ vψ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun y ↦ (ψ y : EReal)) xNext,
      g + H.toEuclideanLin (xNext - x) + ((M / 2) * ‖xNext - x‖) • (xNext - x) + vψ = 0 ∧
      (1 / (1008 * Real.sqrt M)) * ‖gradient fTilde xNext + vψ‖ ^ ((3 : ℝ) / 2) +
          M * ‖x - xNext‖ ^ 3 / 72 -
          4 * ‖gradient fTilde x - g‖ ^ ((3 : ℝ) / 2) / Real.sqrt M -
          73 * ‖hessianMatrix fTilde x - H‖ ^ (3 : ℕ) / M ^ (2 : ℕ) ≤
        (fTilde x + ψ x) - (fTilde xNext + ψ xNext) := by
  obtain ⟨vψ, hvψ_mem, hvψ_opt⟩ := hstep.exists_subgradient_opt hH hψ
  exact ⟨vψ, hvψ_mem, hvψ_opt,
    one_step_composite_convex_progress hM hLM hfTilde hfTilde_conv hvψ_mem hvψ_opt⟩

/-- First-order convexity inequality `f x + ⟪∇f(x), y - x⟫ ≤ f y` for a differentiable convex
function on `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_inner_gradient_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ f x)
    (y : EuclideanSpace ℝ (Fin d)) :
    f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  set u := y - x
  have hslope := slope_tendsto_of_hasFDerivAt (u := u)
    (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt)
  have hbound : ∀ n : ℕ, (f (x + ((n : ℝ) + 1)⁻¹ • u) - f x) / ((n : ℝ) + 1)⁻¹ ≤ f y - f x := by
    intro n
    set t : ℝ := ((n : ℝ) + 1)⁻¹
    have ht0 : 0 < t := inv_pos.mpr (by positivity)
    have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hz_eq : x + t • u = (1 - t) • x + t • y := by
      simp only [u, smul_sub, sub_smul, one_smul]; abel
    have hc := hf.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht1) ht0.le
      (sub_add_cancel 1 t)
    rw [← hz_eq, smul_eq_mul, smul_eq_mul] at hc
    exact (div_le_iff₀ ht0).mpr (by linarith)
  linarith [le_of_tendsto hslope (Eventually.of_forall hbound)]

/-- Composite convex diameter-subgradient bound (Appendix C.4):
`(fTilde x + ψ x) - (fTilde xStar + ψ xStar) ≤ D * ‖∇fTilde(x) + vψ‖` whenever `‖x - xStar‖ ≤ D`. -/
theorem convex_composite_subgrad_bound {fTilde ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfTilde : ConvexOn ℝ Set.univ fTilde) (hfTilde_diff : Differentiable ℝ fTilde)
    {x xStar vψ : EuclideanSpace ℝ (Fin d)}
    (hvψ : vψ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun y ↦ (ψ y : EReal)) x)
    {D : ℝ} (hD : ‖x - xStar‖ ≤ D) :
    (fTilde x + ψ x) - (fTilde xStar + ψ xStar) ≤ D * ‖gradient fTilde x + vψ‖ := by
  have h1 := convex_inner_gradient_le hfTilde (hfTilde_diff x) xStar
  have h2 := (TauCeti.mem_subdifferential_coe_iff
    (innerₗ (EuclideanSpace ℝ (Fin d))) ψ).mp hvψ xStar
  rw [innerₗ_apply_apply, real_inner_comm] at h2
  have hsum : (fTilde x + ψ x) - (fTilde xStar + ψ xStar) ≤
      ⟪gradient fTilde x + vψ, x - xStar⟫_ℝ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at h1 h2
    rw [inner_add_left]; linarith
  calc (fTilde x + ψ x) - (fTilde xStar + ψ xStar)
      ≤ ⟪gradient fTilde x + vψ, x - xStar⟫_ℝ := hsum
    _ ≤ ‖gradient fTilde x + vψ‖ * ‖x - xStar‖ := real_inner_le_norm _ _
    _ ≤ ‖gradient fTilde x + vψ‖ * D := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
    _ = D * ‖gradient fTilde x + vψ‖ := mul_comm _ _

/-- Smooth convex diameter-gradient bound (`\eqref{ConvexityBound}`):
`f x - f xStar ≤ D * ‖∇f(x)‖` whenever `‖x - xStar‖ ≤ D`. -/
theorem convex_grad_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) {x xStar : EuclideanSpace ℝ (Fin d)} {D : ℝ}
    (hD : ‖x - xStar‖ ≤ D) :
    f x - f xStar ≤ D * ‖gradient f x‖ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun _ ↦ ((0 : ℝ) : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin d))) (fun _ ↦ (0 : ℝ))]
    intro y; simp [innerₗ_apply_apply]
  simpa only [add_zero] using convex_composite_subgrad_bound hf hf_diff h0 hD

end CompositeConvex

/-! ### 4. Affine Equivalence of SOM, MVR, and IT Momentums -/

section AffineEquivalence

variable {d : ℕ} {ι : Type*}

/-- For any affine family `π i y = A y + b i` and nonzero `α ≠ 0`, the SOM, MVR, and IT momentum
updates produce the exact same estimator. -/
theorem affine_momentum_equiv {A : Matrix (Fin d) (Fin d) ℝ}
    {b : ι → EuclideanSpace ℝ (Fin d)}
    {π : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : ∀ i y, π i y = A.toEuclideanLin y + b i) {α : ℝ} (hα : α ≠ 0) (i : ι)
    (Pprev xPrev xCurr : EuclideanSpace ℝ (Fin d)) :
    let som := (1 - α) • (Pprev + A.toEuclideanLin (xCurr - xPrev)) + α • π i xCurr
    let mvr := (1 - α) • (Pprev + π i xCurr - π i xPrev) + α • π i xCurr
    let it := (1 - α) • Pprev + α • π i (transportPoint α xPrev xCurr)
    som = mvr ∧ mvr = it := by
  have hdiff : π i xCurr - π i xPrev = A.toEuclideanLin (xCurr - xPrev) := by
    rw [hπ i xCurr, hπ i xPrev, map_sub]; abel
  have hsom_mvr : (1 - α) • (Pprev + A.toEuclideanLin (xCurr - xPrev)) + α • π i xCurr =
      (1 - α) • (Pprev + π i xCurr - π i xPrev) + α • π i xCurr := by
    rw [add_sub_assoc, hdiff]
  have hsom_it : (1 - α) • (Pprev + A.toEuclideanLin (xCurr - xPrev)) + α • π i xCurr =
      (1 - α) • Pprev + α • π i (transportPoint α xPrev xCurr) := by
    rw [transportPoint_def, hπ i (xCurr + ((1 - α) / α) • (xCurr - xPrev)), map_add, map_smul,
      add_right_comm, ← hπ i xCurr, smul_add, smul_add, smul_smul, mul_div_cancel₀ _ hα]
    abel
  exact ⟨hsom_mvr, hsom_mvr.symm.trans hsom_it⟩

/-- For an affine family `π i y = A y + b i` and step `α = 1 / (t + 2)`, the empirical average of
`t + 2` samples at `xCurr` equals the SOM, MVR, and IT momentum updates applied to the empirical
average of the first `t + 1` samples at `xPrev`. -/
theorem affine_empirical_avg_eq_momentum {A : Matrix (Fin d) (Fin d) ℝ}
    {b : ι → EuclideanSpace ℝ (Fin d)}
    {π : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : ∀ i y, π i y = A.toEuclideanLin y + b i) (ξ : ℕ → ι) (t : ℕ)
    (xPrev xCurr : EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := ((t : ℝ) + 2)⁻¹
    let Pprev := ((t : ℝ) + 1)⁻¹ • ∑ j : Fin (t + 1), π (ξ j) xPrev
    let Pcurr := ((t : ℝ) + 2)⁻¹ • ∑ j : Fin (t + 2), π (ξ j) xCurr
    Pcurr = (1 - α) • (Pprev + A.toEuclideanLin (xCurr - xPrev)) + α • π (ξ (t + 1)) xCurr ∧
      Pcurr = (1 - α) • (Pprev + π (ξ (t + 1)) xCurr - π (ξ (t + 1)) xPrev) +
        α • π (ξ (t + 1)) xCurr ∧
      Pcurr = (1 - α) • Pprev + α • π (ξ (t + 1)) (transportPoint α xPrev xCurr) := by
  set α : ℝ := ((t : ℝ) + 2)⁻¹
  set Pprev := ((t : ℝ) + 1)⁻¹ • ∑ j : Fin (t + 1), π (ξ j) xPrev
  set Pcurr := ((t : ℝ) + 2)⁻¹ • ∑ j : Fin (t + 2), π (ξ j) xCurr
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
  have hα : α ≠ 0 := inv_ne_zero ht2
  have h1α : 1 - α = ((t : ℝ) + 1) * ((t : ℝ) + 2)⁻¹ := by
    simp only [α]; field_simp [ht2]; ring
  have hsom : Pcurr =
      (1 - α) • (Pprev + A.toEuclideanLin (xCurr - xPrev)) + α • π (ξ (t + 1)) xCurr := by
    have hsplit : ∑ j : Fin (t + 2), π (ξ j) xCurr =
        (∑ j : Fin (t + 1), π (ξ j) xCurr) + π (ξ (t + 1)) xCurr := by
      simpa only [Fin.val_castSucc, Fin.val_last] using
        Fin.sum_univ_castSucc (fun j : Fin (t + 2) ↦ π (ξ j) xCurr)
    have hshift : ∑ j : Fin (t + 1), π (ξ j) xCurr =
        (∑ j : Fin (t + 1), π (ξ j) xPrev) +
          ((t : ℝ) + 1) • A.toEuclideanLin (xCurr - xPrev) := by
      have hterm : ∀ j : Fin (t + 1),
          π (ξ j) xCurr = π (ξ j) xPrev + A.toEuclideanLin (xCurr - xPrev) := fun j ↦ by
        rw [hπ _ xCurr, hπ _ xPrev, map_sub]; abel
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      push_cast; rfl
    have hprev_eq : (1 - α) • Pprev = α • ∑ j : Fin (t + 1), π (ξ j) xPrev := by
      rw [show Pprev = ((t : ℝ) + 1)⁻¹ • ∑ j : Fin (t + 1), π (ξ j) xPrev from rfl, h1α,
        smul_smul, show α = ((t : ℝ) + 2)⁻¹ from rfl]
      congr 1; field_simp [ht1, ht2]
    have hstep_eq : (1 - α) • A.toEuclideanLin (xCurr - xPrev) =
        α • (((t : ℝ) + 1) • A.toEuclideanLin (xCurr - xPrev)) := by
      rw [h1α, smul_smul, show α = ((t : ℝ) + 2)⁻¹ from rfl, mul_comm]
    calc Pcurr
        = α • ((∑ j : Fin (t + 1), π (ξ j) xPrev +
            ((t : ℝ) + 1) • A.toEuclideanLin (xCurr - xPrev)) + π (ξ (t + 1)) xCurr) := by
          rw [show Pcurr = α • ∑ j : Fin (t + 2), π (ξ j) xCurr from rfl, hsplit, hshift]
      _ = α • ∑ j : Fin (t + 1), π (ξ j) xPrev +
            α • (((t : ℝ) + 1) • A.toEuclideanLin (xCurr - xPrev)) +
            α • π (ξ (t + 1)) xCurr := by rw [smul_add, smul_add]
      _ = (1 - α) • (Pprev + A.toEuclideanLin (xCurr - xPrev)) + α • π (ξ (t + 1)) xCurr := by
          rw [smul_add, hprev_eq, hstep_eq]
  obtain ⟨h1, h2⟩ := affine_momentum_equiv hπ hα (ξ (t + 1)) Pprev xPrev xCurr
  exact ⟨hsom, hsom.trans h1, hsom.trans (h1.trans h2)⟩

end AffineEquivalence

end Papers.arxiv_2410_19644
