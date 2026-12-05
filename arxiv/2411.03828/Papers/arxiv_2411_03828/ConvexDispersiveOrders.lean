module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic orders and shape properties for a new distorted proportional
   odds model", arXiv:2411.03828, https://arxiv.org/abs/2411.03828. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03828.DomoAging
public import Papers.arxiv_2411_03828.EnlargedLogLogistic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convex Transform and Dispersive Orders for the d-oMO and ELL Models

Formalization of the second half of Section 5 (`sec:GLL`, `ModPropOddsREV1_v5.tex`, lines 866–933)
of *Stochastic orders and shape properties for a new distorted proportional odds model*
(`arXiv:2411.03828`) under standard Lean axioms, establishing Van Zwet convex transform
orderings within the enlarged log-logistic family $\mathrm{ELL}(\alpha, \beta, \theta)$ and
between the distorted odds-Marshall-Olkin model $\nG$ and
$\mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$, together with the IOR dominance-class inclusions,
dispersive-order counterexamples and repaired theorems, and usual stochastic order corollaries.

## Main declarations

- `Papers.arxiv_2411_03828.convexTransformLe_ellMeasure_of_le`,
  `Papers.arxiv_2411_03828.convexTransformLe_ellMeasure_of_ge`: Theorem 5.4 (`thm:GLLclasses`)
  characterizing Van Zwet convex transform orderings between $\mathrm{ELL}(\alpha, \beta, \theta)$
  and $\mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$.
- `Papers.arxiv_2411_03828.convexTransformLe_ellMeasure_of_one_le`,
  `Papers.arxiv_2411_03828.convexTransformLe_ellMeasure_of_le_one`,
  `Papers.arxiv_2411_03828.convexTransformLe_logLogisticMeasure_ellMeasure_of_one_le`:
  Corollary 5.5 (`cor:GLLclasses`) sandwiching $\mathrm{ELL}(\alpha, \beta, \theta)$ between
  log-logistic laws $\mathrm{ELL}(0, \beta, 1)$ and $\mathrm{ELL}(0, \beta, \theta)$.
- `Papers.arxiv_2411_03828.EllConvexDominatedClass`,
  `Papers.arxiv_2411_03828.isIOR_iff_convexTransformLe_ellMeasure_zero_one`,
  `Papers.arxiv_2411_03828.ior_eq_ellConvexDominatedClass_zero_one`,
  `Papers.arxiv_2411_03828.ior_subset_ellConvexDominatedClass`,
  `Papers.arxiv_2411_03828.ellConvexDominatedClass_subset_zero_theta`: Remark 5.6 (`inclusion`)
  identifying the $\mathrm{ELL}(0, \beta, 1)$-dominated class with $\mathrm{IOR}$ on nonnegative
  continuous laws and establishing the chain $D_{0,\beta,1} \subseteq D_{\alpha,\beta,\theta}
  \subseteq D_{0,\beta,\theta}$ for $\theta \ge 1$.
- `Papers.arxiv_2411_03828.convexTransformLe_dOmoMeasure_ellMeasure_of_isIOR`,
  `Papers.arxiv_2411_03828.convexTransformLe_ellMeasure_dOmoMeasure_of_isDOR`: Theorem 5.7
  (`thm:conv-gen`) comparing $\nG$ and $\mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$ in the convex
  transform order under IOR and DOR baseline aging.
- `Papers.arxiv_2411_03828.not_dispersiveLe_dOmoMeasure_ellMeasure_literal_counterexample`,
  `Papers.arxiv_2411_03828.not_dispersiveLe_ellMeasure_dOmoMeasure_literal_counterexample`,
  `Papers.arxiv_2411_03828.dispersiveLe_dOmoMeasure_ellMeasure_of_isIOR`,
  `Papers.arxiv_2411_03828.dispersiveLe_ellMeasure_dOmoMeasure_of_isDOR`: Theorem 5.8 (`thm:disp`)
  refuting the literal $\alpha^{\theta - 1} \alpha^{\theta_1 - 1}$ boundary condition and proving
  the repaired dispersive-order criteria with $\alpha^{\theta - 1} \alpha_1^{\theta_1 - 1}$.
- `Papers.arxiv_2411_03828.stochOrderLe_dOmoMeasure_ellMeasure_of_dispersiveLe`,
  `Papers.arxiv_2411_03828.stochOrderLe_ellMeasure_dOmoMeasure_of_dispersiveLe`,
  `Papers.arxiv_2411_03828.convexDispersiveOrders_nonvacuous_witnesses`: Remark 5.9 (`remark`)
  deducing usual stochastic orderings via Shaked--Shanthikumar Theorem 3.B.13(a) and exhibiting
  concrete intended-domain witnesses.

## Source correspondence

Formalizes lines 866–933 of `ModPropOddsREV1_v5.tex`:
- `thm:GLLclasses`: `convexTransformLe_ellMeasure_of_le`, `convexTransformLe_ellMeasure_of_ge`.
- `cor:GLLclasses`: `convexTransformLe_ellMeasure_of_one_le`,
  `convexTransformLe_ellMeasure_of_le_one`,
  `convexTransformLe_logLogisticMeasure_ellMeasure_of_one_le`.
- `inclusion`: `EllConvexDominatedClass`, `isIOR_iff_convexTransformLe_ellMeasure_zero_one`,
  `ior_eq_ellConvexDominatedClass_zero_one`, `ior_subset_ellConvexDominatedClass`,
  `ellConvexDominatedClass_subset_zero_theta`.
- `thm:conv-gen`: `convexTransformLe_dOmoMeasure_ellMeasure_of_isIOR`,
  `convexTransformLe_ellMeasure_dOmoMeasure_of_isDOR`.
- `thm:disp`: `not_dispersiveLe_dOmoMeasure_ellMeasure_literal_counterexample`,
  `not_dispersiveLe_ellMeasure_dOmoMeasure_literal_counterexample`,
  `dispersiveLe_dOmoMeasure_ellMeasure_of_isIOR`, `dispersiveLe_ellMeasure_dOmoMeasure_of_isDOR`.
- `remark` (line 930): `stochOrderLe_dOmoMeasure_ellMeasure_of_dispersiveLe`,
  `stochOrderLe_ellMeasure_dOmoMeasure_of_dispersiveLe`,
  `convexDispersiveOrders_nonvacuous_witnesses`.

## Formalization Notes

In `thm:disp` (`ModPropOddsREV1_v5.tex`, line 925), the boundary condition at $x = 0$ is printed as
$\beta\beta_1\theta\theta_1 f(0)\alpha^{\theta-1}\alpha^{\theta_1-1} \ge 1$ (and $\le 1$) with a
repeated factor $\alpha^{\theta_1-1}$ instead of $\alpha_1^{\theta_1-1}$. Theorems
`not_dispersiveLe_dOmoMeasure_ellMeasure_literal_counterexample` and
`not_dispersiveLe_ellMeasure_dOmoMeasure_literal_counterexample` exhibit explicit rational-parameter
counterexamples on `stdLogLogisticMeasure` refuting both literal parts, while
`dispersiveLe_dOmoMeasure_ellMeasure_of_isIOR` and `dispersiveLe_ellMeasure_dOmoMeasure_of_isDOR`
prove the repaired dispersive-order theorems using the exact right derivative
$\beta\beta_1\theta\theta_1 f(0)\alpha^{\theta-1}\alpha_1^{\theta_1-1}$ at $x = 0$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

/-! ### Convex transform order within the enlarged log-logistic family -/

section EllConvexTransformOrder

private lemma rpow_theta_inv_theta_ell {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 < θ) :
    (α ^ θ) ^ (1 / θ) = α := by
  rw [← Real.rpow_mul hα, mul_one_div_cancel hθ.ne', Real.rpow_one]

private lemma ellDenom_gt_one {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hx : 0 < x) :
    1 < (x / β + α ^ θ) ^ (1 / θ) + 1 - α := by
  have hlt : α ^ θ < x / β + α ^ θ := lt_add_of_pos_left (α ^ θ) (div_pos hx hβ)
  have hrpow : (α ^ θ) ^ (1 / θ) < (x / β + α ^ θ) ^ (1 / θ) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hα θ) hlt (one_div_pos.mpr hθ)
  rw [rpow_theta_inv_theta_ell hα hθ] at hrpow
  linarith

private lemma openCdfDomain_ellMeasure {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    {x : ℝ | 0 < cdf (ellMeasure α β θ) x ∧ cdf (ellMeasure α β θ) x < 1} = Set.Ioi 0 := by
  ext x
  rcases le_or_gt x 0 with hx | hx
  · simp [cdf_ellMeasure_of_nonpos hα hβ hθ hx, not_lt.mpr hx]
  · rw [Set.mem_ofPred_eq, cdf_ellMeasure_of_nonneg hα hβ hθ hx.le]
    have hden : 1 < (x / β + α ^ θ) ^ (1 / θ) + 1 - α := ellDenom_gt_one hα hβ hθ hx
    have hinv_pos : 0 < 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) := by positivity
    have hinv_lt : 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) < 1 :=
      (div_lt_one (by linarith)).mpr hden
    exact ⟨fun _ ↦ hx, fun _ ↦ ⟨by linarith, by linarith⟩⟩

private lemma ellQuantile_comp_cdf_ellMeasure {α β θ α₁ β₁ θ₁ x : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hx : 0 < x) :
    (ellQuantile α₁ β₁ θ₁ ∘ cdf (ellMeasure α β θ)) x =
      β₁ * (((x / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ θ₁ - α₁ ^ θ₁) := by
  dsimp only [Function.comp_apply]
  rw [cdf_ellMeasure_of_nonneg hα hβ hθ hx.le, ellQuantile_apply]
  have hden : 1 < (x / β + α ^ θ) ^ (1 / θ) + 1 - α := ellDenom_gt_one hα hβ hθ hx
  have hden_ne : (x / β + α ^ θ) ^ (1 / θ) + 1 - α ≠ 0 := by linarith
  have hsub : 1 - (1 - 1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α)) =
      1 / ((x / β + α ^ θ) ^ (1 / θ) + 1 - α) := by ring
  rw [hsub, one_div_one_div]
  congr 2
  ring_nf

private lemma hasDerivAt_ellComp_inner {α β θ α₁ θ₁ x : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hα₁ : 0 ≤ α₁) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ ((t / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ θ₁)
      ((θ₁ / (β * θ)) * ((x / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ (θ₁ - 1) *
        (x / β + α ^ θ) ^ (1 / θ - 1)) x := by
  have hw_pos : 0 < x / β + α ^ θ :=
    add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)
  have hu_pos : 0 < (x / β + α ^ θ) ^ (1 / θ) + α₁ - α := by
    have hden := ellDenom_gt_one hα hβ hθ hx
    linarith
  have hw : HasDerivAt (fun t : ℝ ↦ t / β + α ^ θ) (1 / β) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const β⁻¹).add_const (α ^ θ)
  have hrpow1 : HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ))
      ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)) x :=
    (hw.rpow_const (Or.inl hw_pos.ne')).congr_deriv (by ring)
  have hu : HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ) + α₁ - α)
      ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)) x := by
    simpa [sub_eq_add_neg, add_assoc] using hrpow1.add_const (α₁ - α)
  refine (hu.rpow_const (Or.inl hu_pos.ne')).congr_deriv ?_
  ring

private lemma hasDerivAt_ellComp_inner_deriv {α β θ α₁ θ₁ x : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hα₁ : 0 ≤ α₁) (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ (θ₁ / (β * θ)) * ((t / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ (θ₁ - 1) *
        (t / β + α ^ θ) ^ (1 / θ - 1))
      ((θ₁ / (β * θ) ^ 2) * ((x / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ (θ₁ - 2) *
        (x / β + α ^ θ) ^ (1 / θ - 2) *
        ((θ₁ - θ) * (x / β + α ^ θ) ^ (1 / θ) + (1 - θ) * (α₁ - α))) x := by
  have hw_pos : 0 < x / β + α ^ θ :=
    add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)
  have hu_pos : 0 < (x / β + α ^ θ) ^ (1 / θ) + α₁ - α := by
    have hden := ellDenom_gt_one hα hβ hθ hx
    linarith
  have hw : HasDerivAt (fun t : ℝ ↦ t / β + α ^ θ) (1 / β) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const β⁻¹).add_const (α ^ θ)
  have hrpow1 : HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ))
      ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)) x :=
    (hw.rpow_const (Or.inl hw_pos.ne')).congr_deriv (by ring)
  have hu : HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ) + α₁ - α)
      ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β)) x := by
    simpa [sub_eq_add_neg, add_assoc] using hrpow1.add_const (α₁ - α)
  have hu_pow : HasDerivAt (fun t : ℝ ↦ ((t / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ (θ₁ - 1))
      ((θ₁ - 1) * ((x / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ (θ₁ - 2) *
        ((1 / θ) * (x / β + α ^ θ) ^ (1 / θ - 1) * (1 / β))) x := by
    have he : θ₁ - 1 - 1 = θ₁ - 2 := by ring
    exact (hu.rpow_const (Or.inl hu_pos.ne')).congr_deriv (by rw [he]; ring)
  have hw_pow : HasDerivAt (fun t : ℝ ↦ (t / β + α ^ θ) ^ (1 / θ - 1))
      ((1 / θ - 1) * (x / β + α ^ θ) ^ (1 / θ - 2) * (1 / β)) x := by
    have he : 1 / θ - 1 - 1 = 1 / θ - 2 := by ring
    exact (hw.rpow_const (Or.inl hw_pos.ne')).congr_deriv (by rw [he]; ring)
  have hprod := (hu_pow.const_mul (θ₁ / (β * θ))).mul hw_pow
  refine hprod.congr_deriv ?_
  set W : ℝ := x / β + α ^ θ
  set U : ℝ := W ^ (1 / θ) + α₁ - α
  have hW_pow : W ^ (1 / θ - 1) * W ^ (1 / θ - 1) = W ^ (1 / θ) * W ^ (1 / θ - 2) := by
    rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
    congr 1
    ring
  have hU_pow : U ^ (θ₁ - 1) = U ^ (θ₁ - 2) * U := by
    conv_lhs => rw [show θ₁ - 1 = (θ₁ - 2) + 1 by ring]
    rw [Real.rpow_add hu_pos, Real.rpow_one]
  calc θ₁ / (β * θ) * ((θ₁ - 1) * U ^ (θ₁ - 2) * (1 / θ * W ^ (1 / θ - 1) * (1 / β))) *
          W ^ (1 / θ - 1) +
        θ₁ / (β * θ) * U ^ (θ₁ - 1) * ((1 / θ - 1) * W ^ (1 / θ - 2) * (1 / β))
      = (θ₁ / (β * θ) ^ 2) * U ^ (θ₁ - 2) *
          ((θ₁ - 1) * (W ^ (1 / θ - 1) * W ^ (1 / θ - 1)) +
            (1 - θ) * U * W ^ (1 / θ - 2)) := by
          rw [hU_pow]
          field_simp
    _ = (θ₁ / (β * θ) ^ 2) * U ^ (θ₁ - 2) * W ^ (1 / θ - 2) *
          ((θ₁ - 1) * W ^ (1 / θ) + (1 - θ) * U) := by
          rw [hW_pow]
          ring
    _ = (θ₁ / (β * θ) ^ 2) * U ^ (θ₁ - 2) * W ^ (1 / θ - 2) *
          ((θ₁ - θ) * W ^ (1 / θ) + (1 - θ) * (α₁ - α)) := by
          simp only [U]
          ring

/-- Van Zwet convex transform ordering $\mathrm{ELL}(\alpha, \beta, \theta) \le_c
\mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$ when $\theta \le \theta_1$ and
$\alpha(\theta_1 - 1) + \alpha_1(1 - \theta) \ge 0$. -/
theorem convexTransformLe_ellMeasure_of_le {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hθ_le : θ ≤ θ₁) (hlin : 0 ≤ α * (θ₁ - 1) + α₁ * (1 - θ)) :
    ConvexTransformLe (ellMeasure α β θ) (ellMeasure α₁ β₁ θ₁) := by
  rw [convexTransformLe_iff_convexOn_comp (fun _ hu ↦ quantile_ellMeasure hα₁ hβ₁ hθ₁ hu),
    openSupportIoo_def, openCdfDomain_ellMeasure hα hβ hθ]
  let g : ℝ → ℝ := fun x ↦ ((x / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ θ₁
  let g' : ℝ → ℝ := fun x ↦
    (θ₁ / (β * θ)) * ((x / β + α ^ θ) ^ (1 / θ) + α₁ - α) ^ (θ₁ - 1) *
      (x / β + α ^ θ) ^ (1 / θ - 1)
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x := fun x hx ↦
    hasDerivAt_ellComp_inner hα hβ hθ hα₁ hx
  have hg'_mono : MonotoneOn g' (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hasDerivAt_ellComp_inner_deriv hα hβ hθ hα₁ hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        exact (hasDerivAt_ellComp_inner_deriv hα hβ hθ hα₁ hx).differentiableAt
          |>.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    change 0 < x at hx
    rw [(hasDerivAt_ellComp_inner_deriv hα hβ hθ hα₁ hx).deriv]
    have hw_pos : 0 < x / β + α ^ θ :=
      add_pos_of_pos_of_nonneg (div_pos hx hβ) (Real.rpow_nonneg hα θ)
    have hu_pos : 0 < (x / β + α ^ θ) ^ (1 / θ) + α₁ - α := by
      have hden := ellDenom_gt_one hα hβ hθ hx
      linarith
    have hw_ge : α ≤ (x / β + α ^ θ) ^ (1 / θ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hα θ)
        (le_add_of_nonneg_left (div_pos hx hβ).le : α ^ θ ≤ x / β + α ^ θ)
        (one_div_nonneg.mpr hθ.le)
      rwa [rpow_theta_inv_theta_ell hα hθ] at h1
    have hbr : 0 ≤ (θ₁ - θ) * (x / β + α ^ θ) ^ (1 / θ) + (1 - θ) * (α₁ - α) := by
      have hmul : (θ₁ - θ) * α ≤ (θ₁ - θ) * (x / β + α ^ θ) ^ (1 / θ) :=
        mul_le_mul_of_nonneg_left hw_ge (sub_nonneg.mpr hθ_le)
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hu_pos.le _)) (Real.rpow_nonneg hw_pos.le _)) hbr
  have hg_conv : ConvexOn ℝ (Set.Ioi 0) g :=
    (hg'_mono.congr fun x hx ↦ (hg_deriv x (interior_subset hx)).deriv.symm).convexOn_of_deriv
      (convex_Ioi 0)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        exact (hg_deriv x hx).differentiableAt.differentiableWithinAt)
  refine ((hg_conv.smul hβ₁.le).sub (concaveOn_const (β₁ * α₁ ^ θ₁) (convex_Ioi 0))).congr
    fun x hx ↦ ?_
  rw [ellQuantile_comp_cdf_ellMeasure hα hβ hθ hx]
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g]
  ring

/-- Symmetric Van Zwet convex transform ordering $\mathrm{ELL}(\alpha_1, \beta_1, \theta_1) \le_c
\mathrm{ELL}(\alpha, \beta, \theta)$ when $\theta_1 \le \theta$ and
$\alpha(\theta_1 - 1) + \alpha_1(1 - \theta) \le 0$. -/
theorem convexTransformLe_ellMeasure_of_ge {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hθ_ge : θ₁ ≤ θ) (hlin : α * (θ₁ - 1) + α₁ * (1 - θ) ≤ 0) :
    ConvexTransformLe (ellMeasure α₁ β₁ θ₁) (ellMeasure α β θ) := by
  have hlin' : 0 ≤ -(α * (θ₁ - 1) + α₁ * (1 - θ)) := neg_nonneg.mpr hlin
  exact convexTransformLe_ellMeasure_of_le hα₁ hβ₁ hθ₁ hα hβ hθ hθ_ge (by linear_combination hlin')

/-- Corollary for $\theta \ge 1$: $\mathrm{ELL}(0, \beta, 1) \le_c
\mathrm{ELL}(\alpha, \beta, \theta) \le_c \mathrm{ELL}(0, \beta, \theta)$ for every $\alpha \ge 0$
and $\beta > 0$. -/
theorem convexTransformLe_ellMeasure_of_one_le {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 ≤ θ) :
    ConvexTransformLe (ellMeasure 0 β 1) (ellMeasure α β θ) ∧
      ConvexTransformLe (ellMeasure α β θ) (ellMeasure 0 β θ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  refine ⟨?_, ?_⟩
  · exact convexTransformLe_ellMeasure_of_le le_rfl hβ one_pos hα hβ hθ0 hθ (by norm_num)
  · refine convexTransformLe_ellMeasure_of_le hα hβ hθ0 le_rfl hβ hθ0 le_rfl ?_
    have hmul : 0 ≤ α * (θ - 1) := mul_nonneg hα (sub_nonneg.mpr hθ)
    linarith

/-- Log-logistic lower sandwich for $\theta \ge 1$:
`ConvexTransformLe (TauCeti.Probability.logLogisticMeasure β 1) (ellMeasure α β θ)`. -/
theorem convexTransformLe_logLogisticMeasure_ellMeasure_of_one_le {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 ≤ θ) :
    ConvexTransformLe (TauCeti.Probability.logLogisticMeasure β 1) (ellMeasure α β θ) := by
  have h := (convexTransformLe_ellMeasure_of_one_le hα hβ hθ).1
  rwa [ellMeasure_zero_eq_logLogisticMeasure hβ one_pos, inv_one] at h

/-- Corollary for $0 < \theta \le 1$: $\mathrm{ELL}(0, \beta, \theta) \le_c
\mathrm{ELL}(\alpha, \beta, \theta) \le_c \mathrm{ELL}(0, \beta, 1)$ for every $\alpha \ge 0$
and $\beta > 0$. -/
theorem convexTransformLe_ellMeasure_of_le_one {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ConvexTransformLe (ellMeasure 0 β θ) (ellMeasure α β θ) ∧
      ConvexTransformLe (ellMeasure α β θ) (ellMeasure 0 β 1) := by
  refine ⟨?_, ?_⟩
  · refine convexTransformLe_ellMeasure_of_le le_rfl hβ hθ0 hα hβ hθ0 le_rfl ?_
    have hmul : 0 ≤ α * (1 - θ) := mul_nonneg hα (sub_nonneg.mpr hθ1)
    linarith
  · exact convexTransformLe_ellMeasure_of_le hα hβ hθ0 le_rfl hβ one_pos hθ1 (by norm_num)

end EllConvexTransformOrder

/-! ### Convex-transform dominance classes and IOR inclusions -/

section EllDominatedClass

/-- Class $D_{\alpha,\beta,\theta}$ of probability measures on `ℝ` dominated in the Van Zwet
convex transform order by $\mathrm{ELL}(\alpha, \beta, \theta)$. -/
@[expose] def EllConvexDominatedClass (α β θ : ℝ) : Set (Measure ℝ) :=
  {μ : Measure ℝ | IsProbabilityMeasure μ ∧ ConvexTransformLe μ (ellMeasure α β θ)}

/-- Definitional expansion of `EllConvexDominatedClass`. -/
theorem ellConvexDominatedClass_def (α β θ : ℝ) :
    EllConvexDominatedClass α β θ =
      {μ : Measure ℝ | IsProbabilityMeasure μ ∧ ConvexTransformLe μ (ellMeasure α β θ)} :=
  rfl

/-- Membership characterization for `EllConvexDominatedClass`. -/
@[simp, grind =]
theorem mem_ellConvexDominatedClass_iff {α β θ : ℝ} {μ : Measure ℝ} :
    μ ∈ EllConvexDominatedClass α β θ ↔
      IsProbabilityMeasure μ ∧ ConvexTransformLe μ (ellMeasure α β θ) :=
  Iff.rfl

private lemma ellMeasure_zero_one_eq_map_stdLogLogistic {β : ℝ} (hβ : 0 < β) :
    ellMeasure 0 β 1 = stdLogLogisticMeasure.map (β * ·) := by
  let _ := isProbabilityMeasure_ellMeasure le_rfl hβ one_pos
  have hm : Measurable (fun x : ℝ ↦ β * x) := measurable_const.mul measurable_id
  let _ : IsProbabilityMeasure (stdLogLogisticMeasure.map (β * ·)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext x
  rw [Measure.cdf_map stdLogLogisticMeasure (β * ·) hm.aemeasurable]
  have hpre : (fun y : ℝ ↦ β * y) ⁻¹' Set.Iic x = Set.Iic (x / β) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic]
    exact (le_div_iff₀' hβ).symm
  rw [hpre, ← cdf_eq_real]
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_ellMeasure_of_nonpos le_rfl hβ one_pos hx,
      cdf_stdLogLogisticMeasure_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hβ.le)]
  · rw [cdf_ellMeasure_of_nonneg le_rfl hβ one_pos hx.le,
      cdf_stdLogLogisticMeasure_of_nonneg (div_nonneg hx.le hβ.le)]
    simp only [div_one, Real.rpow_one, Real.zero_rpow one_ne_zero, add_zero, sub_zero]
    have hpos : 0 < x / β + 1 := by positivity
    field_simp
    ring

/-- Convex-transform dominance by `ellMeasure 0 β 1` (`β > 0`) is equivalent to convex-transform
dominance by `stdLogLogisticMeasure`. -/
theorem convexTransformLe_ellMeasure_zero_one_iff {μ : Measure ℝ} {β : ℝ} (hβ : 0 < β) :
    ConvexTransformLe μ (ellMeasure 0 β 1) ↔ ConvexTransformLe μ stdLogLogisticMeasure := by
  rw [ellMeasure_zero_one_eq_map_stdLogLogistic hβ]
  exact convexTransformLe_map_mul_right hβ

/-- Characterization of `IsIOR μ` via convex-transform dominance by `ellMeasure 0 β 1` (`β > 0`)
for continuous probability laws on `[0, ∞)`. -/
theorem isIOR_iff_convexTransformLe_ellMeasure_zero_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ)) {β : ℝ} (hβ : 0 < β) :
    IsIOR μ ↔ ConvexTransformLe μ (ellMeasure 0 β 1) := by
  rw [convexTransformLe_ellMeasure_zero_one_iff hβ]
  exact isIOR_iff_convexTransformLe_stdLogLogistic h0 hcont

/-- Set-theoretic identification $\mathrm{IOR} = D_{0,\beta,1}$ on continuous probability measures
supported on `[0, ∞)` for every $\beta > 0$. -/
theorem ior_eq_ellConvexDominatedClass_zero_one {β : ℝ} (hβ : 0 < β) :
    {μ : Measure ℝ | IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Continuous (cdf μ) ∧ IsIOR μ} =
      {μ ∈ EllConvexDominatedClass 0 β 1 | μ (Set.Iio 0) = 0 ∧ Continuous (cdf μ)} := by
  ext μ
  simp only [Set.mem_ofPred_eq, mem_ellConvexDominatedClass_iff]
  refine ⟨fun ⟨hprob, h0, hcont, hior⟩ ↦
      ⟨⟨hprob, (isIOR_iff_convexTransformLe_ellMeasure_zero_one h0 hcont hβ).mp hior⟩, h0, hcont⟩,
    fun ⟨⟨hprob, hconv⟩, h0, hcont⟩ ↦
      ⟨hprob, h0, hcont, (isIOR_iff_convexTransformLe_ellMeasure_zero_one h0 hcont hβ).mpr hconv⟩⟩

/-- Inclusion $D_{0,\beta,1} \subseteq D_{\alpha,\beta,\theta}$ for $\theta \ge 1$, $\alpha \ge 0$,
and $\beta > 0$. -/
theorem ior_subset_ellConvexDominatedClass {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 ≤ θ) :
    EllConvexDominatedClass 0 β 1 ⊆ EllConvexDominatedClass α β θ := fun _ ⟨hprob, hconv⟩ ↦
  ⟨hprob, convexTransformLe_trans (continuous_cdf_ellMeasure le_rfl hβ one_pos) hconv
    (convexTransformLe_ellMeasure_of_one_le hα hβ hθ).1⟩

/-- Inclusion $D_{\alpha,\beta,\theta} \subseteq D_{0,\beta,\theta}$ for $\theta \ge 1$,
$\alpha \ge 0$, and $\beta > 0$. -/
theorem ellConvexDominatedClass_subset_zero_theta {α β θ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 ≤ θ) :
    EllConvexDominatedClass α β θ ⊆ EllConvexDominatedClass 0 β θ := fun _ ⟨hprob, hconv⟩ ↦
  ⟨hprob, convexTransformLe_trans (continuous_cdf_ellMeasure hα hβ (zero_lt_one.trans_le hθ))
    hconv (convexTransformLe_ellMeasure_of_one_le hα hβ hθ).2⟩

end EllDominatedClass

/-! ### Convex transform order between the d-oMO model and ELL laws -/

section DomoEllConvexTransformOrder

private lemma ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos (μ : Measure ℝ)
    {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) {x : ℝ} (hx : 0 < survivalFun μ x) :
    ellQuantile α₁ β₁ θ₁ (cdf (dOmoMeasure μ α β θ hα hβ hθ) x) =
      β₁ * ((β * ((α + oddsFun μ x) ^ θ - α ^ θ) + α₁) ^ θ₁ - α₁ ^ θ₁) := by
  have h1 : 1 - cdf (dOmoMeasure μ α β θ hα hβ hθ) x =
      (1 + β * ((α + oddsFun μ x) ^ θ - α ^ θ))⁻¹ := by
    rw [← survivalFun_def, survivalFun_dOmoMeasure_eq_inv μ α β θ hα hβ hθ hx]
  rw [ellQuantile_apply, h1, one_div, inv_inv]
  congr 2
  ring_nf

private lemma openCdfDomain_dOmoMeasure_eq (μ : Measure ℝ)
    {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    {x : ℝ | 0 < cdf (dOmoMeasure μ α β θ hα hβ hθ) x ∧
      cdf (dOmoMeasure μ α β θ hα hβ hθ) x < 1} =
      {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  have hlt1 : cdf (dOmoMeasure μ α β θ hα hβ hθ) x < 1 ↔ cdf μ x < 1 := by
    rw [← survivalFun_pos_iff_cdf_lt_one, ← survivalFun_pos_iff_cdf_lt_one,
      survivalFun_dOmoMeasure_pos_iff]
  have hgt0 : 0 < cdf (dOmoMeasure μ α β θ hα hβ hθ) x ↔ 0 < cdf μ x := by
    rw [cdf_dOmoMeasure,
      div_pos_iff_of_pos_right (dOmoCdf_denom_pos μ hα hβ hθ x),
      mul_pos_iff_of_pos_left hβ, sub_pos,
      Real.rpow_lt_rpow_iff (mul_nonneg hα (survivalFun_nonneg μ x))
        (add_nonneg (mul_nonneg hα (survivalFun_nonneg μ x)) (cdf_nonneg μ x)) hθ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact and_congr hgt0 hlt1

private lemma dOmo_ell_outer_convexOn_and_monotoneOn {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 ≤ θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 1 ≤ θ₁) :
    ConvexOn ℝ (Set.Ici 0)
        (fun z : ℝ ↦ β₁ * ((β * ((α + z) ^ θ - α ^ θ) + α₁) ^ θ₁ - α₁ ^ θ₁)) ∧
      MonotoneOn
        (fun z : ℝ ↦ β₁ * ((β * ((α + z) ^ θ - α ^ θ) + α₁) ^ θ₁ - α₁ ^ θ₁))
        (Set.Ici 0) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  have hθ₁0 : 0 < θ₁ := zero_lt_one.trans_le hθ₁
  let w : ℝ → ℝ := fun z ↦ β * ((α + z) ^ θ - α ^ θ) + α₁
  have hw_nonneg : ∀ z ∈ Set.Ici (0 : ℝ), 0 ≤ w z := fun z (hz : 0 ≤ z) ↦ by
    have hle := Real.rpow_le_rpow hα (le_add_of_nonneg_right hz) hθ0.le
    dsimp only [w]
    linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
  have hw_mono : MonotoneOn w (Set.Ici 0) := fun z₁ (hz₁ : 0 ≤ z₁) z₂ _ hzz ↦ by
    dsimp only [w]
    have hle := Real.rpow_le_rpow (add_nonneg hα hz₁) (add_le_add_right hzz α) hθ0.le
    nlinarith
  have hw_conv : ConvexOn ℝ (Set.Ici 0) w := by
    have hrpow : ConvexOn ℝ (Set.Ici 0) (fun z : ℝ ↦ (α + z) ^ θ) := by
      refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
      have hlin : α + (a • x + b • y) = a • (α + x) + b • (α + y) := by
        simp only [smul_eq_mul]
        calc α + (a * x + b * y) = (a + b) * α + (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (α + x) + b * (α + y) := by ring
      dsimp only
      rw [hlin]
      exact (convexOn_rpow hθ).2 (add_nonneg hα hx) (add_nonneg hα hy) ha hb hab
    exact (((hrpow.sub (concaveOn_const (α ^ θ) (convex_Ici 0))).smul hβ.le).add
      (convexOn_const α₁ (convex_Ici 0)))
  have hp_conv : ConvexOn ℝ (Set.Ici 0) (fun z : ℝ ↦ (w z) ^ θ₁) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hmono := Real.rpow_le_rpow (hw_nonneg _ (convex_Ici 0 hx hy ha hb hab))
      (hw_conv.2 hx hy ha hb hab) hθ₁0.le
    have hconv := (convexOn_rpow hθ₁).2 (hw_nonneg x hx) (hw_nonneg y hy) ha hb hab
    exact hmono.trans hconv
  have hp_mono : MonotoneOn (fun z : ℝ ↦ (w z) ^ θ₁) (Set.Ici 0) := fun z₁ hz₁ z₂ hz₂ hzz ↦
    Real.rpow_le_rpow (hw_nonneg z₁ hz₁) (hw_mono hz₁ hz₂ hzz) hθ₁0.le
  refine ⟨((hp_conv.sub (concaveOn_const (α₁ ^ θ₁) (convex_Ici 0))).smul hβ₁.le).congr
      fun _ _ ↦ rfl,
    fun z₁ hz₁ z₂ hz₂ hzz ↦ ?_⟩
  dsimp only
  nlinarith [hp_mono hz₁ hz₂ hzz]

private lemma convexOn_ellQuantile_cdf_dOmoMeasure_of_isIOR (μ : Measure ℝ)
    [IsIOR μ]
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 ≤ θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 1 ≤ θ₁) :
    ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
      (fun x ↦
        ellQuantile α₁ β₁ θ₁ (cdf (dOmoMeasure μ α β θ hα hβ (zero_lt_one.trans_le hθ)) x)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  set D : Set ℝ := {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
  have hD : Convex ℝ D := Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩
  have hO := convexOn_oddsFun_of_isIOR μ
  obtain ⟨hg_conv, hg_mono⟩ := dOmo_ell_outer_convexOn_and_monotoneOn hα hβ hθ hα₁ hβ₁ hθ₁
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ D := hD hx hy ha hb hab
  dsimp only
  rw [ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos μ hα hβ hθ0 hxy.2,
    ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos μ hα hβ hθ0 hx.2,
    ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos μ hα hβ hθ0 hy.2]
  have h1 := hg_mono (oddsFun_nonneg μ _)
    (add_nonneg (smul_nonneg ha (oddsFun_nonneg μ x)) (smul_nonneg hb (oddsFun_nonneg μ y)))
    (hO.2 hx hy ha hb hab)
  have h2 := hg_conv.2 (oddsFun_nonneg μ x) (oddsFun_nonneg μ y) ha hb hab
  exact h1.trans h2

/-- Convex transform ordering $\nG \le_c \mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$ when
$F \in \mathrm{IOR}$ (with support on `[0, ∞)`) and $\theta, \theta_1 \ge 1$. -/
theorem convexTransformLe_dOmoMeasure_ellMeasure_of_isIOR (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsIOR μ] (h0 : μ (Set.Iio 0) = 0)
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 ≤ θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 1 ≤ θ₁) :
    ConvexTransformLe (dOmoMeasure μ α β θ hα hβ (zero_lt_one.trans_le hθ))
      (ellMeasure α₁ β₁ θ₁) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  have hθ₁0 : 0 < θ₁ := zero_lt_one.trans_le hθ₁
  rw [convexTransformLe_iff_convexOn_comp (fun _ hu ↦ quantile_ellMeasure hα₁ hβ₁ hθ₁0 hu),
    openSupportIoo_def, openCdfDomain_dOmoMeasure_eq μ hα hβ hθ0]
  exact (convexOn_ellQuantile_cdf_dOmoMeasure_of_isIOR μ hα hβ hθ hα₁ hβ₁ hθ₁).subset
    (fun x hx ↦ by
      have hx0 : 0 ≤ x := by
        by_contra hlt
        have hsub : Set.Iic x ⊆ Set.Iio 0 := fun y hy ↦ hy.trans_lt (not_le.mp hlt)
        have hle : cdf μ x ≤ 0 := by
          rw [cdf_eq_real, measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
        exact hx.1.not_ge hle
      exact ⟨hx0, by rw [survivalFun_def]; exact sub_pos.mpr hx.2⟩)
    (openSupportIoo_def μ ▸ convex_openSupportIoo μ)

private lemma dOmo_ell_outer_concaveOn_and_monotoneOn {α β θ α₁ β₁ θ₁ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁0 : 0 < θ₁) (hθ₁1 : θ₁ ≤ 1) :
    ConcaveOn ℝ (Set.Ici 0)
        (fun z : ℝ ↦ β₁ * ((β * ((α + z) ^ θ - α ^ θ) + α₁) ^ θ₁ - α₁ ^ θ₁)) ∧
      MonotoneOn
        (fun z : ℝ ↦ β₁ * ((β * ((α + z) ^ θ - α ^ θ) + α₁) ^ θ₁ - α₁ ^ θ₁))
        (Set.Ici 0) := by
  let w : ℝ → ℝ := fun z ↦ β * ((α + z) ^ θ - α ^ θ) + α₁
  have hw_nonneg : ∀ z ∈ Set.Ici (0 : ℝ), 0 ≤ w z := fun z (hz : 0 ≤ z) ↦ by
    have hle := Real.rpow_le_rpow hα (le_add_of_nonneg_right hz) hθ0.le
    dsimp only [w]
    linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
  have hw_mono : MonotoneOn w (Set.Ici 0) := fun z₁ (hz₁ : 0 ≤ z₁) z₂ _ hzz ↦ by
    dsimp only [w]
    have hle := Real.rpow_le_rpow (add_nonneg hα hz₁) (add_le_add_right hzz α) hθ0.le
    nlinarith
  have hw_conc : ConcaveOn ℝ (Set.Ici 0) w := by
    have hrpow : ConcaveOn ℝ (Set.Ici 0) (fun z : ℝ ↦ (α + z) ^ θ) := by
      refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
      have hlin : α + (a • x + b • y) = a • (α + x) + b • (α + y) := by
        simp only [smul_eq_mul]
        calc α + (a * x + b * y) = (a + b) * α + (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (α + x) + b * (α + y) := by ring
      dsimp only
      rw [hlin]
      exact (Real.concaveOn_rpow hθ0.le hθ1).2 (add_nonneg hα hx) (add_nonneg hα hy) ha hb hab
    exact (((hrpow.sub (convexOn_const (α ^ θ) (convex_Ici 0))).smul hβ.le).add
      (concaveOn_const α₁ (convex_Ici 0)))
  have hp_conc : ConcaveOn ℝ (Set.Ici 0) (fun z : ℝ ↦ (w z) ^ θ₁) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hconc := (Real.concaveOn_rpow hθ₁0.le hθ₁1).2 (hw_nonneg x hx) (hw_nonneg y hy) ha hb hab
    have hmono := Real.rpow_le_rpow (add_nonneg (smul_nonneg ha (hw_nonneg x hx))
      (smul_nonneg hb (hw_nonneg y hy))) (hw_conc.2 hx hy ha hb hab) hθ₁0.le
    exact hconc.trans hmono
  have hp_mono : MonotoneOn (fun z : ℝ ↦ (w z) ^ θ₁) (Set.Ici 0) := fun z₁ hz₁ z₂ hz₂ hzz ↦
    Real.rpow_le_rpow (hw_nonneg z₁ hz₁) (hw_mono hz₁ hz₂ hzz) hθ₁0.le
  refine ⟨((hp_conc.sub (convexOn_const (α₁ ^ θ₁) (convex_Ici 0))).smul hβ₁.le).congr
      fun _ _ ↦ rfl,
    fun z₁ hz₁ z₂ hz₂ hzz ↦ ?_⟩
  dsimp only
  nlinarith [hp_mono hz₁ hz₂ hzz]

private lemma concaveOn_ellQuantile_cdf_dOmoMeasure_of_isDOR (μ : Measure ℝ)
    [IsDOR μ]
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁0 : 0 < θ₁) (hθ₁1 : θ₁ ≤ 1) :
    ConcaveOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
      (fun x ↦ ellQuantile α₁ β₁ θ₁ (cdf (dOmoMeasure μ α β θ hα hβ hθ0) x)) := by
  set D : Set ℝ := {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
  have hD : Convex ℝ D := Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩
  have hO := concaveOn_oddsFun_of_isDOR μ
  obtain ⟨hg_conc, hg_mono⟩ :=
    dOmo_ell_outer_concaveOn_and_monotoneOn hα hβ hθ0 hθ1 hα₁ hβ₁ hθ₁0 hθ₁1
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ D := hD hx hy ha hb hab
  dsimp only
  rw [ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos μ hα hβ hθ0 hxy.2,
    ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos μ hα hβ hθ0 hx.2,
    ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos μ hα hβ hθ0 hy.2]
  have h1 := hg_conc.2 (oddsFun_nonneg μ x) (oddsFun_nonneg μ y) ha hb hab
  have h2 := hg_mono
    (add_nonneg (smul_nonneg ha (oddsFun_nonneg μ x)) (smul_nonneg hb (oddsFun_nonneg μ y)))
    (oddsFun_nonneg μ _) (hO.2 hx hy ha hb hab)
  exact h1.trans h2

private lemma openCdfDomain_subset_posSurvival_of_Iio_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) :
    {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1} ⊆ {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x} := fun x hx ↦ by
  have hx0 : 0 ≤ x := by
    by_contra hlt
    have hsub : Set.Iic x ⊆ Set.Iio 0 := fun y hy ↦ hy.trans_lt (not_le.mp hlt)
    have hle : cdf μ x ≤ 0 := by
      rw [cdf_eq_real, measureReal_def, measure_mono_null hsub h0, ENNReal.toReal_zero]
    exact hx.1.not_ge hle
  exact ⟨hx0, by rw [survivalFun_def]; exact sub_pos.mpr hx.2⟩

private lemma strictMonoOn_cdf_dOmoMeasure (μ : Measure ℝ)
    (hstrict : StrictMonoOn (cdf μ) {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1})
    {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    StrictMonoOn (cdf (dOmoMeasure μ α β θ hα hβ hθ))
      {x : ℝ | 0 < cdf (dOmoMeasure μ α β θ hα hβ hθ) x ∧
        cdf (dOmoMeasure μ α β θ hα hβ hθ) x < 1} := by
  rw [openCdfDomain_dOmoMeasure_eq μ hα hβ hθ]
  intro x hx y hy hxy
  have hSx : 0 < survivalFun μ x := by rw [survivalFun_def]; exact sub_pos.mpr hx.2
  have hSy : 0 < survivalFun μ y := by rw [survivalFun_def]; exact sub_pos.mpr hy.2
  have hFxy : cdf μ x < cdf μ y := hstrict hx hy hxy
  have hOxy : oddsFun μ x < oddsFun μ y := by
    rw [oddsFun_apply, oddsFun_apply, survivalFun_def, survivalFun_def,
      div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
    nlinarith
  have hpow : (α + oddsFun μ x) ^ θ < (α + oddsFun μ y) ^ θ :=
    Real.rpow_lt_rpow (add_nonneg hα (oddsFun_nonneg μ x)) (add_lt_add_right hOxy α) hθ
  have hS_lt : survivalFun (dOmoMeasure μ α β θ hα hβ hθ) y <
      survivalFun (dOmoMeasure μ α β θ hα hβ hθ) x := by
    rw [survivalFun_dOmoMeasure_eq_inv μ α β θ hα hβ hθ hSy,
      survivalFun_dOmoMeasure_eq_inv μ α β θ hα hβ hθ hSx]
    refine inv_strictAnti₀ ?_ (by nlinarith)
    have hle := Real.rpow_le_rpow hα (le_add_of_nonneg_right (oddsFun_nonneg μ x)) hθ.le
    linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
  rw [survivalFun_def, survivalFun_def] at hS_lt
  linarith

private lemma dOmo_ell_bijection_data (μ : Measure ℝ)
    (hcont : Continuous (cdf μ))
    (hstrict : StrictMonoOn (cdf μ) {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1})
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁) :
    let ν := dOmoMeasure μ α β θ hα hβ hθ
    let η := ellMeasure α₁ β₁ θ₁
    let s := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}
    let f : ℝ → ℝ := fun x ↦ ellQuantile α₁ β₁ θ₁ (cdf ν x)
    let g : ℝ → ℝ := fun y ↦ ν.quantile (cdf η y)
    Set.MapsTo f s (Set.Ioi 0) ∧ Set.MapsTo g (Set.Ioi 0) s ∧
      MonotoneOn f s ∧ MonotoneOn g (Set.Ioi 0) ∧
      (∀ y ∈ Set.Ioi (0 : ℝ), f (g y) = y) ∧ (∀ x ∈ s, g (f x) = x) := by
  intro ν η s f g
  have hν_cont : Continuous (cdf ν) := continuous_cdf_dOmoMeasure hcont α β θ hα hβ hθ
  have hν_strict : StrictMonoOn (cdf ν) {x : ℝ | 0 < cdf ν x ∧ cdf ν x < 1} :=
    strictMonoOn_cdf_dOmoMeasure μ hstrict hα hβ hθ
  have hη_cont : Continuous (cdf η) := continuous_cdf_ellMeasure hα₁ hβ₁ hθ₁
  have hη_strict : StrictMonoOn (cdf η) {y : ℝ | 0 < cdf η y ∧ cdf η y < 1} := by
    rw [openCdfDomain_ellMeasure hα₁ hβ₁ hθ₁]
    intro y₁ hy₁ y₂ hy₂ hy
    rw [cdf_ellMeasure_eq hα₁ hβ₁ hθ₁ y₁, cdf_ellMeasure_eq hα₁ hβ₁ hθ₁ y₂]
    exact strictMonoOn_ellCdf hα₁ hβ₁ hθ₁ hy₁.le hy₂.le hy
  have hdom_ν : {x : ℝ | 0 < cdf ν x ∧ cdf ν x < 1} = s :=
    openCdfDomain_dOmoMeasure_eq μ hα hβ hθ
  have hdom_η : {y : ℝ | 0 < cdf η y ∧ cdf η y < 1} = Set.Ioi 0 :=
    openCdfDomain_ellMeasure hα₁ hβ₁ hθ₁
  have hmaps_f : Set.MapsTo f s (Set.Ioi 0) := fun x hx ↦ by
    have hxν : x ∈ {z : ℝ | 0 < cdf ν z ∧ cdf ν z < 1} := hdom_ν.symm ▸ hx
    have hcdf_eq : cdf η (f x) = cdf ν x := by
      dsimp only [f]
      rw [← quantile_ellMeasure hα₁ hβ₁ hθ₁ hxν]
      exact Measure.cdf_quantile η hη_cont hxν.1 hxν.2
    have hmem : f x ∈ {y : ℝ | 0 < cdf η y ∧ cdf η y < 1} := by
      rw [Set.mem_ofPred_eq, hcdf_eq]
      exact hxν
    rwa [hdom_η] at hmem
  have hmaps_g : Set.MapsTo g (Set.Ioi 0) s := fun y hy ↦ by
    have hyη : y ∈ {z : ℝ | 0 < cdf η z ∧ cdf η z < 1} := hdom_η.symm ▸ hy
    have hcdf_eq : cdf ν (g y) = cdf η y := Measure.cdf_quantile ν hν_cont hyη.1 hyη.2
    have hmem : g y ∈ {x : ℝ | 0 < cdf ν x ∧ cdf ν x < 1} := by
      rw [Set.mem_ofPred_eq, hcdf_eq]
      exact hyη
    rwa [hdom_ν] at hmem
  have hmono_f : MonotoneOn f s := fun x₁ hx₁ x₂ hx₂ hxx ↦ by
    have hx₁ν : x₁ ∈ {z : ℝ | 0 < cdf ν z ∧ cdf ν z < 1} := hdom_ν.symm ▸ hx₁
    have hx₂ν : x₂ ∈ {z : ℝ | 0 < cdf ν z ∧ cdf ν z < 1} := hdom_ν.symm ▸ hx₂
    dsimp only [f]
    rw [← quantile_ellMeasure hα₁ hβ₁ hθ₁ hx₁ν, ← quantile_ellMeasure hα₁ hβ₁ hθ₁ hx₂ν]
    exact Measure.monotoneOn_quantile η hx₁ν hx₂ν (monotone_cdf ν hxx)
  have hmono_g : MonotoneOn g (Set.Ioi 0) := fun y₁ hy₁ y₂ hy₂ hyy ↦ by
    have hy₁η : y₁ ∈ {z : ℝ | 0 < cdf η z ∧ cdf η z < 1} := hdom_η.symm ▸ hy₁
    have hy₂η : y₂ ∈ {z : ℝ | 0 < cdf η z ∧ cdf η z < 1} := hdom_η.symm ▸ hy₂
    exact Measure.monotoneOn_quantile ν hy₁η hy₂η (monotone_cdf η hyy)
  have hfg : ∀ y ∈ Set.Ioi (0 : ℝ), f (g y) = y := fun y hy ↦ by
    have hyη : y ∈ {z : ℝ | 0 < cdf η z ∧ cdf η z < 1} := hdom_η.symm ▸ hy
    dsimp only [f, g]
    rw [Measure.cdf_quantile ν hν_cont hyη.1 hyη.2, ← quantile_ellMeasure hα₁ hβ₁ hθ₁ hyη]
    exact Measure.quantile_cdf η hη_strict hyη
  have hgf : ∀ x ∈ s, g (f x) = x := fun x hx ↦ by
    have hxν : x ∈ {z : ℝ | 0 < cdf ν z ∧ cdf ν z < 1} := hdom_ν.symm ▸ hx
    have hcdf_eq : cdf η (f x) = cdf ν x := by
      dsimp only [f]
      rw [← quantile_ellMeasure hα₁ hβ₁ hθ₁ hxν]
      exact Measure.cdf_quantile η hη_cont hxν.1 hxν.2
    dsimp only [g]
    rw [hcdf_eq]
    exact Measure.quantile_cdf ν hν_strict hxν
  exact ⟨hmaps_f, hmaps_g, hmono_f, hmono_g, hfg, hgf⟩

/-- Convex transform ordering $\mathrm{ELL}(\alpha_1, \beta_1, \theta_1) \le_c \nG$ when
$F \in \mathrm{DOR}$ (supported on `[0, ∞)` with continuous strictly increasing CDF on `(0, ∞)`)
and $0 < \theta, \theta_1 \le 1$. -/
theorem convexTransformLe_ellMeasure_dOmoMeasure_of_isDOR (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsDOR μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    (hstrict : StrictMonoOn (cdf μ) {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1})
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁0 : 0 < θ₁) (hθ₁1 : θ₁ ≤ 1) :
    ConvexTransformLe (ellMeasure α₁ β₁ θ₁) (dOmoMeasure μ α β θ hα hβ hθ0) := by
  rw [convexTransformLe_iff, openSupportIoo_def, openCdfDomain_ellMeasure hα₁ hβ₁ hθ₁0]
  set ν := dOmoMeasure μ α β θ hα hβ hθ0
  set η := ellMeasure α₁ β₁ θ₁
  set s := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}
  set f : ℝ → ℝ := fun x ↦ ellQuantile α₁ β₁ θ₁ (cdf ν x)
  set g : ℝ → ℝ := fun y ↦ ν.quantile (cdf η y)
  obtain ⟨hmaps_f, hmaps_g, _, hmono_g, hfg, hgf⟩ :=
    dOmo_ell_bijection_data μ hcont hstrict hα hβ hθ0 hα₁ hβ₁ hθ₁0
  have hs_conv : Convex ℝ s := by simpa only [openSupportIoo_def] using convex_openSupportIoo μ
  have hf_conc : ConcaveOn ℝ s f :=
    (concaveOn_ellQuantile_cdf_dOmoMeasure_of_isDOR μ hα hβ hθ0 hθ1 hα₁ hβ₁ hθ₁0 hθ₁1).subset
      (openCdfDomain_subset_posSurvival_of_Iio_zero h0) hs_conv
  refine ⟨convex_Ioi 0, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hx₁ : g y₁ ∈ s := hmaps_g hy₁
  have hx₂ : g y₂ ∈ s := hmaps_g hy₂
  have hcomb : a • g y₁ + b • g y₂ ∈ s := hs_conv hx₁ hx₂ ha hb hab
  have hf_ineq := hf_conc.2 hx₁ hx₂ ha hb hab
  dsimp only [f, g] at hfg hgf hf_ineq ⊢
  rw [hfg y₁ hy₁, hfg y₂ hy₂] at hf_ineq
  have hg_ineq := hmono_g (convex_Ioi 0 hy₁ hy₂ ha hb hab) (hmaps_f hcomb) hf_ineq
  dsimp only [f, g] at hg_ineq
  rwa [hgf _ hcomb] at hg_ineq

end DomoEllConvexTransformOrder

/-! ### Dispersive order: erratum counterexamples and repaired theorems -/

section DispersiveOrderAndErratum

private lemma not_dispersiveLe_of_quantile_lt {μ₁ μ₂ : Measure ℝ}
    (hμ₁0 : cdf μ₁ 0 = 0) (hμ₂0 : cdf μ₂ 0 = 0)
    (hμ₁_pos : ∀ x : ℝ, 0 < x → 0 < cdf μ₁ x)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlt : μ₂.quantile q < μ₁.quantile q) :
    ¬ DispersiveLe μ₁ μ₂ := fun hdisp ↦
  hlt.not_ge (stochOrderLe_iff_quantile_le.mp
    (stochOrderLe_of_dispersiveLe_of_cdf_zero hdisp hμ₁0 hμ₂0 hμ₁_pos) q hq0 hq1)

private lemma cdf_dOmoMeasure_pos_of_cdf_pos (μ : Measure ℝ)
    {α β θ x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) (hx : 0 < cdf μ x) :
    0 < cdf (dOmoMeasure μ α β θ hα hβ hθ) x := by
  rw [cdf_dOmoMeasure,
    div_pos_iff_of_pos_right (dOmoCdf_denom_pos μ hα hβ hθ x),
    mul_pos_iff_of_pos_left hβ, sub_pos,
    Real.rpow_lt_rpow_iff (mul_nonneg hα (survivalFun_nonneg μ x))
      (add_nonneg (mul_nonneg hα (survivalFun_nonneg μ x)) (cdf_nonneg μ x)) hθ]
  linarith

private lemma strictMonoOn_cdf_stdLogLogisticMeasure :
    StrictMonoOn (cdf stdLogLogisticMeasure)
      {x : ℝ | 0 < cdf stdLogLogisticMeasure x ∧ cdf stdLogLogisticMeasure x < 1} := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := by
    by_contra hle
    have h0 := cdf_stdLogLogisticMeasure_of_nonpos (not_lt.mp hle)
    linarith [hx.1]
  rw [cdf_stdLogLogisticMeasure_of_nonneg hx_pos.le,
    cdf_stdLogLogisticMeasure_of_nonneg (hx_pos.le.trans hxy.le),
    div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Counterexample to the first part of Theorem 5.8 (`thm:disp`, `ModPropOddsREV1_v5.tex`, line
925): on `μ = stdLogLogisticMeasure` (`IsIOR μ`, right density at `0` equal to `1`) with
`α = 10, β = 1, θ = 2, α₁ = 1/100, β₁ = 1, θ₁ = 2`, the printed boundary product
`β * β₁ * θ * θ₁ * 1 * α ^ (θ - 1) * α ^ (θ₁ - 1)` equals `400 ≥ 1`, whereas the true derivative
factor `β * β₁ * θ * θ₁ * 1 * α ^ (θ - 1) * α₁ ^ (θ₁ - 1)` equals `2/5 < 1` and
`DispersiveLe (dOmoMeasure stdLogLogisticMeasure 10 1 2 ...) (ellMeasure (1/100) 1 2)` fails. -/
theorem not_dispersiveLe_dOmoMeasure_ellMeasure_literal_counterexample :
    (1 : ℝ) ≤ 1 * 1 * 2 * 2 * 1 * (10 : ℝ) ^ ((2 : ℝ) - 1) * (10 : ℝ) ^ ((2 : ℝ) - 1) ∧
      1 * 1 * 2 * 2 * 1 * (10 : ℝ) ^ ((2 : ℝ) - 1) * (1 / 100 : ℝ) ^ ((2 : ℝ) - 1) < 1 ∧
      ¬ DispersiveLe
        (dOmoMeasure stdLogLogisticMeasure 10 1 2 (by norm_num) one_pos (by norm_num))
        (ellMeasure (1 / 100) 1 2) := by
  refine ⟨by norm_num, by norm_num, fun hdisp ↦ ?_⟩
  let ν := dOmoMeasure stdLogLogisticMeasure 10 1 2 (by norm_num) one_pos (by norm_num)
  let η := ellMeasure (1 / 100) 1 2
  let _ : IsProbabilityMeasure η :=
    isProbabilityMeasure_ellMeasure (by norm_num) one_pos (by norm_num)
  have hν0 : cdf ν 0 = 0 := by simp [ν, cdf_dOmoMeasure, survivalFun_def]
  have hη0 : cdf η 0 = 0 := cdf_ellMeasure_of_nonpos (by norm_num) one_pos (by norm_num) le_rfl
  have hν_pos : ∀ x : ℝ, 0 < x → 0 < cdf ν x := fun x hx ↦
    cdf_dOmoMeasure_pos_of_cdf_pos stdLogLogisticMeasure (by norm_num) one_pos (by norm_num)
      (by rw [cdf_stdLogLogisticMeasure_of_nonneg hx.le]; exact div_pos hx (by linarith))
  have hν_strict : StrictMonoOn (cdf ν) {x : ℝ | 0 < cdf ν x ∧ cdf ν x < 1} :=
    strictMonoOn_cdf_dOmoMeasure stdLogLogisticMeasure strictMonoOn_cdf_stdLogLogisticMeasure
      (by norm_num) one_pos (by norm_num)
  set x₀ : ℝ := 1 / 1000
  have hx₀_pos : 0 < x₀ := by norm_num [x₀]
  have hx₀_dom : x₀ ∈ {x : ℝ | 0 < cdf ν x ∧ cdf ν x < 1} := by
    refine ⟨hν_pos x₀ hx₀_pos, ?_⟩
    rw [← survivalFun_pos_iff_cdf_lt_one, survivalFun_dOmoMeasure_pos_iff]
    exact survivalFun_stdLogLogisticMeasure_pos x₀
  set q : ℝ := cdf ν x₀
  have hq_ν : ν.quantile q = x₀ := Measure.quantile_cdf ν hν_strict hx₀_dom
  have hq_η : η.quantile q = ellQuantile (1 / 100) 1 2 q :=
    quantile_ellMeasure (by norm_num) one_pos (by norm_num) hx₀_dom
  have hη_eq : η.quantile q =
      ((10 + x₀) ^ (2 : ℝ) - (10 : ℝ) ^ (2 : ℝ) + 1 / 100) ^ (2 : ℝ) - (1 / 100 : ℝ) ^ (2 : ℝ) := by
    rw [hq_η, ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos stdLogLogisticMeasure
      (by norm_num) one_pos (by norm_num) (survivalFun_stdLogLogisticMeasure_pos x₀),
      oddsFun_stdLogLogisticMeasure hx₀_pos.le]
    ring_nf
  have hlt : η.quantile q < ν.quantile q := by
    rw [hq_ν, hη_eq]
    norm_num [x₀]
  exact not_dispersiveLe_of_quantile_lt hν0 hη0 hν_pos hx₀_dom.1 hx₀_dom.2 hlt hdisp

/-- Counterexample to the second part of Theorem 5.8 (`thm:disp`, `ModPropOddsREV1_v5.tex`, line
925): on `μ = stdLogLogisticMeasure` (`IsDOR μ`, right density at `0` equal to `1`) with
`α = 10, β = 1, θ = 1/2, α₁ = 1/10000, β₁ = 1, θ₁ = 1/2`, the printed boundary product
`β * β₁ * θ * θ₁ * 1 * α ^ (θ - 1) * α ^ (θ₁ - 1)` equals `1/40 ≤ 1`, whereas the true derivative
factor `β * β₁ * θ * θ₁ * 1 * α ^ (θ - 1) * α₁ ^ (θ₁ - 1)` exceeds `1` and
`DispersiveLe (ellMeasure (1/10000) 1 (1/2)) (dOmoMeasure stdLogLogisticMeasure 10 1 (1/2) ...)`
fails. -/
theorem not_dispersiveLe_ellMeasure_dOmoMeasure_literal_counterexample :
    1 * 1 * (1 / 2 : ℝ) * (1 / 2) * 1 * (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) *
        (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) ≤ 1 ∧
      1 < 1 * 1 * (1 / 2 : ℝ) * (1 / 2) * 1 * (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) *
        (1 / 10000 : ℝ) ^ ((1 / 2 : ℝ) - 1) ∧
      ¬ DispersiveLe
        (ellMeasure (1 / 10000) 1 (1 / 2))
        (dOmoMeasure stdLogLogisticMeasure 10 1 (1 / 2) (by norm_num) one_pos (by norm_num)) := by
  refine ⟨?_, ?_, fun hdisp ↦ ?_⟩
  · have h1 :
        (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (10 : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    calc 1 * 1 * (1 / 2 : ℝ) * (1 / 2) * 1 * (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) *
          (10 : ℝ) ^ ((1 / 2 : ℝ) - 1)
        = (1 / 4 : ℝ) * ((10 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (10 : ℝ) ^ ((1 / 2 : ℝ) - 1)) := by ring
      _ = (1 / 4 : ℝ) * (10 : ℝ) ^ (-1 : ℝ) := by rw [h1]
      _ ≤ 1 := by norm_num
  · have h2 : (1 / 10000 : ℝ) ^ ((1 / 2 : ℝ) - 1) = 100 := by
      rw [show (1 / 10000 : ℝ) = ((100 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num,
        Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2]
    have hpos : 0 < (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hgt : (1 : ℝ) < (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) * 25 := by
      have hrt : (10 : ℝ) ^ (1 / 2 : ℝ) < 25 := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hmul := mul_lt_mul_of_pos_left hrt hpos
      have hprod : (10 : ℝ) ^ ((1 / 2 : ℝ) - 1) * (10 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      linarith
    linarith
  · let η := ellMeasure (1 / 10000) 1 (1 / 2)
    let ν := dOmoMeasure stdLogLogisticMeasure 10 1 (1 / 2) (by norm_num) one_pos (by norm_num)
    let _ : IsProbabilityMeasure η :=
      isProbabilityMeasure_ellMeasure (by norm_num) one_pos (by norm_num)
    have hη0 : cdf η 0 = 0 :=
      cdf_ellMeasure_of_nonpos (by norm_num) one_pos (by norm_num) le_rfl
    have hν0 : cdf ν 0 = 0 := by simp [ν, cdf_dOmoMeasure, survivalFun_def]
    have hη_pos : ∀ x : ℝ, 0 < x → 0 < cdf η x := fun x hx ↦ by
      have hlt := @strictMonoOn_ellCdf (1 / 10000) 1 (1 / 2) (by norm_num) one_pos
        (by norm_num) 0 le_rfl x hx.le hx
      rw [ellCdf_zero _ _ _ (by norm_num) (by norm_num),
        ← cdf_ellMeasure_eq (by norm_num) one_pos (by norm_num) x] at hlt
      exact hlt
    have hν_strict : StrictMonoOn (cdf ν) {x : ℝ | 0 < cdf ν x ∧ cdf ν x < 1} :=
      strictMonoOn_cdf_dOmoMeasure stdLogLogisticMeasure strictMonoOn_cdf_stdLogLogisticMeasure
        (by norm_num) one_pos (by norm_num)
    set x₀ : ℝ := 489 / 10000
    have hx₀_pos : 0 < x₀ := by norm_num [x₀]
    have hx₀_dom : x₀ ∈ {x : ℝ | 0 < cdf ν x ∧ cdf ν x < 1} := by
      refine ⟨cdf_dOmoMeasure_pos_of_cdf_pos stdLogLogisticMeasure (by norm_num) one_pos
        (by norm_num) (by rw [cdf_stdLogLogisticMeasure_of_nonneg hx₀_pos.le]; norm_num [x₀]), ?_⟩
      rw [← survivalFun_pos_iff_cdf_lt_one, survivalFun_dOmoMeasure_pos_iff]
      exact survivalFun_stdLogLogisticMeasure_pos x₀
    set q : ℝ := cdf ν x₀
    have hq_ν : ν.quantile q = x₀ := Measure.quantile_cdf ν hν_strict hx₀_dom
    have hq_η : η.quantile q = ellQuantile (1 / 10000) 1 (1 / 2) q :=
      quantile_ellMeasure (by norm_num) one_pos (by norm_num) hx₀_dom
    have hη_eq : η.quantile q =
        ((10 + x₀) ^ (1 / 2 : ℝ) - (10 : ℝ) ^ (1 / 2 : ℝ) + 1 / 10000) ^ (1 / 2 : ℝ) -
          (1 / 10000 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hq_η, ellQuantile_comp_cdf_dOmoMeasure_of_survivalFun_pos stdLogLogisticMeasure
        (by norm_num) one_pos (by norm_num) (survivalFun_stdLogLogisticMeasure_pos x₀),
        oddsFun_stdLogLogisticMeasure hx₀_pos.le]
      ring_nf
    have h10x : (10 + x₀) ^ (1 / 2 : ℝ) = 317 / 100 := by
      rw [show 10 + x₀ = (317 / 100 : ℝ) ^ (2 : ℝ) by norm_num [x₀],
        ← Real.rpow_mul (by positivity)]
      norm_num
    have h10 : (10 : ℝ) ^ (1 / 2 : ℝ) < 3163 / 1000 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h10000 : (1 / 10000 : ℝ) ^ (1 / 2 : ℝ) = 1 / 100 := by
      rw [show (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hbig : 8 / 100 <
        ((10 + x₀) ^ (1 / 2 : ℝ) - (10 : ℝ) ^ (1 / 2 : ℝ) + 1 / 10000) ^ (1 / 2 : ℝ) := by
      have h8 : (8 / 100 : ℝ) = (64 / 10000 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (64 / 10000 : ℝ) = (8 / 100 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h8]
      exact Real.rpow_lt_rpow (by positivity) (by linarith) (by norm_num)
    have hlt : ν.quantile q < η.quantile q := by
      rw [hq_ν, hη_eq, h10000]
      linarith [show x₀ < 7 / 100 by norm_num [x₀]]
    exact not_dispersiveLe_of_quantile_lt hη0 hν0 hη_pos hx₀_dom.1 hx₀_dom.2 hlt hdisp

private lemma hasDerivAt_dOmo_cdf_link {α β θ : ℝ} (hα : 0 < α) :
    HasDerivAt
      (fun u : ℝ ↦ (β * ((α * (1 - u) + u) ^ θ - (α * (1 - u)) ^ θ)) /
        ((1 - u) ^ θ + β * ((α * (1 - u) + u) ^ θ - (α * (1 - u)) ^ θ)))
      (β * θ * α ^ (θ - 1)) 0 := by
  have h1u : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hu1 : HasDerivAt (fun u : ℝ ↦ α * (1 - u) + u) (1 - α) 0 :=
    ((h1u.const_mul α).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  have hu1_0 : α * (1 - (0 : ℝ)) + 0 = α := by ring
  have hdu1 : HasDerivAt (fun u : ℝ ↦ (α * (1 - u) + u) ^ θ)
      (θ * α ^ (θ - 1) * (1 - α)) 0 := by
    have hd := hu1.rpow_const (p := θ) (Or.inl (by rw [hu1_0]; exact hα.ne'))
    rw [hu1_0] at hd
    exact hd.congr_deriv (by ring)
  have hu2 : HasDerivAt (fun u : ℝ ↦ α * (1 - u)) (-α) 0 :=
    (h1u.const_mul α).congr_deriv (by ring)
  have hu2_0 : α * (1 - (0 : ℝ)) = α := by ring
  have hdu2 : HasDerivAt (fun u : ℝ ↦ (α * (1 - u)) ^ θ)
      (θ * α ^ (θ - 1) * (-α)) 0 := by
    have hd := hu2.rpow_const (p := θ) (Or.inl (by rw [hu2_0]; exact hα.ne'))
    rw [hu2_0] at hd
    exact hd.congr_deriv (by ring)
  have hdN := (hdu1.sub hdu2).const_mul β
  have hdS : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ θ) (-θ) 0 := by
    simpa using h1u.rpow_const (p := θ) (Or.inl (by norm_num : 1 - (0 : ℝ) ≠ 0))
  have hden0 : (1 - (0 : ℝ)) ^ θ +
      β * ((α * (1 - (0 : ℝ)) + 0) ^ θ - (α * (1 - (0 : ℝ))) ^ θ) = 1 := by simp
  have hdiv := hdN.div (hdS.add hdN)
    (by dsimp only [Pi.add_apply, Pi.sub_apply]; rw [hden0]; exact one_ne_zero)
  refine hdiv.congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.sub_apply]
  have hN0 : β * ((α * (1 - (0 : ℝ)) + 0) ^ θ - (α * (1 - (0 : ℝ))) ^ θ) = 0 := by simp
  rw [hden0, hN0]
  ring

private lemma hasDerivAt_ellQuantile_zero {α₁ β₁ θ₁ : ℝ} (hα₁ : 0 < α₁) :
    HasDerivAt (ellQuantile α₁ β₁ θ₁) (β₁ * θ₁ * α₁ ^ (θ₁ - 1)) 0 := by
  have h1v : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hinv : HasDerivAt (fun v : ℝ ↦ (1 - v)⁻¹) 1 0 :=
    (h1v.inv (by norm_num : 1 - (0 : ℝ) ≠ 0)).congr_deriv (by norm_num)
  have hbase : HasDerivAt (fun v : ℝ ↦ 1 / (1 - v) + α₁ - 1) 1 0 := by
    simpa [one_div, sub_eq_add_neg, add_assoc] using hinv.add_const (α₁ - 1)
  have hbase0 : 1 / (1 - (0 : ℝ)) + α₁ - 1 = α₁ := by norm_num
  have hrpow : HasDerivAt (fun v : ℝ ↦ (1 / (1 - v) + α₁ - 1) ^ θ₁)
      (θ₁ * α₁ ^ (θ₁ - 1)) 0 := by
    have hd := hbase.rpow_const (p := θ₁) (Or.inl (by rw [hbase0]; exact hα₁.ne'))
    rw [hbase0] at hd
    simpa using hd
  refine ((hrpow.sub_const (α₁ ^ θ₁)).const_mul β₁).congr_deriv ?_
  ring

private lemma hasDerivWithinAt_ellQuantile_cdf_dOmoMeasure_sub_id (μ : Measure ℝ)
    (hcdf0 : cdf μ 0 = 0)
    {α β θ α₁ β₁ θ₁ f0 : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 < α₁)
    (hdf0 : HasDerivWithinAt (cdf μ) f0 (Set.Ici 0) 0) :
    HasDerivWithinAt
      (fun x : ℝ ↦ ellQuantile α₁ β₁ θ₁ (cdf (dOmoMeasure μ α β θ hα.le hβ hθ) x) - x)
      (β * β₁ * θ * θ₁ * f0 * α ^ (θ - 1) * α₁ ^ (θ₁ - 1) - 1) (Set.Ici 0) 0 := by
  let R : ℝ → ℝ := fun u ↦
    (β * ((α * (1 - u) + u) ^ θ - (α * (1 - u)) ^ θ)) /
      ((1 - u) ^ θ + β * ((α * (1 - u) + u) ^ θ - (α * (1 - u)) ^ θ))
  have hcν_eq : (cdf (dOmoMeasure μ α β θ hα.le hβ hθ) : ℝ → ℝ) = R ∘ cdf μ := by
    ext x
    simp only [Function.comp_apply, R, cdf_dOmoMeasure, survivalFun_def]
  have hdR : HasDerivWithinAt R (β * θ * α ^ (θ - 1)) (cdf μ '' Set.Ici 0) (cdf μ 0) := by
    rw [hcdf0]
    exact (hasDerivAt_dOmo_cdf_link hα).hasDerivWithinAt
  have hd_cν : HasDerivWithinAt (cdf (dOmoMeasure μ α β θ hα.le hβ hθ))
      ((β * θ * α ^ (θ - 1)) * f0) (Set.Ici 0) 0 := by
    rw [hcν_eq]
    exact hdR.comp 0 hdf0 (Set.mapsTo_image (cdf μ) (Set.Ici 0))
  have hcν0 : cdf (dOmoMeasure μ α β θ hα.le hβ hθ) 0 = 0 := by
    simp [cdf_dOmoMeasure, survivalFun_def, hcdf0]
  have hdQ : HasDerivWithinAt (ellQuantile α₁ β₁ θ₁) (β₁ * θ₁ * α₁ ^ (θ₁ - 1))
      (cdf (dOmoMeasure μ α β θ hα.le hβ hθ) '' Set.Ici 0)
      (cdf (dOmoMeasure μ α β θ hα.le hβ hθ) 0) := by
    rw [hcν0]
    exact (hasDerivAt_ellQuantile_zero hα₁).hasDerivWithinAt
  have hd_comp : HasDerivWithinAt
      (fun x : ℝ ↦ ellQuantile α₁ β₁ θ₁ (cdf (dOmoMeasure μ α β θ hα.le hβ hθ) x))
      ((β₁ * θ₁ * α₁ ^ (θ₁ - 1)) * ((β * θ * α ^ (θ - 1)) * f0)) (Set.Ici 0) 0 :=
    hdQ.comp 0 hd_cν (Set.mapsTo_image _ (Set.Ici 0))
  refine (hd_comp.sub (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0))).congr_deriv ?_
  ring

/-- Repaired Theorem 5.8 (`thm:disp`, Part 1): if $F \in \mathrm{IOR}$ is continuous with support on
`[0, ∞)` and right derivative $f_0$ at $0$, $\theta, \theta_1 \ge 1$, $\alpha, \alpha_1 > 0$, and
$\beta\beta_1\theta\theta_1 f_0 \alpha^{\theta - 1} \alpha_1^{\theta_1 - 1} \ge 1$, then
$\nG \le_{disp} \mathrm{ELL}(\alpha_1, \beta_1, \theta_1)$. -/
theorem dispersiveLe_dOmoMeasure_ellMeasure_of_isIOR (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsIOR μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    {α β θ α₁ β₁ θ₁ f0 : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 1 ≤ θ)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hθ₁ : 1 ≤ θ₁)
    (hdf0 : HasDerivWithinAt (cdf μ) f0 (Set.Ici 0) 0)
    (hcond : 1 ≤ β * β₁ * θ * θ₁ * f0 * α ^ (θ - 1) * α₁ ^ (θ₁ - 1)) :
    DispersiveLe (dOmoMeasure μ α β θ hα.le hβ (zero_lt_one.trans_le hθ))
      (ellMeasure α₁ β₁ θ₁) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  have hθ₁0 : 0 < θ₁ := zero_lt_one.trans_le hθ₁
  have hnoatom : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0
  set ν := dOmoMeasure μ α β θ hα.le hβ hθ0
  set η := ellMeasure α₁ β₁ θ₁
  set D : Set ℝ := {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
  set Φ : ℝ → ℝ := fun x ↦ ellQuantile α₁ β₁ θ₁ (cdf ν x) - x
  have hΦ_conv : ConvexOn ℝ D Φ :=
    (convexOn_ellQuantile_cdf_dOmoMeasure_of_isIOR μ hα.le hβ hθ hα₁.le hβ₁ hθ₁).sub
      (concaveOn_id (Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
        ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩))
  have h0_mem : (0 : ℝ) ∈ D := ⟨le_rfl, by rw [survivalFun_def, hcdf0]; norm_num⟩
  have hdΦ := hasDerivWithinAt_ellQuantile_cdf_dOmoMeasure_sub_id (β₁ := β₁) (θ₁ := θ₁)
    μ hcdf0 hα hβ hθ0 hα₁ hdf0
  have hΦ_mono : MonotoneOn Φ D :=
    monotoneOn_of_convexOn_hasDerivWithinAt_zero hΦ_conv h0_mem (fun _ hx ↦ hx.1)
      hdΦ (sub_nonneg.mpr hcond)
  refine dispersiveLe_of_monotoneOn_comp_sub
    (continuous_cdf_dOmoMeasure hcont α β θ hα.le hβ hθ0) ?_
  rw [openSupportIoo_def, openCdfDomain_dOmoMeasure_eq μ hα.le hβ hθ0]
  intro x hx y hy hxy
  have hxν : x ∈ {z : ℝ | 0 < cdf ν z ∧ cdf ν z < 1} :=
    (openCdfDomain_dOmoMeasure_eq μ hα.le hβ hθ0).symm ▸ hx
  have hyν : y ∈ {z : ℝ | 0 < cdf ν z ∧ cdf ν z < 1} :=
    (openCdfDomain_dOmoMeasure_eq μ hα.le hβ hθ0).symm ▸ hy
  dsimp only
  rw [quantile_ellMeasure hα₁.le hβ₁ hθ₁0 hxν, quantile_ellMeasure hα₁.le hβ₁ hθ₁0 hyν]
  exact hΦ_mono (openCdfDomain_subset_posSurvival_of_Iio_zero h0 hx)
    (openCdfDomain_subset_posSurvival_of_Iio_zero h0 hy) hxy

/-- Repaired Theorem 5.8 (`thm:disp`, Part 2): if $F \in \mathrm{DOR}$ is continuous with support on
`[0, ∞)`, strictly increasing CDF on `(0, ∞)`, and right derivative $f_0$ at $0$,
$0 < \theta, \theta_1 \le 1$, $\alpha, \alpha_1 > 0$, and
$\beta\beta_1\theta\theta_1 f_0 \alpha^{\theta - 1} \alpha_1^{\theta_1 - 1} \le 1$, then
$\mathrm{ELL}(\alpha_1, \beta_1, \theta_1) \le_{disp} \nG$. -/
theorem dispersiveLe_ellMeasure_dOmoMeasure_of_isDOR (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsDOR μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    (hstrict : StrictMonoOn (cdf μ) {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1})
    {α β θ α₁ β₁ θ₁ f0 : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hθ₁0 : 0 < θ₁) (hθ₁1 : θ₁ ≤ 1)
    (hdf0 : HasDerivWithinAt (cdf μ) f0 (Set.Ici 0) 0)
    (hcond : β * β₁ * θ * θ₁ * f0 * α ^ (θ - 1) * α₁ ^ (θ₁ - 1) ≤ 1) :
    DispersiveLe (ellMeasure α₁ β₁ θ₁)
      (dOmoMeasure μ α β θ hα.le hβ hθ0) := by
  have hnoatom : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0
  set ν := dOmoMeasure μ α β θ hα.le hβ hθ0
  set η := ellMeasure α₁ β₁ θ₁
  set s := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1}
  set D : Set ℝ := {x : ℝ | 0 ≤ x ∧ 0 < survivalFun μ x}
  set f : ℝ → ℝ := fun x ↦ ellQuantile α₁ β₁ θ₁ (cdf ν x)
  set g : ℝ → ℝ := fun y ↦ ν.quantile (cdf η y)
  set Φ : ℝ → ℝ := fun x ↦ f x - x
  have hΦ_conc : ConcaveOn ℝ D Φ :=
    (concaveOn_ellQuantile_cdf_dOmoMeasure_of_isDOR μ hα.le hβ hθ0 hθ1 hα₁.le hβ₁ hθ₁0 hθ₁1).sub
      (convexOn_id (Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
        ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩))
  have h0_mem : (0 : ℝ) ∈ D := ⟨le_rfl, by rw [survivalFun_def, hcdf0]; norm_num⟩
  have hdΦ := hasDerivWithinAt_ellQuantile_cdf_dOmoMeasure_sub_id (β₁ := β₁) (θ₁ := θ₁)
    μ hcdf0 hα hβ hθ0 hα₁ hdf0
  have hΦ_anti : AntitoneOn Φ D :=
    antitoneOn_of_concaveOn_hasDerivWithinAt_zero hΦ_conc h0_mem (fun _ hx ↦ hx.1)
      hdΦ (sub_nonpos.mpr hcond)
  obtain ⟨_, hmaps_g, _, hmono_g, hfg, _⟩ :=
    dOmo_ell_bijection_data μ hcont hstrict hα.le hβ hθ0 hα₁.le hβ₁ hθ₁0
  have hs_sub := openCdfDomain_subset_posSurvival_of_Iio_zero h0
  refine dispersiveLe_of_monotoneOn_comp_sub (continuous_cdf_ellMeasure hα₁.le hβ₁ hθ₁0) ?_
  rw [openSupportIoo_def, openCdfDomain_ellMeasure hα₁.le hβ₁ hθ₁0]
  intro y₁ hy₁ y₂ hy₂ hyy
  have hstep := hΦ_anti (hs_sub (hmaps_g hy₁)) (hs_sub (hmaps_g hy₂)) (hmono_g hy₁ hy₂ hyy)
  dsimp only [Φ, f, g] at hfg hstep ⊢
  rw [hfg y₁ hy₁, hfg y₂ hy₂] at hstep
  linarith

end DispersiveOrderAndErratum

/-! ### Usual stochastic order corollaries and concrete witnesses -/

section DispersiveToStochOrderAndWitnesses

/-- Remark 5.9 (`remark` at line 930, Part 1): if `DispersiveLe (dOmoMeasure μ α β θ)
(ellMeasure α₁ β₁ θ₁)` holds for a probability measure `μ` with `cdf μ 0 = 0` and
`0 < cdf μ x` on `(0, ∞)`, then `StochOrderLe (dOmoMeasure μ α β θ) (ellMeasure α₁ β₁ θ₁)`
follows by Shaked--Shanthikumar Theorem 3.B.13(a). -/
theorem stochOrderLe_dOmoMeasure_ellMeasure_of_dispersiveLe (μ : Measure ℝ)
    (hcdf0 : cdf μ 0 = 0)
    (hpos : ∀ x : ℝ, 0 < x → 0 < cdf μ x)
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hdisp : DispersiveLe (dOmoMeasure μ α β θ hα hβ hθ) (ellMeasure α₁ β₁ θ₁)) :
    StochOrderLe (dOmoMeasure μ α β θ hα hβ hθ) (ellMeasure α₁ β₁ θ₁) := by
  let _ := isProbabilityMeasure_ellMeasure hα₁ hβ₁ hθ₁
  have hν0 : cdf (dOmoMeasure μ α β θ hα hβ hθ) 0 = 0 := by
    simp [cdf_dOmoMeasure, survivalFun_def, hcdf0]
  have hη0 : cdf (ellMeasure α₁ β₁ θ₁) 0 = 0 :=
    cdf_ellMeasure_of_nonpos hα₁ hβ₁ hθ₁ le_rfl
  exact stochOrderLe_of_dispersiveLe_of_cdf_zero hdisp hν0 hη0
    fun x hx ↦ cdf_dOmoMeasure_pos_of_cdf_pos μ hα hβ hθ (hpos x hx)

/-- Remark 5.9 (`remark` at line 930, Part 2): if `DispersiveLe (ellMeasure α₁ β₁ θ₁)
(dOmoMeasure μ α β θ)` holds for a probability measure `μ` with `cdf μ 0 = 0`, then
`StochOrderLe (ellMeasure α₁ β₁ θ₁) (dOmoMeasure μ α β θ)` follows by Shaked--Shanthikumar
Theorem 3.B.13(a). -/
theorem stochOrderLe_ellMeasure_dOmoMeasure_of_dispersiveLe (μ : Measure ℝ)
    (hcdf0 : cdf μ 0 = 0)
    {α β θ α₁ β₁ θ₁ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hθ₁ : 0 < θ₁)
    (hdisp : DispersiveLe (ellMeasure α₁ β₁ θ₁) (dOmoMeasure μ α β θ hα hβ hθ)) :
    StochOrderLe (ellMeasure α₁ β₁ θ₁) (dOmoMeasure μ α β θ hα hβ hθ) := by
  let _ := isProbabilityMeasure_ellMeasure hα₁ hβ₁ hθ₁
  have hη0 : cdf (ellMeasure α₁ β₁ θ₁) 0 = 0 :=
    cdf_ellMeasure_of_nonpos hα₁ hβ₁ hθ₁ le_rfl
  have hν0 : cdf (dOmoMeasure μ α β θ hα hβ hθ) 0 = 0 := by
    simp [cdf_dOmoMeasure, survivalFun_def, hcdf0]
  have hη_pos : ∀ x : ℝ, 0 < x → 0 < cdf (ellMeasure α₁ β₁ θ₁) x := fun x hx ↦ by
    have hlt := strictMonoOn_ellCdf hα₁ hβ₁ hθ₁ le_rfl hx.le hx
    rw [ellCdf_zero _ _ _ hα₁ hθ₁, ← cdf_ellMeasure_eq hα₁ hβ₁ hθ₁ x] at hlt
    exact hlt
  exact stochOrderLe_of_dispersiveLe_of_cdf_zero hdisp hη0 hν0 hη_pos

private lemma hasDerivWithinAt_cdf_stdLogLogisticMeasure_zero :
    HasDerivWithinAt (cdf stdLogLogisticMeasure) 1 (Set.Ici 0) 0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x / (x + 1)) 1 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).fun_div ((hasDerivAt_id (0 : ℝ)).add_const 1)
      (by norm_num : (0 : ℝ) + 1 ≠ 0)
    simpa using h1
  refine hd.hasDerivWithinAt.congr (fun x (hx : 0 ≤ x) ↦ ?_) ?_
  · exact cdf_stdLogLogisticMeasure_of_nonneg hx
  · exact cdf_stdLogLogisticMeasure_of_nonneg le_rfl

/-- Intended-domain non-vacuity witnesses on `stdLogLogisticMeasure` for both the IOR regime
(`α = 1, β = 1, θ = 2, α₁ = 1, β₁ = 1, θ₁ = 2`) and the DOR regime
(`α = 1, β = 1, θ = 1/2, α₁ = 1, β₁ = 1, θ₁ = 1/2`), establishing `ConvexTransformLe`,
`DispersiveLe`, and `StochOrderLe` simultaneously. -/
theorem convexDispersiveOrders_nonvacuous_witnesses :
    (ConvexTransformLe
        (dOmoMeasure stdLogLogisticMeasure 1 1 2 zero_le_one one_pos (by norm_num))
        (ellMeasure 1 1 2) ∧
      DispersiveLe
        (dOmoMeasure stdLogLogisticMeasure 1 1 2 zero_le_one one_pos (by norm_num))
        (ellMeasure 1 1 2) ∧
      StochOrderLe
        (dOmoMeasure stdLogLogisticMeasure 1 1 2 zero_le_one one_pos (by norm_num))
        (ellMeasure 1 1 2)) ∧
    (ConvexTransformLe
        (ellMeasure 1 1 (1 / 2))
        (dOmoMeasure stdLogLogisticMeasure 1 1 (1 / 2) zero_le_one one_pos (by norm_num)) ∧
      DispersiveLe
        (ellMeasure 1 1 (1 / 2))
        (dOmoMeasure stdLogLogisticMeasure 1 1 (1 / 2) zero_le_one one_pos (by norm_num)) ∧
      StochOrderLe
        (ellMeasure 1 1 (1 / 2))
        (dOmoMeasure stdLogLogisticMeasure 1 1 (1 / 2) zero_le_one one_pos (by norm_num))) := by
  have h0 : stdLogLogisticMeasure (Set.Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self
      (TauCeti.Probability.logLogisticMeasure_Iic_zero 1 1)
  have hcont : Continuous (cdf stdLogLogisticMeasure) := by
    rw [← ellMeasure_zero_one_one_eq_stdLogLogisticMeasure]
    exact continuous_cdf_ellMeasure le_rfl one_pos one_pos
  have hcdf0 : cdf stdLogLogisticMeasure 0 = 0 := cdf_stdLogLogisticMeasure_of_nonpos le_rfl
  have hpos : ∀ x : ℝ, 0 < x → 0 < cdf stdLogLogisticMeasure x := fun x hx ↦ by
    rw [cdf_stdLogLogisticMeasure_of_nonneg hx.le]
    exact div_pos hx (by linarith)
  have hstrict := strictMonoOn_cdf_stdLogLogisticMeasure
  have hior : IsIOR stdLogLogisticMeasure := isIOR_logLogisticMeasure one_pos le_rfl
  have hdor : IsDOR stdLogLogisticMeasure := isDOR_logLogisticMeasure one_pos one_pos le_rfl
  have hdf0 := hasDerivWithinAt_cdf_stdLogLogisticMeasure_zero
  have hdisp1 := dispersiveLe_dOmoMeasure_ellMeasure_of_isIOR stdLogLogisticMeasure h0 hcont
    one_pos one_pos (by norm_num : (1 : ℝ) ≤ 2)
    one_pos one_pos (by norm_num : (1 : ℝ) ≤ 2) hdf0 (by norm_num)
  have hdisp2 := dispersiveLe_ellMeasure_dOmoMeasure_of_isDOR stdLogLogisticMeasure h0 hcont hstrict
    one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hdf0 (by norm_num)
  exact ⟨⟨convexTransformLe_dOmoMeasure_ellMeasure_of_isIOR stdLogLogisticMeasure h0
      zero_le_one one_pos (by norm_num) zero_le_one one_pos (by norm_num),
      hdisp1,
      stochOrderLe_dOmoMeasure_ellMeasure_of_dispersiveLe stdLogLogisticMeasure hcdf0 hpos
        zero_le_one one_pos (by norm_num) zero_le_one one_pos (by norm_num) hdisp1⟩,
    ⟨convexTransformLe_ellMeasure_dOmoMeasure_of_isDOR stdLogLogisticMeasure h0 hcont hstrict
      zero_le_one one_pos (by norm_num) (by norm_num)
      zero_le_one one_pos (by norm_num) (by norm_num),
      hdisp2,
      stochOrderLe_ellMeasure_dOmoMeasure_of_dispersiveLe stdLogLogisticMeasure hcdf0
        zero_le_one one_pos (by norm_num) zero_le_one one_pos (by norm_num) hdisp2⟩⟩

end DispersiveToStochOrderAndWitnesses

end Papers.arxiv_2411_03828
