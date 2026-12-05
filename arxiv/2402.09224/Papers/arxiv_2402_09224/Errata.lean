module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Petraszczuk, "Prescribing
   singularities of weak solutions of a nonlinear elliptic system in the plane",
   arXiv:2402.09224, https://arxiv.org/abs/2402.09224, DOI:
   https://doi.org/10.1007/s00209-025-03851-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09224.PrescribedSingularities

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexamples for the Unsigned Weak Formulation

In `arXiv:2402.09224`, the classical elliptic system `Δ u = F(u, ∇ u)` is written in weak form
without the minus sign from Green's first identity,
`∫_{B_r} ∇ u · ∇ φ dx = ∫_{B_r} F(u, ∇ u) φ dx`, both for `u` (`\label{weak equation for our u}`,
Lemma 3.2) and for the finite-pole approximations `u^N` (`\label{helper 1}`). Integrating by parts
against a smooth compactly supported test function `φ` supported away from the singularities
actually yields `∫_{B_r} Du(∇ φ) dx = -∫_{B_r} φ • F(u, Du)`.

We exhibit explicit nonnegative smooth bump functions `φ` refuting the unsigned equation in all
three settings of the paper:
1. Frehse's 1973 map `frehseMap` on `B(0, e⁻¹)`,
2. the finite-pole approximation `prescribedSingularityApprox (fun _ ↦ 1) (fun _ ↦ 0) 1` on
   `B(0, 1 / 4)`, and
3. an infinite-pole geometric-weight solution `prescribedSingularitySol (fun i ↦ (1 / 2) ^ i) p`
   with `a 0 = 1`, `p 0 = 0`, and injective poles `p` in a compact subset of `B(0, 1 / 4)`
   satisfying every hypothesis of Lemma 3.1 and Lemma 3.2.

## Main declarations

* `Papers.«arxiv-2402.09224».unsigned_weak_equation_frehseMap_counterexample`
* `Papers.«arxiv-2402.09224».unsigned_weak_equation_approx_counterexample`
* `Papers.«arxiv-2402.09224».unsigned_weak_equation_sol_counterexample`

## Source correspondence

* `\label{weak equation for our u}` (`main.tex`, line 287):
  `Papers.«arxiv-2402.09224».unsigned_weak_equation_sol_counterexample` and
  `Papers.«arxiv-2402.09224».unsigned_weak_equation_frehseMap_counterexample`.
* `\label{helper 1}` (`main.tex`, line 360):
  `Papers.«arxiv-2402.09224».unsigned_weak_equation_approx_counterexample`.

## Formalization notes

* Missing integration-by-parts sign in Equation (3.10) (`main.tex`, line 287)
  and Equation (3.11) (`main.tex`, line 360), arising from line 349 of `main.tex`.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Gradient Topology

namespace Papers.arxiv_2402_09224

private lemma one_fourth_lt_exp_neg_one : (1 / 4 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
  exact Real.exp_one_lt_three.trans (by norm_num)

private def bumpCenter : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (Real.exp (-Real.exp (9 * Real.pi / 4)))

private lemma norm_bumpCenter : ‖bumpCenter‖ = Real.exp (-Real.exp (9 * Real.pi / 4)) := by
  rw [bumpCenter, EuclideanSpace.single, PiLp.norm_single,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma norm_bumpCenter_pos : 0 < ‖bumpCenter‖ := by
  rw [norm_bumpCenter]; exact Real.exp_pos _

private lemma norm_bumpCenter_lt_one_eighth : ‖bumpCenter‖ < 1 / 8 := by
  have he1 : 7 < Real.exp (9 * Real.pi / 4) := by
    linarith [Real.add_one_lt_exp (by positivity : 9 * Real.pi / 4 ≠ 0), Real.pi_gt_three]
  have he2 : 8 < Real.exp (Real.exp (9 * Real.pi / 4)) := by
    linarith [Real.add_one_lt_exp (by positivity : Real.exp (9 * Real.pi / 4) ≠ 0)]
  rw [norm_bumpCenter, Real.exp_neg]
  exact (inv_strictAnti₀ (by norm_num) he2).trans_eq (by norm_num)

private lemma frehseMap_bumpCenter_sum_pos :
    0 < frehseMap bumpCenter 0 + frehseMap bumpCenter 1 := by
  rw [frehseMap_apply_zero, frehseMap_apply_one, norm_bumpCenter, Real.exp_neg, inv_inv,
    Real.log_exp, Real.log_exp, show 9 * Real.pi / 4 = Real.pi / 4 + 2 * Real.pi by ring,
    Real.sin_periodic (Real.pi / 4), Real.cos_periodic (Real.pi / 4),
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  positivity

private lemma sq_hilbertSchmidtNorm_fderiv_frehseMap_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-1)) \ {0}) :
    0 < (fderiv ℝ frehseMap x).hilbertSchmidtNorm ^ 2 := by
  have hx_ne : x ≠ 0 := hx.2
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx_ne
  have hx_norm_lt : ‖x‖ < 1 :=
    (mem_ball_zero_iff.1 hx.1).trans (Real.exp_lt_one_iff.2 (by norm_num))
  have hlog_pos : 0 < Real.log (‖x‖⁻¹) := Real.log_pos ((one_lt_inv₀ hx_norm_pos).2 hx_norm_lt)
  have hgrad_pos : 0 < ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖⁻¹)) x‖ := by
    have hdual : ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖⁻¹)) x‖ =
        ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖⁻¹)) x‖ := by
      simpa [toDual_gradient] using
        ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map
          (∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖⁻¹)) x)).symm
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖⁻¹)) =
        fun y ↦ Real.log (‖y - 0‖⁻¹) := funext fun y ↦ by simp
    rw [hdual, heq, fderiv_log_norm_inv hx_ne, norm_logNormInvFDeriv hx_ne, sub_zero]
    exact inv_pos.2 hx_norm_pos
  have himg : (((Finset.range 1).image
      (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 2))) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) = {0} := by simp
  have hhs := sq_hilbertSchmidtNorm_fderiv_prescribedSingularityApprox
    (a := fun _ ↦ 1) (p := fun _ ↦ 0) (N := 1) (r := Real.exp (-1)) (x := x)
    Nat.one_pos two_mul_exp_neg_one_lt_one (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ Metric.mem_ball_self (Real.exp_pos (-1))) (by rwa [himg])
  rw [prescribedSingularityApprox_one_zero,
    show logPotentialPartial (fun _ ↦ 1) (fun _ ↦ 0) 1 =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖⁻¹) from
      funext logPotentialPartial_one_zero] at hhs
  rw [hhs]
  exact mul_pos (sq_pos_of_pos (inv_pos.2 hlog_pos)) (sq_pos_of_pos hgrad_pos)

private lemma frehseNonlinearity_frehseMap_zero_neg {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-1)) \ {0})
    (hsum : 0 < frehseMap x 0 + frehseMap x 1) :
    frehseNonlinearity (frehseMap x) (fderiv ℝ frehseMap x) 0 < 0 := by
  rw [frehseNonlinearity_apply_zero]
  have hhs := sq_hilbertSchmidtNorm_fderiv_frehseMap_pos hx
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

private lemma exists_bump_counterexample_of_one_fourth_le {r : ℝ}
    (hr_low : 1 / 4 ≤ r) (hr_high : r ≤ Real.exp (-1)) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    ∃ φ : 𝓓(Ω, ℝ),
      (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ frehseMap x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (frehseMap x) (fderiv ℝ frehseMap x)) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ frehseMap x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ≠
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (frehseMap x) (fderiv ℝ frehseMap x)) := by
  intro Ω
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-1)) \ {0}
  let Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 r \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hΩ₀_sub : (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ U := fun _ hx ↦
    ⟨Metric.ball_subset_ball hr_high hx.1, hx.2⟩
  have hcenter_U : bumpCenter ∈ U := ⟨mem_ball_zero_iff.2
    (norm_bumpCenter_lt_one_eighth.trans (by linarith [one_fourth_lt_exp_neg_one])),
    norm_pos_iff.1 norm_bumpCenter_pos⟩
  have hcont_u : ContinuousAt frehseMap bumpCenter :=
    contDiffOn_frehseMap.continuousOn.continuousAt
      ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hcenter_U)
  have hcont_sum : ContinuousAt (fun x ↦ frehseMap x 0 + frehseMap x 1) bumpCenter :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.comp hcont_u).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.comp hcont_u)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
    (hcont_sum.eventually (lt_mem_nhds frehseMap_bumpCenter_sum_pos))
  let R : ℝ := min (δ / 2) (‖bumpCenter‖ / 2)
  have hR_pos : 0 < R := lt_min (half_pos hδ_pos) (half_pos norm_bumpCenter_pos)
  have hclosed_sub : Metric.closedBall bumpCenter R ⊆ (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    have hnorm_sub : ‖x - bumpCenter‖ ≤ ‖bumpCenter‖ / 2 := by
      simpa [dist_eq_norm] using (Metric.mem_closedBall.1 hx).trans (min_le_right _ _)
    have htri : ‖x‖ ≤ ‖x - bumpCenter‖ + ‖bumpCenter‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - bumpCenter) bumpCenter
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      rw [hx0, zero_sub, norm_neg] at hnorm_sub; linarith [norm_bumpCenter_pos]
    exact ⟨mem_ball_zero_iff.2 (by linarith [norm_bumpCenter_lt_one_eighth]), hx_ne⟩
  have hsum_pos_on : ∀ x ∈ Metric.closedBall bumpCenter R, 0 < frehseMap x 0 + frehseMap x 1 :=
    fun _ hx ↦ hδ (lt_of_le_of_lt ((Metric.mem_closedBall.1 hx).trans (min_le_left _ _))
      (half_lt_self hδ_pos))
  let b : ContDiffBump bumpCenter := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport,
    by rw [b.tsupport_eq]; exact hclosed_sub.trans Set.sdiff_subset⟩
  let φ₀ : 𝓓(Ω₀, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport,
    by rw [b.tsupport_eq]; exact hclosed_sub⟩
  have hφ_eq : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) = (φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ) := rfl
  have hφ_nonneg : ∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := fun _ ↦ b.nonneg
  have hae_set : (Ω : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume]
      (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (fun _ hx ↦ by by_contra hne; exact hx.2 ⟨hx.1, hne⟩)
        (measure_singleton (0 : EuclideanSpace ℝ (Fin 2))),
      by
        have hsub : (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
          Set.sdiff_subset
        rw [Set.sdiff_eq_empty.2 hsub, measure_empty]⟩
  let F_map : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ frehseNonlinearity (frehseMap x) (fderiv ℝ frehseMap x)
  have hsigned :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ frehseMap x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x := by
    rw [setIntegral_congr_set hae_set, setIntegral_congr_set hae_set, hφ_eq]
    exact integral_fderiv_grad_eq_of_contDiffOn_of_laplacian_eq
      ((contDiffOn_frehseMap.mono hΩ₀_sub).of_le (by simp))
      (fun _ hx ↦ laplacian_frehseMap (hΩ₀_sub hx)) φ₀
  have hcont_F₀ : ContinuousOn F_map Ω₀ :=
    continuous_frehseNonlinearity.comp_continuousOn
      ((contDiffOn_frehseMap.mono hΩ₀_sub).continuousOn.prodMk
        ((contDiffOn_frehseMap.mono hΩ₀_sub).continuousOn_fderiv_of_isOpen Ω₀.isOpen (by simp)))
  have hint_Ω : IntegrableOn (fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x)
      Ω volume := by
    simpa only [hφ_eq] using
      (φ₀.integrable_smul (hcont_F₀.locallyIntegrableOn Ω₀.isOpen.measurableSet)).integrableOn
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * F_map x 0)
  have hcoord : -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x) 0 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), g x := by
    have h0 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x) 0 =
        π₀ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x) := rfl
    rw [h0, ← ContinuousLinearMap.integral_comp_comm π₀ hint_Ω, ← integral_neg]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by simp [g, π₀, smul_eq_mul]
  have hg_int : IntegrableOn g Ω volume :=
    Integrable.congr (π₀.integrable_comp hint_Ω).neg
      (Filter.Eventually.of_forall fun x ↦ by simp [g, π₀, smul_eq_mul])
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall bumpCenter R
    · have hFneg := frehseNonlinearity_frehseMap_zero_neg
        (hΩ₀_sub (hclosed_sub hx)) (hsum_pos_on x hx)
      have hmul := mul_nonpos_of_nonneg_of_nonpos (hφ_nonneg x) hFneg.le
      dsimp only [g]; linarith
    · have hzero : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
        b.zero_of_le_dist (not_le.1 (by simpa [Metric.mem_closedBall] using hx)).le
      simp [g, hzero]
  have hsupp_sub : Metric.ball bumpCenter (R / 2) ⊆
      Function.support g ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    have hx_closed : x ∈ Metric.closedBall bumpCenter R :=
      Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (half_le_self hR_pos.le)) hx
    have hφ1 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1 :=
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    have hFneg := frehseNonlinearity_frehseMap_zero_neg
      (hΩ₀_sub (hclosed_sub hx_closed)) (hsum_pos_on x hx_closed)
    refine ⟨?_, Set.sdiff_subset (hclosed_sub hx_closed)⟩
    simp only [Function.mem_support, g, hφ1, one_mul, ne_eq, neg_eq_zero]
    exact hFneg.ne
  have hint_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), g x :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg) hg_int).2
      (lt_of_lt_of_le (Metric.measure_ball_pos volume bumpCenter (half_pos hR_pos))
        (measure_mono hsupp_sub))
  refine ⟨φ, hφ_nonneg, hsigned, fun hunsigned ↦ ?_⟩
  rw [hsigned] at hunsigned
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hunsigned
  change -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x) 0 =
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x) 0 at h0
  rw [hcoord] at h0
  linarith

/-- Counterexample showing that Frehse's map `frehseMap` on `B(0, e⁻¹)` satisfies the signed weak
equation `∫_Ω Du(∇ φ) = -∫_Ω φ • F(u, Du)` against a smooth nonnegative bump function `φ`,
while violating the unsigned equation `∫_Ω Du(∇ φ) = ∫_Ω φ • F(u, Du)`. -/
theorem unsigned_weak_equation_frehseMap_counterexample :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball 0 (Real.exp (-1)), Metric.isOpen_ball⟩
    ∃ φ : 𝓓(Ω, ℝ),
      (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ frehseMap x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (frehseMap x) (fderiv ℝ frehseMap x)) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ frehseMap x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ≠
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (frehseMap x) (fderiv ℝ frehseMap x)) :=
  exists_bump_counterexample_of_one_fourth_le one_fourth_lt_exp_neg_one.le le_rfl

/-- Counterexample showing that the finite-pole approximation `prescribedSingularityApprox a p 1`
for `r = 1 / 4 < e⁻¹`, `a ≡ 1`, `p ≡ 0`, and `N = 1` satisfies the signed weak equation on
`B(0, 1 / 4)` against a smooth nonnegative bump function `φ`, while violating the unsigned weak
equation. -/
theorem unsigned_weak_equation_approx_counterexample :
    let r : ℝ := 1 / 4
    let a : ℕ → ℝ := fun _ ↦ 1
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let N : ℕ := 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    0 < r ∧ r < Real.exp (-1) ∧
    ∃ φ : 𝓓(Ω, ℝ),
      (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ (prescribedSingularityApprox a p N) x
            (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (prescribedSingularityApprox a p N x)
              (fderiv ℝ (prescribedSingularityApprox a p N) x)) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          fderiv ℝ (prescribedSingularityApprox a p N) x
            (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ≠
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (prescribedSingularityApprox a p N x)
              (fderiv ℝ (prescribedSingularityApprox a p N) x)) := by
  refine ⟨by norm_num, one_fourth_lt_exp_neg_one, ?_⟩
  simpa only [prescribedSingularityApprox_one_zero] using
    exists_bump_counterexample_of_one_fourth_le (r := 1 / 4) le_rfl one_fourth_lt_exp_neg_one.le

/-- Counterexample refuting the unsigned weak equation `∫ Du(∇ φ) = ∫ φ • F(u, Du)` for an
infinite-pole geometric-weight solution `prescribedSingularitySol a p` on `B(0, 1 / 4)` with
`a_i = (1 / 2) ^ i`, `a_0 = 1`, `p_0 = 0`, and injective poles `p` lying in
`Metric.closedBall 0 (1 / 32) ⊂ B(0, 1 / 4)`: the solution satisfies `IsWeakFrehseSolution` (the
signed weak equation) while violating the unsigned weak equation against a nonnegative smooth bump
`φ`. -/
theorem unsigned_weak_equation_sol_counterexample :
    let r : ℝ := 1 / 4
    let a : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i
    let p : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 ((32 * (i : ℝ))⁻¹)
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    0 < r ∧ r < Real.exp (-1) ∧ Function.Injective p ∧
    (∀ i, p i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 32)) ∧
    IsWeakFrehseSolution Ω (prescribedSingularitySol a p) (prescribedSingularityFDeriv a p) ∧
    ∃ φ : 𝓓(Ω, ℝ),
      (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          prescribedSingularityFDeriv a p x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (prescribedSingularitySol a p x)
              (prescribedSingularityFDeriv a p x)) ∧
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          prescribedSingularityFDeriv a p x (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) ≠
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x •
            frehseNonlinearity (prescribedSingularitySol a p x)
              (prescribedSingularityFDeriv a p x)) := by
  intro r a p Ω
  have hr0 : 0 < r := by norm_num [r]
  have hr_exp : r < Real.exp (-1) := one_fourth_lt_exp_neg_one
  have h2r : 2 * r < 1 := by norm_num [r]
  have ha : ∀ i, 0 < a i := fun i ↦ pow_pos (by norm_num) i
  have ha_sum : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hp_inj : Function.Injective p := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · simp only [p, hi, hj, ↓reduceIte, PiLp.zero_apply, EuclideanSpace.single,
        PiLp.single_eq_same] at h0
      have hpos : (0 : ℝ) < (32 * (j : ℝ))⁻¹ := inv_pos.2 (by positivity)
      linarith
    · simp only [p, hi, hj, ↓reduceIte, PiLp.zero_apply, EuclideanSpace.single,
        PiLp.single_eq_same] at h0
      have hpos : (0 : ℝ) < (32 * (i : ℝ))⁻¹ := inv_pos.2 (by positivity)
      linarith
    · simp only [p, hi, hj, ↓reduceIte, EuclideanSpace.single, PiLp.single_eq_same] at h0
      have hinv := inv_injective h0
      have hnat : (i : ℝ) = (j : ℝ) := by linarith
      exact Nat.cast_injective hnat
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 32)
  have hpK : ∀ i, p i ∈ K := fun i ↦ by
    by_cases hi : i = 0
    · simp [K, p, hi]
    · simp only [K, p, hi, ↓reduceIte, Metric.mem_closedBall, dist_zero_right,
        EuclideanSpace.single, PiLp.norm_single]
      rw [Real.norm_of_nonneg (inv_nonneg.2 (by positivity)), one_div]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hi)
      exact inv_anti₀ (by norm_num) (by linarith)
  have hp_ball : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := fun i ↦ by
    have hle : ‖p i‖ ≤ 1 / 32 := by simpa [K] using hpK i
    exact mem_ball_zero_iff.2 (by dsimp only [r]; linarith)
  have hweak : IsWeakFrehseSolution Ω (prescribedSingularitySol a p)
      (prescribedSingularityFDeriv a p) :=
    isWeakFrehseSolution_prescribedSingularitySol_geometric (by norm_num) (by norm_num)
      hr0 h2r hp_ball
  refine ⟨hr0, hr_exp, hp_inj, hpK, hweak, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 8)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = 1 / 8 := by
    simp [x₀, EuclideanSpace.single, PiLp.norm_single]
  have hx₀_U : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ K := by
    refine ⟨mem_ball_zero_iff.2 (by rw [hx₀_norm]; norm_num [r]), fun hK ↦ ?_⟩
    have hle : ‖x₀‖ ≤ 1 / 32 := by simpa [K] using hK
    linarith
  have hx₀_sub : ∀ i, 3 / 32 ≤ (x₀ - p i) 0 ∧ ‖x₀ - p i‖ = (x₀ - p i) 0 := fun i ↦ by
    let s : ℝ := if i = 0 then 0 else (32 * (i : ℝ))⁻¹
    have hs_le : s ≤ 1 / 32 := by
      by_cases hi : i = 0
      · simp [s, hi]
      · simp only [s, hi, ↓reduceIte, one_div]
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hi)
        exact inv_anti₀ (by norm_num) (by linarith)
    have hvec : x₀ - p i = EuclideanSpace.single 0 (1 / 8 - s) := by
      ext k; fin_cases k
      · by_cases hi : i = 0 <;> simp [x₀, p, s, hi]
      · by_cases hi : i = 0 <;> simp [x₀, p, s, hi]
    have hpos : 0 < 1 / 8 - s := by linarith
    have hcoord : (x₀ - p i) 0 = 1 / 8 - s := by rw [hvec]; simp
    refine ⟨by linarith, ?_⟩
    rw [hcoord, hvec, EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg hpos.le]
  have hsum_L : Summable fun i ↦ a i • logNormInvFDeriv (p i) x₀ := by
    refine Summable.of_norm_bounded (ha_sum.mul_left (32 / 3 : ℝ)) fun i ↦ ?_
    obtain ⟨hge, hneq⟩ := hx₀_sub i
    have hne : x₀ ≠ p i := sub_ne_zero.1 (norm_pos_iff.1 (by linarith))
    rw [norm_smul, Real.norm_of_nonneg (ha i).le, norm_logNormInvFDeriv hne, mul_comm]
    have hinv : ‖x₀ - p i‖⁻¹ ≤ 32 / 3 := by
      rw [show (32 / 3 : ℝ) = (3 / 32 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_right hinv (ha i).le
  have hL_eval : logPotentialFDeriv a p x₀ e₀ < 0 := by
    let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ e₀
    have hev : logPotentialFDeriv a p x₀ e₀ = ∑' i, a i * logNormInvFDeriv (p i) x₀ e₀ := by
      change ev (logPotentialFDeriv a p x₀) = _
      rw [logPotentialFDeriv_def, ev.map_tsum hsum_L]
      simp [ev]
    have hterm_neg : ∀ i, a i * logNormInvFDeriv (p i) x₀ e₀ ≤ 0 := fun i ↦ by
      obtain ⟨hge, hneq⟩ := hx₀_sub i
      have hinner : @inner ℝ _ _ (x₀ - p i) e₀ = (x₀ - p i) 0 := by
        simp [e₀, EuclideanSpace.inner_single_right]
      rw [logNormInvFDeriv_apply, hinner, hneq]
      have hpos : 0 < (x₀ - p i) 0 := by linarith
      have hfrac : -((x₀ - p i) 0 ^ 2)⁻¹ * (x₀ - p i) 0 ≤ 0 := by
        have : 0 ≤ ((x₀ - p i) 0 ^ 2)⁻¹ * (x₀ - p i) 0 := by positivity
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (ha i).le hfrac
    have hterm_0 : a 0 * logNormInvFDeriv (p 0) x₀ e₀ = -8 := by
      have hinner : @inner ℝ _ _ (x₀ - p 0) e₀ = 1 / 8 := by
        simp [x₀, p, e₀, EuclideanSpace.inner_single_right]
      rw [logNormInvFDeriv_apply, hinner]
      simp [a, p, hx₀_norm]
      norm_num
    have hsum_ev : Summable fun i ↦ a i * logNormInvFDeriv (p i) x₀ e₀ := by
      simpa [ev] using ev.summable hsum_L
    have hle : -(a 0 * logNormInvFDeriv (p 0) x₀ e₀) ≤
        ∑' i, -(a i * logNormInvFDeriv (p i) x₀ e₀) :=
      hsum_ev.neg.le_tsum 0 fun i _ ↦ neg_nonneg.2 (hterm_neg i)
    rw [tsum_neg] at hle
    rw [hev]
    linarith
  have hF_ne : frehseNonlinearity (prescribedSingularitySol a p x₀)
      (prescribedSingularityFDeriv a p x₀) ≠ 0 := by
    have hL_ne : logPotentialFDeriv a p x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hL_eval
    have hf_pos : 0 < logPotential a p x₀ :=
      logPotential_pos_of_notMem h2r Metric.isClosed_closedBall ha ha_sum hp_ball hpK hx₀_U
    have hhs_pos : 0 < (prescribedSingularityFDeriv a p x₀).hilbertSchmidtNorm ^ 2 := by
      rw [prescribedSingularityFDeriv_apply, sq_hilbertSchmidtNorm_sinCosLogFDeriv]
      exact mul_pos (sq_pos_of_pos (inv_pos.2 hf_pos)) (sq_pos_of_pos (norm_pos_iff.2 hL_ne))
    have hnorm_pos : 0 < ‖frehseNonlinearity (prescribedSingularitySol a p x₀)
        (prescribedSingularityFDeriv a p x₀)‖ := by
      rw [norm_frehseNonlinearity_of_norm_eq_one (norm_prescribedSingularitySol a p x₀)]
      positivity
    exact norm_pos_iff.1 hnorm_pos
  have hex_j : ∃ j : Fin 2, frehseNonlinearity (prescribedSingularitySol a p x₀)
      (prescribedSingularityFDeriv a p x₀) j ≠ 0 := by
    by_contra h
    push Not at h
    exact hF_ne (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hex_j
  let F_map : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ frehseNonlinearity (prescribedSingularitySol a p x)
      (prescribedSingularityFDeriv a p x)
  let sgn : ℝ := if 0 < F_map x₀ j then 1 else -1
  have hsgn_pos : 0 < sgn * F_map x₀ j := by
    by_cases h : 0 < F_map x₀ j
    · simp [sgn, h]
    · have hlt : F_map x₀ j < 0 := lt_of_le_of_ne (not_lt.1 h) hj
      simp only [sgn, h, ↓reduceIte]; linarith
  let U : Set (EuclideanSpace ℝ (Fin 2)) := (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ K
  have hU_open : IsOpen U := Ω.isOpen.sdiff Metric.isClosed_closedBall
  have hcont_u : ContDiffOn ℝ ∞ (prescribedSingularitySol a p) U :=
    contDiffOn_prescribedSingularitySol h2r Metric.isClosed_closedBall ha ha_sum hp_ball hpK
  have hcont_F : ContinuousOn F_map U := by
    have hcont_fd : ContinuousOn (fderiv ℝ (prescribedSingularitySol a p)) U :=
      hcont_u.continuousOn_fderiv_of_isOpen hU_open (by simp)
    have hcont_F' : ContinuousOn (fun x ↦ frehseNonlinearity (prescribedSingularitySol a p x)
        (fderiv ℝ (prescribedSingularitySol a p) x)) U :=
      continuous_frehseNonlinearity.comp_continuousOn (hcont_u.continuousOn.prodMk hcont_fd)
    refine hcont_F'.congr fun x hx ↦ ?_
    dsimp only [F_map]
    rw [fderiv_prescribedSingularitySol_of_notMem h2r Metric.isClosed_closedBall
      ha ha_sum hp_ball hpK hx]
  have hcont_coord : ContinuousAt (fun x ↦ sgn * F_map x j) x₀ :=
    continuousAt_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp
        (hcont_F.continuousAt (hU_open.mem_nhds hx₀_U)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1
    (hcont_coord.eventually (lt_mem_nhds hsgn_pos))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.1 hU_open x₀ hx₀_U
  let R : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hR_pos : 0 < R := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
  have hclosed_sub : Metric.closedBall x₀ R ⊆ U := fun x hx ↦
    hδ₂ (lt_of_le_of_lt ((Metric.mem_closedBall.1 hx).trans (min_le_right _ _))
      (half_lt_self hδ₂_pos))
  have hpos_on : ∀ x ∈ Metric.closedBall x₀ R, 0 < sgn * F_map x j := fun _ hx ↦
    hδ₁ (lt_of_le_of_lt ((Metric.mem_closedBall.1 hx).trans (min_le_left _ _))
      (half_lt_self hδ₁_pos))
  let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport,
    by rw [b.tsupport_eq]; exact hclosed_sub.trans Set.sdiff_subset⟩
  have hsigned := hweak.integral_deriv_grad_eq φ
  have hint_Ω : IntegrableOn (fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x)
      Ω volume := by
    obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    refine (hweak.integrableOn_frehseNonlinearity.norm.const_mul C).mono'
      (φ.continuous.aestronglyMeasurable.smul
        hweak.integrableOn_frehseNonlinearity.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  let πj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ sgn * ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * F_map x j)
  have hcoord : sgn * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x) j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), g x := by
    have hj0 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x) j =
        πj (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • F_map x) := rfl
    rw [hj0, ← ContinuousLinearMap.integral_comp_comm πj hint_Ω, ← integral_const_mul]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by simp [g, πj, smul_eq_mul]
  have hg_int : IntegrableOn g Ω volume :=
    Integrable.congr ((πj.integrable_comp hint_Ω).const_mul sgn)
      (Filter.Eventually.of_forall fun x ↦ by simp [g, πj, smul_eq_mul])
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall x₀ R
    · have hpos := hpos_on x hx
      have hmul := mul_nonneg (b.nonneg (x := x)) hpos.le
      have heq : g x = b x * (sgn * F_map x j) := by
        change sgn * (b x * F_map x j) = _; ring
      linarith
    · have hzero : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
        b.zero_of_le_dist (not_le.1 (by simpa [Metric.mem_closedBall] using hx)).le
      simp [g, hzero]
  have hsupp_sub : Metric.ball x₀ (R / 2) ⊆
      Function.support g ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    have hx_closed : x ∈ Metric.closedBall x₀ R :=
      Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (half_le_self hR_pos.le)) hx
    have hφ1 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1 :=
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    refine ⟨?_, Set.sdiff_subset (hclosed_sub hx_closed)⟩
    simp only [Function.mem_support, g, hφ1, one_mul, ne_eq]
    exact (hpos_on x hx_closed).ne'
  have hint_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), g x :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg) hg_int).2
      (lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (half_pos hR_pos))
        (measure_mono hsupp_sub))
  refine ⟨φ, fun _ ↦ b.nonneg, hsigned, fun hunsigned ↦ ?_⟩
  rw [hsigned] at hunsigned
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ sgn * v j) hunsigned
  simp only [PiLp.neg_apply, mul_neg] at h0
  rw [hcoord] at h0
  linarith

end Papers.arxiv_2402_09224
