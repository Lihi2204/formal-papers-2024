/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Maria
   Fantinatti, Tiago Roux Oliveira, Wilton dos Santos Freitas, "Population Control of Giardia
   lamblia", arXiv:2408.12573 (v1), https://arxiv.org/abs/2408.12573v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12573.Comparison
public import Papers.arxiv_2408_12573.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norm Observer, Output Exponential Stabilization, and Full-State Convergence

This module formalizes the three main analytical results of `arXiv:2408.12573v1`
(*Population Control of Giardia lamblia*):
1. Lemma 1 (`lemma:normObserver`): exponential norm-observer upper bound on the unmeasured
   drug-resistance mutation variable `|x₂(t)|`.
2. Theorem 1 (`theorem:drugDelivery` / `theorem:increaseDosage`): closed-loop output exponential
   stabilization of the *G. lamblia* trophozoite population `y(t) = x₁(t)` under parametric
   uncertainty (`(A1)`), output feedback (`(A2)`), and positive drug dosage (`(A3)`), together
   with uniform boundedness of the full state `x(t) = [x₁(t), x₂(t)]ᵀ`.
3. Corollary 1 (`IFAC2023_giardia_arxiv.tex:244-246`): input-to-state stability (ISS) of the norm
   observer `x̂₂(t)` with respect to `x₁(t)` and exponential convergence of `x₂(t)` (and hence the
   full state `x(t) ∈ EuclideanSpace ℝ (Fin 2)`) to zero.

## Main declarations

* `Papers.arxiv_2408_12573.plant_population_mem_Icc`: forward invariance of `[0, K]` for `x₁(t)`.
* `Papers.arxiv_2408_12573.norm_observer_signed_bound`, `norm_observer_bound`: Lemma 1
  (`lemma:normObserver`, `eq:hatX2_2`, `eq:dotAbsX4`).
* `Papers.arxiv_2408_12573.closed_loop_growth_rate_bound`: closed-loop growth-rate bound
  `r(t) ≤ -δ` (`eq:dotV2-1`–`eq:dotY2-0`).
* `Papers.arxiv_2408_12573.drug_delivery_output_stabilization`: Theorem 1
  (`theorem:drugDelivery` / `theorem:increaseDosage`, `eq:yUpperBound2`).
* `Papers.arxiv_2408_12573.norm_observer_iss`,
  `Papers.arxiv_2408_12573.closed_loop_full_state_exp_convergence`: Corollary 1.
* `Papers.arxiv_2408_12573.constant_dosage_output_stabilization`: constant-dosage exponential
  stabilization remark (`eq:u2`).

## Source correspondence

* `IFAC2023_giardia_arxiv.tex:129-171` (`lemma:normObserver`, `eq:hatX2_2`, `eq:dotAbsX4`):
  `norm_observer_signed_bound`, `norm_observer_bound`.
* `IFAC2023_giardia_arxiv.tex:194-240` (`theorem:drugDelivery`, `theorem:increaseDosage`,
  `eq:yUpperBound2`): `closed_loop_growth_rate_bound`, `drug_delivery_output_stabilization`.
* `IFAC2023_giardia_arxiv.tex:244-246` (Corollary 1): `norm_observer_iss`,
  `closed_loop_full_state_exp_convergence`.
* `IFAC2023_giardia_arxiv.tex:268-272` (`eq:u2`): `constant_dosage_output_stabilization`.

## Formalization Notes

* `IFAC2023_giardia_arxiv.tex:195, 245` cite `(A1)--(A4)`, whereas Section 2 defines only
  `(A1)`–`(A3)`; the hypotheses here use `(A1)`–`(A3)` and `x₁(0) ∈ [0, K)`.
* `IFAC2023_giardia_arxiv.tex:189, 231` (`eq:yUpperBound2`, `eq:barY2-0`) state
  `y(t) ≤ y(0) e^{-δ t}` using `1 - (y(0)/K)(e^{-δ t} - 1)` in the denominator of `ȳ(t)`;
  `drug_delivery_output_stabilization` proves the exact repaired bounds
  `y(t) ≤ y(0) e^{-δ t} / (1 - (y(0)/K)(1 - e^{-δ t}))`,
  `y(t) ≤ (y(0) / (1 - y(0)/K)) e^{-δ t}`, and `y(t) ≤ y(0) e^{-δ(1 - y(0)/K) t}`.
-/

public section

open Set MeasureTheory
open scoped intervalIntegral

namespace Papers.arxiv_2408_12573

/-- Forward invariance of `[0, K]` for the trophozoite population `x₁(t)` along any plant
solution starting in `[0, K]`. -/
theorem plant_population_mem_Icc {p : PlantParams} {x₁ x₂ u : ℝ → ℝ}
    (hsol : IsPlantSolution p x₁ x₂ u) (hx₁₀ : x₁ 0 ∈ Icc 0 p.K) :
    ∀ t ∈ Ici (0 : ℝ), x₁ t ∈ Icc 0 p.K := by
  have hx₁_cont : ContinuousOn x₁ (Ici 0) :=
    fun t ht ↦ (hsol.hasDerivAt_x₁ ht).continuousAt.continuousWithinAt
  have hx₂_cont : ContinuousOn x₂ (Ici 0) :=
    fun t ht ↦ (hsol.hasDerivAt_x₂ ht).continuousAt.continuousWithinAt
  let r : ℝ → ℝ := fun t ↦ growthRate p (x₁ t) (x₂ t) (u t)
  have hr_cont : ContinuousOn r (Ici 0) := by
    have h1 : ContinuousOn (fun t ↦ p.r₀ * (x₁ t / p.K)) (Ici 0) :=
      continuousOn_const.mul (hx₁_cont.div_const p.K)
    have h2 : ContinuousOn
        (fun t ↦ p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ))) (Ici 0) := by
      refine (continuousOn_const.mul hx₂_cont).mul ?_
      exact Real.continuous_exp.comp_continuousOn
        (((hx₂_cont.pow 2).div_const p.wₘ).neg)
    have h3 : ContinuousOn (fun t ↦ p.βd * u t) (Ici 0) :=
      continuousOn_const.mul hsol.continuousOn_u
    have h12 : ContinuousOn
        (fun t ↦ p.r₀ * (x₁ t / p.K) + p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ))) (Ici 0) :=
      h1.add h2
    have h123 : ContinuousOn
        (fun t ↦ p.r₀ * (x₁ t / p.K) + p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) -
          p.βd * u t) (Ici 0) :=
      h12.sub h3
    simpa only [r, growthRate_apply] using h123
  exact logistic_invariance_Icc p.hK hr_cont hx₁₀ fun t ht ↦ by
    simpa only [plantDrift₁_apply, r] using hsol.hasDerivAt_x₁ ht

/-- Signed norm-observer comparison inequality (`eq:dotAbsX4`, first line):
`|x₂(t)| ≤ x̂₂(t) + e^{-λ t}(|x₂(0)| - x̂₂(0))` for all `t ≥ 0`. -/
theorem norm_observer_signed_bound {p : PlantParams} {obs : ObserverParams}
    {x₁ x₂ u xhat₂ : ℝ → ℝ}
    (hobs_valid : obs.ValidFor p)
    (hx₁₀ : x₁ 0 ∈ Icc 0 p.K)
    (hsol : IsPlantSolution p x₁ x₂ u)
    (hobs : IsNormObserver obs x₁ xhat₂) :
    ∀ t ∈ Ici (0 : ℝ),
      |x₂ t| ≤ xhat₂ t + Real.exp (-obs.lam * t) * (|x₂ 0| - xhat₂ 0) := by
  have hx₁_in := plant_population_mem_Icc hsol hx₁₀
  have hx₁_cont : ContinuousOn x₁ (Ici 0) :=
    fun t ht ↦ (hsol.hasDerivAt_x₁ ht).continuousAt.continuousWithinAt
  have hx₂_cont : ContinuousOn x₂ (Ici 0) :=
    fun t ht ↦ (hsol.hasDerivAt_x₂ ht).continuousAt.continuousWithinAt
  have hxhat₂_cont : ContinuousOn xhat₂ (Ici 0) :=
    fun t ht ↦ (hobs.hasDerivAt ht).continuousAt.continuousWithinAt
  let c₀ : ℝ := |x₂ 0| - xhat₂ 0
  let z : ℝ → ℝ := fun t ↦ xhat₂ t + Real.exp (-obs.lam * t) * c₀
  have hz_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt z (-obs.lam * z t + obs.gamma * |x₁ t|) t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (-obs.lam * s) * c₀)
        (Real.exp (-obs.lam * t) * (-obs.lam) * c₀) t := by
      simpa using (((hasDerivAt_id t).const_mul (-obs.lam)).exp).mul_const c₀
    refine ((hobs.hasDerivAt ht).add hexp).congr_deriv ?_
    dsimp only [z]
    ring
  have hz_cont : ContinuousOn z (Ici 0) :=
    fun t ht ↦ (hz_deriv t ht).continuousAt.continuousWithinAt
  have hz_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ z t := by
    intro t ht
    have hg_cont : ContinuousOn (fun s ↦ obs.gamma * |x₁ s|) (Ici 0) :=
      continuousOn_const.mul hx₁_cont.abs
    have hform := linear_ode_explicit_formula hg_cont hz_deriv t ht
    rw [hform]
    have hz0 : z 0 = |x₂ 0| := by simp [z, c₀]
    have hterm1 : 0 ≤ Real.exp (-obs.lam * t) * z 0 := by
      rw [hz0]
      positivity
    have hterm2 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-obs.lam * (t - s)) * (obs.gamma * |x₁ s|) :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ by
        have := obs.hgamma_pos
        positivity
    linarith
  have hgain_bound : ∀ t ∈ Ici (0 : ℝ),
      p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 *
        Real.exp (-(x₂ t ^ 2 / p.wₘ)) * (x₁ t / p.K) ≤ obs.gamma * |x₁ t| := by
    intro t ht
    have hx₁_nonneg : 0 ≤ x₁ t := (hx₁_in t ht).1
    have hexp_le : Real.exp (-(x₂ t ^ 2 / p.wₘ)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ x₂ t ^ 2 / p.wₘ := div_nonneg (sq_nonneg _) p.hwₘ.le
      linarith
    have hcoeff_pos : 0 ≤ p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 := by
      have := p.hσ_sq_βₘ_pos
      have := p.hsqrt_wₘ_pos
      positivity
    have h1 :
        p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 *
          Real.exp (-(x₂ t ^ 2 / p.wₘ)) * (x₁ t / p.K) ≤
        p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 * 1 * (x₁ t / p.K) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le hcoeff_pos)
        (div_nonneg hx₁_nonneg p.hK.le)
    have h2 :
        p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 * 1 * (x₁ t / p.K) =
        (p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / (p.K * Real.sqrt 2)) * |x₁ t| := by
      rw [abs_of_nonneg hx₁_nonneg]
      ring
    have h3 :
        (p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / (p.K * Real.sqrt 2)) * |x₁ t| ≤
          obs.gamma * |x₁ t| :=
      mul_le_mul_of_nonneg_right hobs_valid.gamma_gt.le (abs_nonneg _)
    linarith
  have hupper : ∀ t ∈ Ici (0 : ℝ), x₂ t ≤ z t := by
    have hcomp := nonpos_of_hasDerivAt_nonpos_where_pos
      (f := fun s ↦ x₂ s - z s)
      (f' := fun s ↦ plantDrift₂ p (x₁ s) (x₂ s) - (-obs.lam * z s + obs.gamma * |x₁ s|))
      (hx₂_cont.sub hz_cont)
      (by simp [z, c₀, le_abs_self])
      (fun s hs_pos hfs ↦ by
        have hs0 : s ∈ Ici (0 : ℝ) := hs_pos.le
        refine ⟨(hsol.hasDerivAt_x₂ hs0).sub (hz_deriv s hs0), ?_⟩
        have hzs : 0 ≤ z s := hz_nonneg s hs0
        have hx₂s_pos : 0 < x₂ s := by linarith
        have hrate_pos : 0 < p.σ ^ 2 * p.βₘ - obs.lam := sub_pos.mpr hobs_valid.lam_lt
        have hlam_pos : 0 < obs.lam := obs.hlam_pos
        have hg := hgain_bound s hs0
        rw [plantDrift₂_apply]
        have h1 : -(p.σ ^ 2 * p.βₘ - obs.lam) * x₂ s ≤ 0 := by nlinarith
        have h2 : -obs.lam * (x₂ s - z s) ≤ 0 := by nlinarith
        linarith)
    intro t ht
    linarith [hcomp t ht]
  have hlower : ∀ t ∈ Ici (0 : ℝ), -x₂ t ≤ z t := by
    have hcomp := nonpos_of_hasDerivAt_nonpos_where_pos
      (f := fun s ↦ -x₂ s - z s)
      (f' := fun s ↦ -plantDrift₂ p (x₁ s) (x₂ s) - (-obs.lam * z s + obs.gamma * |x₁ s|))
      (hx₂_cont.neg.sub hz_cont)
      (by simp [z, c₀, neg_le_abs])
      (fun s hs_pos hfs ↦ by
        have hs0 : s ∈ Ici (0 : ℝ) := hs_pos.le
        refine ⟨(hsol.hasDerivAt_x₂ hs0).neg.sub (hz_deriv s hs0), ?_⟩
        have hzs : 0 ≤ z s := hz_nonneg s hs0
        have hx₂s_neg : x₂ s < 0 := by linarith
        have hrate_pos : 0 < p.σ ^ 2 * p.βₘ - obs.lam := sub_pos.mpr hobs_valid.lam_lt
        have hlam_pos : 0 < obs.lam := obs.hlam_pos
        have hgain_nonneg :
            0 ≤ p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 *
              Real.exp (-(x₂ s ^ 2 / p.wₘ)) * (x₁ s / p.K) := by
          have := p.hσ_sq_βₘ_pos
          have := p.hsqrt_wₘ_pos
          have := (hx₁_in s hs0).1
          have := p.hK
          positivity
        have hgamma_nonneg : 0 ≤ obs.gamma * |x₁ s| :=
          mul_nonneg obs.hgamma_pos.le (abs_nonneg _)
        rw [plantDrift₂_apply]
        have h1 : (p.σ ^ 2 * p.βₘ - obs.lam) * x₂ s ≤ 0 := by nlinarith
        have h2 : -obs.lam * (-x₂ s - z s) ≤ 0 := by nlinarith
        linarith)
    intro t ht
    linarith [hcomp t ht]
  intro t ht
  exact abs_le.mpr ⟨by linarith [hlower t ht], hupper t ht⟩

/-- **Lemma 1 (`lemma:normObserver`, `eq:hatX2_2`)**: Under `(A1)`–`(A3)`, the first-order filter
`x̂₂(t)` satisfies `|x₂(t)| ≤ |x̂₂(t)| + π(t)` for all `t ≥ 0`, where
`π(t) = e^{-λ t}(|x₂(0)| + |x̂₂(0)|)`. -/
theorem norm_observer_bound {p : PlantParams} {obs : ObserverParams}
    {x₁ x₂ u xhat₂ : ℝ → ℝ}
    (hobs_valid : obs.ValidFor p)
    (hx₁₀ : x₁ 0 ∈ Icc 0 p.K)
    (hsol : IsPlantSolution p x₁ x₂ u)
    (hobs : IsNormObserver obs x₁ xhat₂) :
    ∀ t ∈ Ici (0 : ℝ),
      |x₂ t| ≤ |xhat₂ t| + observerTransient obs.lam (x₂ 0) (xhat₂ 0) t := by
  intro t ht
  have hsigned := norm_observer_signed_bound hobs_valid hx₁₀ hsol hobs t ht
  have h1 : xhat₂ t ≤ |xhat₂ t| := le_abs_self _
  have h2 : |x₂ 0| - xhat₂ 0 ≤ |x₂ 0| + |xhat₂ 0| := by linarith [neg_le_abs (xhat₂ 0)]
  have h3 : Real.exp (-obs.lam * t) * (|x₂ 0| - xhat₂ 0) ≤
      observerTransient obs.lam (x₂ 0) (xhat₂ 0) t := by
    rw [observerTransient_apply]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
  linarith

/-- Closed-loop growth-rate bound (`eq:dotV2-1`–`eq:dotY2-0`): under `obs.ValidFor p` and
`ctrl.ValidFor p (x₂ 0) (xhat₂ 0)`, the closed-loop time-varying growth rate satisfies
`r(t) ≤ -δ` for all `t ≥ 0`, where `δ = η - \bar{\beta}_m(|x₂(0)| + |x̂₂(0)|) > 0`. -/
theorem closed_loop_growth_rate_bound {p : PlantParams} {obs : ObserverParams}
    {ctrl : ControlParams} {x₁ x₂ xhat₂ : ℝ → ℝ}
    (hobs_valid : obs.ValidFor p)
    (hctrl_valid : ctrl.ValidFor p (x₂ 0) (xhat₂ 0))
    (hx₁₀ : x₁ 0 ∈ Icc 0 p.K)
    (hcl : IsClosedLoop p obs ctrl x₁ x₂ xhat₂) :
    ∀ t ∈ Ici (0 : ℝ),
      growthRate p (x₁ t) (x₂ t) (controlLaw ctrl (x₁ t) (xhat₂ t)) ≤
        -ctrl.decayRate (x₂ 0) (xhat₂ 0) := by
  have hx₁_in := plant_population_mem_Icc hcl.plantSolution hx₁₀
  have hobs_bnd := norm_observer_bound hobs_valid hx₁₀ hcl.plantSolution hcl.normObserver
  intro t ht
  have hx₁_nonneg : 0 ≤ x₁ t := (hx₁_in t ht).1
  have hterm1 : p.r₀ * (x₁ t / p.K) ≤ ctrl.rBar₀ * |x₁ t| := by
    rw [abs_of_nonneg hx₁_nonneg]
    have hmul : p.r₀ * (x₁ t / p.K) = (p.r₀ / p.K) * x₁ t := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hctrl_valid.rBar₀_gt.le hx₁_nonneg
  have hexp_le : Real.exp (-(x₂ t ^ 2 / p.wₘ)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ x₂ t ^ 2 / p.wₘ := div_nonneg (sq_nonneg _) p.hwₘ.le
    linarith
  have hx₂_le_abs : p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) ≤ ctrl.betaBarₘ * |x₂ t| := by
    have h1 : p.βₘ * x₂ t ≤ p.βₘ * |x₂ t| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) p.hβₘ.le
    have h2 : p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) ≤ p.βₘ * |x₂ t| := by
      nlinarith [Real.exp_nonneg (-(x₂ t ^ 2 / p.wₘ)),
        mul_nonneg p.hβₘ.le (abs_nonneg (x₂ t))]
    have h3 : p.βₘ * |x₂ t| ≤ ctrl.betaBarₘ * |x₂ t| :=
      mul_le_mul_of_nonneg_right hctrl_valid.betaBarₘ_gt.le (abs_nonneg _)
    linarith
  have hobs_t : |x₂ t| ≤ |xhat₂ t| + (|x₂ 0| + |xhat₂ 0|) :=
    (hobs_bnd t ht).trans
      (add_le_add_right (observerTransient_le_init obs.hlam_pos (x₂ 0) (xhat₂ 0) ht) _)
  have hterm2 :
      p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) ≤
        ctrl.betaBarₘ * |xhat₂ t| + ctrl.betaBarₘ * (|x₂ 0| + |xhat₂ 0|) := by
    have hmul := mul_le_mul_of_nonneg_left hobs_t ctrl.hbetaBarₘ_pos.le
    linarith
  have hu_pos : 0 < controlLaw ctrl (x₁ t) (xhat₂ t) :=
    controlLaw_pos ctrl (x₁ t) (xhat₂ t)
  have hterm3 :
      ctrl.rBar₀ * |x₁ t| + ctrl.betaBarₘ * |xhat₂ t| + ctrl.eta ≤
        p.βd * controlLaw ctrl (x₁ t) (xhat₂ t) := by
    have h1 : ctrl.betaUnderd * controlLaw ctrl (x₁ t) (xhat₂ t) ≤
        p.βd * controlLaw ctrl (x₁ t) (xhat₂ t) :=
      mul_le_mul_of_nonneg_right hctrl_valid.betaUnderd_lt.le hu_pos.le
    have h2 : ctrl.betaUnderd * controlLaw ctrl (x₁ t) (xhat₂ t) =
        ctrl.rBar₀ * |x₁ t| + ctrl.betaBarₘ * |xhat₂ t| + ctrl.eta := by
      rw [controlLaw_apply]
      field_simp [ctrl.hbetaUnderd_pos.ne']
    linarith
  rw [growthRate_apply, ControlParams.decayRate_apply]
  linarith

/-- **Theorem 1 (`theorem:drugDelivery` / `theorem:increaseDosage`, `eq:yUpperBound2`)**:
In closed loop with the norm observer (`eq:hatX2_1`) and output-feedback metronidazole dosage
control law (`eq:increaseDosage`), for any initial population `y(0) = x₁(0) ∈ [0, K)` and
admissible uncertain parameter bounds (`obs.ValidFor p`, `ctrl.ValidFor p (x₂ 0) (xhat₂ 0)`):
1. The output `y(t) = x₁(t)` decays exponentially to zero with rate `δ > 0`:
   `y(t) ≤ y(0) e^{-δ t} / (1 - (y(0)/K)(1 - e^{-δ t})) ≤ (y(0) / (1 - y(0)/K)) e^{-δ t}`
   and `y(t) ≤ y(0) e^{-δ(1 - y(0)/K) t}` for all `t ≥ 0`.
2. The full state vector `x(t) = stateVec (x₁ t) (x₂ t) ∈ EuclideanSpace ℝ (Fin 2)` is
   uniformly bounded on `[0, ∞)`. -/
theorem drug_delivery_output_stabilization {p : PlantParams} {obs : ObserverParams}
    {ctrl : ControlParams} {x₁ x₂ xhat₂ : ℝ → ℝ}
    (hobs_valid : obs.ValidFor p)
    (hctrl_valid : ctrl.ValidFor p (x₂ 0) (xhat₂ 0))
    (hx₁₀ : x₁ 0 ∈ Ico 0 p.K)
    (hcl : IsClosedLoop p obs ctrl x₁ x₂ xhat₂) :
    let δ := ctrl.decayRate (x₂ 0) (xhat₂ 0)
    0 < δ ∧
    (∀ t ∈ Ici (0 : ℝ),
      x₁ t ∈ Icc 0 p.K ∧
      x₁ t ≤ bernoulliUpper p.K δ (x₁ 0) t ∧
      x₁ t ≤ x₁ 0 * Real.exp (-δ * t) / (1 - (x₁ 0 / p.K) * (1 - Real.exp (-δ * t))) ∧
      x₁ t ≤ (x₁ 0 / (1 - x₁ 0 / p.K)) * Real.exp (-δ * t) ∧
      x₁ t ≤ x₁ 0 * Real.exp (-(δ * (1 - x₁ 0 / p.K)) * t)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ici (0 : ℝ), ‖stateVec (x₁ t) (x₂ t)‖ ≤ M := by
  intro δ
  have hδ_pos : 0 < δ := ctrl.decayRate_pos_of_validFor hctrl_valid
  have hx₁₀_Icc : x₁ 0 ∈ Icc 0 p.K := ⟨hx₁₀.1, hx₁₀.2.le⟩
  have hx₁_in := plant_population_mem_Icc hcl.plantSolution hx₁₀_Icc
  have hrate := closed_loop_growth_rate_bound hobs_valid hctrl_valid hx₁₀_Icc hcl
  have hx₁_ineq : ∀ t ∈ Ici (0 : ℝ),
      plantDrift₁ p (x₁ t) (x₂ t) (controlLaw ctrl (x₁ t) (xhat₂ t)) ≤
        -δ * x₁ t * (1 - x₁ t / p.K) := by
    intro t ht
    rw [plantDrift₁_apply]
    have hfac : 0 ≤ x₁ t * (1 - x₁ t / p.K) :=
      mul_nonneg (hx₁_in t ht).1 (sub_nonneg.mpr ((div_le_one p.hK).mpr (hx₁_in t ht).2))
    calc
      growthRate p (x₁ t) (x₂ t) (controlLaw ctrl (x₁ t) (xhat₂ t)) * x₁ t * (1 - x₁ t / p.K)
        = growthRate p (x₁ t) (x₂ t) (controlLaw ctrl (x₁ t) (xhat₂ t)) *
            (x₁ t * (1 - x₁ t / p.K)) := by ring
      _ ≤ (-δ) * (x₁ t * (1 - x₁ t / p.K)) := mul_le_mul_of_nonneg_right (hrate t ht) hfac
      _ = -δ * x₁ t * (1 - x₁ t / p.K) := by ring
  have hbern := bernoulli_decay_bound p.hK hδ_pos hx₁₀.1 hx₁₀.2 le_rfl hx₁_in
    (fun t ht ↦ hcl.plantSolution.hasDerivAt_x₁ ht) hx₁_ineq
  refine ⟨hδ_pos, fun t ht ↦ ?_, ?_⟩
  · rcases hbern t ht with ⟨hb1, hb2, hb3, hb4⟩
    exact ⟨hx₁_in t ht, hb1, hb2, hb3, hb4⟩
  · have hx₁_cont : ContinuousOn x₁ (Ici 0) :=
      fun t ht ↦ (hcl.plantSolution.hasDerivAt_x₁ ht).continuousAt.continuousWithinAt
    have hobs_bnd := norm_observer_bound hobs_valid hx₁₀_Icc hcl.plantSolution hcl.normObserver
    let M₁ : ℝ := p.K
    let M₂ : ℝ := |xhat₂ 0| + (obs.gamma * p.K) / obs.lam + (|x₂ 0| + |xhat₂ 0|)
    refine ⟨M₁ + M₂, by have := p.hK; have := obs.hlam_pos; have := obs.hgamma_pos; positivity, ?_⟩
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h_iss := (linear_ode_iss_bound obs.hlam_pos
      (mul_nonneg obs.hgamma_pos.le p.hK.le) ht0
      (g := fun s ↦ obs.gamma * |x₁ s|)
      (continuousOn_const.mul hx₁_cont.abs)
      (fun s hs ↦ hcl.normObserver.hasDerivAt hs)
      (fun s hs ↦ by
        have hs_in := hx₁_in s hs.1
        rw [abs_of_nonneg (mul_nonneg obs.hgamma_pos.le (abs_nonneg _)), abs_of_nonneg hs_in.1]
        exact mul_le_mul_of_nonneg_left hs_in.2 obs.hgamma_pos.le)).2
    have hexp_le : Real.exp (-obs.lam * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [obs.hlam_pos])
    have hxhat₂_le : |xhat₂ t| ≤ |xhat₂ 0| + (obs.gamma * p.K) / obs.lam := by
      have : Real.exp (-obs.lam * t) * |xhat₂ 0| ≤ 1 * |xhat₂ 0| :=
        mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
      linarith
    have hx₂_le : |x₂ t| ≤ M₂ := by
      have htr := observerTransient_le_init obs.hlam_pos (x₂ 0) (xhat₂ 0) ht0
      have ho := hobs_bnd t ht
      dsimp only [M₂]
      linarith
    have hx₁_abs : |x₁ t| ≤ M₁ := by
      rw [abs_of_nonneg (hx₁_in t ht).1]
      exact (hx₁_in t ht).2
    exact (norm_stateVec_le_add (x₁ t) (x₂ t)).trans (add_le_add hx₁_abs hx₂_le)

/-- **Corollary 1 (Part 1, ISS of the norm observer)**: The norm observer `x̂₂(t)` (`eq:hatX2_1`)
is input-to-state stable (ISS) with respect to the plant output `y(t) = x₁(t)`: for any `t ≥ 0`
and `M ≥ 0` with `|y(s)| ≤ M` on `[0, t]`,
`|x̂₂(t)| ≤ e^{-λ t} |x̂₂(0)| + (γ / λ) M`. -/
theorem norm_observer_iss {obs : ObserverParams} {y xhat₂ : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0))
    (hobs : IsNormObserver obs y xhat₂)
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hy_bound : ∀ s ∈ Icc (0 : ℝ) t, |y s| ≤ M) :
    |xhat₂ t| ≤ Real.exp (-obs.lam * t) * |xhat₂ 0| + (obs.gamma / obs.lam) * M := by
  have h := (linear_ode_iss_bound obs.hlam_pos (mul_nonneg obs.hgamma_pos.le hM) ht
    (g := fun s ↦ obs.gamma * |y s|)
    (continuousOn_const.mul hy.abs)
    (fun s hs ↦ hobs.hasDerivAt hs)
    (fun s hs ↦ by
      rw [abs_of_nonneg (mul_nonneg obs.hgamma_pos.le (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hy_bound s hs) obs.hgamma_pos.le)).2
  refine h.trans_eq ?_
  ring

/-- **Corollary 1 (Part 2, Exponential convergence of the full state)**: Under the closed-loop
hypotheses of `drug_delivery_output_stabilization`, both `x₁(t)` and `x₂(t)` (and hence the full
state vector `x(t) = [x₁(t), x₂(t)]ᵀ ∈ EuclideanSpace ℝ (Fin 2)`) converge exponentially to zero
as `t → ∞`. -/
theorem closed_loop_full_state_exp_convergence {p : PlantParams} {obs : ObserverParams}
    {ctrl : ControlParams} {x₁ x₂ xhat₂ : ℝ → ℝ}
    (hobs_valid : obs.ValidFor p)
    (hctrl_valid : ctrl.ValidFor p (x₂ 0) (xhat₂ 0))
    (hx₁₀ : x₁ 0 ∈ Ico 0 p.K)
    (hcl : IsClosedLoop p obs ctrl x₁ x₂ xhat₂) :
    ∃ C₁ C₂ α : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < α ∧
      ∀ t ∈ Ici (0 : ℝ),
        |x₁ t| ≤ C₁ * Real.exp (-α * t) ∧
        |x₂ t| ≤ C₂ * Real.exp (-α * t) ∧
        ‖stateVec (x₁ t) (x₂ t)‖ ≤ (C₁ + C₂) * Real.exp (-α * t) := by
  have hthm := drug_delivery_output_stabilization hobs_valid hctrl_valid hx₁₀ hcl
  rcases hthm with ⟨hδ_pos, houtput, _⟩
  let δ := ctrl.decayRate (x₂ 0) (xhat₂ 0)
  let C₁ : ℝ := x₁ 0 / (1 - x₁ 0 / p.K)
  have hden_pos : 0 < 1 - x₁ 0 / p.K := sub_pos.mpr ((div_lt_one p.hK).mpr hx₁₀.2)
  have hC₁_nonneg : 0 ≤ C₁ := div_nonneg hx₁₀.1 hden_pos.le
  have hx₁_cont : ContinuousOn x₁ (Ici 0) :=
    fun t ht ↦ (hcl.plantSolution.hasDerivAt_x₁ ht).continuousAt.continuousWithinAt
  have hg_decay : ∀ s ∈ Ici (0 : ℝ),
      abs (obs.gamma * |x₁ s|) ≤ (obs.gamma * C₁) * Real.exp (-δ * s) := by
    intro s hs
    rcases houtput s hs with ⟨hs_in, _, _, hscaled, _⟩
    rw [abs_of_nonneg (mul_nonneg obs.hgamma_pos.le (abs_nonneg _)), abs_of_nonneg hs_in.1]
    calc
      obs.gamma * x₁ s ≤ obs.gamma * (C₁ * Real.exp (-δ * s)) :=
        mul_le_mul_of_nonneg_left hscaled obs.hgamma_pos.le
      _ = (obs.gamma * C₁) * Real.exp (-δ * s) := by ring
  have hiss_exp := linear_ode_exp_decay_of_input_decay obs.hlam_pos hδ_pos
    (mul_nonneg obs.hgamma_pos.le hC₁_nonneg)
    (g := fun s ↦ obs.gamma * |x₁ s|)
    (continuousOn_const.mul hx₁_cont.abs)
    (fun s hs ↦ hcl.normObserver.hasDerivAt hs)
    hg_decay
  let α : ℝ := min obs.lam δ / 2
  rcases hiss_exp with ⟨hα_pos, hxhat₂_decay⟩
  have hα_le_lam : α ≤ obs.lam := by
    dsimp only [α]
    linarith [min_le_left obs.lam δ]
  have hα_le_δ : α ≤ δ := by
    dsimp only [α]
    linarith [min_le_right obs.lam δ]
  let C₂ : ℝ := |xhat₂ 0| + 2 * (obs.gamma * C₁) / obs.lam + (|x₂ 0| + |xhat₂ 0|)
  have hC₂_nonneg : 0 ≤ C₂ := by
    have := obs.hlam_pos
    have := obs.hgamma_pos
    positivity
  have hobs_bnd :=
    norm_observer_bound hobs_valid ⟨hx₁₀.1, hx₁₀.2.le⟩ hcl.plantSolution hcl.normObserver
  refine ⟨C₁, C₂, α, hC₁_nonneg, hC₂_nonneg, hα_pos, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  rcases houtput t ht with ⟨ht_in, _, _, hscaled, _⟩
  have hx₁_exp : |x₁ t| ≤ C₁ * Real.exp (-α * t) := by
    rw [abs_of_nonneg ht_in.1]
    have hle : -δ * t ≤ -α * t := by
      change -ctrl.decayRate (x₂ 0) (xhat₂ 0) * t ≤ -α * t
      have : α ≤ ctrl.decayRate (x₂ 0) (xhat₂ 0) := hα_le_δ
      nlinarith
    exact hscaled.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hC₁_nonneg)
  have htr_exp : observerTransient obs.lam (x₂ 0) (xhat₂ 0) t ≤
      (|x₂ 0| + |xhat₂ 0|) * Real.exp (-α * t) := by
    rw [observerTransient_apply, mul_comm]
    have hle : -obs.lam * t ≤ -α * t := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
  have hx₂_exp : |x₂ t| ≤ C₂ * Real.exp (-α * t) := by
    have h1 := hobs_bnd t ht
    have h2 := hxhat₂_decay t ht
    dsimp only [C₂]
    calc
      |x₂ t| ≤ |xhat₂ t| + observerTransient obs.lam (x₂ 0) (xhat₂ 0) t := h1
      _ ≤ (|xhat₂ 0| + 2 * (obs.gamma * C₁) / obs.lam) * Real.exp (-α * t) +
            (|x₂ 0| + |xhat₂ 0|) * Real.exp (-α * t) := add_le_add h2 htr_exp
      _ = (|xhat₂ 0| + 2 * (obs.gamma * C₁) / obs.lam + (|x₂ 0| + |xhat₂ 0|)) *
            Real.exp (-α * t) := by ring
  have hvec_exp : ‖stateVec (x₁ t) (x₂ t)‖ ≤ (C₁ + C₂) * Real.exp (-α * t) := by
    calc
      ‖stateVec (x₁ t) (x₂ t)‖ ≤ |x₁ t| + |x₂ t| := norm_stateVec_le_add (x₁ t) (x₂ t)
      _ ≤ C₁ * Real.exp (-α * t) + C₂ * Real.exp (-α * t) := add_le_add hx₁_exp hx₂_exp
      _ = (C₁ + C₂) * Real.exp (-α * t) := by ring
  exact ⟨hx₁_exp, hx₂_exp, hvec_exp⟩

/-- Constant-dosage stabilization remark (`eq:u2`, Section 5.2): when all plant parameters are
known and `u(t) = (r₀ + βₘ √(wₘ / 2) + δ) / βd` (`δ > 0`) is applied for all `t ≥ 0` with
`y(0) = x₁(0) ∈ [0, K)`, the growth rate satisfies `r(t) ≤ -δ` and `y(t)` decays exponentially
with `y(t) ≤ (y(0) / (1 - y(0)/K)) e^{-δ t}` and `y(t) ≤ y(0) e^{-δ(1 - y(0)/K) t}`. -/
theorem constant_dosage_output_stabilization {p : PlantParams} {x₁ x₂ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hx₁₀ : x₁ 0 ∈ Ico 0 p.K)
    (hsol : IsPlantSolution p x₁ x₂
      (fun _ ↦ (p.r₀ + p.βₘ * Real.sqrt (p.wₘ / 2) + δ) / p.βd)) :
    ∀ t ∈ Ici (0 : ℝ),
      x₁ t ≤ bernoulliUpper p.K δ (x₁ 0) t ∧
      x₁ t ≤ (x₁ 0 / (1 - x₁ 0 / p.K)) * Real.exp (-δ * t) ∧
      x₁ t ≤ x₁ 0 * Real.exp (-(δ * (1 - x₁ 0 / p.K)) * t) := by
  have hx₁_in := plant_population_mem_Icc hsol ⟨hx₁₀.1, hx₁₀.2.le⟩
  have hgauss_bound : ∀ z : ℝ, z * Real.exp (-(z ^ 2 / p.wₘ)) ≤ Real.sqrt (p.wₘ / 2) := by
    intro z
    rcases le_or_gt z 0 with hz | hz
    · have hnonpos : z * Real.exp (-(z ^ 2 / p.wₘ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hz (Real.exp_nonneg _)
      exact hnonpos.trans (Real.sqrt_nonneg _)
    · have h2 : 2 * (z / Real.sqrt p.wₘ) ^ 2 ≤ Real.exp ((z / Real.sqrt p.wₘ) ^ 2) ^ 2 := by
        have hstep : 1 + (z / Real.sqrt p.wₘ) ^ 2 ≤ Real.exp ((z / Real.sqrt p.wₘ) ^ 2) := by
          linarith [Real.add_one_le_exp ((z / Real.sqrt p.wₘ) ^ 2)]
        have hsq_nonneg : 0 ≤ (z / Real.sqrt p.wₘ) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg ((z / Real.sqrt p.wₘ) ^ 2)]
      have hsq_eq : (z / Real.sqrt p.wₘ) ^ 2 = z ^ 2 / p.wₘ := by
        rw [div_pow, Real.sq_sqrt p.hwₘ.le]
      rw [hsq_eq] at h2
      have hprod_sq : (z * Real.exp (-(z ^ 2 / p.wₘ))) ^ 2 ≤ (Real.sqrt (p.wₘ / 2)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith [p.hwₘ]), mul_pow, Real.exp_neg, inv_pow,
          mul_inv_le_iff₀ (pow_pos (Real.exp_pos _) 2)]
        have hmul := mul_le_mul_of_nonneg_left h2 (p.hwₘ.le)
        have hcancel : p.wₘ * (2 * (z ^ 2 / p.wₘ)) = 2 * z ^ 2 := by
          field_simp [p.hwₘ.ne']
        nlinarith
      nlinarith [Real.sqrt_nonneg (p.wₘ / 2),
        mul_nonneg hz.le (Real.exp_nonneg (-(z ^ 2 / p.wₘ)))]
  have hx₁_ineq : ∀ t ∈ Ici (0 : ℝ),
      plantDrift₁ p (x₁ t) (x₂ t) ((p.r₀ + p.βₘ * Real.sqrt (p.wₘ / 2) + δ) / p.βd) ≤
        -δ * x₁ t * (1 - x₁ t / p.K) := by
    intro t ht
    rw [plantDrift₁_apply, growthRate_apply]
    have hx₁_le1 : x₁ t / p.K ≤ 1 := (div_le_one p.hK).mpr (hx₁_in t ht).2
    have h1 : p.r₀ * (x₁ t / p.K) ≤ p.r₀ := by nlinarith [p.hr₀]
    have h2 : p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) ≤ p.βₘ * Real.sqrt (p.wₘ / 2) := by
      have := mul_le_mul_of_nonneg_left (hgauss_bound (x₂ t)) p.hβₘ.le
      linarith [show p.βₘ * (x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ))) =
        p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) by ring]
    have h3 : p.βd * ((p.r₀ + p.βₘ * Real.sqrt (p.wₘ / 2) + δ) / p.βd) =
        p.r₀ + p.βₘ * Real.sqrt (p.wₘ / 2) + δ := by
      field_simp [p.hβd.ne']
    have hrate_le :
        p.r₀ * (x₁ t / p.K) + p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) -
          p.βd * ((p.r₀ + p.βₘ * Real.sqrt (p.wₘ / 2) + δ) / p.βd) ≤ -δ := by
      linarith
    have hfac : 0 ≤ x₁ t * (1 - x₁ t / p.K) :=
      mul_nonneg (hx₁_in t ht).1 (sub_nonneg.mpr hx₁_le1)
    calc
      (p.r₀ * (x₁ t / p.K) + p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) -
          p.βd * ((p.r₀ + p.βₘ * Real.sqrt (p.wₘ / 2) + δ) / p.βd)) *
        x₁ t * (1 - x₁ t / p.K)
        = (p.r₀ * (x₁ t / p.K) + p.βₘ * x₂ t * Real.exp (-(x₂ t ^ 2 / p.wₘ)) -
            p.βd * ((p.r₀ + p.βₘ * Real.sqrt (p.wₘ / 2) + δ) / p.βd)) *
          (x₁ t * (1 - x₁ t / p.K)) := by ring
      _ ≤ (-δ) * (x₁ t * (1 - x₁ t / p.K)) := mul_le_mul_of_nonneg_right hrate_le hfac
      _ = -δ * x₁ t * (1 - x₁ t / p.K) := by ring
  have hbern := bernoulli_decay_bound p.hK hδ hx₁₀.1 hx₁₀.2 le_rfl hx₁_in
    (fun t ht ↦ hsol.hasDerivAt_x₁ ht) hx₁_ineq
  intro t ht
  rcases hbern t ht with ⟨hb1, _, hb3, hb4⟩
  exact ⟨hb1, hb3, hb4⟩

end Papers.arxiv_2408_12573
