/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Lin Xiao, "An Adaptive
   Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes", arXiv:2407.04358,
   https://arxiv.org/abs/2407.04358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04358.Deterministic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Preliminary NGN Inequalities, Step Decompositions, and Pointwise Descent Bounds

Formalizes Section 4.1 (`\label{lemma:NGN_lemma}`, and the
`\label{eq:delta-choice}` parameter-selection remark), the time-dependent analogues in
Section 4.3, the deterministic stepsize decomposition
`γ = ρ + ε` with coefficients `T₀`, `T₁`, `T₂` from Section 4.2.2, the sharp annealed
regime split and harmonic-sum bound `(2 / 3) * H_K ≤ ln (K + 1)` / `(4 / 6) * H_K ≤ ln (K + 1)`
used to repair the proof of `\label{thm:stoc_cvx_dec}`, and the one-step pointwise SPS
inequalities for `\label{thm:loizou}`.

## Source correspondence

Read against `main.tex` (`arXiv:2407.04358`):

* `\label{lemma:NGN_lemma}` and `\label{lemma:NGN_lemma_decreasing}`:
  `ngnStepsize_mul_norm_grad_sq`, `ngnStepsize_sq_mul_norm_grad_sq_eq`,
  `ngnStepsize_mul_norm_grad_sq_annealed`.
* `\label{lemma:step_bounds_decreasing}`: `ngnStepsize_annealed_mem_Icc`.
* `\label{eq:delta-choice}` (Remark): `ngn_delta_param_general`, `ngn_delta_param_A_le`,
  `ngn_delta_param_B_le`.
* `\label{lemma:fundamental_NGN}` and `\label{lemma:fundamental_NGN_decreasing}`:
  `fundamental_ngn_ineq_of_lower`, `fundamental_ngn_ineq`,
  `fundamental_ngn_ineq_vanishing_pos_err`, `fundamental_ngn_ineq_annealed`.
* `\label{eq:T_0}`,
  `\label{eq:local_exp_convex}`: `ngnRho`, `ngnT0`, `ngnT1`, `ngnT2`, `ngnEta`, `ngnAnnealedT0`,
  `ngn_eps_bounds`, `ngn_one_step_convex_pointwise`, `ngn_one_step_inner_pointwise`,
  `ngn_one_step_convex_annealed_pointwise`.
* Harmonics & root sums for repaired `\label{thm:stoc_cvx_dec}`: `harmonic_sum_le_three_halves_log`,
  `sum_inv_sqrt_succ_ge`, `two_mul_sqrt_sub_one_le_sum_inv_sqrt_succ`.
* One-step SPS bounds for `\label{thm:loizou}`: `sps_one_step_inner_pointwise`,
  `sps_one_step_convex_pointwise`.

## Formalization Notes

See `README.md#formalization-notes` regarding the proof step `H_K ≤ ln (K + 1)` in
`\label{thm:stoc_cvx_dec}`, which fails for all `K ≥ 1`; `ngn_one_step_convex_annealed_pointwise`
and `harmonic_sum_le_three_halves_log` establish the theorem statement cleanly without it.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04358

open Real Set
open scoped RealInnerProductSpace

section FundamentalLemmas

variable {H : Type*} [NormedAddCommGroup H]

/-- **Fundamental Equality (pointwise form):** for `σ > 0` and either `0 < f x` or
`f x = 0 ∧ g x = 0`, `ngnStepsize σ f g x * ‖g x‖^2 = 2 * ((σ - ngnStepsize σ f g x) / σ) * f x`.
Note that the assumption `f x = 0 → g x = 0` (automatically satisfied by nonnegative `L`-smooth
functions) avoids the totalized-division mismatch when `f x = 0` and `g x ≠ 0`. -/
theorem ngnStepsize_mul_norm_grad_sq_of_pos {σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    {x : H} (hf : 0 < f x ∨ (f x = 0 ∧ g x = 0)) :
    ngnStepsize σ f g x * ‖g x‖ ^ 2 = 2 * ((σ - ngnStepsize σ f g x) / σ) * f x := by
  rcases hf with hpos | ⟨hf0, hg0⟩
  · have hden : 0 < 1 + (σ / (2 * f x)) * ‖g x‖ ^ 2 := by positivity
    rw [ngnStepsize_def]
    field_simp [hσ.ne', hpos.ne', hden.ne']
    ring
  · simp [hf0, hg0]

variable [InnerProductSpace ℝ H]

/-- **Lemma `NGN_lemma` (Fundamental Equality):** for any nonnegative `L`-smooth function
`f : H → ℝ` and `σ > 0`, `γ * ‖g x‖^2 = 2 * ((σ - γ) / σ) * f x`. -/
theorem ngnStepsize_mul_norm_grad_sq {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (x : H) :
    ngnStepsize σ f g x * ‖g x‖ ^ 2 = 2 * ((σ - ngnStepsize σ f g x) / σ) * f x := by
  refine ngnStepsize_mul_norm_grad_sq_of_pos hσ ?_
  rcases (hf_nonneg x).eq_or_lt with h0 | hpos
  · exact Or.inr ⟨h0.symm, grad_eq_zero_of_obj_eq_zero hsmooth hf_nonneg h0.symm⟩
  · exact Or.inl hpos

/-- Squared-stepsize variant of `ngnStepsize_mul_norm_grad_sq`. -/
theorem ngnStepsize_sq_mul_norm_grad_sq_eq {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (x : H) :
    ngnStepsize σ f g x ^ 2 * ‖g x‖ ^ 2 =
      2 * ngnStepsize σ f g x * ((σ - ngnStepsize σ f g x) / σ) * f x := by
  have h := congrArg (ngnStepsize σ f g x * ·)
    (ngnStepsize_mul_norm_grad_sq hσ hsmooth hf_nonneg x)
  linarith [sq (ngnStepsize σ f g x)]

/-- **Lemma `step_bounds_decreasing`:** time-dependent stepsize range for `σ_k > 0`. -/
theorem ngnStepsize_annealed_mem_Icc {L : ℝ} {σ : ℕ → ℝ} (hσ : ∀ k, 0 < σ k) {f : H → ℝ}
    {g : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y)
    (k : ℕ) (x : H) :
    ngnStepsize (σ k) f g x ∈ Icc (σ k / (1 + σ k * L)) (σ k) :=
  ngnStepsize_mem_Icc (hσ k) hsmooth hf_nonneg x

/-- **Lemma `NGN_lemma_decreasing`:** time-dependent fundamental equality for `σ_k > 0`. -/
theorem ngnStepsize_mul_norm_grad_sq_annealed {L : ℝ} {σ : ℕ → ℝ} (hσ : ∀ k, 0 < σ k)
    {f : H → ℝ} {g : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hf_nonneg : ∀ y : H, 0 ≤ f y) (k : ℕ) (x : H) :
    ngnStepsize (σ k) f g x * ‖g x‖ ^ 2 =
      2 * ((σ k - ngnStepsize (σ k) f g x) / σ k) * f x :=
  ngnStepsize_mul_norm_grad_sq (hσ k) hsmooth hf_nonneg x

end FundamentalLemmas

section DeltaParameterAnalysis

/-- General parameter-selection lemma (`Remark` after `\label{lemma:fundamental_NGN}`): if `0 <
σ`, `0 < L`, `σ * L / (1 + σ * L) ≤ α`, `δ ≤ α`, and
`1 - α / (L * σ) ≤ δ`, then for every `γ ∈ [σ / (1 + σ * L), σ]`,
`δ * ((σ - γ) / σ) + (1 - δ) * L * γ ≤ α`. -/
theorem ngn_delta_param_general {σ L γ α δ : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (hγ : γ ∈ Icc (σ / (1 + σ * L)) σ) (hδ_le : δ ≤ α)
    (hδ_ge : 1 - α / (L * σ) ≤ δ) :
    δ * ((σ - γ) / σ) + (1 - δ) * L * γ ≤ α := by
  have h1 : (1 - δ) * L * σ ≤ α := by
    have hLσ : 0 < L * σ := mul_pos hL hσ
    have hdiv : 1 - δ ≤ α / (L * σ) := by linarith
    calc (1 - δ) * L * σ = (1 - δ) * (L * σ) := by ring
      _ ≤ (α / (L * σ)) * (L * σ) := mul_le_mul_of_nonneg_right hdiv hLσ.le
      _ = α := div_mul_cancel₀ α hLσ.ne'
  have hlin : δ * ((σ - γ) / σ) + (1 - δ) * L * γ =
      ((1 - δ) * L * σ - δ) * (γ / σ) + δ := by
    field_simp [hσ.ne']
    ring
  rw [hlin]
  rcases le_or_gt ((1 - δ) * L * σ - δ) 0 with hc | hc
  · have hγ_nn : 0 ≤ γ / σ := div_nonneg ((div_nonneg hσ.le (by positivity)).trans hγ.1) hσ.le
    have hmul : ((1 - δ) * L * σ - δ) * (γ / σ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hγ_nn
    linarith
  · have hγ_le : γ / σ ≤ 1 := (div_le_one hσ).2 hγ.2
    have hmul : ((1 - δ) * L * σ - δ) * (γ / σ) ≤ (1 - δ) * L * σ - δ :=
      mul_le_of_le_one_right hc.le hγ_le
    linarith

/-- Coefficient `A(δ)` bound for the canonical choice `δ = (2 * σ * L - 1) / (2 * σ * L + 1)`:
for `0 < σ`, `0 ≤ L`, and `γ ∈ [σ / (1 + σ * L), σ]`,
`δ * ((σ - γ) / σ) + (1 - δ) * L * γ ≤ (2 * σ * L) / (1 + 2 * σ * L)`. -/
theorem ngn_delta_param_A_le {σ L γ : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) (hγ : γ ≤ σ) :
    let δ := (2 * σ * L - 1) / (2 * σ * L + 1)
    δ * ((σ - γ) / σ) + (1 - δ) * L * γ ≤ 2 * σ * L / (1 + 2 * σ * L) := by
  intro δ
  have hden : 0 < 2 * σ * L + 1 := by positivity
  have hid : δ * ((σ - γ) / σ) + (1 - δ) * L * γ =
      (2 * σ * L - 1) / (2 * σ * L + 1) + γ / ((2 * σ * L + 1) * σ) := by
    dsimp only [δ]
    field_simp [hden.ne', hσ.ne']
    ring
  rw [hid]
  have hγ_le : γ / ((2 * σ * L + 1) * σ) ≤ σ / ((2 * σ * L + 1) * σ) :=
    div_le_div_of_nonneg_right hγ (by positivity)
  have hright : (2 * σ * L - 1) / (2 * σ * L + 1) + σ / ((2 * σ * L + 1) * σ) =
      2 * σ * L / (1 + 2 * σ * L) := by
    field_simp [hden.ne', hσ.ne']
    ring
  linarith

/-- Error coefficient `B(δ)` bound for `δ = (2 * σ * L - 1) / (2 * σ * L + 1)`:
for `0 < σ`, `0 ≤ L`, and `γ ∈ [σ / (1 + σ * L), σ]`,
`2 * γ * δ * ((σ - γ) / σ) ≤ (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 δ`. -/
theorem ngn_delta_param_B_le {σ L γ : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (hγ : γ ∈ Icc (σ / (1 + σ * L)) σ) :
    let δ := (2 * σ * L - 1) / (2 * σ * L + 1)
    2 * γ * δ * ((σ - γ) / σ) ≤
      (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) := by
  intro δ
  have hγ_nn : 0 ≤ γ := (div_nonneg hσ.le (by positivity)).trans hγ.1
  have hσγ_nn : 0 ≤ (σ - γ) / σ := div_nonneg (sub_nonneg.2 hγ.2) hσ.le
  rcases le_or_gt (σ * L) (1 / 2) with hhalf | hhalf
  · have hδ_nonpos : δ ≤ 0 := by
      dsimp only [δ]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hmax : max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) = 0 := max_eq_left hδ_nonpos
    rw [hmax, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hγ_nn) hδ_nonpos) hσγ_nn
  · have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact div_pos (by linarith) (by positivity)
    have hmax : max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) = δ := max_eq_right hδ_pos.le
    rw [hmax]
    have hσγ_le : (σ - γ) / σ ≤ (σ * L) / (1 + σ * L) := by
      have h1 : σ - γ ≤ σ - σ / (1 + σ * L) := sub_le_sub_left hγ.1 σ
      have h2 : (σ - σ / (1 + σ * L)) / σ = (σ * L) / (1 + σ * L) := by
        have hden : 0 < 1 + σ * L := by positivity
        field_simp [hσ.ne', hden.ne']
        ring
      exact (div_le_div_of_nonneg_right h1 hσ.le).trans_eq h2
    have hfac1 : 2 * γ * δ ≤ 2 * σ * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ.2 zero_le_two) hδ_pos.le
    calc 2 * γ * δ * ((σ - γ) / σ)
        ≤ (2 * σ * δ) * ((σ - γ) / σ) := mul_le_mul_of_nonneg_right hfac1 hσγ_nn
      _ ≤ (2 * σ * δ) * ((σ * L) / (1 + σ * L)) :=
            mul_le_mul_of_nonneg_left hσγ_le (by positivity)
      _ = (2 * σ ^ 2 * L / (1 + σ * L)) * δ := by ring

end DeltaParameterAnalysis

section FundamentalInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Generalized Fundamental Inequality (`lemma:fundamental_NGN` without convexity):**
for any nonnegative `L`-smooth function `f : H → ℝ` bounded below by `fStar ≥ 0`,
for every `σ > 0` and `x : H`:
`γ^2 * ‖g x‖^2 ≤ (4 σ L / (1 + 2 σ L)) * γ * (f x - fStar) +`
`(2 σ^2 L / (1 + σ L)) * max 0 ((2σL-1)/(2σL+1)) * fStar`. -/
theorem fundamental_ngn_ineq_of_lower {L σ fStar : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y)
    (hfStar : 0 ≤ fStar) (hmin : ∀ y : H, fStar ≤ f y) (x : H) :
    ngnStepsize σ f g x ^ 2 * ‖g x‖ ^ 2 ≤
      (4 * σ * L / (1 + 2 * σ * L)) * ngnStepsize σ f g x * (f x - fStar) +
        (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) * fStar := by
  set γ := ngnStepsize σ f g x
  have hL : 0 ≤ L := hsmooth.nonneg
  have hγ_Icc : γ ∈ Icc (σ / (1 + σ * L)) σ := ngnStepsize_mem_Icc hσ hsmooth hf_nonneg x
  have hγ_nn : 0 ≤ γ := (div_nonneg hσ.le (by positivity)).trans hγ_Icc.1
  have hself : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
    rcases hL.eq_or_lt with hL0 | hLpos
    · have h0 : ‖g x‖ ^ 2 ≤ 2 * L * f x := norm_grad_sq_le_two_mul_of_nonneg hsmooth hf_nonneg x
      rw [← hL0] at h0 ⊢
      simpa using h0
    · exact TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
        (hsmooth.apply_le_add_inner_add_div_norm_sq x) hmin
  have hq1 : γ ^ 2 * ‖g x‖ ^ 2 ≤ 2 * L * γ ^ 2 * (f x - fStar) := by
    have hmul := mul_le_mul_of_nonneg_left hself (sq_nonneg γ)
    linarith
  have hq2 : γ ^ 2 * ‖g x‖ ^ 2 = 2 * γ * ((σ - γ) / σ) * f x :=
    ngnStepsize_sq_mul_norm_grad_sq_eq hσ hsmooth hf_nonneg x
  set δ := (2 * σ * L - 1) / (2 * σ * L + 1)
  have hδ_le_one : 0 ≤ 1 - δ := by
    dsimp only [δ]
    have hden : 0 < 2 * σ * L + 1 := by positivity
    rw [sub_nonneg, div_le_one hden]
    linarith
  have hcomb : γ ^ 2 * ‖g x‖ ^ 2 ≤
      2 * δ * γ * ((σ - γ) / σ) * f x + 2 * (1 - δ) * L * γ ^ 2 * (f x - fStar) := by
    have h1 := mul_le_mul_of_nonneg_left hq1 hδ_le_one
    have h2 : δ * (γ ^ 2 * ‖g x‖ ^ 2) = 2 * δ * γ * ((σ - γ) / σ) * f x := by
      rw [hq2]; ring
    linarith
  have hsplit : 2 * δ * γ * ((σ - γ) / σ) * f x + 2 * (1 - δ) * L * γ ^ 2 * (f x - fStar) =
      2 * γ * (δ * ((σ - γ) / σ) + (1 - δ) * L * γ) * (f x - fStar) +
        (2 * γ * δ * ((σ - γ) / σ)) * fStar := by ring
  rw [hsplit] at hcomb
  have hA := ngn_delta_param_A_le hσ hL hγ_Icc.2
  have hA_mul : 2 * γ * (δ * ((σ - γ) / σ) + (1 - δ) * L * γ) * (f x - fStar) ≤
      (4 * σ * L / (1 + 2 * σ * L)) * γ * (f x - fStar) := by
    have hfx : 0 ≤ f x - fStar := sub_nonneg.2 (hmin x)
    have h2γ : 0 ≤ 2 * γ * (f x - fStar) := by positivity
    calc 2 * γ * (δ * ((σ - γ) / σ) + (1 - δ) * L * γ) * (f x - fStar)
        = (δ * ((σ - γ) / σ) + (1 - δ) * L * γ) * (2 * γ * (f x - fStar)) := by ring
      _ ≤ (2 * σ * L / (1 + 2 * σ * L)) * (2 * γ * (f x - fStar)) :=
            mul_le_mul_of_nonneg_right hA h2γ
      _ = (4 * σ * L / (1 + 2 * σ * L)) * γ * (f x - fStar) := by ring
  have hB := ngn_delta_param_B_le hσ hL hγ_Icc
  have hB_mul : (2 * γ * δ * ((σ - γ) / σ)) * fStar ≤
      (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) * fStar :=
    mul_le_mul_of_nonneg_right hB hfStar
  exact hcomb.trans (add_le_add hA_mul hB_mul)

/-- **Fundamental Inequality** (`fStar := sInf (Set.range f)`), generalizing the convex statement
to any nonnegative `L`-smooth function `f : H → ℝ`. -/
theorem fundamental_ngn_ineq {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (x : H) :
    let fStar := sInf (Set.range f)
    ngnStepsize σ f g x ^ 2 * ‖g x‖ ^ 2 ≤
      (4 * σ * L / (1 + 2 * σ * L)) * ngnStepsize σ f g x * (f x - fStar) +
        (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) * fStar := by
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hf_nonneg y⟩
  have hfStar_nn : 0 ≤ sInf (Set.range f) := le_csInf (Set.range_nonempty f) (by
    rintro _ ⟨y, rfl⟩; exact hf_nonneg y)
  exact fundamental_ngn_ineq_of_lower hσ hsmooth hf_nonneg hfStar_nn
    (fun y ↦ csInf_le hbdd (mem_range_self y)) x

/-- Vanishing-error case of `fundamental_ngn_ineq`: whenever `σ * L ≤ 1 / 2` (i.e. `σ ≤ 1 / (2 L)`
for `L > 0`) or `sInf (Set.range f) = 0`, the last error term vanishes identically. -/
theorem fundamental_ngn_ineq_vanishing_pos_err {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y)
    (hvanish : σ * L ≤ 1 / 2 ∨ sInf (Set.range f) = 0) (x : H) :
    let fStar := sInf (Set.range f)
    ngnStepsize σ f g x ^ 2 * ‖g x‖ ^ 2 ≤
      (4 * σ * L / (1 + 2 * σ * L)) * ngnStepsize σ f g x * (f x - fStar) := by
  have hbase := fundamental_ngn_ineq hσ hsmooth hf_nonneg x
  have hL : 0 ≤ L := hsmooth.nonneg
  have hzero :
      (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) *
        sInf (Set.range f) = 0 := by
    rcases hvanish with hsmall | hf0
    · have hneg : (2 * σ * L - 1) / (2 * σ * L + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [max_eq_left hneg, mul_zero, zero_mul]
    · rw [hf0, mul_zero]
  linarith

/-- **Time-dependent Fundamental Inequality** for any schedule `σ : ℕ → ℝ` with `σ k > 0`. -/
theorem fundamental_ngn_ineq_annealed {L : ℝ} {σ : ℕ → ℝ} (hσ : ∀ k, 0 < σ k) {f : H → ℝ}
    {g : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y)
    (k : ℕ) (x : H) :
    let fStar := sInf (Set.range f)
    ngnStepsize (σ k) f g x ^ 2 * ‖g x‖ ^ 2 ≤
      (4 * σ k * L / (1 + 2 * σ k * L)) * ngnStepsize (σ k) f g x * (f x - fStar) +
        (2 * (σ k) ^ 2 * L / (1 + σ k * L)) *
          max 0 ((2 * σ k * L - 1) / (2 * σ k * L + 1)) * fStar :=
  fundamental_ngn_ineq (hσ k) hsmooth hf_nonneg x

end FundamentalInequality

section PointwiseStepDecomposition

/-- Deterministic lower-bound offset `ρ = σ / ((1 + 2 σ L) * (1 + σ L))`. -/
@[expose] def ngnRho (σ L : ℝ) : ℝ :=
  σ / ((1 + 2 * σ * L) * (1 + σ * L))

/-- Defining formula for `ngnRho`. -/
theorem ngnRho_def (σ L : ℝ) :
    ngnRho σ L = σ / ((1 + 2 * σ * L) * (1 + σ * L)) := rfl

/-- Descent coefficient `T₀(σ) = 2 * σ / ((1 + 2 σ L) * (1 + σ L))`. -/
@[expose] def ngnT0 (σ L : ℝ) : ℝ :=
  2 * σ / ((1 + 2 * σ * L) * (1 + σ * L))

/-- Defining formula for `ngnT0`. -/
theorem ngnT0_def (σ L : ℝ) :
    ngnT0 σ L = 2 * σ / ((1 + 2 * σ * L) * (1 + σ * L)) := rfl

/-- Interpolation-gap coefficient `T₁(σ²) = 6 * L * σ² / (1 + 2 σ L)`. -/
@[expose] def ngnT1 (σ L : ℝ) : ℝ :=
  6 * L * σ ^ 2 / (1 + 2 * σ * L)

/-- Defining formula for `ngnT1`. -/
theorem ngnT1_def (σ L : ℝ) :
    ngnT1 σ L = 6 * L * σ ^ 2 / (1 + 2 * σ * L) := rfl

/-- Position-gap coefficient `T₂(σ²) = (2 σ² L / (1 + σ L)) * max 0 ((2 σ L - 1)/(2 σ L + 1))`. -/
@[expose] def ngnT2 (σ L : ℝ) : ℝ :=
  (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1))

/-- Defining formula for `ngnT2`. -/
theorem ngnT2_def (σ L : ℝ) :
    ngnT2 σ L = (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) := rfl

/-- Effective convex rate constant `η_σ = 2 σ / (1 + 2 σ L)²`. -/
@[expose] def ngnEta (σ L : ℝ) : ℝ :=
  2 * σ / (1 + 2 * σ * L) ^ 2

/-- Defining formula for `ngnEta`. -/
theorem ngnEta_def (σ L : ℝ) :
    ngnEta σ L = 2 * σ / (1 + 2 * σ * L) ^ 2 := rfl

theorem ngnRho_pos {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) : 0 < ngnRho σ L := by
  rw [ngnRho_def]; positivity

theorem ngnT0_pos {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) : 0 < ngnT0 σ L := by
  rw [ngnT0_def]; positivity

theorem ngnT1_nonneg {σ L : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L) : 0 ≤ ngnT1 σ L := by
  rw [ngnT1_def]; positivity

theorem ngnT2_nonneg {σ L : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L) : 0 ≤ ngnT2 σ L := by
  rw [ngnT2_def]; positivity

theorem ngnEta_pos {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) : 0 < ngnEta σ L := by
  rw [ngnEta_def]; positivity

theorem ngnT0_eq_two_mul_ngnRho (σ L : ℝ) :
    ngnT0 σ L = 2 * ngnRho σ L := by
  rw [ngnT0_def, ngnRho_def]; ring

theorem ngnEta_le_ngnT0 {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    ngnEta σ L ≤ ngnT0 σ L := by
  rw [ngnEta_def, ngnT0_def, sq]
  have h1 : 0 < (1 + 2 * σ * L) * (1 + σ * L) := by positivity
  refine div_le_div_of_nonneg_left (by positivity) h1 ?_
  exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hσ.le hL]) (by positivity)

theorem ngnT1_div_ngnT0 {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    ngnT1 σ L / ngnT0 σ L = 3 * σ * L * (1 + σ * L) := by
  have h1 : 1 + 2 * σ * L ≠ 0 := by positivity
  have h2 : 1 + σ * L ≠ 0 := by positivity
  rw [ngnT1_def, ngnT0_def]
  field_simp [hσ.ne', h1, h2]
  ring

theorem ngnT2_div_ngnT0 {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    ngnT2 σ L / ngnT0 σ L = σ * L * max 0 (2 * σ * L - 1) := by
  have h1 : 1 + 2 * σ * L ≠ 0 := by positivity
  have h2 : 1 + σ * L ≠ 0 := by positivity
  rw [ngnT2_def, ngnT0_def]
  have hmax : (2 * σ * L + 1) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) =
      max 0 (2 * σ * L - 1) := by
    have h1' : 2 * σ * L + 1 ≠ 0 := by positivity
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_div_cancel₀ _ h1']
  calc ((2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1))) /
        (2 * σ / ((1 + 2 * σ * L) * (1 + σ * L)))
      = σ * L * ((2 * σ * L + 1) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1))) := by
          field_simp [hσ.ne', h1, h2]
          ring
    _ = σ * L * max 0 (2 * σ * L - 1) := by rw [hmax]

/-- Stepsize-decomposition bounds (`eq:bound_epsilon`): for `σ > 0`, `L ≥ 0`, and
`γ ∈ [σ / (1 + σ L), σ]`, setting `ρ = ngnRho σ L` and `ε = γ - ρ`, we have
`0 ≤ ε`, `0 ≤ ε - 2 σ L γ / (1 + 2 σ L)`, and `2 * ε ≤ ngnT1 σ L`. -/
theorem ngn_eps_bounds {σ L γ : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (hγ : γ ∈ Icc (σ / (1 + σ * L)) σ) :
    0 ≤ γ - ngnRho σ L ∧
      0 ≤ (γ - ngnRho σ L) - 2 * σ * L * γ / (1 + 2 * σ * L) ∧
      2 * (γ - ngnRho σ L) ≤ ngnT1 σ L := by
  have h1 : 0 < 1 + 2 * σ * L := by positivity
  have h2 : 0 < 1 + σ * L := by positivity
  have hdom : 0 ≤ (γ - ngnRho σ L) - 2 * σ * L * γ / (1 + 2 * σ * L) := by
    have hcoeff : (γ - ngnRho σ L) - 2 * σ * L * γ / (1 + 2 * σ * L) =
        γ / (1 + 2 * σ * L) - σ / ((1 + 2 * σ * L) * (1 + σ * L)) := by
      rw [ngnRho_def]
      field_simp [h1.ne', h2.ne']
      ring
    rw [hcoeff, sub_nonneg]
    calc σ / ((1 + 2 * σ * L) * (1 + σ * L))
        = (σ / (1 + σ * L)) / (1 + 2 * σ * L) := by
            rw [div_div, mul_comm (1 + σ * L)]
      _ ≤ γ / (1 + 2 * σ * L) := div_le_div_of_nonneg_right hγ.1 h1.le
  have hnonneg : 0 ≤ γ - ngnRho σ L := by
    have hpos_t : 0 ≤ 2 * σ * L * γ / (1 + 2 * σ * L) :=
      div_nonneg (mul_nonneg (by positivity) ((div_nonneg hσ.le h2.le).trans hγ.1)) h1.le
    linarith
  have hupper : 2 * (γ - ngnRho σ L) ≤ ngnT1 σ L := by
    have hle1 : γ - ngnRho σ L ≤ σ - ngnRho σ L := sub_le_sub_right hγ.2 _
    have hid : σ - ngnRho σ L = L * σ ^ 2 * (3 + 2 * σ * L) / ((1 + 2 * σ * L) * (1 + σ * L)) := by
      rw [ngnRho_def]
      field_simp [h1.ne', h2.ne']
      ring
    have hfrac : (3 + 2 * σ * L) / (1 + σ * L) ≤ 3 := by
      rw [div_le_iff₀ h2]
      linarith [mul_nonneg hσ.le hL]
    have hle2 : L * σ ^ 2 * (3 + 2 * σ * L) / ((1 + 2 * σ * L) * (1 + σ * L)) ≤
        3 * L * σ ^ 2 / (1 + 2 * σ * L) := by
      calc L * σ ^ 2 * (3 + 2 * σ * L) / ((1 + 2 * σ * L) * (1 + σ * L))
          = (L * σ ^ 2 / (1 + 2 * σ * L)) * ((3 + 2 * σ * L) / (1 + σ * L)) := by
              rw [div_mul_div_comm]
        _ ≤ (L * σ ^ 2 / (1 + 2 * σ * L)) * 3 :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 3 * L * σ ^ 2 / (1 + 2 * σ * L) := by ring
    have h2hle2 : 2 * (L * σ ^ 2 * (3 + 2 * σ * L) / ((1 + 2 * σ * L) * (1 + σ * L))) ≤
        6 * L * σ ^ 2 / (1 + 2 * σ * L) :=
      (mul_le_mul_of_nonneg_left hle2 zero_le_two).trans_eq (by ring)
    rw [ngnT1_def]
    linarith
  exact ⟨hnonneg, hdom, hupper⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-step pointwise inner-product NGN inequality** (core of `thm:stoc_strong_cvx` and
`thm:stoc_cvx`, keeping `-2 * ρ * ⟪g x, x - xStar⟫` unrelaxed): for nonnegative `L`-smooth
convex `f : H → ℝ`, `fStar ≥ 0` with `∀ y, fStar ≤ f y`, `σ > 0`, and any `x xStar : H`:
`‖ngnStep σ f g x - xStar‖^2 - ‖x - xStar‖^2 ≤
  -2 * ngnRho σ L * ⟪g x, x - xStar⟫ + ngnT1 σ L * (f xStar - fStar) + ngnT2 σ L * fStar`. -/
theorem ngn_one_step_inner_pointwise {L σ fStar : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y)
    (hf_conv : ConvexOn ℝ univ f) (hfStar : 0 ≤ fStar) (hmin : ∀ y : H, fStar ≤ f y)
    (x xStar : H) :
    ‖ngnStep σ f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -2 * ngnRho σ L * ⟪g x, x - xStar⟫ + ngnT1 σ L * (f xStar - fStar) + ngnT2 σ L * fStar := by
  set γ := ngnStepsize σ f g x
  set ρ := ngnRho σ L
  set ε := γ - ρ
  have hL : 0 ≤ L := hsmooth.nonneg
  have hγ_Icc := ngnStepsize_mem_Icc hσ hsmooth hf_nonneg x
  obtain ⟨hε_nn, hε_dom, hε_ub⟩ := ngn_eps_bounds hσ hL hγ_Icc
  have hexp : ‖ngnStep σ f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 =
      -2 * γ * ⟪g x, x - xStar⟫ + γ ^ 2 * ‖g x‖ ^ 2 := by
    rw [ngnStep_def]
    have h := norm_sub_sq_real (x - xStar) (γ • g x)
    rw [show x - γ • g x - xStar = (x - xStar) - γ • g x by abel, h,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [real_inner_comm]
    ring
  have hfund := fundamental_ngn_ineq_of_lower hσ hsmooth hf_nonneg hfStar hmin x
  have hconv_in : f x - f xStar ≤ ⟪g x, x - xStar⟫ := by
    have hc := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
    rw [← neg_sub x xStar, inner_neg_right] at hc
    linarith
  have hsplit : -2 * γ * ⟪g x, x - xStar⟫ =
      -2 * ρ * ⟪g x, x - xStar⟫ - 2 * ε * ⟪g x, x - xStar⟫ := by
    dsimp only [ε]; ring
  have hconv_mul : -2 * ε * ⟪g x, x - xStar⟫ ≤ -2 * ε * (f x - f xStar) := by
    have := mul_le_mul_of_nonneg_left hconv_in (mul_nonneg zero_le_two hε_nn)
    linarith
  have hid_eps : -2 * ε * (f x - f xStar) + (4 * σ * L / (1 + 2 * σ * L)) * γ * (f x - fStar) =
      -2 * (ε - 2 * σ * L * γ / (1 + 2 * σ * L)) * (f x - fStar) + 2 * ε * (f xStar - fStar) := by
    ring
  have hdrop : -2 * (ε - 2 * σ * L * γ / (1 + 2 * σ * L)) * (f x - fStar) ≤ 0 := by
    have hnn : 0 ≤ 2 * (ε - 2 * σ * L * γ / (1 + 2 * σ * L)) * (f x - fStar) :=
      mul_nonneg (mul_nonneg zero_le_two hε_dom) (sub_nonneg.2 (hmin x))
    linarith
  have hgap : 2 * ε * (f xStar - fStar) ≤ ngnT1 σ L * (f xStar - fStar) :=
    mul_le_mul_of_nonneg_right hε_ub (sub_nonneg.2 (hmin xStar))
  rw [hexp, hsplit]
  have hngnT2 : ngnT2 σ L = (2 * σ ^ 2 * L / (1 + σ * L)) *
      max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) := rfl
  rw [← hngnT2] at hfund
  linarith

/-- **One-step pointwise convex NGN inequality (`eq:local_exp_convex`):**
`‖ngnStep σ f g x - xStar‖^2 - ‖x - xStar‖^2 ≤
  -ngnT0 σ L * (f x - f xStar) + ngnT1 σ L * (f xStar - fStar) + ngnT2 σ L * fStar`. -/
theorem ngn_one_step_convex_pointwise {L σ fStar : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y)
    (hf_conv : ConvexOn ℝ univ f) (hfStar : 0 ≤ fStar) (hmin : ∀ y : H, fStar ≤ f y)
    (x xStar : H) :
    ‖ngnStep σ f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -ngnT0 σ L * (f x - f xStar) + ngnT1 σ L * (f xStar - fStar) + ngnT2 σ L * fStar := by
  have h := ngn_one_step_inner_pointwise hσ hsmooth hf_nonneg hf_conv hfStar hmin x xStar
  have hconv_in : f x - f xStar ≤ ⟪g x, x - xStar⟫ := by
    have hc := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
    rw [← neg_sub x xStar, inner_neg_right] at hc
    linarith
  have hρ := (ngnRho_pos hσ hsmooth.nonneg).le
  have hmul : -2 * ngnRho σ L * ⟪g x, x - xStar⟫ ≤ -2 * ngnRho σ L * (f x - f xStar) := by
    have := mul_le_mul_of_nonneg_left hconv_in (mul_nonneg zero_le_two hρ)
    linarith
  rw [ngnT0_eq_two_mul_ngnRho]
  linarith

/-- Regime-dependent deterministic descent coefficient used in the annealed proof:
`2 * σ / (1 + σ * L) ^ 2` when `σ * L ≤ 1 / 2` and `ngnT0 σ L` when `σ * L > 1 / 2`.
Because it depends only on `σ` and `L`, it passes through averaging over `i` untouched,
after which `ngnT0_le_ngnAnnealedT0` reduces it back to `ngnT0 σ L`. -/
@[expose] def ngnAnnealedT0 (σ L : ℝ) : ℝ :=
  if σ * L ≤ 1 / 2 then 2 * σ / (1 + σ * L) ^ 2 else ngnT0 σ L

/-- Defining formula for `ngnAnnealedT0`. -/
theorem ngnAnnealedT0_def (σ L : ℝ) :
    ngnAnnealedT0 σ L = if σ * L ≤ 1 / 2 then 2 * σ / (1 + σ * L) ^ 2 else ngnT0 σ L := rfl

/-- Lower bound `ngnT0 σ L ≤ ngnAnnealedT0 σ L` for `0 ≤ σ` and `0 ≤ L`. -/
theorem ngnT0_le_ngnAnnealedT0 {σ L : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L) :
    ngnT0 σ L ≤ ngnAnnealedT0 σ L := by
  rw [ngnAnnealedT0_def]
  split_ifs with h
  · rw [ngnT0_def, sq]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hσ hL]) (by positivity)
  · exact le_rfl

/-- Positivity `0 < ngnAnnealedT0 σ L` for `0 < σ` and `0 ≤ L`. -/
theorem ngnAnnealedT0_pos {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) : 0 < ngnAnnealedT0 σ L :=
  (ngnT0_pos hσ hL).trans_le (ngnT0_le_ngnAnnealedT0 hσ.le hL)

/-- **Tightened one-step pointwise convex NGN inequality (for annealed regularization):**
for ALL `σ > 0` (covering both `σ L ≤ 1/2` via `δ = 0` and `σ L > 1/2` via `δ = (2σL-1)/(2σL+1)`),
`‖ngnStep σ f g x - xStar‖^2 - ‖x - xStar‖^2 ≤
  -ngnAnnealedT0 σ L * (f x - f xStar) + (4 * L * σ^2) * (f xStar - fStar) +
    ((2 / 3) * σ^2 * L * max 0 (2 * σ * L - 1)) * fStar`. -/
theorem ngn_one_step_convex_annealed_pointwise {L σ fStar : ℝ} (hσ : 0 < σ) {f : H → ℝ}
    {g : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y)
    (hf_conv : ConvexOn ℝ univ f) (hfStar : 0 ≤ fStar) (hmin : ∀ y : H, fStar ≤ f y)
    (x xStar : H) :
    ‖ngnStep σ f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -ngnAnnealedT0 σ L * (f x - f xStar) + (4 * L * σ ^ 2) * (f xStar - fStar) +
        ((2 / 3) * σ ^ 2 * L * max 0 (2 * σ * L - 1)) * fStar := by
  have hL : 0 ≤ L := hsmooth.nonneg
  rcases le_or_gt (σ * L) (1 / 2) with hsmall | hbig
  · set γ := ngnStepsize σ f g x
    set ρ := σ / (1 + σ * L) ^ 2
    set ε := γ - ρ
    have hγ_Icc := ngnStepsize_mem_Icc hσ hsmooth hf_nonneg x
    have hγ_nn : 0 ≤ γ := (div_nonneg hσ.le (by positivity)).trans hγ_Icc.1
    have h1 : 0 < 1 + σ * L := by positivity
    have hε_dom : 0 ≤ ε - L * γ ^ 2 := by
      have hid : ε - L * γ ^ 2 = (γ - L * γ ^ 2) - ρ := by dsimp only [ε]; ring
      rw [hid, sub_nonneg]
      have hleft : σ / (1 + σ * L) - L * (σ / (1 + σ * L)) ^ 2 = σ / (1 + σ * L) ^ 2 := by
        field_simp [h1.ne']; ring
      have hdiff : (γ - L * γ ^ 2) - (σ / (1 + σ * L) - L * (σ / (1 + σ * L)) ^ 2) =
          (γ - σ / (1 + σ * L)) * (1 - L * (γ + σ / (1 + σ * L))) := by ring
      have h1g : 0 ≤ γ - σ / (1 + σ * L) := sub_nonneg.2 hγ_Icc.1
      have hsum_le : L * (γ + σ / (1 + σ * L)) ≤ 1 := by
        have hg1 : γ ≤ σ := hγ_Icc.2
        have hg2 : σ / (1 + σ * L) ≤ σ := div_le_self hσ.le (by linarith [mul_nonneg hσ.le hL])
        nlinarith
      have hprod : 0 ≤ (γ - σ / (1 + σ * L)) * (1 - L * (γ + σ / (1 + σ * L))) :=
        mul_nonneg h1g (sub_nonneg.2 hsum_le)
      linarith
    have h2ε_ub : 2 * ε ≤ 4 * L * σ ^ 2 := by
      have hsub : ε ≤ σ - σ / (1 + σ * L) ^ 2 := sub_le_sub_right hγ_Icc.2 _
      have hid : σ - σ / (1 + σ * L) ^ 2 = L * σ ^ 2 * (2 + σ * L) / (1 + σ * L) ^ 2 := by
        field_simp [h1.ne']; ring
      have hpoly : 2 + σ * L ≤ 2 * (1 + σ * L) ^ 2 := by nlinarith [mul_nonneg hσ.le hL]
      have hmul : L * σ ^ 2 * (2 + σ * L) ≤ 2 * L * σ ^ 2 * (1 + σ * L) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ L * σ ^ 2)
        linarith
      have hle : L * σ ^ 2 * (2 + σ * L) / (1 + σ * L) ^ 2 ≤ 2 * L * σ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos h1)).2 hmul
      linarith
    have hself : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
      rcases hL.eq_or_lt with hL0 | hLpos
      · have h0 := norm_grad_sq_le_two_mul_of_nonneg hsmooth hf_nonneg x
        rw [← hL0] at h0 ⊢; simpa using h0
      · exact TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
          (hsmooth.apply_le_add_inner_add_div_norm_sq x) hmin
    have hconv_in : f x - f xStar ≤ ⟪g x, x - xStar⟫ := by
      have hc := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
      rw [← neg_sub x xStar, inner_neg_right] at hc
      linarith
    have hexp : ‖ngnStep σ f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 =
        -2 * γ * ⟪g x, x - xStar⟫ + γ ^ 2 * ‖g x‖ ^ 2 := by
      rw [ngnStep_def]
      have h := norm_sub_sq_real (x - xStar) (γ • g x)
      rw [show x - γ • g x - xStar = (x - xStar) - γ • g x by abel, h,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm]
      ring
    have hstep1 : ‖ngnStep σ f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
        -2 * γ * (f x - f xStar) + 2 * L * γ ^ 2 * (f x - fStar) := by
      have h1_in : -2 * γ * ⟪g x, x - xStar⟫ ≤ -2 * γ * (f x - f xStar) := by
        have := mul_le_mul_of_nonneg_left hconv_in (mul_nonneg zero_le_two hγ_nn)
        linarith
      have h2_sq : γ ^ 2 * ‖g x‖ ^ 2 ≤ 2 * L * γ ^ 2 * (f x - fStar) := by
        have := mul_le_mul_of_nonneg_left hself (sq_nonneg γ)
        linarith
      linarith
    have hstep2 : -2 * γ * (f x - f xStar) + 2 * L * γ ^ 2 * (f x - fStar) =
        -2 * ρ * (f x - f xStar) - 2 * (ε - L * γ ^ 2) * (f x - fStar) +
          2 * ε * (f xStar - fStar) := by
      dsimp only [ε]; ring
    have hdrop1 : -2 * (ε - L * γ ^ 2) * (f x - fStar) ≤ 0 := by
      have : 0 ≤ 2 * (ε - L * γ ^ 2) * (f x - fStar) :=
        mul_nonneg (mul_nonneg zero_le_two hε_dom) (sub_nonneg.2 (hmin x))
      linarith
    have hgap : 2 * ε * (f xStar - fStar) ≤ (4 * L * σ ^ 2) * (f xStar - fStar) :=
      mul_le_mul_of_nonneg_right h2ε_ub (sub_nonneg.2 (hmin xStar))
    have ht0 : ngnAnnealedT0 σ L = 2 * ρ := by
      rw [ngnAnnealedT0_def]
      split_ifs
      · dsimp only [ρ]; ring
      · exact absurd hsmall ‹_›
    have hmax0 : max 0 (2 * σ * L - 1) = 0 := max_eq_left (by linarith)
    rw [ht0, hmax0]
    linarith
  · have hbase := ngn_one_step_convex_pointwise hσ hsmooth hf_nonneg hf_conv hfStar hmin x xStar
    have ht0 : ngnAnnealedT0 σ L = ngnT0 σ L := by
      rw [ngnAnnealedT0_def]
      split_ifs with h
      · exact absurd h (not_le.2 hbig)
      · rfl
    have ht1 : ngnT1 σ L ≤ 4 * L * σ ^ 2 := by
      rw [ngnT1_def, div_le_iff₀ (by positivity : 0 < 1 + 2 * σ * L)]
      nlinarith [mul_nonneg hL (sq_nonneg σ)]
    have ht2 : ngnT2 σ L ≤ (2 / 3) * σ ^ 2 * L * max 0 (2 * σ * L - 1) := by
      rw [ngnT2_def]
      have hpos : 0 < 2 * σ * L - 1 := by linarith
      have hden : 0 < 2 * σ * L + 1 := by positivity
      have hmax1 : max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) =
          (2 * σ * L - 1) / (2 * σ * L + 1) :=
        max_eq_right (div_nonneg hpos.le hden.le)
      have hmax2 : max 0 (2 * σ * L - 1) = 2 * σ * L - 1 := max_eq_right hpos.le
      rw [hmax1, hmax2]
      have hprod : 3 ≤ (1 + σ * L) * (2 * σ * L + 1) := by nlinarith
      calc (2 * σ ^ 2 * L / (1 + σ * L)) * ((2 * σ * L - 1) / (2 * σ * L + 1))
          = (2 * σ ^ 2 * L * (2 * σ * L - 1)) / ((1 + σ * L) * (2 * σ * L + 1)) := by
              rw [div_mul_div_comm]
        _ ≤ (2 * σ ^ 2 * L * (2 * σ * L - 1)) / 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
        _ = (2 / 3) * σ ^ 2 * L * (2 * σ * L - 1) := by ring
    have hgap1 : ngnT1 σ L * (f xStar - fStar) ≤ (4 * L * σ ^ 2) * (f xStar - fStar) :=
      mul_le_mul_of_nonneg_right ht1 (sub_nonneg.2 (hmin xStar))
    have hgap2 : ngnT2 σ L * fStar ≤ ((2 / 3) * σ ^ 2 * L * max 0 (2 * σ * L - 1)) * fStar :=
      mul_le_mul_of_nonneg_right ht2 hfStar
    rw [ht0]
    linarith

end PointwiseStepDecomposition

section DiscreteHarmonicAndRootSums

/-- Repaired harmonic-sum logarithmic bound for `thm:stoc_cvx_dec`:
for every `K ≥ 2`, `∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ≤ (3 / 2) * Real.log (K + 1)`.
Note that the unscaled inequality `H_K ≤ ln (K + 1)` claimed in `main.tex` fails for all `K ≥ 1`,
whereas `(2 / 3) * H_K ≤ ln (K + 1)` suffices with room to spare (`4 * (3 / 2) = 6`). -/
theorem harmonic_sum_le_three_halves_log {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ≤ (3 / 2) * Real.log ((K : ℝ) + 1) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hexp : Real.exp 1 < 3 := (Real.exp_one_lt_d9).trans (by norm_num)
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp
    norm_num
    linarith
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk2_pos hk1_pos)
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne', inv_div] at hlog
    have hsub : (1 : ℝ) - ((k : ℝ) + 1) / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) := by
      field_simp [hk2_pos.ne']; ring
    rw [hsub] at hlog
    have hcmp : (1 : ℝ) / ((k : ℝ) + 1) ≤ (3 / 2) * (1 / ((k : ℝ) + 2)) := by
      rw [show (3 / 2 : ℝ) * (1 / ((k : ℝ) + 2)) = (3 / 2 : ℝ) / ((k : ℝ) + 2) by ring,
        div_le_div_iff₀ hk1_pos hk2_pos]
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_of_lt hk
      linarith
    have hring : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    push_cast
    rw [hring]
    linarith

/-- Integral lower bound on inverse square-root partial sums for `thm:stoc_cvx_dec`:
for every `K : ℕ`, `2 * (Real.sqrt (K + 1) - 1) ≤ ∑ k ∈ Finset.range K, 1 / Real.sqrt (k + 1)`
and hence `2 * (Real.sqrt K - 1) ≤ ∑ k ∈ Finset.range K, 1 / Real.sqrt (k + 1)`. -/
theorem sum_inv_sqrt_succ_ge (K : ℕ) :
    2 * (Real.sqrt ((K : ℝ) + 1) - 1) ≤ ∑ k ∈ Finset.range K, 1 / Real.sqrt ((k : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1_pos : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hk2_pos : (0 : ℝ) < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    have hsum_den : 0 < Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1) := by linarith
    have hid : Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1) =
        1 / (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) := by
      rw [eq_div_iff hsum_den.ne']
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hstep : 2 * (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) ≤
        1 / Real.sqrt ((k : ℝ) + 1) := by
      rw [hid, show 2 * (1 / (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1))) =
          2 / (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) by ring]
      rw [div_le_div_iff₀ hsum_den hk1_pos]
      linarith
    have hring : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    push_cast
    rw [hring]
    linarith

/-- Weakened integral lower bound `2 * (Real.sqrt K - 1) ≤ ∑ k ∈ Finset.range K, 1 / √(k + 1)`
matching `main.tex:1312` for all `K : ℕ`. -/
theorem two_mul_sqrt_sub_one_le_sum_inv_sqrt_succ (K : ℕ) :
    2 * (Real.sqrt (K : ℝ) - 1) ≤ ∑ k ∈ Finset.range K, 1 / Real.sqrt ((k : ℝ) + 1) := by
  have h1 : Real.sqrt (K : ℝ) ≤ Real.sqrt ((K : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  linarith [sum_inv_sqrt_succ_ge K]

end DiscreteHarmonicAndRootSums

section SPSPointwiseLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-step pointwise inner-product SPS inequality (for `c ≥ 1 / 2`):**
used in the strongly convex case of `thm:loizou` (`Loizou et al. 2021`). For any `L`-smooth
convex `f : H → ℝ` (`L > 0`) bounded below by `fStar`, `0 ≤ γ_b`, `c ≥ 1 / 2`, and
`α = min (1 / (2 * c * L)) γ_b`:
`‖TauCeti.spsStep c γ_b fStar f (g x) x - xStar‖^2 - ‖x - xStar‖^2 ≤
  -2 * α * ⟪g x, x - xStar⟫ + 2 * α * (f x - f xStar) + 2 * γ_b * (f xStar - fStar)`. -/
theorem sps_one_step_inner_pointwise {L c γ_b fStar : ℝ} (hL : 0 < L) (hc : 1 / 2 ≤ c)
    (hγb : 0 ≤ γ_b) {f : H → ℝ} {g : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hf_conv : ConvexOn ℝ univ f) (hmin : ∀ y : H, fStar ≤ f y) (x xStar : H) :
    let α := min (1 / (2 * c * L)) γ_b
    ‖TauCeti.spsStep c γ_b fStar f (g x) x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -2 * α * ⟪g x, x - xStar⟫ + 2 * α * (f x - f xStar) + 2 * γ_b * (f xStar - fStar) := by
  intro α
  have hc_pos : 0 < c := by linarith
  have hα_nn : 0 ≤ α := le_min (by positivity) hγb
  have hα_le : α ≤ γ_b := min_le_right _ _
  rcases eq_or_ne (g x) 0 with hg | hg
  · rw [hg, TauCeti.spsStep_zero_grad, sub_self, inner_zero_left, mul_zero, zero_add]
    have hre : 2 * α * (f x - f xStar) + 2 * γ_b * (f xStar - fStar) =
        2 * α * (f x - fStar) + 2 * (γ_b - α) * (f xStar - fStar) := by ring
    rw [hre]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (hmin x)))
      (mul_nonneg (by linarith) (sub_nonneg.2 (hmin xStar)))
  · set γ := TauCeti.spsStepsize c γ_b fStar f (g x) x
    have hγ_nn : 0 ≤ γ := TauCeti.spsStepsize_nonneg (g x) hc_pos.le hγb (hmin x)
    have hγ_ub : γ ≤ γ_b := TauCeti.spsStepsize_le_cap c fStar f (g x) x hγb
    have hself : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) :=
      TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hL
        (hsmooth.apply_le_add_inner_add_div_norm_sq x) hmin
    have hα_le_γ : α ≤ γ := TauCeti.min_le_spsStepsize_of_ne_zero γ_b hL hc_pos hself hg
    have hsq : γ ^ 2 * ‖g x‖ ^ 2 ≤ (1 / c) * γ * (f x - fStar) := by
      rw [sq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (TauCeti.spsStepsize_mul_norm_sq_le γ_b (g x) hc_pos (hmin x)) hγ_nn).trans_eq (by ring)
    have hc2 : (1 / c) * γ * (f x - fStar) ≤ 2 * γ * (f x - fStar) := by
      have hinv : 1 / c ≤ 2 := div_le_of_le_mul₀ hc_pos.le zero_le_two (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hinv hγ_nn) (sub_nonneg.2 (hmin x))
    have hexp : ‖TauCeti.spsStep c γ_b fStar f (g x) x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 =
        -2 * γ * ⟪g x, x - xStar⟫ + γ ^ 2 * ‖g x‖ ^ 2 := by
      rw [TauCeti.spsStep_def, TauCeti.norm_sub_smul_sub_sq]
      ring
    have hconv_in : f x - f xStar ≤ ⟪g x, x - xStar⟫ := by
      have h := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
      rw [← neg_sub x xStar, inner_neg_right] at h
      linarith
    have hsplit : -2 * γ * ⟪g x, x - xStar⟫ =
        -2 * α * ⟪g x, x - xStar⟫ - 2 * (γ - α) * ⟪g x, x - xStar⟫ := by ring
    have hdiff : -2 * (γ - α) * ⟪g x, x - xStar⟫ ≤ -2 * (γ - α) * (f x - f xStar) := by
      have := mul_le_mul_of_nonneg_left hconv_in (mul_nonneg zero_le_two (sub_nonneg.2 hα_le_γ))
      linarith
    have hgap : 2 * γ * (f xStar - fStar) ≤ 2 * γ_b * (f xStar - fStar) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_ub zero_le_two)
        (sub_nonneg.2 (hmin xStar))
    linarith

/-- **One-step pointwise convex SPS inequality (`c ≥ 1 / 2`, specializing to `-α` at `c = 1`):**
used in the convex case of `thm:loizou` (`Loizou et al. 2021`). -/
theorem sps_one_step_convex_pointwise {L c γ_b fStar : ℝ} (hL : 0 < L) (hc : 1 / 2 ≤ c)
    (hγb : 0 ≤ γ_b) {f : H → ℝ} {g : H → H} (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hf_conv : ConvexOn ℝ univ f) (hmin : ∀ y : H, fStar ≤ f y) (x xStar : H) :
    let α := min (1 / (2 * c * L)) γ_b
    ‖TauCeti.spsStep c γ_b fStar f (g x) x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -(2 - 1 / c) * α * (f x - f xStar) + 2 * γ_b * (f xStar - fStar) := by
  intro α
  have hc_pos : 0 < c := by linarith
  have hα_nn : 0 ≤ α := le_min (by positivity) hγb
  have h2c : 0 ≤ 2 - 1 / c := by
    rw [sub_nonneg]
    exact div_le_of_le_mul₀ hc_pos.le zero_le_two (by linarith)
  have hconv_in : f x - f xStar ≤ ⟪g x, x - xStar⟫ := by
    have h := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
    rw [← neg_sub x xStar, inner_neg_right] at h
    linarith
  rcases eq_or_ne (g x) 0 with hg | hg
  · rw [hg, TauCeti.spsStep_zero_grad, sub_self]
    rw [hg, inner_zero_left] at hconv_in
    have h1 : 0 ≤ (2 - 1 / c) * α * (f xStar - f x) :=
      mul_nonneg (mul_nonneg h2c hα_nn) (by linarith)
    have h2 : 0 ≤ 2 * γ_b * (f xStar - fStar) :=
      mul_nonneg (by positivity) (sub_nonneg.2 (hmin xStar))
    linarith
  · set γ := TauCeti.spsStepsize c γ_b fStar f (g x) x
    have hγ_nn : 0 ≤ γ := TauCeti.spsStepsize_nonneg (g x) hc_pos.le hγb (hmin x)
    have hγ_ub : γ ≤ γ_b := TauCeti.spsStepsize_le_cap c fStar f (g x) x hγb
    have hself : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) :=
      TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hL
        (hsmooth.apply_le_add_inner_add_div_norm_sq x) hmin
    have hα_le_γ : α ≤ γ := TauCeti.min_le_spsStepsize_of_ne_zero γ_b hL hc_pos hself hg
    have hsq : γ ^ 2 * ‖g x‖ ^ 2 ≤ (1 / c) * γ * (f x - fStar) := by
      rw [sq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (TauCeti.spsStepsize_mul_norm_sq_le γ_b (g x) hc_pos (hmin x)) hγ_nn).trans_eq (by ring)
    have hexp : ‖TauCeti.spsStep c γ_b fStar f (g x) x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 =
        -2 * γ * ⟪g x, x - xStar⟫ + γ ^ 2 * ‖g x‖ ^ 2 := by
      rw [TauCeti.spsStep_def, TauCeti.norm_sub_smul_sub_sq]
      ring
    have h1 : -2 * γ * ⟪g x, x - xStar⟫ ≤ -2 * γ * (f x - f xStar) := by
      have := mul_le_mul_of_nonneg_left hconv_in (mul_nonneg zero_le_two hγ_nn)
      linarith
    have halg : -2 * γ * (f x - f xStar) + (1 / c) * γ * (f x - fStar) =
        -(2 - 1 / c) * γ * (f x - fStar) + 2 * γ * (f xStar - fStar) := by ring
    have hdrop1 : -(2 - 1 / c) * γ * (f x - fStar) ≤ -(2 - 1 / c) * α * (f x - fStar) := by
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hα_le_γ (sub_nonneg.2 (hmin x))) h2c
      linarith
    have hdrop2 : -(2 - 1 / c) * α * (f x - fStar) ≤ -(2 - 1 / c) * α * (f x - f xStar) := by
      have h : 0 ≤ (2 - 1 / c) * α * (f xStar - fStar) :=
        mul_nonneg (mul_nonneg h2c hα_nn) (sub_nonneg.2 (hmin xStar))
      linarith
    have hgap : 2 * γ * (f xStar - fStar) ≤ 2 * γ_b * (f xStar - fStar) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_ub zero_le_two)
        (sub_nonneg.2 (hmin xStar))
    linarith

end SPSPointwiseLemmas

end Papers.arxiv_2407_04358

end
