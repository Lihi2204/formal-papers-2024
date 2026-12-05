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

public import Papers.arxiv_2407_04358.StochasticModel

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Non-Convex Stochastic NGN Convergence and Annealed Regularization

Formalizes the non-convex stochastic NGN convergence analysis in Section 4.2.3 and the annealed
(decreasing `σ_k`) stochastic NGN analysis in Section 4.3 of Antonio Orvieto and Lin Xiao,
"An Adaptive Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes"
(`arXiv:2407.04358`), under standard Lean axioms.

## Main declarations

* `abs_inner_le_half_sum_norm_sq_add_sub`, `ngnStepsize_eq_base_add_xi`,
  `ngn_nonconvex_coeff_le_neg_div_twelve`, `ngn_nonconvex_avg_step_le`: stepsize variation
  decomposition `γ = σ / (σ L + 1) + (σ² L / (σ L + 1)) ξ` (`ξ ∈ [0, 1]`), inner-product
  variance bound, and one-step conditional descent for smooth non-convex finite sums.
* `ngn_stoch_nonconvex_one_step`, `ngn_stoch_nonconvex_rate_of_mul_le`,
  `ngn_stoch_nonconvex_rate`, `ngn_stoch_nonconvex_rate_trajectory`: expected squared gradient
  norm rate for stochastic NGN in the non-convex setting with bounded variance `Δ_noise²`.
* `stochNgnAnnealedStepsize_mem_Icc`, `stochNgnAnnealedStepsize_mul_norm_grad_sq`,
  `stochNgnAnnealedStepsize_sq_mul_norm_grad_sq_le`: trajectory-level realizations of the
  time-dependent stepsize bounds, fundamental equality, and fundamental inequality.
* `annealedSchedule`, `annealedC1`, `annealedC2`, `ngn_stoch_convex_annealed_rate`,
  `ngn_stoch_convex_annealed_rate_trajectory`, `ngn_stoch_nonconvex_annealed_rate`: annealed
  schedule `σ_k = σ₀ / √(k + 1)` and `O(ln(K + 1) / (√K - 1))` convex and non-convex rates.

## Source correspondence

Read against `main.tex` (`arXiv:2407.04358`):

* Section 4.2.3:
  `abs_inner_le_half_sum_norm_sq`, `abs_inner_le_half_sum_norm_sq_add_sub`,
  `ngnStepsize_eq_base_add_xi`, `abs_ngnStepsize_sub_base_le`,
  `ngn_nonconvex_coeff_le_neg_div_twelve`, `ngn_nonconvex_avg_step_le`,
  `ngn_stoch_nonconvex_one_step`, `ngn_stoch_nonconvex_rate_of_mul_le`,
  `ngn_stoch_nonconvex_rate`, `ngn_stoch_nonconvex_rate_trajectory`.
* Section 4.3: `stochNgnAnnealedStepsize_mem_Icc`,
  `annealedLowerBound_eq_one_div_add_inv`, `stochNgnAnnealedStepsize_mul_norm_grad_sq`,
  `stochNgnAnnealedStepsize_sq_mul_norm_grad_sq_le`, `annealedSchedule`, `annealedC1`,
  `annealedC2`, `ngn_stoch_convex_annealed_one_step`, `ngn_stoch_convex_annealed_rate`,
  `ngn_stoch_convex_annealed_rate_trajectory`, `ngn_stoch_nonconvex_annealed_rate`.

## Formalization Notes

See `README.md#formalization-notes`: in `\label{thm:stoc_cvx_dec}`, the intermediate step
`H_K ≤ ln (K + 1)` fails for all `K ≥ 1`, while the exact theorem statement holds unmodified with
`C₁` and `C₂` via `ngn_one_step_convex_annealed_pointwise` and `harmonic_sum_le_three_halves_log`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04358

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finiteSumObj_nonneg {H : Type*} {N : ℕ} {f : Fin N → H → ℝ}
    (hf : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (x : H) : 0 ≤ TauCeti.finiteSumObj f x := by
  rw [TauCeti.finiteSumObj_def]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ hf i x)

section NonconvexPointwiseAndAvg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Elementary Cauchy-Schwarz / AM-GM inequality `|⟪a, b⟫| ≤ (1 / 2) ‖a‖² + (1 / 2) ‖b‖²`. -/
theorem abs_inner_le_half_sum_norm_sq (a b : H) :
    |⟪a, b⟫| ≤ (1 / 2) * ‖a‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2 := by
  nlinarith [abs_real_inner_le_norm a b, sq_nonneg (‖a‖ - ‖b‖)]

/-- Relaxed inner-product norm-square inequality
`|⟪a, b⟫| ≤ (1 / 2) ‖a‖² + (1 / 2) ‖b‖² + (1 / 2) ‖a - b‖²` used to bound the correlated
stepsize-gradient cross term in the non-convex analysis. -/
theorem abs_inner_le_half_sum_norm_sq_add_sub (a b : H) :
    |⟪a, b⟫| ≤ (1 / 2) * ‖a‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2 + (1 / 2) * ‖a - b‖ ^ 2 := by
  linarith [abs_inner_le_half_sum_norm_sq a b, sq_nonneg ‖a - b‖]

/-- Stepsize variation representation: for any non-negative `L`-smooth function `f : H → ℝ`,
`σ > 0`, and `x : H`, there exists `ξ ∈ [0, 1]` such that
`ngnStepsize σ f g x = σ / (σ * L + 1) + (σ ^ 2 * L / (σ * L + 1)) * ξ`. -/
theorem ngnStepsize_eq_base_add_xi {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (x : H) :
    ∃ ξ ∈ Icc (0 : ℝ) 1,
      ngnStepsize σ f g x = σ / (σ * L + 1) + (σ ^ 2 * L / (σ * L + 1)) * ξ := by
  have hL : 0 ≤ L := hsmooth.nonneg
  have hγ := ngnStepsize_mem_Icc hσ hsmooth hf_nonneg x
  rw [add_comm 1 (σ * L)] at hγ
  rcases hL.eq_or_lt with rfl | hL_pos
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [mul_zero, zero_add, div_one, add_zero] at hγ ⊢
    exact le_antisymm hγ.2 hγ.1
  · have hden : 0 < σ * L + 1 := by positivity
    set Δ := σ ^ 2 * L / (σ * L + 1)
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
    have hdiff : σ - σ / (σ * L + 1) = Δ := by dsimp only [Δ]; field_simp [hden.ne']; ring
    refine ⟨(ngnStepsize σ f g x - σ / (σ * L + 1)) / Δ,
      ⟨div_nonneg (sub_nonneg.2 hγ.1) hΔ_pos.le, ?_⟩, ?_⟩
    · rw [div_le_one hΔ_pos, ← hdiff]; exact sub_le_sub_right hγ.2 _
    · rw [mul_div_cancel₀ _ hΔ_pos.ne', add_sub_cancel]

/-- Pointwise `O(σ²)` deviation bound
`|ngnStepsize σ f g x - σ / (σ L + 1)| ≤ σ² L / (σ L + 1)`. -/
theorem abs_ngnStepsize_sub_base_le {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (x : H) :
    |ngnStepsize σ f g x - σ / (σ * L + 1)| ≤ σ ^ 2 * L / (σ * L + 1) := by
  have hL : 0 ≤ L := hsmooth.nonneg
  obtain ⟨ξ, hξ, hγ⟩ := ngnStepsize_eq_base_add_xi hσ hsmooth hf_nonneg x
  have hΔ_nn : 0 ≤ σ ^ 2 * L / (σ * L + 1) := by positivity
  rw [hγ, add_sub_cancel_left, abs_mul, abs_of_nonneg hΔ_nn, abs_of_nonneg hξ.1]
  exact mul_le_of_le_one_right hΔ_nn hξ.2

private lemma neg_ngnStepsize_mul_inner_le {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (v x : H) :
    -ngnStepsize σ f g x * ⟪v, g x⟫ ≤
      -(σ / (σ * L + 1)) * ⟪v, g x⟫ + (σ ^ 2 * L / (σ * L + 1)) * |⟪v, g x⟫| := by
  have hL : 0 ≤ L := hsmooth.nonneg
  obtain ⟨ξ, hξ, hγ⟩ := ngnStepsize_eq_base_add_xi hσ hsmooth hf_nonneg x
  have hin : -(ξ * ⟪v, g x⟫) ≤ |⟪v, g x⟫| := by
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs ⟪v, g x⟫) hξ.1,
      mul_le_mul_of_nonneg_right hξ.2 (abs_nonneg ⟪v, g x⟫)]
  have hmul := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ σ ^ 2 * L / (σ * L + 1))
  rw [hγ]; linarith

/-- Non-convex stepsize condition: whenever `0 < σ`, `0 ≤ L`, and `σ * L ≤ 1 / 2`,
`-σ * ((1 - σ * L) / (1 + σ * L)) + L * σ ^ 2 / 2 ≤ -σ / 12`. -/
theorem ngn_nonconvex_coeff_le_neg_div_twelve {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    (hσL : σ * L ≤ 1 / 2) :
    -σ * ((1 - σ * L) / (1 + σ * L)) + L * σ ^ 2 / 2 ≤ -σ / 12 := by
  have hu_nn : 0 ≤ σ * L := mul_nonneg hσ.le hL
  have hden : 0 < 1 + σ * L := by positivity
  have hid : (-σ / 12) - (-σ * ((1 - σ * L) / (1 + σ * L)) + L * σ ^ 2 / 2) =
      σ * ((1 - 2 * (σ * L)) * (11 + 3 * (σ * L)) / (12 * (1 + σ * L))) := by
    field_simp [hden.ne']; ring
  have hnn : 0 ≤ σ * ((1 - 2 * (σ * L)) * (11 + 3 * (σ * L)) / (12 * (1 + σ * L))) :=
    mul_nonneg hσ.le (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
  linarith

/-- Deterministic conditional-expectation step bound over `Fin N` for smooth non-convex finite
sums with `σ * L ≤ 1 / 2`: averaging `F(ngnStep σ (f i) (g i) x) - F(x)` over `i : Fin N` yields
descent `-(σ / 12) ‖∇F(x)‖²` up to the gradient-variance error `(3 σ² L / 2) Δ_noise²`. -/
theorem ngn_nonconvex_avg_step_le {N : ℕ} (hN : 1 ≤ N) {L σ : ℝ} (hσ : 0 < σ)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hσL : σ * L ≤ 1 / 2)
    (hbdd_var : BddAbove (Set.range (stochGradVar g))) (x : H) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, TauCeti.finiteSumObj f (ngnStep σ (f i) (g i) x)) -
        TauCeti.finiteSumObj f x ≤
      -(σ / 12) * ‖TauCeti.finiteSumGrad g x‖ ^ 2 +
        (3 * σ ^ 2 * L / 2) * stochGradNoiseSq g := by
  set F := TauCeti.finiteSumObj f
  set gf := TauCeti.finiteSumGrad g
  have hF_smooth : TauCeti.HasLipschitzGrad L F gf :=
    TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hL : 0 ≤ L := hF_smooth.nonneg
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hden : 0 < σ * L + 1 := by positivity
  have hpointwise : ∀ i : Fin N, F (ngnStep σ (f i) (g i) x) - F x ≤
      -(σ / (σ * L + 1)) * ⟪gf x, g i x⟫ + (σ ^ 2 * L / (σ * L + 1)) * |⟪gf x, g i x⟫| +
        (L * σ ^ 2 / 2) * ‖g i x‖ ^ 2 := fun i ↦ by
    set γ := ngnStepsize σ (f i) (g i) x
    have hγ_nn := ngnStepsize_nonneg hσ.le (hf_nonneg i x) (g i)
    have hquad := hF_smooth.apply_le_add_inner_add_div_norm_sq x (ngnStep σ (f i) (g i) x)
    rw [show ngnStep σ (f i) (g i) x - x = -(γ • g i x) by rw [ngnStep_def, sub_sub_cancel_left],
      inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hγ_nn,
      mul_pow] at hquad
    have hγ2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hγ_nn (ngnStepsize_le hσ.le (hf_nonneg i x) (g i)) 2)
      (sq_nonneg ‖g i x‖)) (div_nonneg hL zero_le_two)
    linarith [neg_ngnStepsize_mul_inner_le hσ (hsmooth i) (hf_nonneg i) (gf x) x]
  have havg_lhs : ((N : ℝ)⁻¹ * ∑ i : Fin N, F (ngnStep σ (f i) (g i) x)) - F x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (F (ngnStep σ (f i) (g i) x) - F x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_pos.ne']
  have hsum_in : (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪gf x, g i x⟫ = ‖gf x‖ ^ 2 := by
    rw [← inner_sum, ← real_inner_smul_right, ← TauCeti.finiteSumGrad_def,
      real_inner_self_eq_norm_sq]
  have hvar_le := stochGradVar_le_stochGradNoiseSq hbdd_var x
  have hnoise_nn := stochGradNoiseSq_nonneg hbdd_var
  have havg_sq : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i x‖ ^ 2 ≤ ‖gf x‖ ^ 2 + stochGradNoiseSq g := by
    linarith [avg_norm_grad_sq_eq_add_stochGradVar hN g x]
  have havg_abs : (N : ℝ)⁻¹ * ∑ i : Fin N, |⟪gf x, g i x⟫| ≤ ‖gf x‖ ^ 2 + stochGradNoiseSq g := by
    have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      abs_inner_le_half_sum_norm_sq_add_sub (gf x) (g i x)) (inv_nonneg.2 hN_pos.le)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hmul
    have hexp : (N : ℝ)⁻¹ * ((1 / 2) * ((N : ℝ) * ‖gf x‖ ^ 2) +
        (1 / 2) * (∑ i : Fin N, ‖g i x‖ ^ 2) + (1 / 2) * (∑ i : Fin N, ‖gf x - g i x‖ ^ 2)) =
        (1 / 2) * ‖gf x‖ ^ 2 + (1 / 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i x‖ ^ 2) +
          (1 / 2) * stochGradVar g x := by rw [stochGradVar_def]; field_simp [hN_pos.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpointwise i) (inv_nonneg.2 hN_pos.le)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hmul
  have hrhs : (N : ℝ)⁻¹ * (-(σ / (σ * L + 1)) * (∑ i : Fin N, ⟪gf x, g i x⟫) +
      (σ ^ 2 * L / (σ * L + 1)) * (∑ i : Fin N, |⟪gf x, g i x⟫|) +
      (L * σ ^ 2 / 2) * (∑ i : Fin N, ‖g i x‖ ^ 2)) =
      -(σ / (σ * L + 1)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ⟪gf x, g i x⟫) +
        (σ ^ 2 * L / (σ * L + 1)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, |⟪gf x, g i x⟫|) +
        (L * σ ^ 2 / 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i x‖ ^ 2) := by ring
  rw [hrhs, hsum_in] at hmul
  have h1 := mul_le_mul_of_nonneg_left havg_abs (by positivity : 0 ≤ σ ^ 2 * L / (σ * L + 1))
  have h2 := mul_le_mul_of_nonneg_left havg_sq (by positivity : 0 ≤ L * σ ^ 2 / 2)
  have hgrad_id : -(σ / (σ * L + 1)) + σ ^ 2 * L / (σ * L + 1) =
      -σ * ((1 - σ * L) / (1 + σ * L)) := by
    have hden' : 1 + σ * L ≠ 0 := by positivity
    field_simp [hden.ne', hden']; ring
  have hgrad_coeff : (-(σ / (σ * L + 1)) + σ ^ 2 * L / (σ * L + 1) + L * σ ^ 2 / 2) *
      ‖gf x‖ ^ 2 ≤ -(σ / 12) * ‖gf x‖ ^ 2 := by
    rw [hgrad_id]
    linarith [mul_le_mul_of_nonneg_right
      (ngn_nonconvex_coeff_le_neg_div_twelve hσ hL hσL) (sq_nonneg ‖gf x‖)]
  have hdiv_le : σ ^ 2 * L / (σ * L + 1) ≤ σ ^ 2 * L :=
    div_le_self (by positivity) (by linarith [mul_nonneg hσ.le hL])
  have hnoise_coeff := mul_le_mul_of_nonneg_right
    (by linarith : σ ^ 2 * L / (σ * L + 1) + L * σ ^ 2 / 2 ≤ 3 * σ ^ 2 * L / 2) hnoise_nn
  rw [havg_lhs]; linarith

end NonconvexPointwiseAndAvg

section NonconvexStochasticRate

section GeneralNonconvexStochastic

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Measure Ω}

private lemma integrable_finiteSumObj_ngnStep_slice {N : ℕ} (hN : 1 ≤ N) {L σ : ℝ} (hσ : 0 ≤ σ)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) {X : Ω → H} (hX_meas : StronglyMeasurable X)
    (hX_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (X ω)) P) (i : Fin N) :
    Integrable (fun ω ↦ TauCeti.finiteSumObj f (ngnStep σ (f i) (g i) (X ω))) P := by
  simpa only [stochNgnIter_succ, stochNgnIter_zero] using
    integrable_finiteSumObj_stochNgnIter hN hσ hsmooth hf_nonneg hX_meas hX_int
      (idx := fun _ _ ↦ i) (fun _ ↦ measurable_const) 1

private lemma integrable_norm_finiteSumGrad_sq_of_obj {N : ℕ} (hN : 1 ≤ N) {L : ℝ}
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) {X : Ω → H} (hX_meas : StronglyMeasurable X)
    (hX_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (X ω)) P) :
    Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (X ω)‖ ^ 2) P := by
  have hF := TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  refine (hX_int.const_mul (2 * L)).mono'
    (((hF.continuous_grad.comp_stronglyMeasurable hX_meas).norm).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_grad_sq_le_two_mul_of_nonneg hF (finiteSumObj_nonneg hf_nonneg) (X ω)

private lemma integrable_finiteSumObj_stochNgnAnnealedIter {N : ℕ} (hN : 1 ≤ N) {L : ℝ}
    {σ : ℕ → ℝ} (hσ : ∀ k, 0 ≤ σ k) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P)
    {idx : ℕ → Ω → Fin N} (hidx : ∀ k, Measurable (idx k)) (k : ℕ) :
    Integrable (fun ω ↦ TauCeti.finiteSumObj f (stochNgnAnnealedIter σ f g x₀ idx k ω)) P := by
  have hF := TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hcont : ∀ t i, Continuous (ngnStep (σ t) (f i) (g i)) :=
    fun t i ↦ continuous_ngnStep (hσ t) (hsmooth i) (hf_nonneg i)
  induction k with
  | zero => rw [stochNgnAnnealedIter_zero]; exact hx₀_int
  | succ n ih =>
    have hXn : StronglyMeasurable (stochNgnAnnealedIter σ f g x₀ idx n) := by
      rw [stochNgnAnnealedIter_def]; exact stronglyMeasurable_stochStepIter hcont hx₀_meas hidx n
    have hXn1 : StronglyMeasurable (stochNgnAnnealedIter σ f g x₀ idx (n + 1)) := by
      rw [stochNgnAnnealedIter_def]
      exact stronglyMeasurable_stochStepIter hcont hx₀_meas hidx (n + 1)
    have hdom := integrable_finset_sum_real (Finset.univ : Finset (Fin N)) fun i _ ↦
      integrable_finiteSumObj_ngnStep_slice hN (hσ n) hsmooth hf_nonneg hXn ih i
    refine hdom.mono' (hF.continuous.comp_stronglyMeasurable hXn1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (finiteSumObj_nonneg hf_nonneg _), stochNgnAnnealedIter_succ]
    exact Finset.single_le_sum
      (fun j _ ↦ finiteSumObj_nonneg hf_nonneg
        (ngnStep (σ n) (f j) (g j) (stochNgnAnnealedIter σ f g x₀ idx n ω)))
      (Finset.mem_univ (idx n ω))

variable [MeasurableSpace H] [BorelSpace H] [IsProbabilityMeasure P]

private lemma ngn_stoch_nonconvex_annealed_one_step {N : ℕ} (hN : 1 ≤ N) {L : ℝ} {σ : ℕ → ℝ}
    (hσ : ∀ k, 0 < σ k) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hbdd_var : BddAbove (Set.range (stochGradVar g)))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P)
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) {k : ℕ}
    (hσkL : σ k * L ≤ 1 / 2) :
    ∫ ω, ‖TauCeti.finiteSumGrad g (stochNgnAnnealedIter σ f g x₀ idx k ω)‖ ^ 2 ∂P ≤
      -(12 / σ k) *
          ((∫ ω, TauCeti.finiteSumObj f (stochNgnAnnealedIter σ f g x₀ idx (k + 1) ω) ∂P) -
            (∫ ω, TauCeti.finiteSumObj f (stochNgnAnnealedIter σ f g x₀ idx k ω) ∂P)) +
        18 * σ k * L * stochGradNoiseSq g := by
  set F := TauCeti.finiteSumObj f
  set gf := TauCeti.finiteSumGrad g
  set X := stochNgnAnnealedIter σ f g x₀ idx
  have hidx := (isUniformIndexSampling_iff.1 hsamp).1
  have hF : TauCeti.HasLipschitzGrad L F gf :=
    TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hcont : ∀ t i, Continuous (ngnStep (σ t) (f i) (g i)) :=
    fun t i ↦ continuous_ngnStep (hσ t).le (hsmooth i) (hf_nonneg i)
  have hXk_meas : StronglyMeasurable (X k) := by
    rw [show X = stochStepIter (fun t i ↦ ngnStep (σ t) (f i) (g i)) x₀ idx from
      stochNgnAnnealedIter_def _ _ _ _ _]
    exact stronglyMeasurable_stochStepIter hcont hx₀_meas hidx k
  have hXk_int := integrable_finiteSumObj_stochNgnAnnealedIter hN (fun t ↦ (hσ t).le) hsmooth
    hf_nonneg hx₀_meas hx₀_int hidx k
  have hgrad_int := integrable_norm_finiteSumGrad_sq_of_obj hN hsmooth hf_nonneg hXk_meas hXk_int
  have hslice : ∀ i : Fin N, Integrable (fun ω ↦ F (ngnStep (σ k) (f i) (g i) (X k ω))) P :=
    fun i ↦ integrable_finiteSumObj_ngnStep_slice hN (hσ k).le hsmooth hf_nonneg
      hXk_meas hXk_int i
  have havg := integral_step_avg_of_isUniformIndexSampling hcont hsamp k
    (Φ := fun y i ↦ F (ngnStep (σ k) (f i) (g i) y))
    (fun i ↦ (hF.continuous.comp (hcont k i)).measurable)
    (fun i ↦ by rw [← stochNgnAnnealedIter_def]; exact hslice i)
  have hnext_eq : ∫ ω, F (X (k + 1) ω) ∂P =
      ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, F (ngnStep (σ k) (f i) (g i) (X k ω))) ∂P := by
    simpa only [show X = stochNgnAnnealedIter σ f g x₀ idx from rfl,
      stochNgnAnnealedIter_def, stochStepIter_succ] using havg.2
  have havg_int := (integrable_finset_sum_real Finset.univ fun i _ ↦ hslice i).const_mul (N : ℝ)⁻¹
  have hrhs_int : Integrable (fun ω ↦ -(σ k / 12) * ‖gf (X k ω)‖ ^ 2 +
      (3 * (σ k) ^ 2 * L / 2) * stochGradNoiseSq g) P :=
    (hgrad_int.const_mul _).add (integrable_const _)
  have hmono : (∫ ω, F (X (k + 1) ω) ∂P) - (∫ ω, F (X k ω) ∂P) ≤
      -(σ k / 12) * (∫ ω, ‖gf (X k ω)‖ ^ 2 ∂P) +
        (3 * (σ k) ^ 2 * L / 2) * stochGradNoiseSq g := by
    rw [hnext_eq, ← integral_sub havg_int hXk_int]
    refine (integral_mono (havg_int.sub hXk_int) hrhs_int fun ω ↦
      ngn_nonconvex_avg_step_le hN (hσ k) hsmooth hf_nonneg hσkL hbdd_var _).trans_eq ?_
    rw [integral_add (hgrad_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hk_ne : σ k ≠ 0 := (hσ k).ne'
  have hmul := mul_le_mul_of_nonneg_left hmono
    (div_nonneg (by positivity) (hσ k).le : 0 ≤ 12 / σ k)
  have h1 : (12 / σ k) * (-(σ k / 12) * ∫ ω, ‖gf (X k ω)‖ ^ 2 ∂P) =
      -(∫ ω, ‖gf (X k ω)‖ ^ 2 ∂P) := by field_simp [hk_ne]
  have h2 : (12 / σ k) * ((3 * (σ k) ^ 2 * L / 2) * stochGradNoiseSq g) =
      18 * σ k * L * stochGradNoiseSq g := by field_simp [hk_ne]; ring
  linarith

/-- One-step expected gradient norm-squared bound along `stochNgnIter` for non-convex smooth
finite-sum optimization with `σ * L ≤ 1 / 2` and bounded gradient variance. -/
theorem ngn_stoch_nonconvex_one_step {N : ℕ} (hN : 1 ≤ N) {L σ : ℝ} (hσ : 0 < σ)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hσL : σ * L ≤ 1 / 2)
    (hbdd_var : BddAbove (Set.range (stochGradVar g)))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P)
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    ∫ ω, ‖TauCeti.finiteSumGrad g (stochNgnIter σ f g x₀ idx k ω)‖ ^ 2 ∂P ≤
      -(12 / σ) * ((∫ ω, TauCeti.finiteSumObj f (stochNgnIter σ f g x₀ idx (k + 1) ω) ∂P) -
        (∫ ω, TauCeti.finiteSumObj f (stochNgnIter σ f g x₀ idx k ω) ∂P)) +
        18 * σ * L * stochGradNoiseSq g := by
  rw [show stochNgnIter σ f g x₀ idx = stochNgnAnnealedIter (fun _ ↦ σ) f g x₀ idx by
    rw [stochNgnIter_def, stochNgnAnnealedIter_def]]
  exact ngn_stoch_nonconvex_annealed_one_step hN (fun _ ↦ hσ) hsmooth hf_nonneg hbdd_var
    hx₀_meas hx₀_int hsamp hσL

/-- Non-convex stochastic NGN convergence rate under the general product condition `σ * L ≤ 1 / 2`
(allowing `L = 0` as well as `0 < L` with `σ ≤ 1 / (2 L)`). -/
theorem ngn_stoch_nonconvex_rate_of_mul_le {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {L σ : ℝ} (hσ : 0 < σ) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hσL : σ * L ≤ 1 / 2)
    (hbdd_var : BddAbove (Set.range (stochGradVar g)))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P)
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) :
    let fStar := sInf (Set.range (TauCeti.finiteSumObj f))
    ∫ ω, ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ‖TauCeti.finiteSumGrad g (stochNgnIter σ f g x₀ idx k ω)‖ ^ 2) ∂P ≤
      12 * (∫ ω, (TauCeti.finiteSumObj f (x₀ ω) - fStar) ∂P) / (σ * (K : ℝ)) +
        18 * σ * L * stochGradNoiseSq g := by
  intro fStar
  set F := TauCeti.finiteSumObj f
  set gf := TauCeti.finiteSumGrad g
  set X := stochNgnIter σ f g x₀ idx
  have hidx := (isUniformIndexSampling_iff.1 hsamp).1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hbdd_F : BddBelow (Set.range F) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact finiteSumObj_nonneg hf_nonneg y⟩
  have hmin_F : ∀ y : H, fStar ≤ F y := fun y ↦ csInf_le hbdd_F (mem_range_self y)
  have hcont : ∀ (_ : ℕ) (i : Fin N), Continuous (ngnStep σ (f i) (g i)) :=
    fun _ i ↦ continuous_ngnStep hσ.le (hsmooth i) (hf_nonneg i)
  have hgrad_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖gf (X k ω)‖ ^ 2) P := fun k ↦
    integrable_norm_finiteSumGrad_sq_of_obj hN hsmooth hf_nonneg
      (by
        rw [show X = stochStepIter (fun _ i ↦ ngnStep σ (f i) (g i)) x₀ idx from
          stochNgnIter_def _ _ _ _ _]
        exact stronglyMeasurable_stochStepIter hcont hx₀_meas hidx k)
      (integrable_finiteSumObj_stochNgnIter hN hσ.le hsmooth hf_nonneg hx₀_meas hx₀_int hidx k)
  have hsum_step := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
    ngn_stoch_nonconvex_one_step hN hσ hsmooth hf_nonneg hσL hbdd_var hx₀_meas hx₀_int hsamp k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun k ↦ ∫ ω, F (X k ω) ∂P),
    show X 0 = x₀ from stochNgnIter_zero _ _ _ _ _, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_step
  have hFK_int := integrable_finiteSumObj_stochNgnIter hN hσ.le hsmooth hf_nonneg hx₀_meas
    hx₀_int hidx K
  have hFK_ge : fStar ≤ ∫ ω, F (X K ω) ∂P := by
    simpa [integral_const] using integral_mono (integrable_const fStar) hFK_int fun _ ↦ hmin_F _
  have hx0_sub : (∫ ω, F (x₀ ω) ∂P) - fStar = ∫ ω, (F (x₀ ω) - fStar) ∂P := by
    rw [integral_sub hx₀_int (integrable_const fStar), integral_const, probReal_univ, one_smul]
  have hsum_bound : ∑ k ∈ Finset.range K, (∫ ω, ‖gf (X k ω)‖ ^ 2 ∂P) ≤
      (12 / σ) * (∫ ω, (F (x₀ ω) - fStar) ∂P) + (K : ℝ) * (18 * σ * L * stochGradNoiseSq g) := by
    have hsub_le : (∫ ω, F (x₀ ω) ∂P) - (∫ ω, F (X K ω) ∂P) ≤
        (∫ ω, (F (x₀ ω) - fStar) ∂P) := by linarith
    linarith [mul_le_mul_of_nonneg_left hsub_le (by positivity : 0 ≤ 12 / σ)]
  rw [integral_const_mul, integral_finset_sum_real _ fun k _ ↦ hgrad_int k]
  have hdiv := mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.2 hK_pos.le)
  have hrhs_eq : (K : ℝ)⁻¹ * ((12 / σ) * (∫ ω, (F (x₀ ω) - fStar) ∂P) +
      (K : ℝ) * (18 * σ * L * stochGradNoiseSq g)) =
      12 * (∫ ω, (F (x₀ ω) - fStar) ∂P) / (σ * (K : ℝ)) + 18 * σ * L * stochGradNoiseSq g := by
    field_simp [hK_pos.ne', hσ.ne']
  linarith

/-- **Non-Convex Stochastic NGN Convergence Rate:** for `N ≥ 1`, `K ≥ 1`, `L > 0`, and
`0 < σ ≤ 1 / (2 L)`, the expected ergodic squared gradient norm of `stochNgnIter` is bounded by
`12 * E[f(x⁰) - f^*] / (σ K) + 18 σ L Δ_noise²`. -/
theorem ngn_stoch_nonconvex_rate {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {L σ : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hσ_le : σ ≤ 1 / (2 * L))
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hbdd_var : BddAbove (Set.range (stochGradVar g)))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P)
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) :
    let fStar := sInf (Set.range (TauCeti.finiteSumObj f))
    ∫ ω, ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ‖TauCeti.finiteSumGrad g (stochNgnIter σ f g x₀ idx k ω)‖ ^ 2) ∂P ≤
      12 * (∫ ω, (TauCeti.finiteSumObj f (x₀ ω) - fStar) ∂P) / (σ * (K : ℝ)) +
        18 * σ * L * stochGradNoiseSq g :=
  ngn_stoch_nonconvex_rate_of_mul_le hN hK hσ hsmooth hf_nonneg
    ((mul_le_mul_of_nonneg_right hσ_le hL.le).trans_eq (by field_simp [hL.ne']))
    hbdd_var hx₀_meas hx₀_int hsamp

end GeneralNonconvexStochastic

/-- Deterministic-initialization specialization of `ngn_stoch_nonconvex_rate` on the canonical
product trajectory space `uniformTrajectoryMeasure N hN`. -/
theorem ngn_stoch_nonconvex_rate_trajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {L σ : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) (hσ_le : σ ≤ 1 / (2 * L))
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hbdd_var : BddAbove (Set.range (stochGradVar g))) (x₀ : H) :
    let fStar := sInf (Set.range (TauCeti.finiteSumObj f))
    ∫ ω, ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ‖TauCeti.finiteSumGrad g
          (stochNgnIter σ f g (fun _ ↦ x₀) (fun t ω' ↦ ω' t) k ω)‖ ^ 2)
        ∂(uniformTrajectoryMeasure N hN) ≤
      12 * (TauCeti.finiteSumObj f x₀ - fStar) / (σ * (K : ℝ)) +
        18 * σ * L * stochGradNoiseSq g := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    ngn_stoch_nonconvex_rate (P := uniformTrajectoryMeasure N hN) hN hK hL hσ hσ_le
      hsmooth hf_nonneg hbdd_var (x₀ := fun _ ↦ x₀) stronglyMeasurable_const
      (integrable_const _) (isUniformIndexSampling_trajectory hN x₀)

end NonconvexStochasticRate

section AnnealedRegularization

section AnnealedStepLemmasAndDefs

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory-level time-dependent NGN stepsize bounds: for any schedule `σ : ℕ → ℝ` with
`σ k > 0`, `stochNgnAnnealedStepsize σ f g x₀ idx k ω ∈ [σ k / (1 + σ k * L), σ k]`. -/
theorem stochNgnAnnealedStepsize_mem_Icc {N : ℕ} {L : ℝ} {σ : ℕ → ℝ} (hσ : ∀ k, 0 < σ k)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochNgnAnnealedStepsize σ f g x₀ idx k ω ∈ Icc (σ k / (1 + σ k * L)) (σ k) := by
  rw [stochNgnAnnealedStepsize_def]
  exact ngnStepsize_annealed_mem_Icc hσ (hsmooth (idx k ω)) (hf_nonneg (idx k ω)) k _

/-- Equivalent reciprocal lower-bound form `σ k / (1 + σ k * L) = 1 / (L + (σ k)⁻¹)` for `σ k > 0`
and `L ≥ 0`. -/
theorem annealedLowerBound_eq_one_div_add_inv {L : ℝ} {σ : ℕ → ℝ} (hσ : ∀ k, 0 < σ k)
    (hL : 0 ≤ L) (k : ℕ) : σ k / (1 + σ k * L) = 1 / (L + (σ k)⁻¹) := by
  have hk : σ k ≠ 0 := (hσ k).ne'
  have h1 : 1 + σ k * L ≠ 0 := by have := hσ k; positivity
  have h2 : L + (σ k)⁻¹ ≠ 0 := by have := hσ k; positivity
  rw [div_eq_div_iff h1 h2, one_mul, mul_comm, add_mul, inv_mul_cancel₀ hk]; ring

/-- Trajectory-level time-dependent fundamental equality along `stochNgnAnnealedIter`. -/
theorem stochNgnAnnealedStepsize_mul_norm_grad_sq {N : ℕ} {L : ℝ} {σ : ℕ → ℝ}
    (hσ : ∀ k, 0 < σ k) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochNgnAnnealedStepsize σ f g x₀ idx k ω *
        ‖g (idx k ω) (stochNgnAnnealedIter σ f g x₀ idx k ω)‖ ^ 2 =
      2 * ((σ k - stochNgnAnnealedStepsize σ f g x₀ idx k ω) / σ k) *
        f (idx k ω) (stochNgnAnnealedIter σ f g x₀ idx k ω) := by
  rw [stochNgnAnnealedStepsize_def]
  exact ngnStepsize_mul_norm_grad_sq_annealed hσ (hsmooth (idx k ω)) (hf_nonneg (idx k ω)) k _

/-- Trajectory-level time-dependent fundamental inequality along `stochNgnAnnealedIter`. -/
theorem stochNgnAnnealedStepsize_sq_mul_norm_grad_sq_le {N : ℕ} {L : ℝ} {σ : ℕ → ℝ}
    (hσ : ∀ k, 0 < σ k) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (x₀ : Ω → H) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    stochNgnAnnealedStepsize σ f g x₀ idx k ω ^ 2 *
        ‖g (idx k ω) (stochNgnAnnealedIter σ f g x₀ idx k ω)‖ ^ 2 ≤
      (4 * σ k * L / (1 + 2 * σ k * L)) * stochNgnAnnealedStepsize σ f g x₀ idx k ω *
          (f (idx k ω) (stochNgnAnnealedIter σ f g x₀ idx k ω) - compInf f (idx k ω)) +
        (2 * (σ k) ^ 2 * L / (1 + σ k * L)) *
          max 0 ((2 * σ k * L - 1) / (2 * σ k * L + 1)) * compInf f (idx k ω) := by
  rw [stochNgnAnnealedStepsize_def, compInf_def]
  exact fundamental_ngn_ineq_annealed hσ (hsmooth (idx k ω)) (hf_nonneg (idx k ω)) k _

/-- Canonical annealed regularization schedule `σ_k = σ₀ / √(k + 1)`. -/
def annealedSchedule (σ₀ : ℝ) (k : ℕ) : ℝ := σ₀ / Real.sqrt ((k : ℝ) + 1)

/-- Defining formula for `annealedSchedule`. -/
theorem annealedSchedule_def (σ₀ : ℝ) (k : ℕ) :
    annealedSchedule σ₀ k = σ₀ / Real.sqrt ((k : ℝ) + 1) := by rfl

/-- Initial value `annealedSchedule σ₀ 0 = σ₀`. -/
@[simp, grind =]
theorem annealedSchedule_zero (σ₀ : ℝ) : annealedSchedule σ₀ 0 = σ₀ := by
  simp [annealedSchedule_def]

/-- Positivity `0 < annealedSchedule σ₀ k` for `0 < σ₀`. -/
theorem annealedSchedule_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (k : ℕ) : 0 < annealedSchedule σ₀ k := by
  rw [annealedSchedule_def]; exact div_pos hσ₀ (Real.sqrt_pos.2 (by positivity))

/-- Upper bound `annealedSchedule σ₀ k ≤ σ₀` for `0 ≤ σ₀`. -/
theorem annealedSchedule_le {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) (k : ℕ) : annealedSchedule σ₀ k ≤ σ₀ := by
  rw [annealedSchedule_def]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact div_le_self hσ₀ ((Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (by linarith)))

/-- Monotone decrease of `k ↦ annealedSchedule σ₀ k` for `0 ≤ σ₀`. -/
theorem annealedSchedule_antitone {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) : Antitone (annealedSchedule σ₀) :=
  fun _ _ hk ↦ by
    rw [annealedSchedule_def, annealedSchedule_def]
    exact div_le_div_of_nonneg_left hσ₀ (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hk 1))

/-- Exact square identity `(annealedSchedule σ₀ k) ^ 2 = σ₀ ^ 2 * (1 / (k + 1))`. -/
theorem annealedSchedule_sq (σ₀ : ℝ) (k : ℕ) :
    annealedSchedule σ₀ k ^ 2 = σ₀ ^ 2 * (1 / ((k : ℝ) + 1)) := by
  rw [annealedSchedule_def, div_pow, Real.sq_sqrt (by positivity), div_eq_mul_one_div]

private lemma sum_annealedSchedule_sq_le (σ₀ : ℝ) {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.range K, annealedSchedule σ₀ k ^ 2 ≤
      σ₀ ^ 2 * ((3 / 2) * Real.log ((K : ℝ) + 1)) := by
  simp_rw [annealedSchedule_sq, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_sum_le_three_halves_log hK) (sq_nonneg σ₀)

private lemma sum_annealedWeight_mul_le_div {σ₀ B : ℝ} (hσ₀ : 0 < σ₀) {K : ℕ} (hK : 2 ≤ K)
    (hB : 0 ≤ B) {a : ℕ → ℝ}
    (hsum : ∑ k ∈ Finset.range K, annealedSchedule σ₀ k * a k ≤ B) :
    ∑ k ∈ Finset.range K, annealedWeight (annealedSchedule σ₀) K k * a k ≤
        B / (2 * σ₀ * (Real.sqrt (K : ℝ) - 1)) ∧ 0 < Real.sqrt (K : ℝ) - 1 := by
  have hsqrt : 0 < Real.sqrt (K : ℝ) - 1 := sub_pos.2 <| by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < K))
  have hden_ge : 2 * σ₀ * (Real.sqrt (K : ℝ) - 1) ≤
      ∑ j ∈ Finset.range K, annealedSchedule σ₀ j := by
    have heq : ∑ j ∈ Finset.range K, annealedSchedule σ₀ j =
        σ₀ * ∑ j ∈ Finset.range K, (1 / Real.sqrt ((j : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [annealedSchedule_def, div_eq_mul_one_div]
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left (two_mul_sqrt_sub_one_le_sum_inv_sqrt_succ K) hσ₀.le]
  have hS_pos : 0 < ∑ j ∈ Finset.range K, annealedSchedule σ₀ j :=
    lt_of_lt_of_le (by positivity) hden_ge
  refine ⟨?_, hsqrt⟩
  have hlhs : ∑ k ∈ Finset.range K, annealedWeight (annealedSchedule σ₀) K k * a k =
      (∑ k ∈ Finset.range K, annealedSchedule σ₀ k * a k) /
        ∑ j ∈ Finset.range K, annealedSchedule σ₀ j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [annealedWeight_def, mul_div_right_comm]
  rw [hlhs]
  exact (div_le_div_of_nonneg_right hsum hS_pos.le).trans
    (div_le_div_of_nonneg_left hB (by positivity) hden_ge)

/-- Leading rate constant `C₁ = (1 + 2 σ₀ L)(1 + σ₀ L) / (4 σ₀)` for annealed convex NGN. -/
def annealedC1 (σ₀ L : ℝ) : ℝ := (1 + 2 * σ₀ * L) * (1 + σ₀ * L) / (4 * σ₀)

/-- Defining formula for `annealedC1`. -/
theorem annealedC1_def (σ₀ L : ℝ) :
    annealedC1 σ₀ L = (1 + 2 * σ₀ * L) * (1 + σ₀ * L) / (4 * σ₀) := by rfl

/-- Positivity of `annealedC1 σ₀ L` for `0 < σ₀` and `0 ≤ L`. -/
theorem annealedC1_pos {σ₀ L : ℝ} (hσ₀ : 0 < σ₀) (hL : 0 ≤ L) : 0 < annealedC1 σ₀ L := by
  rw [annealedC1_def]; positivity

/-- Logarithmic variance constant `C₂ = (6 Δ_int + 2 max{0, 2 σ₀ L - 1} Δ_pos) L σ₀²`
for annealed convex NGN. -/
def annealedC2 (σ₀ L Δ_int Δ_pos : ℝ) : ℝ :=
  (6 * Δ_int + 2 * max 0 (2 * σ₀ * L - 1) * Δ_pos) * L * σ₀ ^ 2

/-- Defining formula for `annealedC2`. -/
theorem annealedC2_def (σ₀ L Δ_int Δ_pos : ℝ) :
    annealedC2 σ₀ L Δ_int Δ_pos =
      (6 * Δ_int + 2 * max 0 (2 * σ₀ * L - 1) * Δ_pos) * L * σ₀ ^ 2 := by rfl

/-- Non-negativity of `annealedC2` when `L, Δ_int, Δ_pos ≥ 0`. -/
theorem annealedC2_nonneg {σ₀ L Δ_int Δ_pos : ℝ} (hL : 0 ≤ L) (hΔ_int : 0 ≤ Δ_int)
    (hΔ_pos : 0 ≤ Δ_pos) : 0 ≤ annealedC2 σ₀ L Δ_int Δ_pos := by
  rw [annealedC2_def]; positivity

end AnnealedStepLemmasAndDefs

section AnnealedRates

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Deterministic conditional-expectation step bound over `Fin N` for convex annealed NGN. -/
theorem ngn_convex_annealed_avg_step_le {N : ℕ} (hN : 1 ≤ N) {L σ : ℝ} (hσ : 0 < σ)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i)) (x xStar : H) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖ngnStep σ (f i) (g i) x - xStar‖ ^ 2) - ‖x - xStar‖ ^ 2 ≤
      -ngnAnnealedT0 σ L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        (4 * L * σ ^ 2) * interpolationGap f xStar +
        ((2 / 3) * σ ^ 2 * L * max 0 (2 * σ * L - 1)) * positionGap f := by
  have : Nonempty H := ⟨x⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)) := fun i ↦
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hf_nonneg i y⟩
  have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    ngn_one_step_convex_annealed_pointwise hσ (hsmooth i) (hf_nonneg i) (hf_conv i)
      (compInf_nonneg (hf_nonneg i)) (compInf_le (hbdd i)) x xStar) (inv_nonneg.2 hN_pos.le)
  have hlhs : (N : ℝ)⁻¹ * ∑ i : Fin N, (‖ngnStep σ (f i) (g i) x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) =
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖ngnStep σ (f i) (g i) x - xStar‖ ^ 2) - ‖x - xStar‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_pos.ne']
  have hrhs : (N : ℝ)⁻¹ * ∑ i : Fin N, (-ngnAnnealedT0 σ L * (f i x - f i xStar) +
      (4 * L * σ ^ 2) * (f i xStar - compInf f i) +
      ((2 / 3) * σ ^ 2 * L * max 0 (2 * σ * L - 1)) * compInf f i) =
      -ngnAnnealedT0 σ L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        (4 * L * σ ^ 2) * interpolationGap f xStar +
        ((2 / 3) * σ ^ 2 * L * max 0 (2 * σ * L - 1)) * positionGap f := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def,
      interpolationGap_def, positionGap_def]
    ring
  rwa [hlhs, hrhs] at hmul

section GeneralAnnealedStochastic

variable [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- One-step expected Lyapunov inequality along `stochNgnAnnealedIter` for convex smooth
non-negative finite sums under any positive schedule `σ : ℕ → ℝ`. -/
theorem ngn_stoch_convex_annealed_one_step {N : ℕ} (hN : 1 ≤ N) {L : ℝ} {σ : ℕ → ℝ}
    (hσ : ∀ k, 0 < σ k) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀) {xStar : H}
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    ngnAnnealedT0 (σ k) L *
        ∫ ω, (TauCeti.finiteSumObj f (stochNgnAnnealedIter σ f g x₀ idx k ω) -
          TauCeti.finiteSumObj f xStar) ∂P ≤
      (∫ ω, ‖stochNgnAnnealedIter σ f g x₀ idx k ω - xStar‖ ^ 2 ∂P) -
        (∫ ω, ‖stochNgnAnnealedIter σ f g x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂P) +
        (4 * L * (σ k) ^ 2) * interpolationGap f xStar +
        ((2 / 3) * (σ k) ^ 2 * L * max 0 (2 * σ k * L - 1)) * positionGap f := by
  set F := TauCeti.finiteSumObj f
  set X := stochNgnAnnealedIter σ f g x₀ idx
  have hidx := (isUniformIndexSampling_iff.1 hsamp).1
  have hF_smooth := TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hcont : ∀ (t : ℕ) (i : Fin N), Continuous (ngnStep (σ t) (f i) (g i)) :=
    fun t i ↦ continuous_ngnStep (hσ t).le (hsmooth i) (hf_nonneg i)
  have hXk_meas : StronglyMeasurable (X k) := by
    rw [show X = stochStepIter (fun t i ↦ ngnStep (σ t) (f i) (g i)) x₀ idx from
      stochNgnAnnealedIter_def _ _ _ _ _]
    exact stronglyMeasurable_stochStepIter hcont hx₀_meas hidx k
  have hXk_sq := integrable_norm_stochNgnAnnealedIter_sub_sq (fun t ↦ (hσ t).le) hsmooth
    hf_nonneg hx₀_meas hx₀_int hidx k
  have hslice : ∀ i : Fin N,
      Integrable (fun ω ↦ ‖ngnStep (σ k) (f i) (g i) (X k ω) - xStar‖ ^ 2) P :=
    fun i ↦ by
      simpa only [stochNgnIter_succ, stochNgnIter_zero] using
        integrable_norm_stochNgnIter_sub_sq (hσ k).le hsmooth hf_nonneg hXk_meas hXk_sq
          (idx := fun _ _ ↦ i) (fun _ ↦ measurable_const) 1
  have havg := integral_step_avg_of_isUniformIndexSampling hcont hsamp k
    (Φ := fun y i ↦ ‖ngnStep (σ k) (f i) (g i) y - xStar‖ ^ 2)
    (fun i ↦ ((((hcont k i).sub continuous_const).norm).pow 2).measurable)
    (fun i ↦ by rw [← stochNgnAnnealedIter_def]; exact hslice i)
  have hnext_eq : ∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂P =
      ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖ngnStep (σ k) (f i) (g i) (X k ω) - xStar‖ ^ 2) ∂P := by
    simpa only [show X = stochNgnAnnealedIter σ f g x₀ idx from rfl,
      stochNgnAnnealedIter_def, stochStepIter_succ] using havg.2
  have havg_int := (integrable_finset_sum_real Finset.univ fun i _ ↦ hslice i).const_mul (N : ℝ)⁻¹
  have hF_sub_int : Integrable (fun ω ↦ F (X k ω) - F xStar) P :=
    (integrable_apply_of_hasLipschitzGrad hF_smooth hXk_meas hXk_sq).sub (integrable_const _)
  let err : ℝ := (4 * L * (σ k) ^ 2) * interpolationGap f xStar +
    ((2 / 3) * (σ k) ^ 2 * L * max 0 (2 * σ k * L - 1)) * positionGap f
  have hrhs_int : Integrable (fun ω ↦ -ngnAnnealedT0 (σ k) L * (F (X k ω) - F xStar) + err) P :=
    (hF_sub_int.const_mul _).add (integrable_const err)
  have hmono : (∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂P) - (∫ ω, ‖X k ω - xStar‖ ^ 2 ∂P) ≤
      -ngnAnnealedT0 (σ k) L * (∫ ω, (F (X k ω) - F xStar) ∂P) + err := by
    rw [hnext_eq, ← integral_sub havg_int hXk_sq]
    refine (integral_mono (havg_int.sub hXk_sq) hrhs_int fun ω ↦ ?_).trans_eq ?_
    · have hp := ngn_convex_annealed_avg_step_le hN (hσ k) hsmooth hf_nonneg hf_conv (X k ω) xStar
      rw [Pi.sub_apply]; dsimp only [F, err]; linarith
    · rw [integral_add (hF_sub_int.const_mul _) (integrable_const err), integral_const_mul,
        integral_const, probReal_univ, one_smul]
  dsimp only [err] at hmono; linarith

/-- **Convex Stochastic NGN Convergence with Annealed Schedule `σ_k = σ₀ / √(k + 1)`:**
for any `σ₀ > 0`, `N ≥ 1`, `K ≥ 2`, and global minimizer `xStar` of `TauCeti.finiteSumObj f`,
the `annealedWeight`-averaged iterate `x̄^K` achieves
`E[f(x̄^K) - f(x^*)] ≤ C₁ E[‖x⁰ - x^*‖²] / (√K - 1) + C₁ C₂ ln(K + 1) / (√K - 1)`
with the exact constants `annealedC1` and `annealedC2`. -/
theorem ngn_stoch_convex_annealed_rate {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {L σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) :
    let σ := annealedSchedule σ₀
    let xBar := annealedAvg σ (stochNgnAnnealedIter σ f g x₀ idx) K
    ∫ ω, (TauCeti.finiteSumObj f (xBar ω) - TauCeti.finiteSumObj f xStar) ∂P ≤
      annealedC1 σ₀ L * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (Real.sqrt (K : ℝ) - 1) +
        annealedC1 σ₀ L * annealedC2 σ₀ L (interpolationGap f xStar) (positionGap f) *
          Real.log ((K : ℝ) + 1) / (Real.sqrt (K : ℝ) - 1) := by
  intro σ xBar
  have : Nonempty H := ⟨xStar⟩
  set F := TauCeti.finiteSumObj f
  set X := stochNgnAnnealedIter σ f g x₀ idx
  have hidx := (isUniformIndexSampling_iff.1 hsamp).1
  have hF_smooth := TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hF_conv : ConvexOn ℝ univ F := TauCeti.convexOn_finiteSumObj hf_conv
  have hL : 0 ≤ L := hF_smooth.nonneg
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ annealedSchedule_pos hσ₀ k
  have hσ_le : ∀ k, σ k ≤ σ₀ := fun k ↦ annealedSchedule_le hσ₀.le k
  have hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)) := fun i ↦
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hf_nonneg i y⟩
  have hΔ_int_nn := interpolationGap_nonneg hbdd xStar
  have hΔ_pos_nn := positionGap_nonneg hf_nonneg
  have hF_min : ∀ y : H, F xStar ≤ F y := isMinOn_univ_iff.1 hxStar
  set D : ℝ := (1 + 2 * σ₀ * L) * (1 + σ₀ * L)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hcont : ∀ t i, Continuous (ngnStep (σ t) (f i) (g i)) :=
    fun t i ↦ continuous_ngnStep (hσ_pos t).le (hsmooth i) (hf_nonneg i)
  have hXk_meas : ∀ k : ℕ, StronglyMeasurable (X k) := fun k ↦ by
    rw [show X = stochStepIter (fun t i ↦ ngnStep (σ t) (f i) (g i)) x₀ idx from
      stochNgnAnnealedIter_def _ _ _ _ _]
    exact stronglyMeasurable_stochStepIter hcont hx₀_meas hidx k
  have hF_sub_int : ∀ k : ℕ, Integrable (fun ω ↦ F (X k ω) - F xStar) P := fun k ↦
    (integrable_apply_of_hasLipschitzGrad hF_smooth (hXk_meas k)
      (integrable_norm_stochNgnAnnealedIter_sub_sq (fun t ↦ (hσ_pos t).le) hsmooth hf_nonneg
        hx₀_meas hx₀_int hidx k)).sub (integrable_const _)
  have hstep_k : ∀ k : ℕ, (2 / D * σ k) * ∫ ω, (F (X k ω) - F xStar) ∂P ≤
      (∫ ω, ‖X k ω - xStar‖ ^ 2 ∂P) - (∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂P) +
        (4 * interpolationGap f xStar +
          (2 / 3) * max 0 (2 * σ₀ * L - 1) * positionGap f) * L * (σ k) ^ 2 := fun k ↦ by
    have hk_pos := hσ_pos k
    have hden_le : (1 + 2 * σ k * L) * (1 + σ k * L) ≤ D :=
      mul_le_mul (by nlinarith [hσ_le k]) (by nlinarith [hσ_le k]) (by positivity) (by positivity)
    have ht0 : 2 / D * σ k ≤ ngnAnnealedT0 (σ k) L := by
      have ht0_le : 2 / D * σ k ≤ ngnT0 (σ k) L := by
        rw [ngnT0_def, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      exact ht0_le.trans (ngnT0_le_ngnAnnealedT0 hk_pos.le hL)
    have hint_nn : 0 ≤ ∫ ω, (F (X k ω) - F xStar) ∂P :=
      integral_nonneg fun ω ↦ sub_nonneg.2 (hF_min (X k ω))
    have hlhs_le := mul_le_mul_of_nonneg_right ht0 hint_nn
    have hone := ngn_stoch_convex_annealed_one_step hN hσ_pos hsmooth hf_nonneg hf_conv
      hx₀_meas hx₀_int hsamp k
    have hmax_le : max 0 (2 * σ k * L - 1) ≤ max 0 (2 * σ₀ * L - 1) :=
      max_le_max le_rfl (by nlinarith [hσ_le k])
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ (2 / 3) * (σ k) ^ 2 * L)) hΔ_pos_nn
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_k k
  simp_rw [mul_assoc (2 / D)] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖X k ω - xStar‖ ^ 2 ∂P),
    show X 0 = x₀ from stochNgnAnnealedIter_zero _ _ _ _ _] at hsum
  have hXK_nn : 0 ≤ ∫ ω, ‖X K ω - xStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith)
  set B₀ : ℝ := (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
    annealedC2 σ₀ L (interpolationGap f xStar) (positionGap f) * Real.log ((K : ℝ) + 1)
  have hB₀_nn : 0 ≤ B₀ := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (annealedC2_nonneg hL hΔ_int_nn hΔ_pos_nn) hlog_nn)
  have hsum_sigma_le : ∑ k ∈ Finset.range K, σ k * (∫ ω, (F (X k ω) - F xStar) ∂P) ≤
      (D / 2) * B₀ := by
    have hsq : ∑ k ∈ Finset.range K, (σ k) ^ 2 ≤ σ₀ ^ 2 * ((3 / 2) * Real.log ((K : ℝ) + 1)) :=
      sum_annealedSchedule_sq_le σ₀ hK
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (4 * interpolationGap f xStar +
      (2 / 3) * max 0 (2 * σ₀ * L - 1) * positionGap f) * L)
    have hmax_nn : 0 ≤ max 0 (2 * σ₀ * L - 1) * positionGap f * L * σ₀ ^ 2 *
        Real.log ((K : ℝ) + 1) := by positivity
    have h2 : (2 / D) * ∑ k ∈ Finset.range K, σ k * (∫ ω, (F (X k ω) - F xStar) ∂P) ≤ B₀ := by
      dsimp only [B₀]; rw [annealedC2_def]; linarith
    have hm := mul_le_mul_of_nonneg_left h2 (div_nonneg hD_pos.le zero_le_two)
    have hcancel : (D / 2) * (2 / D) = 1 := by field_simp [hD_pos.ne']
    linarith [show (D / 2) * ((2 / D) * ∑ k ∈ Finset.range K,
      σ k * (∫ ω, (F (X k ω) - F xStar) ∂P)) =
      ∑ k ∈ Finset.range K, σ k * (∫ ω, (F (X k ω) - F xStar) ∂P) by
      rw [← mul_assoc, hcancel, one_mul]]
  obtain ⟨hw_div, hsqrt_pos⟩ := sum_annealedWeight_mul_le_div hσ₀ hK
    (mul_nonneg (div_nonneg hD_pos.le zero_le_two) hB₀_nn) hsum_sigma_le
  obtain ⟨hw_nn, hw_sum⟩ := annealedWeight_nonneg_and_sum_eq_one hσ_pos (by omega : 1 ≤ K)
  have hjensen : ∀ ω : Ω, F (xBar ω) - F xStar ≤
      ∑ k ∈ Finset.range K, annealedWeight σ K k * (F (X k ω) - F xStar) := fun ω ↦ by
    have hj := hF_conv.map_sum_le hw_nn hw_sum (p := fun k ↦ X k ω) (fun _ _ ↦ mem_univ _)
    simp only [smul_eq_mul] at hj
    have hconst : F xStar = ∑ k ∈ Finset.range K, annealedWeight σ K k * F xStar := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have hsub_sum : (∑ k ∈ Finset.range K, annealedWeight σ K k * F (X k ω)) -
        (∑ k ∈ Finset.range K, annealedWeight σ K k * F xStar) =
        ∑ k ∈ Finset.range K, annealedWeight σ K k * (F (X k ω) - F xStar) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
    rw [show xBar ω = ∑ k ∈ Finset.range K, annealedWeight σ K k • X k ω from
      annealedAvg_def _ _ _ _]
    linarith
  have hxBar_meas : StronglyMeasurable xBar := by
    have heq : xBar = ∑ k ∈ Finset.range K, (fun ω ↦ annealedWeight σ K k • X k ω) := by
      ext ω; dsimp only [xBar, X]; rw [annealedAvg_def, Finset.sum_apply]
    rw [heq]
    exact Finset.stronglyMeasurable_sum (Finset.range K) fun k _ ↦
      (hXk_meas k).const_smul (annealedWeight σ K k)
  have hcomb_int := integrable_finset_sum_real (Finset.range K) fun k _ ↦
    (hF_sub_int k).const_mul (annealedWeight σ K k)
  have hxBar_int : Integrable (fun ω ↦ F (xBar ω) - F xStar) P :=
    hcomb_int.mono'
      ((hF_smooth.continuous.comp_stronglyMeasurable hxBar_meas).sub
        stronglyMeasurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.2 (hF_min (xBar ω)))]; exact hjensen ω)
  calc ∫ ω, (F (xBar ω) - F xStar) ∂P
      ≤ ∫ ω, (∑ k ∈ Finset.range K, annealedWeight σ K k * (F (X k ω) - F xStar)) ∂P :=
        integral_mono hxBar_int hcomb_int hjensen
    _ = ∑ k ∈ Finset.range K, annealedWeight σ K k * (∫ ω, (F (X k ω) - F xStar) ∂P) := by
        rw [integral_finset_sum_real _ fun k _ ↦ (hF_sub_int k).const_mul _]
        exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ ≤ ((D / 2) * B₀) / (2 * σ₀ * (Real.sqrt (K : ℝ) - 1)) := hw_div
    _ = annealedC1 σ₀ L * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (Real.sqrt (K : ℝ) - 1) +
          annealedC1 σ₀ L * annealedC2 σ₀ L (interpolationGap f xStar) (positionGap f) *
            Real.log ((K : ℝ) + 1) / (Real.sqrt (K : ℝ) - 1) := by
        dsimp only [D, B₀]; rw [annealedC1_def]
        field_simp [hσ₀.ne', hsqrt_pos.ne']; ring

/-- **Annealed Non-Convex Stochastic NGN Rate:** under `σ_k = σ₀ / √(k + 1)` with `0 < σ₀`,
`σ₀ * L ≤ 1 / 2`, and `K ≥ 2`, the `annealedWeight`-weighted expected squared gradient norm
decays as `O(ln(K + 1) / (√K - 1))`. -/
theorem ngn_stoch_nonconvex_annealed_rate {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {L σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₀L : σ₀ * L ≤ 1 / 2)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hbdd_var : BddAbove (Set.range (stochGradVar g)))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P)
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) :
    let σ := annealedSchedule σ₀
    let fStar := sInf (Set.range (TauCeti.finiteSumObj f))
    ∫ ω, (∑ k ∈ Finset.range K, annealedWeight σ K k *
        ‖TauCeti.finiteSumGrad g (stochNgnAnnealedIter σ f g x₀ idx k ω)‖ ^ 2) ∂P ≤
      6 * (∫ ω, (TauCeti.finiteSumObj f (x₀ ω) - fStar) ∂P) /
          (σ₀ * (Real.sqrt (K : ℝ) - 1)) +
        (27 / 2) * σ₀ * L * stochGradNoiseSq g * Real.log ((K : ℝ) + 1) /
          (Real.sqrt (K : ℝ) - 1) := by
  intro σ fStar
  set F := TauCeti.finiteSumObj f
  set gf := TauCeti.finiteSumGrad g
  set X := stochNgnAnnealedIter σ f g x₀ idx
  have hidx := (isUniformIndexSampling_iff.1 hsamp).1
  have hF_smooth : TauCeti.HasLipschitzGrad L F gf :=
    TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hL : 0 ≤ L := hF_smooth.nonneg
  have hbdd_F : BddBelow (Set.range F) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact finiteSumObj_nonneg hf_nonneg y⟩
  have hmin_F : ∀ y : H, fStar ≤ F y := fun y ↦ csInf_le hbdd_F (mem_range_self y)
  have hσ_pos : ∀ k, 0 < σ k := fun k ↦ annealedSchedule_pos hσ₀ k
  have hcont : ∀ t i, Continuous (ngnStep (σ t) (f i) (g i)) :=
    fun t i ↦ continuous_ngnStep (hσ_pos t).le (hsmooth i) (hf_nonneg i)
  have hXk_int : ∀ k : ℕ, Integrable (fun ω ↦ F (X k ω)) P := fun k ↦
    integrable_finiteSumObj_stochNgnAnnealedIter hN (fun t ↦ (hσ_pos t).le) hsmooth
      hf_nonneg hx₀_meas hx₀_int hidx k
  have hgrad_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖gf (X k ω)‖ ^ 2) P := fun k ↦
    integrable_norm_finiteSumGrad_sq_of_obj hN hsmooth hf_nonneg
      (by
        rw [show X = stochStepIter (fun t i ↦ ngnStep (σ t) (f i) (g i)) x₀ idx from
          stochNgnAnnealedIter_def _ _ _ _ _]
        exact stronglyMeasurable_stochStepIter hcont hx₀_meas hidx k)
      (hXk_int k)
  have hstep_k : ∀ k : ℕ, σ k * (∫ ω, ‖gf (X k ω)‖ ^ 2 ∂P) ≤
      12 * ((∫ ω, F (X k ω) ∂P) - (∫ ω, F (X (k + 1) ω) ∂P)) +
        18 * L * stochGradNoiseSq g * (σ k) ^ 2 := fun k ↦ by
    have hσkL : σ k * L ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (annealedSchedule_le hσ₀.le k) hL).trans hσ₀L
    have hone := ngn_stoch_nonconvex_annealed_one_step hN hσ_pos hsmooth hf_nonneg hbdd_var
      hx₀_meas hx₀_int hsamp (k := k) hσkL
    have hmul := mul_le_mul_of_nonneg_left hone (hσ_pos k).le
    have hk_ne : σ k ≠ 0 := (hσ_pos k).ne'
    have h1 : σ k * (-(12 / σ k) * ((∫ ω, F (X (k + 1) ω) ∂P) - (∫ ω, F (X k ω) ∂P))) =
        12 * ((∫ ω, F (X k ω) ∂P) - (∫ ω, F (X (k + 1) ω) ∂P)) := by field_simp [hk_ne]; ring
    linarith [show σ k * (18 * σ k * L * stochGradNoiseSq g) =
      18 * L * stochGradNoiseSq g * (σ k) ^ 2 by ring]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_k k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k ↦ ∫ ω, F (X k ω) ∂P),
    show X 0 = x₀ from stochNgnAnnealedIter_zero _ _ _ _ _] at hsum
  have hFK_ge : fStar ≤ ∫ ω, F (X K ω) ∂P := by
    simpa [integral_const] using
      integral_mono (integrable_const fStar) (hXk_int K) fun _ ↦ hmin_F _
  have hx0_sub : (∫ ω, F (x₀ ω) ∂P) - fStar = ∫ ω, (F (x₀ ω) - fStar) ∂P := by
    rw [integral_sub hx₀_int (integrable_const fStar), integral_const, probReal_univ, one_smul]
  have hx0_nn : 0 ≤ ∫ ω, (F (x₀ ω) - fStar) ∂P :=
    integral_nonneg fun _ ↦ sub_nonneg.2 (hmin_F _)
  have hnoise_nn := stochGradNoiseSq_nonneg hbdd_var
  have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith)
  set B_nc : ℝ := 12 * (∫ ω, (F (x₀ ω) - fStar) ∂P) +
    27 * σ₀ ^ 2 * L * stochGradNoiseSq g * Real.log ((K : ℝ) + 1)
  have hB_nn : 0 ≤ B_nc := by dsimp only [B_nc]; positivity
  have hnum_le : ∑ k ∈ Finset.range K, σ k * (∫ ω, ‖gf (X k ω)‖ ^ 2 ∂P) ≤ B_nc := by
    have hm := mul_le_mul_of_nonneg_left (sum_annealedSchedule_sq_le σ₀ hK :
      ∑ k ∈ Finset.range K, (σ k) ^ 2 ≤ _) (by positivity : 0 ≤ 18 * L * stochGradNoiseSq g)
    dsimp only [B_nc]; linarith
  obtain ⟨hw_div, hsqrt_pos⟩ := sum_annealedWeight_mul_le_div hσ₀ hK hB_nn hnum_le
  calc ∫ ω, (∑ k ∈ Finset.range K, annealedWeight σ K k * ‖gf (X k ω)‖ ^ 2) ∂P
      = ∑ k ∈ Finset.range K, annealedWeight σ K k * (∫ ω, ‖gf (X k ω)‖ ^ 2 ∂P) := by
        rw [integral_finset_sum_real _ fun k _ ↦ (hgrad_int k).const_mul _]
        exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ ≤ B_nc / (2 * σ₀ * (Real.sqrt (K : ℝ) - 1)) := hw_div
    _ = 6 * (∫ ω, (F (x₀ ω) - fStar) ∂P) / (σ₀ * (Real.sqrt (K : ℝ) - 1)) +
          (27 / 2) * σ₀ * L * stochGradNoiseSq g * Real.log ((K : ℝ) + 1) /
            (Real.sqrt (K : ℝ) - 1) := by
        dsimp only [B_nc]; field_simp [hσ₀.ne', hsqrt_pos.ne']; ring

end GeneralAnnealedStochastic

/-- Deterministic-initialization specialization of `ngn_stoch_convex_annealed_rate` on
`uniformTrajectoryMeasure N hN`, matching `‖x₀ - xStar‖ ^ 2` directly. -/
theorem ngn_stoch_convex_annealed_rate_trajectory {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {L σ₀ : ℝ} (hσ₀ : 0 < σ₀) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (x₀ : H) :
    let σ := annealedSchedule σ₀
    let xBar := annealedAvg σ
      (stochNgnAnnealedIter σ f g (fun _ ↦ x₀) (fun k ω ↦ ω k)) K
    ∫ ω, (TauCeti.finiteSumObj f (xBar ω) - TauCeti.finiteSumObj f xStar)
        ∂(uniformTrajectoryMeasure N hN) ≤
      annealedC1 σ₀ L * ‖x₀ - xStar‖ ^ 2 / (Real.sqrt (K : ℝ) - 1) +
        annealedC1 σ₀ L * annealedC2 σ₀ L (interpolationGap f xStar) (positionGap f) *
          Real.log ((K : ℝ) + 1) / (Real.sqrt (K : ℝ) - 1) := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    ngn_stoch_convex_annealed_rate (P := uniformTrajectoryMeasure N hN) hN hK hσ₀
      hsmooth hf_nonneg hf_conv hxStar (x₀ := fun _ ↦ x₀) stronglyMeasurable_const
      (integrable_const _) (isUniformIndexSampling_trajectory hN x₀)

end AnnealedRates

end AnnealedRegularization

end Papers.arxiv_2407_04358

end
