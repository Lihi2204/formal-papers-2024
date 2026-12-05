module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.ProbabilityFlowInvariance
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.DiscretizationMap

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum
import Papers.arxiv_2410_23285.ProbabilityFlowODE

/-!
# Counterexamples for Literal Compiled-Source Statements

Proves self-contained counterexamples (under standard Lean axioms) on genuine probability measures
on `EuclideanSpace ℝ (Fin d)` (`Measure.dirac 0` and `stdGaussian (EuclideanSpace ℝ (Fin d))`) for
the four literal source-statement discrepancies requiring refined hypotheses or disambiguation in
`arXiv:2410.23285v3`:

1. `counterexample_lem_bound_cond_literal`: literal `lem:bound_cond` (`eq:bound_cond` and
   `eq:bound_cond_score_fn`) without a polynomial lower bound `τ ≥ T^{-c}` fails for every
   constant `C > 0`.
2. `counterexample_u1_l2norm_high_prob_literal`: literal `eq:u1-l2norm-high-prob-ub` without a
   polynomial lower bound `τ ≥ T^{-c}` fails for every constant `C > 0`.
3. `exists_log_one_sub_lt_neg` and `counterexample_klDiv_step_T_literal`: literal step `(iii)` of
   `eq:KL-step-T` (`log (1 - x) ≥ -x` and `KL(p_{X_T} ‖ N(0, I_d)) ≤ (1/2) ᾱ_T E[‖X₀‖²]`) fails
   on `P₀ = Measure.dirac 0`.
4. `counterexample_Y_t_1_alt_literal`: literal identity `eq:Y-t-1-alt` (`proof-lemma-disc.tex:140`)
   relating `Y_{t-1}^\star` (`analysis.tex:74`, `eq:Y-star-defn-1`) and `\varphi_t^{\mathrm{acc}}`
   fails on `P₀ = stdGaussian (EuclideanSpace ℝ (Fin d))` at a point in `typicalSet`.

## Main declarations

* `tildeDensity_dirac_zero`, `neg_log_tildeDensity_dirac_zero`, `integral_posterior_dirac_zero`,
  `tildeScore_dirac_zero`, `gradLogHeatConv_dirac_zero`, `probFlowHeat_dirac_zero`,
  `probFlow_dirac_zero`, `deriv_scaled_tildeScore_probFlow_dirac_zero`
* `counterexample_lem_bound_cond_literal`
* `counterexample_u1_l2norm_high_prob_literal`
* `exists_log_one_sub_lt_neg`, `klDiv_forwardLaw_dirac_zero`,
  `counterexample_klDiv_step_T_literal`
* `counterexample_Y_t_1_alt_literal`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### Exact formulas for `P₀ = Measure.dirac 0` -/

section DiracZero

/-- Exact Gaussian-smoothed density for the point-mass data distribution `P₀ = Measure.dirac 0`. -/
theorem tildeDensity_dirac_zero {d : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    tildeDensity (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ x =
      (2 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * τ)) := by
  rw [tildeDensity_eq_integral_gaussian _ hτ x, integral_dirac, smul_zero, sub_zero]

/-- Negative log-density for `P₀ = Measure.dirac 0`. -/
theorem neg_log_tildeDensity_dirac_zero {d : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    -Real.log (tildeDensity (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ x) =
      (d : ℝ) / 2 * Real.log (2 * π * τ) + ‖x‖ ^ 2 / (2 * τ) := by
  have hτ0 : 0 < τ := hτ.1
  rw [tildeDensity_dirac_zero hτ x,
    Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
    Real.log_rpow (by positivity), Real.log_exp]
  ring

/-- Posterior expectation for `P₀ = Measure.dirac 0` evaluates at `0`. -/
theorem integral_posterior_dirac_zero {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → G) :
    ∫ x₀, f x₀ ∂(posterior (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ x) = f 0 := by
  rw [integral_posterior_eq _ hτ x f, integral_dirac, integral_dirac, smul_smul,
    inv_mul_cancel₀ (postWeight_pos τ x 0).ne', one_smul]

/-- Exact score function `s̃⋆(x, τ) = -τ⁻¹ x` for `P₀ = Measure.dirac 0`. -/
theorem tildeScore_dirac_zero {d : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    tildeScore (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ x = -(τ⁻¹) • x := by
  rw [tildeScore_eq_tweedie _ hτ x, integral_posterior_dirac_zero hτ.1 x, smul_zero, sub_zero]

/-- Exact heat-kernel score `∇ log (K_s ⋆ δ_0)(y) = -(2s)⁻¹ y` for `P₀ = Measure.dirac 0`. -/
theorem gradLogHeatConv_dirac_zero {d : ℕ} {s : ℝ} (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin d)) :
    gradLogHeatConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) s y = -(2 * s)⁻¹ • y := by
  set τ : ℝ := 2 * s / (1 + 2 * s)
  have hτ : τ ∈ Set.Ioo 0 1 :=
    ⟨div_pos (by positivity) (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
  have h1τ : 1 - τ = (1 + 2 * s)⁻¹ := by simp only [τ]; field_simp; ring
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr (sub_pos.mpr hτ.2)
  have hheat : heatTime τ = s := by rw [heatTime_def, h1τ]; simp only [τ]; field_simp
  have h := tildeScore_eq_gradLogHeatConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) hτ
    (√(1 - τ) • y)
  rw [smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul, hheat, tildeScore_dirac_zero hτ] at h
  have h' := congrArg (fun v ↦ √(1 - τ) • v) h
  rw [smul_smul, smul_smul] at h'
  have hrhs : √(1 - τ) • (√(1 - τ))⁻¹ •
      gradLogHeatConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) s y =
      gradLogHeatConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) s y := by
    rw [smul_smul, mul_inv_cancel₀ hs1τ.ne', one_smul]
  rw [hrhs] at h'
  rw [← h']; congr 1
  rw [mul_assoc, mul_comm (-τ⁻¹), ← mul_assoc, Real.mul_self_sqrt (sub_pos.mpr hτ.2).le, h1τ]
  simp only [τ]; field_simp [hs.ne']

/-- Exact heat-time probability flow `probFlowHeat (Measure.dirac 0) s₀ s y₀ = (√s / √s₀) • y₀`. -/
theorem probFlowHeat_dirac_zero {d : ℕ} {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    probFlowHeat (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) s₀ s y₀ = (√s / √s₀) • y₀ := by
  set a := min s₀ s / 2; set b := max s₀ s + 1
  have ha : 0 < a := half_pos (lt_min hs₀ hs)
  have hs₀_m : s₀ ∈ Set.Icc a b :=
    ⟨(half_lt_self (lt_min hs₀ hs)).le.trans (min_le_left _ _),
      (le_max_left _ _).trans (by linarith)⟩
  have hs_m : s ∈ Set.Icc a b :=
    ⟨(half_lt_self (lt_min hs₀ hs)).le.trans (min_le_right _ _),
      (le_max_right _ _).trans (by linarith)⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (√t / √s₀) • y₀
  have hγ_cont : ContinuousOn γ (Set.Icc a b) :=
    ((Real.continuous_sqrt.div_const _).smul continuous_const).continuousOn
  have hγ_init : γ s₀ = y₀ := by simp [γ, div_self (Real.sqrt_pos.mpr hs₀).ne']
  have hγ_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt γ (-gradLogHeatConv (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) t (γ t)) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    rw [gradLogHeatConv_dirac_zero ht0, neg_smul, neg_neg]
    have hd : HasDerivAt (fun r ↦ √r / √s₀) (1 / (2 * √t) / √s₀) t :=
      (Real.hasDerivAt_sqrt ht0.ne').div_const (√s₀)
    refine (hd.smul_const y₀).congr_deriv ?_
    simp only [γ, smul_smul]; congr 1
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    field_simp [(Real.sqrt_pos.mpr hs₀).ne', (Real.sqrt_pos.mpr ht0).ne', ht0.ne']
    linarith
  exact (eq_probFlowHeat_of_hasDerivAt _ ha hs₀_m hγ_cont hγ_init hγ_deriv hs_m).symm

/-- Exact diffusion-time probability flow `probFlow (Measure.dirac 0) τ₀ τ x = (√τ / √τ₀) • x`. -/
theorem probFlow_dirac_zero {d : ℕ} {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    probFlow (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ₀ τ x = (√τ / √τ₀) • x := by
  rw [probFlow_def, probFlowHeat_dirac_zero (heatTime_pos hτ₀) (heatTime_pos hτ),
    smul_smul, smul_smul]
  congr 1
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [heatTime_def, heatTime_def, Real.sqrt_div hτ.1.le, Real.sqrt_mul zero_le_two (1 - τ),
    Real.sqrt_div hτ₀.1.le, Real.sqrt_mul zero_le_two (1 - τ₀)]
  field_simp [(Real.sqrt_pos.mpr h1τ).ne', (Real.sqrt_pos.mpr h1τ₀).ne',
    (Real.sqrt_pos.mpr hτ₀.1).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Exact derivative of `r ↦ (1 - r)^{-3/2} s̃⋆(x_r^⋆, r)` at `r = τ` for `P₀ = Measure.dirac 0`. -/
theorem deriv_scaled_tildeScore_probFlow_dirac_zero {d : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun r ↦ (1 - r) ^ (-(3 : ℝ) / 2) •
        tildeScore (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) r
          (probFlow (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ r x)) τ =
      ((1 / 2) * (1 - 4 * τ) * (1 - τ) ^ (-(5 : ℝ) / 2) * τ ^ (-(2 : ℝ))) • x := by
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  let g : ℝ → ℝ := fun r ↦ -(√τ)⁻¹ * ((1 - r) ^ (-(3 : ℝ) / 2) * r ^ (-(1 : ℝ) / 2))
  have hev : (fun r ↦ (1 - r) ^ (-(3 : ℝ) / 2) •
      tildeScore (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) r
        (probFlow (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ r x)) =ᶠ[𝓝 τ]
      fun r ↦ g r • x := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun r hr ↦ ?_
    dsimp only [g]
    rw [probFlow_dirac_zero hτ hr x, tildeScore_dirac_zero hr, smul_smul, smul_smul]
    congr 1
    have hr0 : 0 < r := hr.1
    have hpow : r⁻¹ * √r = r ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hr0]; norm_num
    rw [← hpow]; ring
  have hd1 : HasDerivAt (fun r ↦ (1 - r) ^ (-(3 : ℝ) / 2))
      ((3 / 2) * (1 - τ) ^ (-(5 : ℝ) / 2)) τ := by
    have h := ((hasDerivAt_id τ).const_sub 1).rpow_const (p := -(3 : ℝ) / 2) (Or.inl h1τ.ne')
    refine h.congr_deriv ?_
    rw [id_eq, show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]; ring
  have hd2 : HasDerivAt (fun r ↦ r ^ (-(1 : ℝ) / 2))
      (-(1 / 2) * τ ^ (-(3 : ℝ) / 2)) τ := by
    have h := (hasDerivAt_id τ).rpow_const (p := -(1 : ℝ) / 2) (Or.inl hτ0.ne')
    refine h.congr_deriv ?_
    rw [id_eq, show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by norm_num]; ring
  have hdg : HasDerivAt g
      ((1 / 2) * (1 - 4 * τ) * (1 - τ) ^ (-(5 : ℝ) / 2) * τ ^ (-(2 : ℝ))) τ := by
    refine ((hd1.mul hd2).const_mul (-(√τ)⁻¹)).congr_deriv ?_
    have hinv_sqrt : (√τ)⁻¹ = τ ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ0.le, neg_div]
    have hτ1 : τ ^ (-(1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 2) = τ * τ ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hτ0]; conv_rhs => lhs; rw [← Real.rpow_one τ]
      rw [← Real.rpow_add hτ0]; norm_num
    have hτ2 : τ ^ (-(1 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) = τ ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hτ0]; norm_num
    have h1τ_eq : (1 - τ) ^ (-(3 : ℝ) / 2) = (1 - τ) * (1 - τ) ^ (-(5 : ℝ) / 2) := by
      conv_rhs => lhs; rw [← Real.rpow_one (1 - τ)]
      rw [← Real.rpow_add h1τ]; norm_num
    rw [hinv_sqrt]
    calc -(τ ^ (-(1 : ℝ) / 2)) *
          ((3 / 2) * (1 - τ) ^ (-(5 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 2) +
            (1 - τ) ^ (-(3 : ℝ) / 2) * (-(1 / 2) * τ ^ (-(3 : ℝ) / 2)))
        = -(3 / 2) * (1 - τ) ^ (-(5 : ℝ) / 2) * (τ ^ (-(1 : ℝ) / 2) * τ ^ (-(1 : ℝ) / 2)) +
          (1 / 2) * (1 - τ) ^ (-(3 : ℝ) / 2) * (τ ^ (-(1 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2)) := by
            ring
      _ = -(3 / 2) * (1 - τ) ^ (-(5 : ℝ) / 2) * (τ * τ ^ (-(2 : ℝ))) +
          (1 / 2) * ((1 - τ) * (1 - τ) ^ (-(5 : ℝ) / 2)) * τ ^ (-(2 : ℝ)) := by
            rw [hτ1, hτ2, ← h1τ_eq]
      _ = (1 / 2) * (1 - 4 * τ) * (1 - τ) ^ (-(5 : ℝ) / 2) * τ ^ (-(2 : ℝ)) := by ring
  exact (hdg.smul_const x).congr_of_eventuallyEq hev |>.deriv

private lemma sq_rpow_half_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ 2) ^ ((k : ℝ) / 2) = x ^ k := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx,
    show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]

private lemma exists_tau_dirac_zero {d : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 1 ≤ M) :
    ∃ (τ : ℝ) (_ : τ ∈ Set.Ioo 0 (1 / 8)) (x : EuclideanSpace ℝ (Fin d)),
      ‖x‖ = √(τ * d * M) ∧
      -Real.log (tildeDensity (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ x) = 0 := by
  let τ : ℝ := Real.exp (-M) / (2 * π)
  have hτ_pos : 0 < τ := div_pos (Real.exp_pos _) (by positivity)
  have hexp_le : Real.exp (-M) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos M) (by norm_num), one_div, inv_inv]
    linarith [Real.add_one_le_exp M]
  have hτ_lt : τ < 1 / 8 := by
    have hpi : (6 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
    calc τ = Real.exp (-M) / (2 * π) := rfl
      _ ≤ (1 / 2) / (2 * π) := div_le_div_of_nonneg_right hexp_le (by positivity)
      _ < (1 / 2) / 6 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
      _ < 1 / 8 := by norm_num
  have hτ01 : τ ∈ Set.Ioo 0 1 := ⟨hτ_pos, by linarith⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let x : EuclideanSpace ℝ (Fin d) := √(τ * d * M) • EuclideanSpace.single i₀ (1 : ℝ)
  have hnorm : ‖x‖ = √(τ * d * M) := by
    have h1 : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one i₀
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hlog : Real.log (2 * π * τ) = -M := by
    rw [show 2 * π * τ = Real.exp (-M) by simp only [τ]; field_simp [Real.pi_ne_zero],
      Real.log_exp]
  refine ⟨τ, ⟨hτ_pos, hτ_lt⟩, x, hnorm, ?_⟩
  rw [neg_log_tildeDensity_dirac_zero hτ01 x, hnorm, hlog,
    Real.sq_sqrt (by positivity : 0 ≤ τ * d * M)]
  field_simp [hτ_pos.ne']; ring

end DiracZero

/-! ### Counterexample 1: Literal `lem:bound_cond` (`eq:bound_cond`, `eq:bound_cond_score_fn`) -/

section CounterexampleBoundCond

/-- Counterexample to literal `lem:bound_cond` (`eq:bound_cond` and `eq:bound_cond_score_fn`) when
no polynomial lower bound `τ ≥ T^{-c}` is imposed: for every `C > 0`, `d ≥ 1`, `T ≥ 2`, `θ > 1`,
and `k ≥ 1`, taking `P₀ = Measure.dirac 0` and sufficiently small `τ ∈ (0, 1)` violates both the
posterior moment bound and the score norm bound at a point `x` with `-log p_{X̃_τ}(x) = 0`. -/
theorem counterexample_lem_bound_cond_literal {d T k : ℕ} {C θ : ℝ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hk : 1 ≤ k) (hC : 0 < C) (hθ : 1 < θ) :
    ∃ (P₀ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure P₀ ∧
      ∃ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ x : EuclideanSpace ℝ (Fin d),
        -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T ∧
        C * (θ * d * τ * Real.log T) ^ ((k : ℝ) / 2) <
          ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) ∧
        C * √(θ * d * Real.log T / τ) < ‖tildeScore P₀ τ x‖ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  set M : ℝ := max 1 ((C + 1) ^ 2 * θ * Real.log T)
  obtain ⟨τ, hτ8, x, hnorm, hdens⟩ := exists_tau_dirac_zero hd (le_max_left 1 _)
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ8.1, by linarith [hτ8.2]⟩
  have hτ0 : 0 < τ := hτ.1
  have hM_ge : (C + 1) ^ 2 * θ * Real.log T ≤ M := le_max_right _ _
  have hC1_pow : C < (C + 1) ^ k := by
    have h1 : C + 1 ≤ (C + 1) ^ k := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ C + 1) hk
    linarith
  have hpost : ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior (Measure.dirac 0) τ x) =
      (τ * d * M) ^ ((k : ℝ) / 2) := by
    rw [integral_posterior_dirac_zero hτ0 x, smul_zero, sub_zero, hnorm, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hbase_le : (C + 1) ^ 2 * (θ * d * τ * Real.log T) ≤ τ * d * M := by
    have := mul_le_mul_of_nonneg_left hM_ge (mul_nonneg hτ0.le hd_pos.le)
    linarith
  have hmom_lt : C * (θ * d * τ * Real.log T) ^ ((k : ℝ) / 2) < (τ * d * M) ^ ((k : ℝ) / 2) := by
    have h1 : ((C + 1) ^ 2 * (θ * d * τ * Real.log T)) ^ ((k : ℝ) / 2) ≤
        (τ * d * M) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
      sq_rpow_half_nat (by linarith : 0 ≤ C + 1) k] at h1
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hC1_pow (Real.rpow_pos_of_pos (by positivity) _))
      h1
  have hscore_lt : C * √(θ * d * Real.log T / τ) < ‖tildeScore (Measure.dirac 0) τ x‖ := by
    rw [tildeScore_dirac_zero hτ x, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hτ0), hnorm]
    have hsqrt_eq : τ⁻¹ * √(τ * d * M) = √(d * M / τ) := by
      rw [show τ⁻¹ = √(τ⁻¹ ^ 2) by rw [Real.sqrt_sq (inv_nonneg.mpr hτ0.le)],
        ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hτ0.ne']
    rw [hsqrt_eq]
    have hdiv_le : (C + 1) ^ 2 * (θ * d * Real.log T / τ) ≤ d * M / τ := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hτ0]
      nlinarith
    have h2 : (C + 1) * √(θ * d * Real.log T / τ) ≤ √(d * M / τ) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ C + 1), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hdiv_le
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith)
      (Real.sqrt_pos.mpr (by positivity))) h2
  refine ⟨Measure.dirac 0, inferInstance, τ, hτ, x, ?_, ?_, hscore_lt⟩
  · rw [hdens]; positivity
  · rwa [hpost]

end CounterexampleBoundCond

/-! ### Counterexample 2: Literal `eq:u1-l2norm-high-prob-ub` -/

section CounterexampleU1

/-- Counterexample to literal `eq:u1-l2norm-high-prob-ub` without a polynomial lower bound
`τ ≥ T^{-c}`: for every `C > 0`, `d ≥ 1`, `T ≥ 2`, `C₂ > 0`, and `k ≥ 1`, taking
`P₀ = Measure.dirac 0` and sufficiently small `τ ∈ (0, 1)` makes the derivative norm exceed the
claimed bound at a point `x` with `-log p_{X̃_τ}(x) = 0 ≤ 2 C₂ d log T`. -/
theorem counterexample_u1_l2norm_high_prob_literal {d T k : ℕ} {C C₂ : ℝ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hk : 1 ≤ k) (hC : 0 < C) (hC₂ : 0 < C₂) :
    ∃ (P₀ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure P₀ ∧
      ∃ τ ∈ Set.Ioo (0 : ℝ) 1, ∃ x : EuclideanSpace ℝ (Fin d),
        -Real.log (tildeDensity P₀ τ x) ≤ 2 * C₂ * d * Real.log T ∧
        C * (1 - τ) ^ (-(k : ℝ)) * (d * Real.log T / (τ * (1 - τ))) ^ ((3 : ℝ) * k / 2) <
          ‖deriv (fun r ↦ (1 - r) ^ (-(3 : ℝ) / 2) •
            tildeScore P₀ r (probFlow P₀ τ r x)) τ‖ ^ k := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  set M : ℝ := max 1 (16 * (C + 1) ^ 2 * (d : ℝ) ^ 2 * (Real.log T) ^ 3)
  obtain ⟨τ, hτ8, x, hnorm, hdens⟩ := exists_tau_dirac_zero hd (le_max_left 1 _)
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ8.1, by linarith [hτ8.2]⟩
  have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hM_ge : 16 * (C + 1) ^ 2 * (d : ℝ) ^ 2 * (Real.log T) ^ 3 ≤ M := le_max_right _ _
  have h14 : (1 / 2 : ℝ) ≤ 1 - 4 * τ := by linarith [hτ8.2]
  have hC1_pow : C < (C + 1) ^ k := by
    have h1 : C + 1 ≤ (C + 1) ^ k := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ C + 1) hk
    linarith
  let scale : ℝ := (1 - τ) ^ (-(5 : ℝ) * k / 2) * τ ^ (-(3 : ℝ) * k / 2)
  have hscale_pos : 0 < scale :=
    mul_pos (Real.rpow_pos_of_pos h1τ _) (Real.rpow_pos_of_pos hτ0 _)
  have hlhs_eq :
      C * (1 - τ) ^ (-(k : ℝ)) * (d * Real.log T / (τ * (1 - τ))) ^ ((3 : ℝ) * k / 2) =
        C * scale * (d * Real.log T) ^ ((3 : ℝ) * k / 2) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hτ0.le h1τ.le,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg hτ0.le, ← Real.rpow_neg h1τ.le]
    have h1τ_pow : (1 - τ) ^ (-(k : ℝ)) * (1 - τ) ^ (-((3 : ℝ) * k / 2)) =
        (1 - τ) ^ (-(5 : ℝ) * k / 2) := by
      rw [← Real.rpow_add h1τ]; congr 1; ring
    simp only [scale]
    calc C * (1 - τ) ^ (-(k : ℝ)) * ((d * Real.log T) ^ ((3 : ℝ) * k / 2) *
            (τ ^ (-((3 : ℝ) * k / 2)) * (1 - τ) ^ (-((3 : ℝ) * k / 2))))
        = C * ((1 - τ) ^ (-(k : ℝ)) * (1 - τ) ^ (-((3 : ℝ) * k / 2))) *
            τ ^ (-((3 : ℝ) * k / 2)) * (d * Real.log T) ^ ((3 : ℝ) * k / 2) := by ring
      _ = C * ((1 - τ) ^ (-(5 : ℝ) * k / 2) * τ ^ (-(3 : ℝ) * k / 2)) *
            (d * Real.log T) ^ ((3 : ℝ) * k / 2) := by
            rw [h1τ_pow, show -((3 : ℝ) * k / 2) = -(3 : ℝ) * k / 2 by ring]; ring
  have hderiv_norm :
      ‖deriv (fun r ↦ (1 - r) ^ (-(3 : ℝ) / 2) •
          tildeScore (Measure.dirac 0) r (probFlow (Measure.dirac 0) τ r x)) τ‖ =
        (1 / 2) * (1 - 4 * τ) * (1 - τ) ^ (-(5 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * √(d * M) := by
    rw [deriv_scaled_tildeScore_probFlow_dirac_zero hτ x, norm_smul,
      Real.norm_of_nonneg (by positivity), hnorm, mul_assoc τ, Real.sqrt_mul hτ0.le,
      Real.sqrt_eq_rpow τ]
    have hτ_comb : τ ^ (-(2 : ℝ)) * τ ^ ((1 : ℝ) / 2) = τ ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_add hτ0]; norm_num
    calc (1 / 2) * (1 - 4 * τ) * (1 - τ) ^ (-(5 : ℝ) / 2) * τ ^ (-(2 : ℝ)) *
          (τ ^ (1 / 2 : ℝ) * √(d * M))
        = (1 / 2) * (1 - 4 * τ) * (1 - τ) ^ (-(5 : ℝ) / 2) *
          (τ ^ (-(2 : ℝ)) * τ ^ ((1 : ℝ) / 2)) * √(d * M) := by ring
      _ = (1 / 2) * (1 - 4 * τ) * (1 - τ) ^ (-(5 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * √(d * M) := by
          rw [hτ_comb]
  have hderiv_lb :
      (1 / 4 : ℝ) * (1 - τ) ^ (-(5 : ℝ) / 2) * τ ^ (-(3 : ℝ) / 2) * √(d * M) ≤
        ‖deriv (fun r ↦ (1 - r) ^ (-(3 : ℝ) / 2) •
          tildeScore (Measure.dirac 0) r (probFlow (Measure.dirac 0) τ r x)) τ‖ := by
    rw [hderiv_norm]
    have hcoeff : (1 / 4 : ℝ) ≤ (1 / 2) * (1 - 4 * τ) := by linarith
    gcongr
  have hrhs_ge :
      scale * (d * M / 16) ^ ((k : ℝ) / 2) ≤
        ‖deriv (fun r ↦ (1 - r) ^ (-(3 : ℝ) / 2) •
          tildeScore (Measure.dirac 0) r (probFlow (Measure.dirac 0) τ r x)) τ‖ ^ k := by
    have hpow := pow_le_pow_left₀ (by positivity) hderiv_lb k
    refine le_trans ?_ hpow
    rw [mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((1 - τ) ^ _), ← Real.rpow_mul h1τ.le,
      ← Real.rpow_natCast (τ ^ _), ← Real.rpow_mul hτ0.le,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast ((d * M) ^ _), ← Real.rpow_mul (by positivity)]
    have h16 : (1 / 4 : ℝ) ^ k * (d * M) ^ ((1 / 2 : ℝ) * k) =
        (d * M / 16) ^ ((k : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by norm_num),
        show (16 : ℝ) ^ ((k : ℝ) / 2) = (4 : ℝ) ^ k by
          rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, sq_rpow_half_nat (by norm_num) k],
        one_div, inv_pow, show (1 / 2 : ℝ) * k = (k : ℝ) / 2 by ring, mul_comm, ← div_eq_mul_inv]
    have he1 : -(5 : ℝ) / 2 * k = -(5 : ℝ) * k / 2 := by ring
    have he2 : -(3 : ℝ) / 2 * k = -(3 : ℝ) * k / 2 := by ring
    rw [he1, he2]; simp only [scale]
    rw [← h16]; ring_nf; rfl
  have hcore : C * (d * Real.log T) ^ ((3 : ℝ) * k / 2) < (d * M / 16) ^ ((k : ℝ) / 2) := by
    have hbase : (C + 1) ^ 2 * (d * Real.log T) ^ 3 ≤ d * M / 16 := by
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left hM_ge hd_pos.le
      linarith [show (d : ℝ) * (16 * (C + 1) ^ 2 * (d : ℝ) ^ 2 * (Real.log T) ^ 3) =
        (C + 1) ^ 2 * (d * Real.log T) ^ 3 * 16 by ring]
    have h1 := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    rw [Real.mul_rpow (by positivity) (by positivity),
      sq_rpow_half_nat (by linarith : 0 ≤ C + 1) k,
      show ((d * Real.log T) ^ 3) ^ ((k : ℝ) / 2) = (d * Real.log T) ^ ((3 : ℝ) * k / 2) by
        rw [← Real.rpow_natCast (d * Real.log T) 3, ← Real.rpow_mul (by positivity)]
        congr 1; ring] at h1
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hC1_pow
      (Real.rpow_pos_of_pos (by positivity) _)) h1
  refine ⟨Measure.dirac 0, inferInstance, τ, hτ, x, ?_, ?_⟩
  · rw [hdens]; positivity
  · rw [hlhs_eq]
    exact lt_of_lt_of_le
      (by
        rw [show C * scale * (d * Real.log T) ^ ((3 : ℝ) * k / 2) =
          scale * (C * (d * Real.log T) ^ ((3 : ℝ) * k / 2)) by ring]
        exact mul_lt_mul_of_pos_left hcore hscale_pos)
      hrhs_ge

end CounterexampleU1

/-! ### Counterexample 3: Literal step `(iii)` of `eq:KL-step-T` -/

section CounterexampleTerminalKL

/-- Strict reverse of the literal inequality `log (1 - x) ≥ -x` claimed in step `(iii)` of
`eq:KL-step-T`: for every `x ∈ (0, 1)`, `Real.log (1 - x) < -x`. -/
theorem exists_log_one_sub_lt_neg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (1 - x) < -x := by
  have h := Real.log_lt_sub_one_of_pos (sub_pos.mpr hx.2) (by linarith [hx.1])
  linarith

private lemma tildeLaw_dirac_zero {d : ℕ} (τ : ℝ) :
    tildeLaw (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) τ =
      multivariateGaussian 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [tildeLaw_def, Measure.map_dirac' (continuous_const_smul _).measurable, smul_zero]
  apply Measure.ext_of_lintegral; intro f hf
  rw [Measure.lintegral_conv hf, lintegral_dirac']
  · simp
  · exact (hf.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'

/-- Exact terminal KL divergence for `P₀ = Measure.dirac 0`:
`KL(p_{X_T} ‖ N(0, I_d)) = (d / 2) (-log(1 - ᾱ_T) - ᾱ_T)`. -/
theorem klDiv_forwardLaw_dirac_zero {d T : ℕ} {C₀ C₁ : ℝ}
    (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) :
    InformationTheory.klDiv
        (forwardLaw (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) (alpha T C₀ C₁) T)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal ((d : ℝ) / 2 * (-Real.log (1 - alphaBar T C₀ C₁ T) - alphaBar T C₀ C₁ T)) := by
  rw [forwardLaw_eq_tildeLaw _ hT hC₀ hC₁ hStep (by omega : 1 ≤ T) le_rfl, tildeLaw_dirac_zero,
    ← multivariateGaussian_zero_one]
  set a : ℝ := alphaBar T C₀ C₁ T; set τ : ℝ := tau T C₀ C₁ T
  have hτ_eq : τ = 1 - a := tau_def T C₀ C₁ T
  have hτ_pos : 0 < τ := tau_pos hT hC₀ hC₁ hStep T
  rw [InformationTheory.klDiv_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 0
    (Matrix.PosDef.one.smul hτ_pos) Matrix.PosDef.one]
  have hdet : Real.log ((1 : Matrix (Fin d) (Fin d) ℝ).det /
      (τ • (1 : Matrix (Fin d) (Fin d) ℝ)).det) = -(d : ℝ) * Real.log (1 - a) := by
    rw [Matrix.det_one, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      one_div, Real.log_inv, Real.log_pow, hτ_eq]; ring
  have htr : ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
      (τ • (1 : Matrix (Fin d) (Fin d) ℝ))).trace = (1 - a) * d := by
    rw [inv_one, one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, hτ_eq]
  rw [Fintype.card_fin, hdet, htr]
  simp only [sub_self, map_zero, inner_zero_right, add_zero]
  congr 1; ring

/-- Counterexample to the literal terminal KL bound `KL(p_{X_T} ‖ N(0, I_d)) ≤ (1/2) ᾱ_T E[‖X₀‖²]`
of `eq:KL-step-T`: taking `P₀ = Measure.dirac 0` satisfies `MomentAssumption P₀ T C_R` with zero
second moment, yet `KL(p_{X_T} ‖ N(0, I_d)) > 0`. -/
theorem counterexample_klDiv_step_T_literal {d T : ℕ} {C₀ C₁ C_R : ℝ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) :
    ∃ (P₀ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure P₀ ∧
      MomentAssumption P₀ T C_R ∧
      ∫ x₀, ‖x₀‖ ^ 2 ∂P₀ = 0 ∧
      ENNReal.ofReal ((1 / 2) * alphaBar T C₀ C₁ T * ∫ x₀, ‖x₀‖ ^ 2 ∂P₀) <
        InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have ha_mem : alphaBar T C₀ C₁ T ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨alphaBar_pos hT hC₀ hC₁ hStep T, alphaBar_lt_one hT hC₀ hC₁ hStep T⟩
  have hlog_pos : 0 < -Real.log (1 - alphaBar T C₀ C₁ T) - alphaBar T C₀ C₁ T := by
    linarith [exists_log_one_sub_lt_neg ha_mem]
  have hzero : ∫ x₀, ‖x₀‖ ^ 2 ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) = 0 := by
    simp
  refine ⟨Measure.dirac 0, inferInstance, ?_, hzero, ?_⟩
  · rw [momentAssumption_iff]
    exact ⟨integrable_dirac (by simp), by rw [hzero]; exact Real.rpow_pos_of_pos hT_pos C_R⟩
  · rw [hzero, mul_zero, ENNReal.ofReal_zero, klDiv_forwardLaw_dirac_zero hT hC₀ hC₁ hStep]
    exact ENNReal.ofReal_pos.mpr (mul_pos (half_pos hd_pos) hlog_pos)

end CounterexampleTerminalKL

/-! ### Counterexample 4: Literal `eq:Y-t-1-alt` vs `eq:Y-star-defn-1` -/

section CounterexampleYStarAlt

private lemma tildeLaw_stdGaussian (d : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    tildeLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) τ =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmap : (stdGaussian E).map (fun x ↦ √(1 - τ) • x) =
      multivariateGaussian (0 : E) ((1 - τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← multivariateGaussian_zero_one]
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : E) Matrix.PosSemidef.one 0 (√(1 - τ))
    simpa only [smul_zero, zero_add, Real.sq_sqrt (sub_pos.mpr hτ.2).le] using h
  rw [tildeLaw_def, hmap, TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
    (Matrix.PosSemidef.one.smul (sub_pos.mpr hτ.2).le) (Matrix.PosSemidef.one.smul hτ.1.le),
    add_zero, ← add_smul, sub_add_cancel, one_smul, multivariateGaussian_zero_one]

private lemma tildeDensity_stdGaussian (d : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    tildeDensity (stdGaussian (EuclideanSpace ℝ (Fin d))) τ y =
      (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hwith : volume.withDensity (fun z ↦ ENNReal.ofReal (tildeDensity (stdGaussian E) τ z)) =
      volume.withDensity (fun z : E ↦
        ENNReal.ofReal ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))) := by
    rw [← tildeLaw_eq_withDensity (stdGaussian E) hτ, tildeLaw_stdGaussian d hτ]
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d)
  have hcont_p : Continuous (tildeDensity (stdGaussian E) τ) :=
    (contDiff_tildeDensity (stdGaussian E) hτ).continuous
  have hcont_q : Continuous (fun z : E ↦ (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) :=
    by fun_prop
  have hp0 : (0 : E → ℝ) ≤ tildeDensity (stdGaussian E) τ := fun z ↦
    (tildeDensity_pos (stdGaussian E) hτ z).le
  have hq0 : (0 : E → ℝ) ≤ fun z ↦ (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) :=
    fun _ ↦ by positivity
  exact congrFun (continuous_eq_of_withDensity_ofReal_eq hcont_p hcont_q hp0 hq0 hwith) y

private lemma tildeScore_stdGaussian (d : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    tildeScore (stdGaussian (EuclideanSpace ℝ (Fin d))) τ y = -y := by
  let E := EuclideanSpace ℝ (Fin d)
  have hlog_eq : (fun z : E ↦ Real.log (tildeDensity (stdGaussian E) τ z)) =
      fun z ↦ Real.log ((2 * π) ^ (-(d : ℝ) / 2)) - (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    funext z
    rw [tildeDensity_stdGaussian d hτ z,
      Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  have hfderiv : HasFDerivAt (fun z : E ↦ Real.log (tildeDensity (stdGaussian E) τ z))
      (-innerSL ℝ y) y := by
    rw [hlog_eq]
    have h1 := ((hasFDerivAt_id y).norm_sq).const_mul (1 / 2 : ℝ)
    rw [ContinuousLinearMap.comp_id] at h1
    have h2 := h1.const_sub (Real.log ((2 * π) ^ (-(d : ℝ) / 2)))
    refine h2.congr_fderiv ?_
    ext v; simp [nsmul_eq_mul]
  rw [tildeScore_def, hfderiv.fderiv, map_neg,
    show innerSL ℝ y = (InnerProductSpace.toDual ℝ E) y from by
      ext z; rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply],
    LinearIsometryEquiv.symm_apply_apply]

/-- Counterexample to the literal identity `eq:Y-t-1-alt` (`Y_{t-1}^\star =
\sqrt{(1 - \tau_t)/(1 - \tau_{t-1})} \varphi_t^{\mathrm{acc}}(X_t)`) under the `eq:Y-star-defn-1`
definition of `yStar`: for `P₀ = stdGaussian (EuclideanSpace ℝ (Fin d))`, the first coordinate
unit vector lies in `typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t`, yet the two sides differ by
`(3 / 2) (1 - \alpha_t)^3 x ≠ 0`. -/
theorem counterexample_Y_t_1_alt_literal {d T : ℕ} {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (hC₂ : 6 ≤ C₂) (hC₃ : 2 ≤ C₃)
    (hcR : 0 ≤ c_R) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    ∃ (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure P₀)
      (x : EuclideanSpace ℝ (Fin d)),
      x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t ∧
      yStar P₀ T C₀ C₁ C₂ C₃ c_R t x ≠
        √((1 - tau T C₀ C₁ t) / (1 - tauPrev T C₀ C₁ t)) • varphiAcc P₀ T C₀ C₁ t x := by
  let E := EuclideanSpace ℝ (Fin d)
  let P₀ : Measure E := stdGaussian E
  let x : E := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hx_norm : ‖x‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one ⟨0, hd⟩
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)
  have hτt : tau T C₀ C₁ t ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτm : tauMid T C₀ C₁ t ∈ Set.Ioo 0 1 := by
    rw [tauMid_def]
    exact ⟨sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep (t - 1)),
      by linarith [alphaBar_pos hT hC₀ hC₁ hStep (t - 1)]⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hdens : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T := by
    have hpi : 2 * π < (2 : ℝ) ^ (3 : ℕ) := by linarith [Real.pi_lt_four]
    have hlog_pi : Real.log (2 * π) ≤ 3 * Real.log T := by
      have h1 : Real.log (2 * π) ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
        Real.log_le_log (by positivity) hpi.le
      have h2 : Real.log 2 ≤ Real.log T :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hT)
      rw [Real.log_pow] at h1
      norm_num at h1
      linarith
    have hneg_eq : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) =
        (d : ℝ) / 2 * Real.log (2 * π) + 1 / 2 := by
      rw [tildeDensity_stdGaussian d hτt x, hx_norm, one_pow,
        Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
        Real.log_rpow (by positivity), Real.log_exp]
      ring
    have hd_log : (1 : ℝ) * (1 / 2) ≤ (d : ℝ) * Real.log T :=
      mul_le_mul hd1 hlogT (by norm_num) (by positivity)
    rw [hneg_eq]
    nlinarith [mul_le_mul_of_nonneg_left hlog_pi (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)]
  have hnorm_bd : ‖x‖ ≤ C₃ * (√(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) +
      √((1 - alphaBar T C₀ C₁ t) * d * Real.log T)) := by
    have hsum : 1 / 2 ≤ √(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) +
        √((1 - alphaBar T C₀ C₁ t) * d * Real.log T) := by
      rcases le_or_gt (alphaBar T C₀ C₁ t) (1 / 2) with hab | hab
      · have hmul : (1 / 4 : ℝ) ≤ (1 - alphaBar T C₀ C₁ t) * d * Real.log T := by
          have h1 : (1 / 2 : ℝ) ≤ (1 - alphaBar T C₀ C₁ t) * d := by nlinarith
          nlinarith
        have hsqrt : (1 / 2 : ℝ) ≤ √((1 - alphaBar T C₀ C₁ t) * d * Real.log T) :=
          Real.le_sqrt_of_sq_le (by linarith)
        linarith [show 0 ≤ √(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) by positivity]
      · have hsqrt : (1 / 2 : ℝ) ≤ √(alphaBar T C₀ C₁ t) :=
          Real.le_sqrt_of_sq_le (by linarith)
        have hTpow : (1 : ℝ) ≤ (T : ℝ) ^ (2 * c_R) :=
          Real.one_le_rpow hT1 (by positivity)
        have hprod : (1 / 2 : ℝ) ≤ √(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) := by nlinarith
        linarith [Real.sqrt_nonneg ((1 - alphaBar T C₀ C₁ t) * d * Real.log T)]
    rw [hx_norm]
    nlinarith
  have hx_mem : x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t :=
    (mem_typicalSet_iff P₀ T C₀ C₁ C₂ C₃ c_R t x).mpr ⟨hdens, hnorm_bd⟩
  refine ⟨P₀, inferInstance, x, hx_mem, fun heq ↦ ?_⟩
  have hdiff := yStar_sub_rescaled_varphiAcc P₀ hT hC₀ hC₁ hStep ht₁ ht₂ hx_mem
  rw [heq, sub_self] at hdiff
  set a : ℝ := alpha T C₀ C₁ t
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀ hC₁ hStep ht₂
  have hy_mid : yStarMid P₀ T C₀ C₁ t x = ((√a)⁻¹ * (1 - (1 - a) / (2 * a))) • x := by
    rw [yStarMid_def, tildeScore_stdGaussian d hτt x, smul_neg, ← sub_eq_add_neg]
    conv_lhs => rhs; lhs; rw [← one_smul ℝ x]
    rw [← sub_smul, smul_smul]
  have hpow_a : a ^ ((3 : ℝ) / 2) * (√a)⁻¹ = a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le, ← Real.rpow_add ha_pos]
    norm_num
  have hinner : a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
      tildeScore P₀ (tau T C₀ C₁ t) x = ((3 / 2 : ℝ) * (1 - a)) • x := by
    rw [tildeScore_stdGaussian d hτm _, tildeScore_stdGaussian d hτt x, hy_mid, smul_neg,
      smul_smul, sub_neg_eq_add, neg_add_eq_sub]
    conv_lhs => lhs; rw [← one_smul ℝ x]
    rw [← sub_smul]
    congr 1
    rw [← mul_assoc, hpow_a]
    field_simp [ha_pos.ne']
    ring
  rw [hinner, smul_smul] at hdiff
  have hcoeff : (1 - a) ^ 2 * ((3 / 2 : ℝ) * (1 - a)) ≠ 0 := by
    positivity
  rcases smul_eq_zero.mp hdiff.symm with h0 | hx0
  · exact hcoeff h0
  · exact hx_ne hx0

end CounterexampleYStarAlt

end

end Papers.arxiv_2410_23285
