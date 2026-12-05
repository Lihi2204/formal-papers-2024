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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.CondDensityBounds
public import Papers.arxiv_2410_23285.ScoreFlowExpr
public import Papers.arxiv_2410_23285.ScoreFlowCalc
public import Papers.arxiv_2410_23285.ScoreFlowU1Bounds
public import Papers.arxiv_2410_23285.ScoreFlowU2Bounds
public import Papers.arxiv_2410_23285.PosteriorComparison
public import Papers.arxiv_2410_23285.DiscretizationMap
public import Papers.arxiv_2410_23285.OutlierDistBound
public import Papers.arxiv_2410_23285.MidpointTvBound
public import Papers.arxiv_2410_23285.TvCrude
public import Papers.arxiv_2410_23285.RandomPerturbation
public import Papers.arxiv_2410_23285.EstimationBounds
public import Papers.arxiv_2410_23285.AuxProcessKL

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.L2
import Papers.arxiv_2410_23285.ProbabilityFlowInvariance

/-!
# Consolidated Lemmas and One-Step Conditional KL Bound (`eq:cond-KL-ub`)

Formalizes the consolidated statements of the numbered definitions, remarks, and lemmas from
`problem.tex`, `results.tex`, `analysis.tex`, and `proof-lemma-disc.tex`, together with the
fine- and coarse-regime one-step conditional KL bounds (`cond_klDiv_step_fine_and_coarse`,
`cond_klDiv_step_le`, `analysis.tex:317-322`) in `arXiv:2410.23285v3` under standard Lean axioms.
The final convergence theorems (`thm:main`) and non-vacuity witness live in
`Papers/arxiv-2410.23285/MainResults.lean`.

## Main declarations

* `scoreStar`, `scoreStar_def`, `scoreStar_eq_fderiv_log_tildeDensity` (`def-score`,
  `problem.tex:55-63`)
* `early_stopping_noise_pos` (`Remark`, `results.tex:77-80`)
* `lemma_step_size` (`lemma:step-size`, `analysis.tex:12-26`)
* `lemma_x_star_x0_dist_l2norm` (`lemma:x-star-x0-dist-l2norm`, `proof-lemma-disc.tex:279-291`)
* `lemma_bound_cond` (`lem:bound_cond`, `proof-lemma-disc.tex:343-360`, repaired)
* `lemma_u1_u2_l2norm` (`lemma:u1-u2-l2norm`, `proof-lemma-disc.tex:206-223`, repaired)
* `lemma_outlier` (`lem:outlier`, `analysis.tex:216-231`)
* `lemma_TV_crude` (`lem:TV-crude`, `analysis.tex:279-284`)
* `lemma_2_order_approx_error` (`lemma:2-order-approx-error`, `analysis.tex:286-294`)
* `lemma_estimation` (`lem:estimation`, `analysis.tex:298-312`)
* `cond_klDiv_step_fine_and_coarse`, `cond_klDiv_step_le` (`eq:cond-KL-ub`,
  `analysis.tex:317-322`)

## Formalization notes

See `Papers/arxiv-2410.23285/README.md` (`## Formalization Notes`) for all repairs
incorporated into the intermediate lemmas (`lem:bound_cond`, `eq:u1-l2norm-high-prob-ub`,
`eq:KL-step-T`, `eq:u2-expression`, `proof-lemma.tex:244,288`, `proof-lemma.tex:591-604`).
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### 1. Consolidated numbered definitions, remarks, and lemmas -/

section ConsolidatedItems

/-- Score function `s_t^\star(x) = \nabla \log p_{X_t}(x)` of the discrete forward marginal
`X_t` (`def-score`, `problem.tex:55-63`), identified via `forwardLaw_eq_tildeLaw` with
`tildeScore P₀ (tau T C₀ C₁ t) x`. -/
def scoreStar {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  tildeScore P₀ (tau T C₀ C₁ t) x

/-- Unfolding formula for `scoreStar`. -/
theorem scoreStar_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    scoreStar P₀ T C₀ C₁ t x = tildeScore P₀ (tau T C₀ C₁ t) x := by
  rw [scoreStar]

/-- Gradient-log-density representation of `scoreStar` (`def-score`, `problem.tex:57`). -/
theorem scoreStar_eq_fderiv_log_tildeDensity {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    scoreStar P₀ T C₀ C₁ t x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (fun u ↦ Real.log (tildeDensity P₀ (tau T C₀ C₁ t) u)) x) := by
  rw [scoreStar_def, tildeScore_def]

/-- Early-stopping remark (`results.tex:77-80`): stopping the reverse sampler at `t = 1` targets
`X_1`, which retains strictly positive Gaussian smoothing variance `1 - \bar{\alpha}_1 > 0`. -/
theorem early_stopping_noise_pos {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) :
    0 < 1 - alphaBar T C₀ C₁ 1 :=
  sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep 1)

/-- **Lemma `lemma:step-size`** (`analysis.tex:12-26`, `eq:alpha-t-lb`–`eq:alpha-1-lb`):
consolidated learning-rate schedule bounds for `(\alpha_t)_{t \in [T]}`. -/
theorem lemma_step_size {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) :
    (∀ t : ℕ, 2 ≤ t → t ≤ T →
      1 - alpha T C₀ C₁ t ≤ C₁ * Real.log T / T ∧
      (1 - alpha T C₀ C₁ t) / (1 - alphaBar T C₀ C₁ t) ≤ C₁ * Real.log T / T ∧
      (1 - alphaBar T C₀ C₁ t) / (1 - alphaBar T C₀ C₁ (t - 1)) ≤
        1 + 2 * C₁ * Real.log T / T) ∧
    1 - alpha T C₀ C₁ 1 ≤ (T : ℝ) ^ (-C₁ / 4) :=
  ⟨fun t ht _ ↦ ⟨one_sub_alpha_le hT hC₀ hC₁ hStep t,
      one_sub_alpha_div_one_sub_alphaBar_le hT hC₀ hC₁ hStep ht,
      one_sub_alphaBar_div_prev_le hT hC₀ hC₁ hStep t⟩,
    one_sub_alpha_one_le hT hC₀ hC₁ hStep⟩

/-- **Lemma `lemma:x-star-x0-dist-l2norm`** (`proof-lemma-disc.tex:279-291`,
`eq:x-star-x0-dist-l2norm` and `eq:s-star-l2norm-ub`): `L^k` moment bounds for
`\tilde{X}_\tau - \sqrt{1 - \tau} \tilde{X}_0` and `\tilde{s}^\star(\tilde{X}_\tau, \tau)`. -/
theorem lemma_x_star_x0_dist_l2norm {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_k > 0, ∀ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {τ : ℝ}, τ ∈ Set.Ioo 0 1 →
      ∫ x, (∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x)) ∂(tildeLaw P₀ τ) ≤
        C_k * (τ * d) ^ ((k : ℝ) / 2) ∧
      ∫ x, ‖tildeScore P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
        C_k * ((d : ℝ) / τ) ^ ((k : ℝ) / 2) := by
  refine ⟨(2 * k : ℝ) ^ ((k : ℝ) / 2), by positivity, fun {d} P₀ _ {τ} hτ ↦ ?_⟩
  refine ⟨(moment_tildeX_sub_le P₀ hτ hk).trans_eq ?_, moment_tildeScore_le P₀ hτ hk⟩
  rw [Real.mul_rpow hτ.1.le (Nat.cast_nonneg d)]; ring

/-- **Lemma `lem:bound_cond`** (`proof-lemma-disc.tex:343-360`, repaired with `(T : ℝ)^(-c) ≤ τ`):
conditional posterior moment bound (`eq:bound_cond`), score norm bound (`eq:bound_cond_score_fn`),
and log-density propagation along the probability flow ODE (`lem:x-tau-pdf-lb`). -/
theorem lemma_bound_cond {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (_hk : 1 ≤ k) :
    ∃ C_k > 0, ∃ c₀ > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {θ τ τ' : ℝ},
      1 ≤ d → 2 ≤ T → 1 ≤ θ → τ ∈ Set.Ioo 0 1 → (T : ℝ) ^ (-c) ≤ τ →
      ∀ {x : EuclideanSpace ℝ (Fin d)},
      -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T →
      (∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) ≤
          C_k * (θ * d * τ * Real.log T) ^ ((k : ℝ) / 2) ∧
        ‖tildeScore P₀ τ x‖ ≤ C_k * √(θ * d * Real.log T / τ)) ∧
      (τ' ∈ Set.Ioo 0 1 → |τ' - τ| ≤ c₀ * (τ * (1 - τ)) →
        -Real.log (tildeDensity P₀ τ' (probFlow P₀ τ τ' x)) ≤ 2 * θ * d * Real.log T) := by
  refine ⟨max ((2 * c + 6) ^ ((k : ℝ) / 2) + (1 + (Nat.factorial k : ℝ)) * 8 ^ ((k : ℝ) / 2))
      (√(2 * c + 6) + 2 * √8), by positivity, (32 * (c + 20))⁻¹, by positivity,
    fun {d T} P₀ _ {θ τ τ'} hd hT hθ hτ hτ_lb {x} hx ↦ ?_⟩
  refine ⟨⟨?_, ?_⟩, fun hτ' hdiff ↦
    neg_log_tildeDensity_probFlow_le_of_mem_uIcc P₀ hd hT hc hθ hτ hτ_lb hτ' hdiff hx
      τ' Set.right_mem_uIcc⟩
  · have hτ0 : 0 ≤ τ := hτ.1.le
    exact (posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  · exact (norm_tildeScore_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- **Lemma `lemma:u1-u2-l2norm`** (`proof-lemma-disc.tex:206-223`, repaired with `(T : ℝ)^(-c) ≤ τ`
in `eq:u1-l2norm-high-prob-ub`): `L^k` moment bounds for `u₁` and `u₂` and high-probability
norm bound for `u₁`. -/
theorem lemma_u1_u2_l2norm {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_k > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀] {θ τ : ℝ},
      1 ≤ d → 2 ≤ T → 1 ≤ θ → τ ∈ Set.Ioo 0 1 →
      (∫ x, ‖u1Expr P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
          C_k * (1 - τ) ^ (-(k : ℝ)) * ((d : ℝ) / (τ * (1 - τ))) ^ ((3 : ℝ) * k / 2) ∧
        ∫ x, ‖u2Expr P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
          C_k * (1 - τ) ^ (-(k : ℝ)) * ((d : ℝ) / (τ * (1 - τ))) ^ ((5 : ℝ) * k / 2)) ∧
      ((T : ℝ) ^ (-c) ≤ τ → ∀ {x : EuclideanSpace ℝ (Fin d)},
        -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T →
        ‖u1Expr P₀ τ x‖ ^ k ≤
          C_k * (1 - τ) ^ (-(k : ℝ)) * (θ * d * Real.log T / (τ * (1 -
            τ))) ^ ((3 : ℝ) * k / 2)) := by
  obtain ⟨C₁, hC₁_pos, h1⟩ := moment_u1Flow_le hk
  obtain ⟨C₂, _, h2⟩ := moment_u2Flow_le hk
  obtain ⟨C₃, _, h3⟩ := norm_u1Expr_le_of_neg_log_density hc
  refine ⟨max (max C₁ C₂) (C₃ ^ k), by positivity,
    fun {d T} P₀ _ {θ τ} hd hT hθ hτ ↦ ⟨⟨?_, ?_⟩, fun hτ_lb {x} hx ↦ ?_⟩⟩
  · have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    exact (h1 d P₀ hτ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ (C₃ ^ k)))
        (by positivity)) (by positivity))
  · have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    exact (h2 d P₀ hτ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_left _ (C₃ ^ k)))
        (by positivity)) (by positivity))
  · have hτ0 : 0 < τ := hτ.1; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (h3 P₀ hd hT hθ hτ hτ_lb hx) k
    refine hpow.trans ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 - τ)⁻¹), Real.inv_rpow h1τ.le,
      ← Real.rpow_neg h1τ.le, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (by positivity)]
    have hexp_eq : ((3 : ℝ) / 2) * (k : ℝ) = (3 : ℝ) * k / 2 := by ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1τ.le _))
      (Real.rpow_nonneg (by positivity) _)

/-- **Lemma `lem:outlier`** (`analysis.tex:216-231`, with `(1 - α_t)⁴` scaling in
`eq:psi-Y-star-dist`): combines the typical-set `L²` discretization bound (`eq:psi-Y-star-dist`),
the uniform typical-set norm bound (`eq:E-subset-Psi`), and the complement-event expectation bound
(`eq:psi-E-c-ub`). -/
theorem lemma_outlier {C₀ C₁ C₂ C₃ C_R c_R : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hcR_nn : 0 ≤ c_R) (hcR : C_R + 20 ≤ 4 * c_R) (hC₃ : 10 ≤ C₃)
    (hC₂_ge : 2 * c_R + 2 * C₃ + 30 ≤ C₂) :
    ∃ C > 0, ∃ C₄ > 0, ∃ c_small > 0,
      ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
        {t : ℕ},
        1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
        C₁ * Real.log T / T ≤ 1 / 4 →
        MomentAssumption P₀ T C_R →
        (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
        let E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
        ∫ x, E.indicator (fun x ↦
            ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
                tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
              tildeScore P₀ (tau T C₀ C₁ t) x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x
            ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
          C * (1 - alpha T C₀ C₁ t) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5 ∧
        (∀ x ∈ E, ‖psiMap P₀ T C₀ C₁ t x‖ ≤ C₄ * (1 - alpha T C₀ C₁ t) *
          ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)) ∧
        ∫ x, Eᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
            (1 - alpha T C₀ C₁ t) ^ 2 *
              ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x
            ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
          C * (T : ℝ) ^ (-(10 : ℝ)) * (1 - alpha T C₀ C₁ t) ^ 2 *
            ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3 := by
  obtain ⟨C_out, hC_out_pos, c_out, hc_out_pos, hOut⟩ :=
    lemma_outlier_psi_dist (C₃ := C₃) (c_R := c_R) hC₀ hC₁ hC₂
  obtain ⟨C₄, hC₄_pos, hPsi⟩ := norm_psiMap_le_of_mem_typicalSet hC₀ hC₁ hC₂
  obtain ⟨C_compl, _, hCompl⟩ := integral_psiMap_compl_typicalSet_le
  set c_step : ℝ := (256 * (2 * C₁ + 21))⁻¹
  have hC₁_pos : 0 < C₁ := by linarith
  have hc_step_pos : 0 < c_step := by dsimp only [c_step]; positivity
  refine ⟨max C_out C_compl, by positivity, C₄, hC₄_pos, min c_out c_step,
    lt_min hc_out_pos hc_step_pos, fun d T P₀ _ {t} hd hT ht₁ ht₂ hStep4 hMom hSmall ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ_pos : 0 < tau T C₀ C₁ t := tau_pos hT hC₀_pos hC₁ hStep2 t
  have hτ_lt : tau T C₀ C₁ t < 1 := tau_lt_one hT hC₀_pos hC₁ hStep2 t
  have hbar_pos : 0 < alphaBar T C₀ C₁ t := alphaBar_pos hT hC₀_pos hC₁ hStep2 t
  have hclr_le : C₁ * Real.log T / T ≤ 2 * ((1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t) := by
    set c_lr := C₁ * Real.log T / T
    have hstep_eq : alphaBar T C₀ C₁ (t - 1) =
        alphaBar T C₀ C₁ t * (1 + c_lr * tau T C₀ C₁ t) := by
      rw [alphaBar_step C₀ C₁ (by omega : 1 ≤ t) ht₂]; dsimp only [c_lr]; rw [tau_def]; ring
    have hc_nn : 0 ≤ c_lr := by dsimp only [c_lr]; positivity
    have hden_pos : 0 < 1 + c_lr * tau T C₀ C₁ t := by nlinarith only [hc_nn, hτ_pos]
    have hdiv : (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t = c_lr / (1 + c_lr * tau T C₀ C₁ t) := by
      rw [alpha_of_two_le T C₀ C₁ ht₁, hstep_eq, div_mul_eq_div_div, div_self hbar_pos.ne',
        one_div, div_eq_div_iff hτ_pos.ne' hden_pos.ne', sub_mul, one_mul,
        inv_mul_cancel₀ hden_pos.ne']; ring
    have hden_le : 1 + c_lr * tau T C₀ C₁ t ≤ 2 := by nlinarith only [hStep4, hτ_pos, hτ_lt]
    rw [hdiv]
    exact (mul_one c_lr).symm.trans_le
      ((mul_le_mul_of_nonneg_left ((one_le_div hden_pos).mpr hden_le) hc_nn).trans_eq (by ring))
  have h2C₁ : 2 * C₁ * Real.log T / T ≤ (32 * (2 * C₁ + 21))⁻¹ := by
    have h1_le : 1 ≤ (d : ℝ) * (2 * Real.log T) := by nlinarith only [hd_ge1, hlog_ge]
    calc 2 * C₁ * Real.log T / T = 2 * (C₁ * Real.log T / T) := by ring
      _ ≤ 4 * ((1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t) := by linarith only [hclr_le]
      _ ≤ 4 * ((1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t) * ((d : ℝ) * (2 * Real.log T)) := by
          conv_lhs => rw [← mul_one (4 * ((1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t))]
          exact mul_le_mul_of_nonneg_left h1_le
            (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr
              (alpha_le_one hT hC₀_pos hC₁ hStep2 t)) hτ_pos.le))
      _ = 8 * ((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t) := by ring
      _ ≤ 8 * c_step := mul_le_mul_of_nonneg_left (hSmall.trans (min_le_right _ _)) (by norm_num)
      _ = (32 * (2 * C₁ + 21))⁻¹ := by
          dsimp only [c_step]; field_simp [show (2 * C₁ + 21 : ℝ) ≠ 0 by linarith]; ring
  have h1 := hOut d T P₀ hT ht₁ ht₂ hStep4 (hSmall.trans (min_le_left _ _))
  have h2 : ∀ x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t,
      ‖psiMap P₀ T C₀ C₁ t x‖ ≤ C₄ * (1 - alpha T C₀ C₁ t) *
        ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2) :=
    fun x hx ↦ hPsi P₀ (C₃ := C₃) (c_R := c_R) hd hT h2C₁ ht₁ ht₂ hx
  have h3 := (hCompl P₀ hd hT hC₀ hC₁ hStep4 hMom hcR_nn hcR hC₃ hC₂_ge ht₁ ht₂).2
  have hT_nn : (0 : ℝ) ≤ T := by positivity
  have h1bar_nn : 0 ≤ 1 - alphaBar T C₀ C₁ t := by rw [← tau_def]; exact hτ_pos.le
  dsimp only
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)) (by positivity)), h2,
    h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT_nn _))
      (by positivity)) (by positivity))⟩

/-- **Lemma `lem:TV-crude`** (`analysis.tex:279-284`, `eq:clip-Psi-dist-term2`):
total-variation bound on `\mathbb{P}(\mathcal{B}_t^{\mathrm{c}})`. -/
theorem lemma_TV_crude {C₀ C₁ C_R : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hC_R : 0 ≤ C_R) :
    ∃ C > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ},
      1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      MomentAssumption P₀ T C_R →
      ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
      ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
        (eventBt P₀ T C₀ C₁ s t)ᶜ ≤
        C * (((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 +
          (T : ℝ) ^ (-(2 : ℝ)) + (ε t) ^ 2 * Real.log T) := by
  obtain ⟨C_tv, hC_tv_pos, htv⟩ := probTvDist_yStarMid_le hC₀ hC₁ hC_R
  refine ⟨max (28 + 6 * C_tv) 144, by positivity,
    fun d T P₀ _ {s ε ε_score t} hd hT ht₁ ht₂ hStep4 hMom hScore ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have h1 := prob_not_mem_eventBt_le_of_midpoint_tv_sq P₀ hd hT hC₀_pos hC₁ hStep4 ht₁ ht₂ hScore
  have h2 := htv d T P₀ hT ht₁ ht₂ hStep4 hMom
  have hlog_nn : 0 ≤ Real.log T := (log_ge_half hT).trans' (by norm_num)
  rw [tau_def] at h1 h2
  set C : ℝ := max (28 + 6 * C_tv) 144
  set δ : ℝ := (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)
  have hδ_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hT2_nn : 0 ≤ (T : ℝ) ^ (-(2 : ℝ)) := by positivity
  have hε_nn : 0 ≤ (ε t) ^ 2 * Real.log T := mul_nonneg (sq_nonneg _) hlog_nn
  have hc1 : 28 + 6 * C_tv ≤ C := le_max_left _ _
  have hc2 : (8 : ℝ) ≤ C := (by norm_num : (8 : ℝ) ≤ 144).trans (le_max_right _ _)
  have hc3 : (144 : ℝ) ≤ C := le_max_right _ _
  calc ((forwardLaw P₀ (alpha T C₀ C₁) t).prod
          (stdGaussian (EuclideanSpace ℝ (Fin d)))).real (eventBt P₀ T C₀ C₁ s t)ᶜ
      ≤ 28 * δ ^ 2 + (8 * (T : ℝ) ^ (-(2 : ℝ)) + 144 * (ε t) ^ 2 * Real.log T) +
          6 * (C_tv * δ ^ 2) := by linarith only [h1, h2]
    _ = (28 + 6 * C_tv) * δ ^ 2 + 8 * (T : ℝ) ^ (-(2 : ℝ)) +
          144 * ((ε t) ^ 2 * Real.log T) := by ring
    _ ≤ C * δ ^ 2 + C * (T : ℝ) ^ (-(2 : ℝ)) + C * ((ε t) ^ 2 * Real.log T) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 hδ_nn)
          (mul_le_mul_of_nonneg_right hc2 hT2_nn)) (mul_le_mul_of_nonneg_right hc3 hε_nn)
    _ = C * (δ ^ 2 + (T : ℝ) ^ (-(2 : ℝ)) + (ε t) ^ 2 * Real.log T) := by ring

/-- **Lemma `lemma:2-order-approx-error`** (`analysis.tex:286-294`, `eq:clip-Psi-dist-term3`):
second-order approximation and score-estimation error on `A_t ∩ B_t`. -/
theorem lemma_2_order_approx_error {C₀ C₁ C₂ C₃ c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∃ c_small > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀]
      {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ},
      1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      C₁ * (d : ℝ) * Real.log T ^ 2 / T ≤ c_small →
      ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ({p | p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
          (fun p ↦ ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
              s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            (alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
              tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t p.1) -
            s t (p.1 + (1 - alpha T C₀ C₁ t) • p.2) +
            tildeScore P₀ (tau T C₀ C₁ t) p.1‖ ^ 2) p
        ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
      C * ((1 - alphaBar T C₀ C₁ t)⁻¹ *
            ((1 - alpha T C₀ C₁ t) / (1 - alphaBar T C₀ C₁ t)) ^ 4 *
              ((d : ℝ) * Real.log T) ^ 5 +
          (ε (t - 1)) ^ 2 + (ε t) ^ 2 +
          (d : ℝ) / ((1 - alphaBar T C₀ C₁ t) * (T : ℝ) ^ 10)) := by
  obtain ⟨c_rand, hc_rand_pos, C_rand, hC_rand_pos, hRand_all⟩ :=
    lemma_random C₀ C₁ C₂ C₃ c_R hC₀ hC₁ hC₂
  obtain ⟨C_est2, hC_est2_pos, c_est, hc_est_pos, hEst2_all⟩ :=
    lemma_estimation_part2 (C₃ := C₃) (c_R := c_R) hC₀ hC₁ hC₂
  set c_small : ℝ := min c_rand (min c_est 1)
  have hc_small_pos : 0 < c_small := by dsimp only [c_small]; positivity
  set C : ℝ := 3 * max C_rand (8 + C_est2)
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact mul_pos (by norm_num) (lt_of_lt_of_le hC_rand_pos (le_max_left _ _))
  refine ⟨C, hC_pos, c_small, hc_small_pos,
    fun d T P₀ _ {s ε ε_score t} hd hT ht₁ ht₂ hStep4 hSmall hScore ↦ ?_⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hlog_nn : 0 ≤ Real.log T := (log_ge_half hT).trans' (by norm_num)
  set a := alpha T C₀ C₁ t
  set τ := tau T C₀ C₁ t
  set τm := tauMid T C₀ C₁ t
  set P := (forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))
  set E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  set AB : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | p.1 ∈ E} ∩ eventBt P₀ T C₀ C₁ s t
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀_pos hC₁ hStep2 t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀_pos hC₁ hStep2 ht₂
  have ha_rpow_le1 : a ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one ha_pos.le ha_lt.le (by positivity)
  have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep2 t
  have hτ_lt : τ < 1 := tau_lt_one hT hC₀_pos hC₁ hStep2 t
  have hτm_pos : 0 < τm := by
    dsimp only [τm]; rw [tauMid_def, ← tau_def]; exact tau_pos hT hC₀_pos hC₁ hStep2 (t - 1)
  have hτm_lt : τm < 1 := by
    dsimp only [τm]; rw [tauMid_def, ← tau_def]; exact tau_lt_one hT hC₀_pos hC₁ hStep2 (t - 1)
  have hτ_mem : τ ∈ Set.Ioo 0 1 := ⟨hτ_pos, hτ_lt⟩
  have hτm_mem : τm ∈ Set.Ioo 0 1 := ⟨hτm_pos, hτm_lt⟩
  have h1bar_pos : 0 < 1 - alphaBar T C₀ C₁ t := by
    dsimp only [τ] at hτ_pos; rwa [← tau_def]
  have h1bar_lt : 1 - alphaBar T C₀ C₁ t < 1 := by
    dsimp only [τ] at hτ_lt; rwa [← tau_def]
  have hq_le : (1 - a) / (1 - alphaBar T C₀ C₁ t) ≤ C₁ * Real.log T / T :=
    one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep2 ht₁
  have hSmall_ratio : (1 - a) * (d : ℝ) * Real.log T / τ ≤ c_small := by
    have h1 : (1 - a) * (d : ℝ) * Real.log T / τ ≤ C₁ * (d : ℝ) * Real.log T ^ 2 / T := by
      calc (1 - a) * (d : ℝ) * Real.log T / τ
          = ((1 - a) / (1 - alphaBar T C₀ C₁ t)) * ((d : ℝ) * Real.log T) := by
            dsimp only [τ]; rw [tau_def]; ring
        _ ≤ (C₁ * Real.log T / T) * ((d : ℝ) * Real.log T) :=
            mul_le_mul_of_nonneg_right hq_le (mul_nonneg (Nat.cast_nonneg d) hlog_nn)
        _ = C₁ * (d : ℝ) * Real.log T ^ 2 / T := by ring
    exact h1.trans hSmall
  obtain ⟨hint_rand, hRand⟩ :=
    hRand_all P₀ hd hT (hSmall.trans (min_le_left _ _)) ht₁ ht₂
  have hint_est1 := integrable_estimation_part1 P₀ (C₂ := C₂) (C₃ := C₃) (c_R := c_R)
    hT hC₀_pos hC₁ hStep4 ht₁ ht₂ hScore
  have hEst1 := lemma_estimation_part1 P₀ (C₂ := C₂) (C₃ := C₃) (c_R := c_R)
    hT hC₀_pos hC₁ hStep4 ht₁ ht₂ hScore
  have hint_est2 := integrable_estimation_part2 P₀ (C₂ := C₂) (C₃ := C₃) (c_R := c_R)
    hT hC₀_pos hC₁ hStep2 ht₁ ht₂ hScore
  have hEst2 := hEst2_all d T P₀ hT ht₁ ht₂ hStep4
    (hSmall_ratio.trans ((min_le_right _ _).trans (min_le_left _ _))) hScore
  let f₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    AB.indicator (fun p ↦ ‖a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
      a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1) -
      s t (p.1 + (1 - a) • p.2) + tildeScore P₀ τ p.1‖ ^ 2)
  let f₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    AB.indicator (fun p ↦ ‖a ^ ((3 : ℝ) / 2) •
        (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2)) -
      (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ τ (p.1 + (1 - a) • p.2))‖ ^ 2)
  let f₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ E.indicator (fun x ↦
      ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
        tildeScore P₀ τ (x + (1 - a) • p.2) + tildeScore P₀ τ x‖ ^ 2) p.1
  let f₃ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    AB.indicator (fun p ↦ ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
      tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)‖ ^ 2)
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  obtain ⟨hs_t, _, _⟩ := hsc.1 t (by omega) ht₂
  obtain ⟨hs_prev, _, _⟩ := hsc.1 (t - 1) (by omega) (by omega)
  have hE_meas : MeasurableSet E := measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t
  have hB_meas : MeasurableSet (eventBt P₀ T C₀ C₁ s t) :=
    measurableSet_eventBt P₀ hT hC₀_pos hC₁ hStep2 ht₂ hs_t
  have hAB_meas : MeasurableSet AB := (hE_meas.preimage measurable_fst).inter hB_meas
  have hm_mid := measurable_samplerMid_uncurry T C₀ C₁ hs_t
  have hm_ystar : Measurable (yStarMid P₀ T C₀ C₁ t) :=
    (continuous_yStarMid P₀ hτ_mem).measurable
  have hm_sτ : Measurable (tildeScore P₀ τ) :=
    (contDiff_tildeScore P₀ hτ_mem).continuous.measurable
  have hm_sτm : Measurable (tildeScore P₀ τm) :=
    (contDiff_tildeScore P₀ hτm_mem).continuous.measurable
  have hm_shift : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + (1 - a) • p.2) := by fun_prop
  have hm_f₀ : Measurable f₀ := by
    refine Measurable.indicator ?_ hAB_meas
    refine ((((hs_prev.comp hm_mid).const_smul (a ^ ((3 : ℝ) / 2))).sub
      ((hm_sτm.comp (hm_ystar.comp measurable_fst)).const_smul (a ^ ((3 : ℝ) / 2)))).sub
      (hs_t.comp hm_shift)).add (hm_sτ.comp measurable_fst) |>.norm.pow_const 2
  have hdom : ∀ p, f₀ p ≤ 3 * (f₁ p + f₂ p + f₃ p) := fun p ↦ by
    by_cases hp : p ∈ AB
    · have hpE : p.1 ∈ E := hp.1
      dsimp only [f₀, f₁, f₂, f₃]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hpE,
        Set.indicator_of_mem hp]
      set u := a ^ ((3 : ℝ) / 2) •
          (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2)) -
        (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ τ (p.1 + (1 - a) • p.2))
      set v := a ^ ((3 : ℝ) / 2) •
          tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2) -
        a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1) -
        tildeScore P₀ τ (p.1 + (1 - a) • p.2) + tildeScore P₀ τ p.1
      set w := a ^ ((3 : ℝ) / 2) • (tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
        tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2))
      have heq : a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1) -
          s t (p.1 + (1 - a) • p.2) + tildeScore P₀ τ p.1 = u + v + w := by
        dsimp only [u, v, w]
        simp only [smul_sub]
        abel
      have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq3 : ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
        have h1 : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : (‖u‖ + ‖v‖ + ‖w‖) ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
          nlinarith only [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖),
            sq_nonneg (‖v‖ - ‖w‖)]
        exact h1.trans h2
      have hw : ‖w‖ ^ 2 ≤ ‖tildeScore P₀ τm (samplerMid T C₀ C₁ s t p.1 p.2) -
          tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)‖ ^ 2 := by
        dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha_pos.le _), mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) ha_rpow_le1)
      rw [heq]
      nlinarith only [hsq3, hw]
    · dsimp only [f₀, f₂]
      rw [Set.indicator_of_notMem hp]
      have hf1_nn : 0 ≤ f₁ p := Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
      have hf2_nn : 0 ≤ E.indicator (fun x ↦
          ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
            a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ t x) -
            tildeScore P₀ τ (x + (1 - a) • p.2) + tildeScore P₀ τ x‖ ^ 2) p.1 :=
        Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p.1
      have hf3_nn : 0 ≤ f₃ p := Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
      linarith
  have hf₀_nn : ∀ p, 0 ≤ f₀ p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p
  have hdom_int : Integrable (fun p ↦ 3 * (f₁ p + f₂ p + f₃ p)) P :=
    ((hint_est1.add hint_rand).add hint_est2).const_mul 3
  have hf₀_int : Integrable f₀ P := hdom_int.mono' hm_f₀.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (hf₀_nn p)]; exact hdom p)
  have hf₁_int : Integrable f₁ P := hint_est1
  have hf₂_int : Integrable f₂ P := hint_rand
  have hf₃_int : Integrable f₃ P := hint_est2
  have hint_le : ∫ p, f₀ p ∂P ≤ 3 * (∫ p, f₁ p ∂P + ∫ p, f₂ p ∂P + ∫ p, f₃ p ∂P) := by
    refine (integral_mono hf₀_int hdom_int hdom).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    calc ∫ p, f₁ p + f₂ p + f₃ p ∂P
        = ∫ p, f₁ p + f₂ p ∂P + ∫ p, f₃ p ∂P :=
          integral_add (hf₁_int.add hf₂_int) hf₃_int
      _ = ∫ p, f₁ p ∂P + ∫ p, f₂ p ∂P + ∫ p, f₃ p ∂P := by
          rw [integral_add hf₁_int hf₂_int]
  set X : ℝ := (1 - alphaBar T C₀ C₁ t)⁻¹ *
    ((1 - alpha T C₀ C₁ t) / (1 - alphaBar T C₀ C₁ t)) ^ 4 * ((d : ℝ) * Real.log T) ^ 5
  set Y : ℝ := (ε (t - 1)) ^ 2 + (ε t) ^ 2
  set Z : ℝ := (d : ℝ) / ((1 - alphaBar T C₀ C₁ t) * (T : ℝ) ^ 10)
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  have hY_nn : 0 ≤ Y := by dsimp only [Y]; positivity
  have hZ_nn : 0 ≤ Z := by dsimp only [Z]; positivity
  have h1bar_inv : (1 : ℝ) ≤ (1 - alphaBar T C₀ C₁ t)⁻¹ :=
    (one_le_inv₀ h1bar_pos).mpr h1bar_lt.le
  have hRand_X : ∫ p, f₂ p ∂P ≤ C_rand * X := by
    refine hRand.trans ?_
    have hpow_nn : 0 ≤ ((1 - a) / (1 - alphaBar T C₀ C₁ t)) ^ 4 *
        ((d : ℝ) * Real.log T) ^ 5 := by positivity
    calc C_rand * ((1 - a) / (1 - alphaBar T C₀ C₁ t)) ^ 4 * ((d : ℝ) * Real.log T) ^ 5
        = C_rand * (1 * (((1 - a) / (1 - alphaBar T C₀ C₁ t)) ^ 4 *
            ((d : ℝ) * Real.log T) ^ 5)) := by ring
      _ ≤ C_rand * ((1 - alphaBar T C₀ C₁ t)⁻¹ *
            (((1 - a) / (1 - alphaBar T C₀ C₁ t)) ^ 4 * ((d : ℝ) * Real.log T) ^ 5)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1bar_inv hpow_nn)
            hC_rand_pos.le
      _ = C_rand * X := by dsimp only [X, a]; ring
  have hEst1_Y : ∫ p, f₁ p ∂P ≤ 8 * Y := hEst1.trans_eq (by dsimp only [Y]; ring)
  have hEst2_YZ : ∫ p, f₃ p ∂P ≤ C_est2 * (Y + Z) := by
    have hqL_le1 : (1 - a) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t) ≤ 1 := by
      rw [← tau_def]
      exact hSmall_ratio.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hqL_nn : 0 ≤ (1 - a) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t) := by
      positivity
    have hqL_sq : ((1 - a) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 ≤ 1 :=
      pow_le_one₀ hqL_nn hqL_le1
    have h_eps_le : ((1 - a) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 *
        (ε t) ^ 2 ≤ Y :=
      (mul_le_mul_of_nonneg_right hqL_sq (sq_nonneg _)).trans
        (by dsimp only [Y]; linarith [sq_nonneg (ε (t - 1))])
    exact hEst2.trans (mul_le_mul_of_nonneg_left (add_le_add h_eps_le le_rfl) hC_est2_pos.le)
  have hc1 : 3 * C_rand ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hc2 : 3 * (8 + C_est2) ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hc3 : 3 * C_est2 ≤ C :=
    (mul_le_mul_of_nonneg_left (by linarith : C_est2 ≤ 8 + C_est2) (by norm_num)).trans hc2
  calc ∫ p, f₀ p ∂P
      ≤ 3 * (8 * Y + C_rand * X + C_est2 * (Y + Z)) :=
        hint_le.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hEst1_Y hRand_X) hEst2_YZ) (by norm_num))
    _ = 3 * C_rand * X + 3 * (8 + C_est2) * Y + 3 * C_est2 * Z := by ring
    _ ≤ C * X + C * Y + C * Z :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 hX_nn)
          (mul_le_mul_of_nonneg_right hc2 hY_nn)) (mul_le_mul_of_nonneg_right hc3 hZ_nn)
    _ = C * (X + (ε (t - 1)) ^ 2 + (ε t) ^ 2 + Z) := by dsimp only [Y]; ring

/-- **Lemma `lem:estimation`** (`analysis.tex:298-312`, `eq:score-error-1` and `eq:score-error-2`):
consolidated score-estimation error bounds `(IV)` and `(V)` on `A_t ∩ B_t`. -/
theorem lemma_estimation {C₀ C₁ C₂ C₃ c_R : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∃ c_small > 0, ∀ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsProbabilityMeasure P₀]
      {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ},
      2 ≤ T → 2 ≤ t → t ≤ T →
      C₁ * Real.log T / T ≤ 1 / 4 →
      (1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / tau T C₀ C₁ t ≤ c_small →
      ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ({p | p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
            (fun p ↦ ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
                (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
                  tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
              (s t (p.1 + (1 - alpha T C₀ C₁ t) • p.2) -
                tildeScore P₀ (tau T C₀ C₁ t) (p.1 + (1 - alpha T C₀ C₁ t) • p.2))‖ ^ 2) p
          ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
        C * ((ε (t - 1)) ^ 2 + (ε t) ^ 2)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ({p | p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
            (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
              tildeScore P₀ (tauMid T C₀ C₁ t)
                (yStarMid P₀ T C₀ C₁ t p.1 + (1 - alpha T C₀ C₁ t) • p.2)‖ ^ 2) p
          ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) ≤
        C * (((1 - alpha T C₀ C₁ t) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 *
              (ε t) ^ 2 +
            (d : ℝ) / ((1 - alphaBar T C₀ C₁ t) * (T : ℝ) ^ 10))) := by
  obtain ⟨C₂_est, _, c_small, hc_pos, hpart2⟩ :=
    lemma_estimation_part2 (C₃ := C₃) (c_R := c_R) hC₀ hC₁ hC₂
  refine ⟨max 8 C₂_est, by positivity, c_small, hc_pos,
    fun d T P₀ _ {s ε ε_score t} hT ht₁ ht₂ hStep4 hSmall hScore ↦ ⟨?_, ?_⟩⟩
  · have hC₀_pos : 0 < C₀ := by linarith
    have h1 := lemma_estimation_part1 P₀ (C₂ := C₂) (C₃ := C₃) (c_R := c_R)
      hT hC₀_pos hC₁ hStep4 ht₁ ht₂ hScore
    exact h1.trans (by
      have hnn : 0 ≤ (ε (t - 1)) ^ 2 + (ε t) ^ 2 := by positivity
      have hle := mul_le_mul_of_nonneg_right (le_max_left (8 : ℝ) C₂_est) hnn
      linarith)
  · have hC₀_pos : 0 < C₀ := by linarith
    have h1bar : 0 ≤ 1 - alphaBar T C₀ C₁ t := by
      rw [← tau_def]
      exact (tau_pos hT hC₀_pos hC₁ (by linarith) t).le
    exact (hpart2 d T P₀ hT ht₁ ht₂ hStep4 hSmall hScore).trans
      (mul_le_mul_of_nonneg_right (le_max_right 8 C₂_est) (by positivity))

end ConsolidatedItems

/-! ### 2. One-step conditional KL bound (`eq:cond-KL-ub`) -/

section MainConvergence

private lemma cond_klDiv_step_coarse {C₀ C₁ : ℝ} (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) :
    ∃ K_coarse > 0, ∀ C_clip : ℝ, 0 < C_clip →
      ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
        {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ},
        1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
        C₁ * Real.log T / T ≤ 1 / 4 →
        ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
        ∫⁻ x, InformationTheory.klDiv
            (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
            ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
          ENNReal.ofReal (K_coarse * (1 + C_clip ^ 2) *
            ((d : ℝ) ^ 3 * Real.log T ^ 6 / (T : ℝ) ^ 3 +
              (Real.log T / (T : ℝ)) * (ε t) ^ 2)) := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  obtain ⟨C_psi4, hC_psi4_pos, hPsi4_all⟩ := integral_psiMap_pow_four_le
  set K_coarse : ℝ := 20 * (8 * √C_psi4 + 1) * C₁ ^ 3 + 10 * C₁
  refine ⟨K_coarse, by dsimp only [K_coarse]; positivity,
    fun C_clip hC_clip_pos {d T} P₀ _ {s ε ε_score t} hd hT ht₁ ht₂ hStep4 hScore ↦ ?_⟩
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log T := by linarith only [hlog_ge]
  set a := alpha T C₀ C₁ t
  set τ := tau T C₀ C₁ t
  have ha_lt : a < 1 := alpha_lt_one hT hC₀_pos hC₁ hStep2 ht₂
  have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep2 t
  have hτ_lt : τ < 1 := tau_lt_one hT hC₀_pos hC₁ hStep2 t
  have h1a_le : 1 - a ≤ C₁ * Real.log T / T := one_sub_alpha_le hT hC₀_pos hC₁ hStep2 t
  have hq_le : (1 - a) / (1 - alphaBar T C₀ C₁ t) ≤ C₁ * Real.log T / T :=
    one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep2 ht₁
  have hq_nn : 0 ≤ (1 - a) / (1 - alphaBar T C₀ C₁ t) := by rw [← tau_def]; positivity
  set q : ℝ := (1 - a) / (1 - alphaBar T C₀ C₁ t)
  have hkl_base := lintegral_klDiv_step_le (C_clip :=
    C_clip) P₀ hT hC₀_pos hC₁ hStep2 ht₁ ht₂ hScore
  obtain ⟨hint_psi4, hbd_psi4⟩ := hPsi4_all P₀ hd hT hC₀_pos hC₁ hStep4 ht₁ ht₂
  set μ := forwardLaw P₀ (alpha T C₀ C₁) t
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set P := μ.prod γ
  have hτ_pos_bar : 0 < 1 - alphaBar T C₀ C₁ t := by rw [← tau_def]; exact hτ_pos
  set R : ℝ := (1 - a) * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)
  have hR_sq : R ^ 2 = (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 := by
    dsimp only [R]
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
    norm_num
  have hint_psi2 : Integrable (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) μ := by
    have hτ0 : tau T C₀ C₁ t ∈ Set.Ioo 0 1 := ⟨hτ_pos, hτ_lt⟩
    have hτ1 : tauPrev T C₀ C₁ t ∈ Set.Ioo 0 1 :=
      ⟨tauPrev_pos hT hC₀_pos hC₁ hStep2 ht₁,
        ((tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep2 ht₁ ht₂).trans
          (tauMid_lt_tau hT hC₀_pos hC₁ hStep2 ht₁ ht₂)).trans hτ_lt⟩
    refine ((integrable_const (1 : ℝ)).add hint_psi4).mono'
      ((continuous_psiMap P₀ hτ0 hτ1).norm.fun_pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    set v : ℝ := ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2
    have hv_nn : 0 ≤ v := sq_nonneg _
    have hsq_exp : (v - 1) ^ 2 = v ^ 2 - 2 * v + 1 := by ring
    have hv4 : ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 = v ^ 2 := by dsimp only [v]; ring
    rw [hv4]
    linarith only [sq_nonneg (v - 1), hsq_exp, hv_nn]
  have hint_psi2_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2) P := hint_psi2.comp_fst γ
  have hpsi2_sq : (∫ x, ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 ∂μ) ^ 2 ≤
      ∫ x, ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 ∂μ := by
    have hmem2 : MemLp (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) 2 μ :=
      (memLp_two_iff_integrable_sq hint_psi2.aestronglyMeasurable).2 (by
        simpa only [Pi.pow_apply, ← pow_mul, show 2 * 2 = 4 by norm_num] using hint_psi4)
    have hvar := variance_nonneg (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) μ
    rw [variance_eq_sub hmem2] at hvar
    have hsq : ∫ x, ((fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2) ^ 2) x ∂μ =
        ∫ x, ‖psiMap P₀ T C₀ C₁ t x‖ ^ 4 ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Pi.pow_apply]; rw [← pow_mul])
    linarith
  have hpsi2_le : ∫ x, ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 ∂μ ≤
      √C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3 := by
    have h1 := Real.sqrt_le_sqrt (hpsi2_sq.trans hbd_psi4)
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    have hsq_eq : (√C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) ^ 2 =
        C_psi4 * (1 - a) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 6 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC_psi4_pos.le]; ring
    rwa [← hsq_eq, Real.sqrt_sq (by positivity)] at h1
  have hpt_coarse : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 -
          clip T C₀ C₁ C_clip t (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            s t (p.1 + (1 - a) • p.2))‖ ^ 2) ≤
        ENNReal.ofReal (2 * ‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 + 2 * C_clip ^ 2 * R ^ 2) := by
    intro p
    refine ENNReal.ofReal_le_ofReal ?_
    set v := a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
      s t (p.1 + (1 - a) • p.2)
    have htri : ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t v‖ ≤
        ‖psiMap P₀ T C₀ C₁ t p.1‖ + ‖clip T C₀ C₁ C_clip t v‖ := norm_sub_le _ _
    have hclip : ‖clip T C₀ C₁ C_clip t v‖ ≤ C_clip * R := by
      simpa only [R, mul_assoc] using norm_clip_le hT hC₀_pos hC₁ hStep2 hC_clip_pos.le t v
    have hsq1 : ‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t v‖ ^ 2 ≤
        (‖psiMap P₀ T C₀ C₁ t p.1‖ + C_clip * R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add le_rfl hclip)) 2
    have hsq2 : (‖psiMap P₀ T C₀ C₁ t p.1‖ + C_clip * R) ^ 2 ≤
        2 * ‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 + 2 * (C_clip * R) ^ 2 := by
      set x1 := ‖psiMap P₀ T C₀ C₁ t p.1‖
      set x2 := C_clip * R
      have hs : (x1 - x2) ^ 2 = x1 ^ 2 - 2 * x1 * x2 + x2 ^ 2 := by ring
      have hp : (x1 + x2) ^ 2 = x1 ^ 2 + 2 * x1 * x2 + x2 ^ 2 := by ring
      linarith only [sq_nonneg (x1 - x2), hs, hp]
    exact (hsq1.trans hsq2).trans_eq (by ring)
  have hint_coarse : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * ‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 + 2 * C_clip ^ 2 * R ^ 2) P :=
    (hint_psi2_prod.const_mul 2).add (integrable_const _)
  have hlint_coarse :
      ∫⁻ p, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 -
          clip T C₀ C₁ C_clip t (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            s t (p.1 + (1 - a) • p.2))‖ ^ 2) ∂P ≤
        ENNReal.ofReal (2 * (√C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) +
          2 * C_clip ^ 2 * R ^ 2) := by
    refine (lintegral_mono hpt_coarse).trans ?_
    have hfst : ∫ p, ‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 ∂P =
        ∫ x, ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 ∂μ := by
      dsimp only [P]
      rw [MeasureTheory.integral_prod _ hint_psi2_prod]
      simp only [integral_const, probReal_univ, one_smul]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_coarse (ae_of_all _ fun _ ↦ by positivity),
      integral_add (hint_psi2_prod.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hfst]
    exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left hpsi2_le (by norm_num))
      le_rfl)
  set C₃_d : ℝ := (d : ℝ) ^ 3 * Real.log T ^ 6 / (T : ℝ) ^ 3
  set E_co : ℝ := (Real.log T / (T : ℝ)) * (ε t) ^ 2
  have hC3d_nn : 0 ≤ C₃_d := by dsimp only [C₃_d]; positivity
  have hEco_nn : 0 ≤ E_co := by dsimp only [E_co]; positivity
  have hq3_d3_bd : q ^ 3 * (d : ℝ) ^ 3 ≤ 8 * C₁ ^ 3 * C₃_d := by
    calc q ^ 3 * (d : ℝ) ^ 3 = q ^ 3 * (d : ℝ) ^ 3 * 1 := (mul_one _).symm
      _ ≤ q ^ 3 * (d : ℝ) ^ 3 * (2 * Real.log T) ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ h1_le_2log) (by positivity)
      _ = 8 * (q ^ 3 * (d : ℝ) ^ 3 * Real.log T ^ 3) := by ring
      _ ≤ 8 * ((C₁ * Real.log T / T) ^ 3 * (d : ℝ) ^ 3 * Real.log T ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hq_nn hq_le 3) (by positivity)) (by positivity)) (by norm_num)
      _ = 8 * C₁ ^ 3 * C₃_d := by dsimp only [C₃_d]; ring
  have hq3_d3_log3_bd : q ^ 3 * (d : ℝ) ^ 3 * Real.log T ^ 3 ≤ C₁ ^ 3 * C₃_d := by
    calc q ^ 3 * (d : ℝ) ^ 3 * Real.log T ^ 3
        ≤ (C₁ * Real.log T / T) ^ 3 * (d : ℝ) ^ 3 * Real.log T ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hq_nn hq_le 3) (by positivity)) (by positivity)
      _ = C₁ ^ 3 * C₃_d := by dsimp only [C₃_d]; ring
  have h1a_psi2 : (1 - a) * (√C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) ≤
      8 * √C_psi4 * C₁ ^ 3 * C₃_d := by
    have heq : (1 - a) * (√C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) =
        √C_psi4 * (q ^ 3 * (d : ℝ) ^ 3) := by dsimp only [q]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hq3_d3_bd (Real.sqrt_nonneg _)).trans_eq (by ring)
  have h1a_R2 : (1 - a) * R ^ 2 ≤ C₁ ^ 3 * C₃_d := by
    have heq : (1 - a) * R ^ 2 = q ^ 3 * (d : ℝ) ^ 3 * Real.log T ^ 3 := by
      rw [hR_sq]; dsimp only [q]; ring
    rw [heq]; exact hq3_d3_log3_bd
  have h_coarse_prod : 10 * (1 - a) * (2 * (√C_psi4 * (1 - a) ^ 2 *
        ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) + 2 * C_clip ^ 2 * R ^ 2 + (ε t) ^ 2) ≤
      K_coarse * (1 + C_clip ^ 2) * (C₃_d + E_co) := by
    have h_eps : 10 * (1 - a) * (ε t) ^ 2 ≤ 10 * C₁ * E_co := by
      calc 10 * (1 - a) * (ε t) ^ 2
          ≤ 10 * (C₁ * Real.log T / T) * (ε t) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a_le (by norm_num))
              (sq_nonneg _)
        _ = 10 * C₁ * E_co := by dsimp only [E_co]; ring
    have h_psi : 10 * (1 - a) * (2 * (√C_psi4 * (1 - a) ^ 2 *
          ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3)) ≤
        160 * √C_psi4 * C₁ ^ 3 * C₃_d := by
      calc 10 * (1 - a) * (2 * (√C_psi4 * (1 - a) ^ 2 *
            ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3))
          = 20 * ((1 - a) * (√C_psi4 * (1 - a) ^ 2 *
            ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3)) := by ring
        _ ≤ 20 * (8 * √C_psi4 * C₁ ^ 3 * C₃_d) := mul_le_mul_of_nonneg_left h1a_psi2 (by norm_num)
        _ = 160 * √C_psi4 * C₁ ^ 3 * C₃_d := by ring
    have h_R : 10 * (1 - a) * (2 * C_clip ^ 2 * R ^ 2) ≤
        20 * C_clip ^ 2 * C₁ ^ 3 * C₃_d := by
      calc 10 * (1 - a) * (2 * C_clip ^ 2 * R ^ 2)
          = 20 * C_clip ^ 2 * ((1 - a) * R ^ 2) := by ring
        _ ≤ 20 * C_clip ^ 2 * (C₁ ^ 3 * C₃_d) := mul_le_mul_of_nonneg_left h1a_R2 (by positivity)
        _ = 20 * C_clip ^ 2 * C₁ ^ 3 * C₃_d := by ring
    have h_comb : (160 * √C_psi4 * C₁ ^ 3 + 20 * C_clip ^ 2 * C₁ ^ 3) * C₃_d + 10 * C₁ * E_co ≤
        K_coarse * (1 + C_clip ^ 2) * (C₃_d + E_co) := by
      dsimp only [K_coarse]
      have h_c1 : 160 * √C_psi4 * C₁ ^ 3 + 20 * C_clip ^ 2 * C₁ ^ 3 ≤
          (20 * (8 * √C_psi4 + 1) * C₁ ^ 3 + 10 * C₁) * (1 + C_clip ^ 2) := by
        have h1 : 0 ≤ 20 * C₁ ^ 3 + 10 * C₁ * (1 + C_clip ^ 2) +
            160 * √C_psi4 * C₁ ^ 3 * C_clip ^ 2 := by positivity
        linarith only [h1]
      have h_c2 : 10 * C₁ ≤ (20 * (8 * √C_psi4 + 1) * C₁ ^ 3 + 10 * C₁) * (1 + C_clip ^ 2) := by
        have h1 : 0 ≤ 20 * (8 * √C_psi4 + 1) * C₁ ^ 3 * (1 + C_clip ^ 2) +
            10 * C₁ * C_clip ^ 2 := by positivity
        linarith only [h1]
      exact (add_le_add (mul_le_mul_of_nonneg_right h_c1 hC3d_nn)
        (mul_le_mul_of_nonneg_right h_c2 hEco_nn)).trans_eq (by ring)
    have hsum1 : 10 * (1 - a) * (2 * (√C_psi4 * (1 - a) ^ 2 *
          ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) + 2 * C_clip ^ 2 * R ^ 2 + (ε t) ^ 2) =
        10 * (1 - a) * (2 * (√C_psi4 * (1 - a) ^ 2 *
          ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3)) +
        10 * (1 - a) * (2 * C_clip ^ 2 * R ^ 2) + 10 * (1 - a) * (ε t) ^ 2 := by ring
    have hsum2 : 160 * √C_psi4 * C₁ ^ 3 * C₃_d + 20 * C_clip ^ 2 * C₁ ^ 3 * C₃_d +
          10 * C₁ * E_co =
        (160 * √C_psi4 * C₁ ^ 3 + 20 * C_clip ^ 2 * C₁ ^ 3) * C₃_d + 10 * C₁ * E_co := by ring
    exact hsum1.le.trans ((add_le_add (add_le_add h_psi h_R) h_eps).trans
      (hsum2.le.trans h_comb))
  set rhs_in : ℝ := 2 * (√C_psi4 * (1 - a) ^ 2 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) +
    2 * C_clip ^ 2 * R ^ 2
  have hrhs_in_nn : 0 ≤ rhs_in := by dsimp only [rhs_in]; positivity
  refine hkl_base.trans ?_
  calc ENNReal.ofReal (10 * (1 - a)) * ((∫⁻ p, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 -
          clip T C₀ C₁ C_clip t (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
            s t (p.1 + (1 - a) • p.2))‖ ^ 2) ∂P) + ENNReal.ofReal ((ε t) ^ 2))
      ≤ ENNReal.ofReal (10 * (1 - a)) * (ENNReal.ofReal rhs_in + ENNReal.ofReal ((ε t) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hlint_coarse le_rfl) bot_le
    _ = ENNReal.ofReal (10 * (1 - a) * (rhs_in + (ε t) ^ 2)) := by
        rw [← ENNReal.ofReal_add hrhs_in_nn (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (K_coarse * (1 + C_clip ^ 2) * (C₃_d + E_co)) :=
        ENNReal.ofReal_le_ofReal h_coarse_prod

/-- **Fine- and coarse-regime one-step conditional KL bounds** (`eq:cond-KL-ub`,
`analysis.tex:317-322`): for any `2 ≤ t ≤ T` with `C₁ log T / T ≤ 1 / 4`, gives both the fine
bound (when `C₁ d log² T / T ≤ c_small`) and an unconditional coarse bound holding for all
dimensions `d ≥ 1`. -/
theorem cond_klDiv_step_fine_and_coarse {C_R C₀ C₁ : ℝ} (hCR_nn : 0 ≤ C_R)
    (hCR : C_R + 20 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) :
    ∃ C_clip₀ > 0, ∃ c_small > 0, ∃ K_step > 0,
      ∀ C_clip : ℝ, C_clip₀ ≤ C_clip →
        ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
          {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
          {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ},
          1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
          C₁ * Real.log T / T ≤ 1 / 4 →
          MomentAssumption P₀ T C_R →
          ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
          ((C₁ * (d : ℝ) * Real.log T ^ 2 / T ≤ c_small →
              ∫⁻ x, InformationTheory.klDiv
                  (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
                  ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
                ENNReal.ofReal (K_step * (1 + C_clip ^ 2) *
                  (((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) ^ 5 +
                    ((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) ^ 3 * ((ε t) ^ 2 * Real.log T) +
                    (Real.log T / (T : ℝ)) * ((ε (t - 1)) ^ 2 + (ε t) ^ 2)))) ∧
           (∫⁻ x, InformationTheory.klDiv
                (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
                ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
              ENNReal.ofReal (K_step * (1 + C_clip ^ 2) *
                ((d : ℝ) ^ 3 * Real.log T ^ 6 / (T : ℝ) ^ 3 +
                  (Real.log T / (T : ℝ)) * (ε t) ^ 2)))) := by
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  set c_R : ℝ := (C_R + 20) / 4
  set C₃ : ℝ := 10
  set C₂ : ℝ := 2 * c_R + 2 * C₃ + 30
  have hcR_nn' : 0 ≤ c_R := by dsimp only [c_R]; linarith
  have hcR_ge : C_R + 20 ≤ 4 * c_R := by dsimp only [c_R]; linarith
  have hC₃_ge : 10 ≤ C₃ := le_refl _
  have hC₂_ge1 : 1 ≤ C₂ := by dsimp only [C₂, C₃, c_R]; linarith
  have hC₂_ge : 2 * c_R + 2 * C₃ + 30 ≤ C₂ := le_refl _
  obtain ⟨C_out, hC_out_pos, C₄, hC₄_pos, c_out, hc_out_pos, hOut_all⟩ :=
    lemma_outlier hC₀ hC₁ hC₂_ge1 hcR_nn' hcR_ge hC₃_ge hC₂_ge
  obtain ⟨C_tv, hC_tv_pos, hTv_all⟩ := lemma_TV_crude hC₀ hC₁ hCR_nn
  obtain ⟨c_rand, hc_rand_pos, C_rand, hC_rand_pos, hRand_all⟩ :=
    lemma_random C₀ C₁ C₂ C₃ c_R hC₀ hC₁ hC₂_ge1
  obtain ⟨C_est, hC_est_pos, c_est, hc_est_pos, hEst_all⟩ :=
    lemma_estimation (C₃ := C₃) (c_R := c_R) hC₀ hC₁ hC₂_ge1
  obtain ⟨K_coarse, _, hcoarse⟩ := cond_klDiv_step_coarse hC₀ hC₁
  set c_small : ℝ := min (min c_out c_rand) (min c_est 1)
  have hc_small_pos : 0 < c_small := by dsimp only [c_small]; positivity
  set K_fine : ℝ := 2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3 +
    1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 + 20480 * C_est * C₁ + 40 * C_tv * C₁ ^ 3 +
    (10 * C₁ + 80 * C_est * C₁)
  set K_step : ℝ := max K_fine K_coarse
  have hK_fine_pos : 0 < K_fine := by dsimp only [K_fine]; positivity
  have hK_step_pos : 0 < K_step := lt_of_lt_of_le hK_fine_pos (le_max_left _ _)
  refine ⟨2 * C₄, by positivity, c_small, hc_small_pos, K_step, hK_step_pos,
    fun C_clip hC_clip {d T} P₀ _ {s ε ε_score t} hd hT ht₁ ht₂ hStep4 hMom hScore ↦ ?_⟩
  have hStep2 : C₁ * Real.log T / T ≤ 1 / 2 := by linarith
  have hC_clip_pos : 0 < C_clip := by linarith
  have h1_clip : (1 : ℝ) ≤ 1 + C_clip ^ 2 := by linarith [sq_nonneg C_clip]
  have hclip_le : C_clip ^ 2 ≤ 1 + C_clip ^ 2 := by linarith
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hlog_nn : 0 ≤ Real.log T := by linarith
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hT_pos : (0 : ℝ) < T := by positivity
  set a := alpha T C₀ C₁ t
  set τ := tau T C₀ C₁ t
  have ha_lt : a < 1 := alpha_lt_one hT hC₀_pos hC₁ hStep2 ht₂
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha_lt.le
  have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep2 t
  have hτ_lt : τ < 1 := tau_lt_one hT hC₀_pos hC₁ hStep2 t
  have h1a_le : 1 - a ≤ C₁ * Real.log T / T := one_sub_alpha_le hT hC₀_pos hC₁ hStep2 t
  have hq_le : (1 - a) / (1 - alphaBar T C₀ C₁ t) ≤ C₁ * Real.log T / T :=
    one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep2 ht₁
  have hq_nn : 0 ≤ (1 - a) / (1 - alphaBar T C₀ C₁ t) := by rw [← tau_def]; positivity
  have h1a_le_q : 1 - a ≤ (1 - a) / (1 - alphaBar T C₀ C₁ t) := by
    rw [← tau_def]; exact le_div_self h1a_nn hτ_pos hτ_lt.le
  have hkl_base := lintegral_klDiv_step_le (C_clip :=
    C_clip) P₀ hT hC₀_pos hC₁ hStep2 ht₁ ht₂ hScore
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log T := by linarith only [hlog_ge]
  set q : ℝ := (1 - a) / (1 - alphaBar T C₀ C₁ t)
  set L : ℝ := (d : ℝ) * Real.log T
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hqL_le : q * L ≤ C₁ * ((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) := by
    calc q * L ≤ (C₁ * Real.log T / T) * L := mul_le_mul_of_nonneg_right hq_le hL_nn
      _ = C₁ * ((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) := by dsimp only [L]; ring
  have hT_pow10 : (T : ℝ) ^ (-(10 : ℝ)) ≤ ((T : ℝ) ^ 2)⁻¹ := by
    rw [show -(10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
      Real.rpow_natCast, inv_le_inv₀ (pow_pos hT_pos 10) (pow_pos hT_pos 2)]
    exact pow_le_pow_right₀ hT_ge1 (by omega)
  have hT_pow10_4 : (T : ℝ) ^ (-(10 : ℝ)) ≤ ((T : ℝ) ^ 4)⁻¹ := by
    rw [show -(10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
      Real.rpow_natCast, inv_le_inv₀ (pow_pos hT_pos 10) (pow_pos hT_pos 4)]
    exact pow_le_pow_right₀ hT_ge1 (by omega)
  have hlog3_le : Real.log T ^ 3 ≤ 128 * Real.log T ^ 10 := by
    have h7 : (1 : ℝ) ≤ (2 * Real.log T) ^ 7 := one_le_pow₀ h1_le_2log
    calc Real.log T ^ 3 = Real.log T ^ 3 * 1 := (mul_one _).symm
      _ ≤ Real.log T ^ 3 * (2 * Real.log T) ^ 7 :=
          mul_le_mul_of_nonneg_left h7 (pow_nonneg hlog_nn 3)
      _ = 128 * Real.log T ^ 10 := by ring
  have hlog1_le : Real.log T ≤ 512 * Real.log T ^ 10 := by
    have h9 : (1 : ℝ) ≤ (2 * Real.log T) ^ 9 := one_le_pow₀ h1_le_2log
    calc Real.log T = Real.log T * 1 := (mul_one _).symm
      _ ≤ Real.log T * (2 * Real.log T) ^ 9 := mul_le_mul_of_nonneg_left h9 hlog_nn
      _ = 512 * Real.log T ^ 10 := by ring
  have hd3_le : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 5 := pow_le_pow_right₀ hd_ge1 (by omega)
  have hd1_le : (d : ℝ) ≤ (d : ℝ) ^ 5 := by
    simpa using pow_le_pow_right₀ hd_ge1 (by omega : 1 ≤ 5)
  refine ⟨fun hSmall ↦ ?_, ?_⟩
  · have hSmall_ratio : (1 - a) * (d : ℝ) * Real.log T / τ ≤ c_small := by
      have h1 : (1 - a) * (d : ℝ) * Real.log T / τ ≤ C₁ * (d : ℝ) * Real.log T ^ 2 / T := by
        calc (1 - a) * (d : ℝ) * Real.log T / τ = q * L := by
              dsimp only [q, L]; rw [show τ = 1 - alphaBar T C₀ C₁ t from tau_def T C₀ C₁ t]; ring
          _ ≤ C₁ * ((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) := hqL_le
          _ = C₁ * (d : ℝ) * Real.log T ^ 2 / T := by ring
      exact h1.trans hSmall
    obtain ⟨hOut, hPsi, hCompl⟩ := hOut_all d T P₀ hd hT ht₁ ht₂ hStep4 hMom
      (hSmall_ratio.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hTv := hTv_all d T P₀ hd hT ht₁ ht₂ hStep4 hMom hScore
    obtain ⟨hint_rand, hRand⟩ := hRand_all P₀ hd hT
      (hSmall.trans ((min_le_left _ _).trans (min_le_right _ _))) ht₁ ht₂
    obtain ⟨hEst1, hEst2⟩ := hEst_all d T P₀ hT ht₁ ht₂ hStep4
      (hSmall_ratio.trans ((min_le_right _ _).trans (min_le_left _ _))) hScore
    have hint_compl := (integral_psiMap_compl_typicalSet_le.choose_spec.2
      P₀ hd hT hC₀ hC₁ hStep4 hMom hcR_nn' hcR_ge hC₃_ge hC₂_ge ht₁ ht₂).1
    have hdecomp := lintegral_psiMap_sub_clip_sq_le_ofReal P₀ hT hC₀_pos hC₁ hStep4 ht₁ ht₂
      hScore hC₄_pos hC_clip hPsi hint_compl hint_rand
    set D₅ : ℝ := ((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) ^ 5
    set D₃ : ℝ := ((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) ^ 3
    set E_st : ℝ := (Real.log T / (T : ℝ)) * ((ε (t - 1)) ^ 2 + (ε t) ^ 2)
    have hD₅_nn : 0 ≤ D₅ := by dsimp only [D₅]; positivity
    have hD₃_nn : 0 ≤ D₃ := by dsimp only [D₃]; positivity
    have hEst_nn : 0 ≤ E_st := by dsimp only [E_st]; positivity
    have hqL5 : (q * L) ^ 5 ≤ C₁ ^ 5 * D₅ :=
      (pow_le_pow_left₀ (mul_nonneg hq_nn hL_nn) hqL_le 5).trans_eq (by dsimp only [D₅]; ring)
    have hqL3 : (q * L) ^ 3 ≤ C₁ ^ 3 * D₃ :=
      (pow_le_pow_left₀ (mul_nonneg hq_nn hL_nn) hqL_le 3).trans_eq (by dsimp only [D₃]; ring)
    have hqL_le1 : q * L ≤ 1 := by
      have : q * L = (1 - a) * (d : ℝ) * Real.log T / τ := by
        dsimp only [q, L]; rw [← tau_def]; ring
      rw [this]; exact hSmall_ratio.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h_q3_d3 : q ^ 3 * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(10 : ℝ)) ≤ 128 * C₁ ^ 3 * D₅ := by
      calc q ^ 3 * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(10 : ℝ))
          ≤ (C₁ * Real.log T / T) ^ 3 * (d : ℝ) ^ 5 * ((T : ℝ) ^ 2)⁻¹ :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ hq_nn hq_le 3) hd3_le (by positivity)
              (by positivity)) hT_pow10 (by positivity) (by positivity)
        _ = C₁ ^ 3 * (d : ℝ) ^ 5 * Real.log T ^ 3 / (T : ℝ) ^ 5 := by ring
        _ ≤ C₁ ^ 3 * (d : ℝ) ^ 5 * (128 * Real.log T ^ 10) / (T : ℝ) ^ 5 := by gcongr
        _ = 128 * C₁ ^ 3 * D₅ := by dsimp only [D₅]; ring
    have h_q_d_T10 : q * (d : ℝ) * (T : ℝ) ^ (-(10 : ℝ)) ≤ 512 * C₁ * D₅ := by
      calc q * (d : ℝ) * (T : ℝ) ^ (-(10 : ℝ))
          ≤ (C₁ * Real.log T / T) * (d : ℝ) ^ 5 * ((T : ℝ) ^ 4)⁻¹ :=
            mul_le_mul (mul_le_mul hq_le hd1_le (by positivity) (by positivity))
              hT_pow10_4 (by positivity) (by positivity)
        _ = C₁ * (d : ℝ) ^ 5 * Real.log T / (T : ℝ) ^ 5 := by ring
        _ ≤ C₁ * (d : ℝ) ^ 5 * (512 * Real.log T ^ 10) / (T : ℝ) ^ 5 := by gcongr
        _ = 512 * C₁ * D₅ := by dsimp only [D₅]; ring
    have hCompl_eq : (1 - a) * (C_out * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 *
          ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) =
        C_out * (q ^ 3 * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(10 : ℝ))) := by
      dsimp only [q]; ring
    have hEst2_tail_eq : (1 - a) * (C_est * ((d : ℝ) / ((1 - alphaBar T C₀ C₁ t) * (T : ℝ) ^ 10))) =
        C_est * (q * (d : ℝ) * (T : ℝ) ^ (-(10 : ℝ))) := by
      dsimp only [q]
      rw [show -(10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le, Real.rpow_natCast,
        div_eq_mul_inv, mul_inv]
      ring
    have hOut_bd : (1 - a) * (C_out * (1 - a) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5) ≤
        32 * C_out * C₁ ^ 5 * D₅ := by
      have h2 : (1 - a) * (C_out * (1 - a) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5) ≤
          32 * C_out * (q * L) ^ 5 := by
        calc (1 - a) * (C_out * (1 - a) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5)
            = C_out * q ^ 5 * (d : ℝ) ^ 5 * 1 := by dsimp only [q]; ring
          _ ≤ C_out * q ^ 5 * (d : ℝ) ^ 5 * (2 * Real.log T) ^ 5 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ h1_le_2log) (by positivity)
          _ = 32 * C_out * (q * L) ^ 5 := by dsimp only [L]; ring
      exact h2.trans ((mul_le_mul_of_nonneg_left hqL5 (by positivity)).trans_eq (by ring))
    have hTv_bd : (1 - a) ^ 3 * (((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 *
          (C_tv * (((1 - a) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 +
            (T : ℝ) ^ (-(2 : ℝ)) + (ε t) ^ 2 * Real.log T))) =
        C_tv * (q * L) ^ 5 + C_tv * (q * L) ^ 3 * (T : ℝ) ^ (-(2 : ℝ)) +
          C_tv * (q * L) ^ 3 * ((ε t) ^ 2 * Real.log T) := by
      dsimp only [q, L]; ring
    have hRand_bd : (1 - a) * (C_rand * (q ^ 4 * L ^ 5)) ≤ C_rand * C₁ ^ 5 * D₅ := by
      have h1 : (1 - a) * (C_rand * (q ^ 4 * L ^ 5)) ≤ C_rand * (q * L) ^ 5 := by
        calc (1 - a) * (C_rand * (q ^ 4 * L ^ 5))
            = C_rand * ((1 - a) * q ^ 4 * L ^ 5) := by ring
          _ ≤ C_rand * (q * q ^ 4 * L ^ 5) := by gcongr
          _ = C_rand * (q * L) ^ 5 := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_left hqL5 hC_rand_pos.le).trans_eq (by ring))
    have hEst1_bd : (1 - a) * (C_est * ((ε (t - 1)) ^ 2 + (ε t) ^ 2)) ≤
        C_est * C₁ * E_st := by
      calc (1 - a) * (C_est * ((ε (t - 1)) ^ 2 + (ε t) ^ 2))
          ≤ (C₁ * Real.log T / T) * (C_est * ((ε (t - 1)) ^ 2 + (ε t) ^ 2)) :=
            mul_le_mul_of_nonneg_right h1a_le (by positivity)
        _ = C_est * C₁ * E_st := by dsimp only [E_st]; ring
    have hEst2_main_bd : (1 - a) * (C_est * ((q * L) ^ 2 * (ε t) ^ 2)) ≤ C_est * C₁ * E_st := by
      have hqL_sq : (q * L) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hq_nn hL_nn) hqL_le1
      calc (1 - a) * (C_est * ((q * L) ^ 2 * (ε t) ^ 2))
          ≤ (C₁ * Real.log T / T) * (C_est * (1 * ((ε (t - 1)) ^ 2 + (ε t) ^ 2))) := by
            have h_eps : (q * L) ^ 2 * (ε t) ^ 2 ≤ 1 * ((ε (t - 1)) ^ 2 + (ε t) ^ 2) :=
              (mul_le_mul_of_nonneg_right hqL_sq (sq_nonneg _)).trans
                (by linarith [sq_nonneg (ε (t - 1))])
            exact mul_le_mul h1a_le (mul_le_mul_of_nonneg_left h_eps hC_est_pos.le)
              (by positivity) (by positivity)
        _ = C_est * C₁ * E_st := by dsimp only [E_st]; ring
    have hEps_t_bd : (1 - a) * (ε t) ^ 2 ≤ C₁ * E_st := by
      calc (1 - a) * (ε t) ^ 2 ≤ (C₁ * Real.log T / T) * ((ε (t - 1)) ^ 2 + (ε t) ^ 2) :=
            mul_le_mul h1a_le (by linarith [sq_nonneg (ε (t - 1))]) (sq_nonneg _) (by positivity)
        _ = C₁ * E_st := by dsimp only [E_st]; ring
    set I_clip := ∫⁻ p, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 -
        clip T C₀ C₁ C_clip t (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          s t (p.1 + (1 - a) • p.2))‖ ^ 2)
      ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
    have h_inner_bd : ENNReal.ofReal (10 * (1 - a)) * (I_clip + ENNReal.ofReal ((ε t) ^ 2)) ≤
        ENNReal.ofReal (K_step * (1 + C_clip ^ 2) *
          (D₅ + D₃ * ((ε t) ^ 2 * Real.log T) + E_st)) := by
      set S_rhs : ℝ :=
        2 * (1 + C_clip ^ 2) *
          ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ.indicator (fun x ↦ ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
            (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x
            ∂(forwardLaw P₀ (alpha T C₀ C₁) t) +
        4 * C_clip ^ 2 * (1 - a) ^ 2 *
            ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 *
            ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
              (eventBt P₀ T C₀ C₁ s t)ᶜ +
        4 * ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun x ↦
            ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
              tildeScore P₀ (tau T C₀ C₁ t) x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x
            ∂(forwardLaw P₀ (alpha T C₀ C₁) t) +
        4 * ∫ p, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun x ↦
            ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t)
                (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
              a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
              tildeScore P₀ (tau T C₀ C₁ t) (x + (1 - a) • p.2) +
                tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2)
            p.1 ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) +
        4 * ∫ p, ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator (fun p ↦
            ‖a ^ ((3 : ℝ) / 2) •
                (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
                  tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
              (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ (tau T C₀ C₁ t) (p.1 +
                (1 - a) • p.2))‖ ^ 2)
            p ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) +
        4 * ∫ p, ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator (fun p ↦
            ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
              tildeScore P₀ (tauMid T C₀ C₁ t)
                (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)‖ ^ 2) p
            ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
      have h1bar_pos : 0 < 1 - alphaBar T C₀ C₁ t := by rw [← tau_def]; exact hτ_pos
      have hS_nn : 0 ≤ S_rhs := by
        dsimp only [S_rhs]
        refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
        · exact mul_nonneg (by positivity) (integral_nonneg fun x ↦
            Set.indicator_nonneg (fun _ _ ↦ by positivity) x)
        · exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
        · exact mul_nonneg (by norm_num) (integral_nonneg fun x ↦
            Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
        · exact mul_nonneg (by norm_num) (integral_nonneg fun p ↦
            Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p.1)
        · exact mul_nonneg (by norm_num) (integral_nonneg fun p ↦
            Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)
        · exact mul_nonneg (by norm_num) (integral_nonneg fun p ↦
            Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p)
      have h10_prod : 10 * (1 - a) * (S_rhs + (ε t) ^ 2) ≤
          K_fine * (1 + C_clip ^ 2) * (D₅ + D₃ * ((ε t) ^ 2 * Real.log T) + E_st) := by
        have hT1 : 10 * (1 - a) * (2 * (1 + C_clip ^ 2) *
            ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ.indicator (fun x ↦
              ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
                (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x
              ∂(forwardLaw P₀ (alpha T C₀ C₁) t)) ≤
            (2560 * C_out * C₁ ^ 3) * (1 + C_clip ^ 2) * D₅ := by
          have hm := mul_le_mul_of_nonneg_left hCompl
            (by positivity : 0 ≤ 20 * (1 + C_clip ^ 2) * (1 - a))
          have heq1 : 10 * (1 - a) * (2 * (1 + C_clip ^ 2) *
              ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ.indicator (fun x ↦
                ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
                  (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x
                ∂(forwardLaw P₀ (alpha T C₀ C₁) t)) =
              20 * (1 + C_clip ^ 2) * (1 - a) *
              ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ.indicator (fun x ↦
                ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
                  (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x
                ∂(forwardLaw P₀ (alpha T C₀ C₁) t) := by ring
          rw [heq1]
          refine hm.trans ?_
          rw [show 20 * (1 + C_clip ^ 2) * (1 - a) * (C_out * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 *
                ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3) =
              20 * (1 + C_clip ^ 2) * ((1 - a) * (C_out * (T : ℝ) ^ (-(10 : ℝ)) * (1 - a) ^ 2 *
                ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 3)) by ring, hCompl_eq]
          calc 20 * (1 + C_clip ^ 2) * (C_out * (q ^ 3 * (d : ℝ) ^ 3 * (T : ℝ) ^ (-(10 : ℝ))))
              ≤ 20 * (1 + C_clip ^ 2) * (C_out * (128 * C₁ ^ 3 * D₅)) := by gcongr
            _ = (2560 * C_out * C₁ ^ 3) * (1 + C_clip ^ 2) * D₅ := by ring
        have hT2 : 10 * (1 - a) * (4 * C_clip ^ 2 * (1 - a) ^ 2 *
              ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 *
              ((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
                (eventBt P₀ T C₀ C₁ s t)ᶜ) ≤
            ((40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3) * D₅ +
              40 * C_tv * C₁ ^ 3 * D₃ * ((ε t) ^ 2 * Real.log T)) * (1 + C_clip ^ 2) := by
          have h1 : 10 * (1 - a) * (4 * C_clip ^ 2 * (1 - a) ^ 2 *
                ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 *
                ((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                  (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
                  (eventBt P₀ T C₀ C₁ s t)ᶜ) ≤
              40 * C_clip ^ 2 * ((1 - a) ^ 3 * (((d : ℝ) * Real.log T / (1 -
                alphaBar T C₀ C₁ t)) ^ 3 *
                (C_tv * (((1 - a) * (d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 +
                  (T : ℝ) ^ (-(2 : ℝ)) + (ε t) ^ 2 * Real.log T)))) := by
            have hm := mul_le_mul_of_nonneg_left hTv (by positivity :
              0 ≤ 40 * C_clip ^ 2 * (1 - a) ^ 3 *
                ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3)
            exact (hm.trans_eq (by ring)).trans_eq' (by ring)
          rw [hTv_bd] at h1
          have h_qL3_T2 : (q * L) ^ 3 * (T : ℝ) ^ (-(2 : ℝ)) ≤ 16 * C₁ ^ 3 * D₅ := by
            have hlog4 : (1 : ℝ) ≤ 16 * Real.log T ^ 4 := by
              calc (1 : ℝ) ≤ (2 * Real.log T) ^ 4 := one_le_pow₀ h1_le_2log
                _ = 16 * Real.log T ^ 4 := by ring
            have hT2_eq : (T : ℝ) ^ (-(2 : ℝ)) = ((T : ℝ) ^ 2)⁻¹ := by
              rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
                Real.rpow_natCast]
            calc (q * L) ^ 3 * (T : ℝ) ^ (-(2 : ℝ))
                ≤ (C₁ ^ 3 * D₃) * ((T : ℝ) ^ 2)⁻¹ := by rw [hT2_eq]; gcongr
              _ = C₁ ^ 3 * (d : ℝ) ^ 3 * (Real.log T ^ 6 * 1) / (T : ℝ) ^ 5 := by
                  dsimp only [D₃]; ring
              _ ≤ C₁ ^ 3 * (d : ℝ) ^ 5 * (Real.log T ^ 6 * (16 * Real.log T ^ 4)) /
                  (T : ℝ) ^ 5 := by gcongr
              _ = 16 * C₁ ^ 3 * D₅ := by dsimp only [D₅]; ring
          have h2 : C_tv * (q * L) ^ 5 + C_tv * (q * L) ^ 3 * (T : ℝ) ^ (-(2 : ℝ)) +
                C_tv * (q * L) ^ 3 * ((ε t) ^ 2 * Real.log T) ≤
              (C_tv * C₁ ^ 5 + 16 * C_tv * C₁ ^ 3) * D₅ +
                C_tv * C₁ ^ 3 * D₃ * ((ε t) ^ 2 * Real.log T) := by
            have a1 : C_tv * (q * L) ^ 5 ≤ C_tv * C₁ ^ 5 * D₅ :=
              (mul_le_mul_of_nonneg_left hqL5 hC_tv_pos.le).trans_eq (by ring)
            have a2 : C_tv * (q * L) ^ 3 * (T : ℝ) ^ (-(2 : ℝ)) ≤ 16 * C_tv * C₁ ^ 3 * D₅ := by
              rw [mul_assoc]
              exact (mul_le_mul_of_nonneg_left h_qL3_T2 hC_tv_pos.le).trans_eq (by ring)
            have a3 : C_tv * (q * L) ^ 3 * ((ε t) ^ 2 * Real.log T) ≤
                C_tv * C₁ ^ 3 * D₃ * ((ε t) ^ 2 * Real.log T) :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hqL3 hC_tv_pos.le)
                (mul_nonneg (sq_nonneg _) hlog_nn)).trans_eq (by ring)
            linarith only [a1, a2, a3]
          have h3 : 40 * C_clip ^ 2 * (C_tv * (q * L) ^ 5 +
                  C_tv * (q * L) ^ 3 * (T : ℝ) ^ (-(2 : ℝ)) +
                  C_tv * (q * L) ^ 3 * ((ε t) ^ 2 * Real.log T)) ≤
              40 * (1 + C_clip ^ 2) * ((C_tv * C₁ ^ 5 + 16 * C_tv * C₁ ^ 3) * D₅ +
                C_tv * C₁ ^ 3 * D₃ * ((ε t) ^ 2 * Real.log T)) :=
            mul_le_mul (by gcongr) h2 (by positivity) (by positivity)
          exact (h1.trans h3).trans_eq (by ring)
        have hT3 : 10 * (1 - a) * (4 * ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun x ↦
              ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
                tildeScore P₀ (tau T C₀ C₁ t) x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x
              ∂(forwardLaw P₀ (alpha T C₀ C₁) t)) ≤
            (1280 * C_out * C₁ ^ 5) * (1 + C_clip ^ 2) * D₅ := by
          have hm := (mul_le_mul_of_nonneg_left hOut (by positivity : 0 ≤ 40 * (1 - a)))
          have h1 : 40 * (1 - a) * (C_out * (1 - a) ^ 4 * ((d : ℝ) / (1 -
            alphaBar T C₀ C₁ t)) ^ 5) ≤
              1280 * C_out * C₁ ^ 5 * D₅ := by
            calc 40 * (1 - a) * (C_out * (1 - a) ^ 4 * ((d : ℝ) / (1 - alphaBar T C₀ C₁ t)) ^ 5)
                = 40 * ((1 - a) * (C_out * (1 - a) ^ 4 * ((d : ℝ) / (1 -
                  alphaBar T C₀ C₁ t)) ^ 5)) := by
                  ring
              _ ≤ 40 * (32 * C_out * C₁ ^ 5 * D₅) := mul_le_mul_of_nonneg_left hOut_bd (by norm_num)
              _ = 1280 * C_out * C₁ ^ 5 * D₅ := by ring
          have h2 : 1280 * C_out * C₁ ^ 5 * D₅ ≤
            (1280 * C_out * C₁ ^ 5) * (1 + C_clip ^ 2) * D₅ := by
            calc 1280 * C_out * C₁ ^ 5 * D₅
                = (1280 * C_out * C₁ ^ 5) * 1 * D₅ := by ring
              _ ≤ (1280 * C_out * C₁ ^ 5) * (1 + C_clip ^ 2) * D₅ := by gcongr
          exact (hm.trans (h1.trans h2)).trans_eq' (by ring)
        have hT4 : 10 * (1 - a) * (4 * ∫ p, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun x ↦
              ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t)
                  (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
                a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
                tildeScore P₀ (tau T C₀ C₁ t) (x + (1 - a) • p.2) +
                  tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2)
              p.1 ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                (stdGaussian (EuclideanSpace ℝ (Fin d))))) ≤
            (40 * C_rand * C₁ ^ 5) * (1 + C_clip ^ 2) * D₅ := by
          have hm := mul_le_mul_of_nonneg_left hRand (by positivity : 0 ≤ 40 * (1 - a))
          have heq_rand : 40 * (1 - a) * (C_rand * ((1 - a) / (1 - alphaBar T C₀ C₁ t)) ^ 4 *
                ((d : ℝ) * Real.log T) ^ 5) =
              40 * ((1 - a) * (C_rand * (q ^ 4 * L ^ 5))) := by dsimp only [q, L]; ring
          have h1 : 40 * ((1 - a) * (C_rand * (q ^ 4 * L ^ 5))) ≤ 40 * C_rand * C₁ ^ 5 * D₅ :=
            (mul_le_mul_of_nonneg_left hRand_bd (by norm_num)).trans_eq (by ring)
          have h2 : 40 * C_rand * C₁ ^ 5 * D₅ ≤ (40 * C_rand * C₁ ^ 5) * (1 + C_clip ^ 2) * D₅ := by
            calc 40 * C_rand * C₁ ^ 5 * D₅
                = (40 * C_rand * C₁ ^ 5) * 1 * D₅ := by ring
              _ ≤ (40 * C_rand * C₁ ^ 5) * (1 + C_clip ^ 2) * D₅ := by gcongr
          rw [heq_rand] at hm
          exact (hm.trans (h1.trans h2)).trans_eq' (by ring)
        have hT5 : 10 * (1 -
          a) * (4 * ∫ p, ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator (fun p ↦
              ‖a ^ ((3 : ℝ) / 2) •
                  (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
                    tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
                (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ (tau T C₀ C₁ t) (p.1 +
                  (1 - a) • p.2))‖ ^ 2)
              p ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                (stdGaussian (EuclideanSpace ℝ (Fin d))))) ≤
            (40 * C_est * C₁) * (1 + C_clip ^ 2) * E_st := by
          have h1 : 40 * ((1 - a) * (C_est * ((ε (t - 1)) ^ 2 + (ε t) ^ 2))) ≤
              40 * C_est * C₁ * E_st :=
            (mul_le_mul_of_nonneg_left hEst1_bd (by norm_num)).trans_eq (by ring)
          have h2 : 40 * C_est * C₁ * E_st ≤ (40 * C_est * C₁) * (1 + C_clip ^ 2) * E_st := by
            calc 40 * C_est * C₁ * E_st = (40 * C_est * C₁) * 1 * E_st := by ring
              _ ≤ (40 * C_est * C₁) * (1 + C_clip ^ 2) * E_st := by gcongr
          calc 10 * (1 - a) * (4 * ∫ p, ({p : EuclideanSpace ℝ (Fin d) ×
                  EuclideanSpace ℝ (Fin d) |
                  p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
                (fun p ↦ ‖a ^ ((3 : ℝ) / 2) •
                    (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
                      tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
                  (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ (tau T C₀ C₁ t) (p.1 +
                    (1 - a) • p.2))‖ ^ 2)
                p ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                  (stdGaussian (EuclideanSpace ℝ (Fin d)))))
              = 40 * ((1 - a) * ∫ p, ({p : EuclideanSpace ℝ (Fin d) ×
                  EuclideanSpace ℝ (Fin d) |
                  p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
                (fun p ↦ ‖a ^ ((3 : ℝ) / 2) •
                    (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
                      tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
                  (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ (tau T C₀ C₁ t) (p.1 +
                    (1 - a) • p.2))‖ ^ 2)
                p ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                  (stdGaussian (EuclideanSpace ℝ (Fin d))))) := by ring
            _ ≤ 40 * ((1 - a) * (C_est * ((ε (t - 1)) ^ 2 + (ε t) ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEst1 h1a_nn) (by norm_num)
            _ ≤ (40 * C_est * C₁) * (1 + C_clip ^ 2) * E_st := h1.trans h2
        have hT6 : 10 * (1 -
          a) * (4 * ∫ p, ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator (fun p ↦
              ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
                tildeScore P₀ (tauMid T C₀ C₁ t)
                  (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)‖ ^ 2) p
              ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) ≤
            (20480 * C_est * C₁ * D₅ + 40 * C_est * C₁ * E_st) * (1 + C_clip ^ 2) := by
          have hm := mul_le_mul_of_nonneg_left hEst2 (by positivity : 0 ≤ 40 * (1 - a))
          have heq_est2 : 40 * (1 - a) * (C_est * (((1 - a) * (d : ℝ) * Real.log T /
                (1 - alphaBar T C₀ C₁ t)) ^ 2 * (ε t) ^ 2 +
                (d : ℝ) / ((1 - alphaBar T C₀ C₁ t) * (T : ℝ) ^ 10))) =
              40 * ((1 - a) * (C_est * ((q * L) ^ 2 * (ε t) ^ 2))) +
              40 * ((1 - a) * (C_est * ((d : ℝ) / ((1 - alphaBar T C₀ C₁ t) * (T : ℝ) ^ 10)))) := by
            dsimp only [q, L]; ring
          have hsub : 40 * ((1 - a) * (C_est * ((q * L) ^ 2 * (ε t) ^ 2))) +
              40 * ((1 - a) * (C_est * ((d : ℝ) / ((1 - alphaBar T C₀ C₁ t) * (T : ℝ) ^ 10)))) ≤
              20480 * C_est * C₁ * D₅ + 40 * C_est * C₁ * E_st := by
            rw [hEst2_tail_eq]
            have ha1 : 40 * ((1 - a) * (C_est * ((q * L) ^ 2 * (ε t) ^ 2))) ≤
                40 * C_est * C₁ * E_st :=
              (mul_le_mul_of_nonneg_left hEst2_main_bd (by norm_num : (0 : ℝ) ≤ 40)).trans_eq
                (by ring)
            have ha2 : 40 * (C_est * (q * (d : ℝ) * (T : ℝ) ^ (-(10 : ℝ)))) ≤
                20480 * C_est * C₁ * D₅ := by
              calc 40 * (C_est * (q * (d : ℝ) * (T : ℝ) ^ (-(10 : ℝ))))
                  = (40 * C_est) * (q * (d : ℝ) * (T : ℝ) ^ (-(10 : ℝ))) := by ring
                _ ≤ (40 * C_est) * (512 * C₁ * D₅) :=
                    mul_le_mul_of_nonneg_left h_q_d_T10 (by positivity)
                _ = 20480 * C_est * C₁ * D₅ := by ring
            exact (add_le_add ha1 ha2).trans_eq (by ring)
          have h2 : 20480 * C_est * C₁ * D₅ + 40 * C_est * C₁ * E_st ≤
              (20480 * C_est * C₁ * D₅ + 40 * C_est * C₁ * E_st) * (1 + C_clip ^ 2) := by
            calc 20480 * C_est * C₁ * D₅ + 40 * C_est * C₁ * E_st
                = (20480 * C_est * C₁ * D₅ + 40 * C_est * C₁ * E_st) * 1 := (mul_one _).symm
              _ ≤ (20480 * C_est * C₁ * D₅ + 40 * C_est * C₁ * E_st) * (1 + C_clip ^ 2) := by gcongr
          rw [heq_est2] at hm
          exact (hm.trans (hsub.trans h2)).trans_eq' (by ring)
        have hT_eps : 10 * (1 - a) * (ε t) ^ 2 ≤ (10 * C₁) * (1 + C_clip ^ 2) * E_st := by
          calc 10 * (1 - a) * (ε t) ^ 2 = 10 * ((1 - a) * (ε t) ^ 2) := by ring
            _ ≤ 10 * (C₁ * E_st) := mul_le_mul_of_nonneg_left hEps_t_bd (by norm_num)
            _ = (10 * C₁) * 1 * E_st := by ring
            _ ≤ (10 * C₁) * (1 + C_clip ^ 2) * E_st := by gcongr
        have hsum_all : 10 * (1 - a) * (S_rhs + (ε t) ^ 2) ≤
            K_fine * (1 + C_clip ^ 2) * (D₅ + D₃ * ((ε t) ^ 2 * Real.log T) + E_st) := by
          have hsum_ineq := add_le_add (add_le_add (add_le_add (add_le_add
            (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5) hT6) hT_eps
          have hD5_le : (2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3 +
              1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 + 20480 * C_est * C₁) *
              (1 + C_clip ^ 2) * D₅ ≤
              K_fine * (1 + C_clip ^ 2) * D₅ := by
            dsimp only [K_fine]
            have hcoeff : 2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3 +
                1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 + 20480 * C_est * C₁ ≤
                2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3 +
                1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 + 20480 * C_est * C₁ +
                40 * C_tv * C₁ ^ 3 + (10 * C₁ + 80 * C_est * C₁) := by
              have hnn : 0 ≤ 40 * C_tv * C₁ ^ 3 + (10 * C₁ + 80 * C_est * C₁) := by positivity
              linarith only [hnn]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hD₅_nn
          have hD3_le : (40 * C_tv * C₁ ^ 3) * (1 + C_clip ^ 2) *
              (D₃ * ((ε t) ^ 2 * Real.log T)) ≤
              K_fine * (1 + C_clip ^ 2) * (D₃ * ((ε t) ^ 2 * Real.log T)) := by
            dsimp only [K_fine]
            have hcoeff : 40 * C_tv * C₁ ^ 3 ≤
                2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3 +
                1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 + 20480 * C_est * C₁ +
                40 * C_tv * C₁ ^ 3 + (10 * C₁ + 80 * C_est * C₁) := by
              have hnn : 0 ≤ 2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 +
                  640 * C_tv * C₁ ^ 3 + 1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 +
                  20480 * C_est * C₁ + (10 * C₁ + 80 * C_est * C₁) := by positivity
              linarith only [hnn]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff (by positivity))
              (mul_nonneg hD₃_nn (mul_nonneg (sq_nonneg _) hlog_nn))
          have hEst_le : (10 * C₁ + 80 * C_est * C₁) * (1 + C_clip ^ 2) * E_st ≤
              K_fine * (1 + C_clip ^ 2) * E_st := by
            dsimp only [K_fine]
            have hcoeff : 10 * C₁ + 80 * C_est * C₁ ≤
                2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3 +
                1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 + 20480 * C_est * C₁ +
                40 * C_tv * C₁ ^ 3 + (10 * C₁ + 80 * C_est * C₁) := by
              have hnn : 0 ≤ 2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 +
                  640 * C_tv * C₁ ^ 3 + 1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 +
                  20480 * C_est * C₁ + 40 * C_tv * C₁ ^ 3 := by positivity
              linarith only [hnn]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hEst_nn
          calc 10 * (1 - a) * (S_rhs + (ε t) ^ 2)
              = 10 * (1 - a) * (2 * (1 + C_clip ^ 2) *
                  ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ.indicator (fun x ↦
                    ‖psiMap P₀ T C₀ C₁ t x‖ ^ 2 +
                      (1 - a) ^ 2 * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3) x
                    ∂(forwardLaw P₀ (alpha T C₀ C₁) t)) +
                10 * (1 - a) * (4 * C_clip ^ 2 * (1 - a) ^ 2 *
                  ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 3 *
                  ((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                    (stdGaussian (EuclideanSpace ℝ (Fin d)))).real
                    (eventBt P₀ T C₀ C₁ s t)ᶜ) +
                10 * (1 - a) * (4 * ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun x ↦
                  ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t)
                      (yStarMid P₀ T C₀ C₁ t x) -
                    tildeScore P₀ (tau T C₀ C₁ t) x - psiMap P₀ T C₀ C₁ t x‖ ^ 2) x
                  ∂(forwardLaw P₀ (alpha T C₀ C₁) t)) +
                10 * (1 - a) * (4 * ∫ p, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t).indicator (fun x ↦
                  ‖a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t)
                      (yStarMid P₀ T C₀ C₁ t x + (1 - a) • p.2) -
                    a ^ ((3 : ℝ) / 2) • tildeScore P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
                    tildeScore P₀ (tau T C₀ C₁ t) (x + (1 - a) • p.2) +
                      tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2)
                  p.1 ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                    (stdGaussian (EuclideanSpace ℝ (Fin d))))) +
                10 * (1 - a) * (4 * ∫ p, ({p : EuclideanSpace ℝ (Fin d) ×
                    EuclideanSpace ℝ (Fin d) |
                    p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
                  (fun p ↦ ‖a ^ ((3 : ℝ) / 2) •
                      (s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
                        tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2)) -
                    (s t (p.1 + (1 - a) • p.2) - tildeScore P₀ (tau T C₀ C₁ t) (p.1 +
                      (1 - a) • p.2))‖ ^ 2)
                  p ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                    (stdGaussian (EuclideanSpace ℝ (Fin d))))) +
                10 * (1 - a) * (4 * ∫ p, ({p : EuclideanSpace ℝ (Fin d) ×
                    EuclideanSpace ℝ (Fin d) |
                    p.1 ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t} ∩ eventBt P₀ T C₀ C₁ s t).indicator
                  (fun p ↦ ‖tildeScore P₀ (tauMid T C₀ C₁ t) (samplerMid T C₀ C₁ s t p.1 p.2) -
                    tildeScore P₀ (tauMid T C₀ C₁ t)
                      (yStarMid P₀ T C₀ C₁ t p.1 + (1 - a) • p.2)‖ ^ 2) p
                  ∂((forwardLaw P₀ (alpha T C₀ C₁) t).prod
                    (stdGaussian (EuclideanSpace ℝ (Fin d))))) +
                10 * (1 - a) * (ε t) ^ 2 := by dsimp only [S_rhs]; ring
            _ ≤ (2560 * C_out * C₁ ^ 3) * (1 + C_clip ^ 2) * D₅ +
                ((40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3) * D₅ +
                  40 * C_tv * C₁ ^ 3 * D₃ * ((ε t) ^ 2 * Real.log T)) * (1 + C_clip ^ 2) +
                (1280 * C_out * C₁ ^ 5) * (1 + C_clip ^ 2) * D₅ +
                (40 * C_rand * C₁ ^ 5) * (1 + C_clip ^ 2) * D₅ +
                (40 * C_est * C₁) * (1 + C_clip ^ 2) * E_st +
                (20480 * C_est * C₁ * D₅ + 40 * C_est * C₁ * E_st) * (1 + C_clip ^ 2) +
                (10 * C₁) * (1 + C_clip ^ 2) * E_st := hsum_ineq
            _ = (2560 * C_out * C₁ ^ 3 + 40 * C_tv * C₁ ^ 5 + 640 * C_tv * C₁ ^ 3 +
                  1280 * C_out * C₁ ^ 5 + 40 * C_rand * C₁ ^ 5 + 20480 * C_est * C₁) *
                  (1 + C_clip ^ 2) * D₅ +
                (40 * C_tv * C₁ ^ 3) * (1 + C_clip ^ 2) * (D₃ * ((ε t) ^ 2 * Real.log T)) +
                (10 * C₁ + 80 * C_est * C₁) * (1 + C_clip ^ 2) * E_st := by ring
            _ ≤ K_fine * (1 + C_clip ^ 2) * D₅ +
                K_fine * (1 + C_clip ^ 2) * (D₃ * ((ε t) ^ 2 * Real.log T)) +
                K_fine * (1 + C_clip ^ 2) * E_st := add_le_add (add_le_add hD5_le hD3_le) hEst_le
            _ = K_fine * (1 + C_clip ^ 2) * (D₅ + D₃ * ((ε t) ^ 2 * Real.log T) + E_st) := by
                ring
        exact hsum_all
      calc ENNReal.ofReal (10 * (1 - a)) * (I_clip + ENNReal.ofReal ((ε t) ^ 2))
          ≤ ENNReal.ofReal (10 * (1 - a)) *
              (ENNReal.ofReal S_rhs + ENNReal.ofReal ((ε t) ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hdecomp le_rfl) bot_le
        _ = ENNReal.ofReal (10 * (1 - a) * (S_rhs + (ε t) ^ 2)) := by
            rw [← ENNReal.ofReal_add hS_nn (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (K_step * (1 + C_clip ^ 2) *
              (D₅ + D₃ * ((ε t) ^ 2 * Real.log T) + E_st)) := by
            refine ENNReal.ofReal_le_ofReal (h10_prod.trans ?_)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    exact hkl_base.trans h_inner_bd
  · exact (hcoarse C_clip hC_clip_pos P₀ hd hT ht₁ ht₂ hStep4 hScore).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)))

/-- **One-step conditional KL bound** (`eq:cond-KL-ub`, `analysis.tex:317-322`):
for any `2 ≤ t ≤ T` with `(d log^2 T) / T` sufficiently small,
`E_{X_t}[KL(p_{X_{t-1} | X_t} ‖ p_{Y_{t-1} | Y_t})] ≤
  C ((d log^2 T / T)^5 + (d log^2 T / T)^3 ε_t^2 log T + (log T / T)(ε_{t-1}^2 + ε_t^2))`. -/
theorem cond_klDiv_step_le {C_R C₀ C₁ : ℝ} (hCR_nn : 0 ≤ C_R)
    (hCR : C_R + 20 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) :
    ∃ C_clip₀ > 0, ∃ c_small > 0, ∃ C > 0,
      ∀ C_clip : ℝ, C_clip₀ ≤ C_clip →
        ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
          {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
          {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ},
          1 ≤ d → 2 ≤ T → 2 ≤ t → t ≤ T →
          C₁ * Real.log T / T ≤ 1 / 4 →
          (d : ℝ) * Real.log T ^ 2 / T ≤ c_small →
          MomentAssumption P₀ T C_R →
          ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
          ∫⁻ x, InformationTheory.klDiv
              (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
              ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
            ENNReal.ofReal (C * (1 + C_clip ^ 2) *
              (((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) ^ 5 +
                ((d : ℝ) * Real.log T ^ 2 / (T : ℝ)) ^ 3 * ((ε t) ^ 2 * Real.log T) +
                (Real.log T / (T : ℝ)) * ((ε (t - 1)) ^ 2 + (ε t) ^ 2))) := by
  obtain ⟨C_clip₀, hC_clip₀, c_small, hc_small, K_step, hK_pos, hstep⟩ :=
    cond_klDiv_step_fine_and_coarse hCR_nn hCR hC₁
  have hC₁_pos : 0 < C₁ := by linarith
  refine ⟨C_clip₀, hC_clip₀, c_small / C₁, div_pos hc_small hC₁_pos, K_step, hK_pos,
    fun C_clip hC_clip {d T} P₀ _ {s ε ε_score t} hd hT ht₁ ht₂ hStep4 hSmall hMom hScore ↦ ?_⟩
  have hC₁_small : C₁ * (d : ℝ) * Real.log T ^ 2 / T ≤ c_small := by
    calc C₁ * (d : ℝ) * Real.log T ^ 2 / T = C₁ * ((d : ℝ) * Real.log T ^ 2 / T) := by ring
      _ ≤ C₁ * (c_small / C₁) := mul_le_mul_of_nonneg_left hSmall hC₁_pos.le
      _ = c_small := mul_div_cancel₀ _ hC₁_pos.ne'
  exact (hstep C_clip hC_clip P₀ hd hT ht₁ ht₂ hStep4 hMom hScore).1 hC₁_small

end MainConvergence

end

end Papers.arxiv_2410_23285
