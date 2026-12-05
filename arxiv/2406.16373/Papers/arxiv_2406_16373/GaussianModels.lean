module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Estimation of bid
   and ask pricing for European option under mixed fractional Brownian motion environment with
   superimposed jumps", arXiv:2406.16373v1, https://arxiv.org/abs/2406.16373. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Finance.BlackScholes.Basic

/-!
# Geometric Brownian Motion, Fractional Brownian Motion, and Yu–Yan (2008) Pricing

This module formalizes the continuous Gaussian-driven models from Section 2b of
B. L. S. Prakasa Rao's paper *Estimation of bid and ask pricing for European option under mixed
fractional Brownian motion environment with superimposed jumps* (`arXiv:2406.16373v1`):

1. **Geometric Brownian motion and fractional Brownian motion**: `IsGeometricBrownianMotion`, its
   marginal log-normal law and expectation `E[S(t)] = S(0) * exp (μ t + (1 / 2) σ ^ 2 t)`, its
   realization as an exponential of standard Brownian motion, negative witnesses, and the
   fractional Brownian motion covariance formula and `H = 1 / 2` reduction to Brownian motion.
2. **Geometric mixed fractional Brownian motion and Yu–Yan (2008) call price**: `geomMixedFBM`,
   Gaussian law of the linear exponent `g(t) + σ W_t^H + ε W_t`, log-normal marginals and
   moments, and the Yu–Yan European call option formula `yuYanCallPrice` proved equal to the
   discounted risk-neutral expectation `e^{-r t} E[(S(t) - K)_+]`.

## Main declarations

* `Papers.«arxiv-2406.16373».IsGeometricBrownianMotion`,
  `Papers.«arxiv-2406.16373».IsGeometricBrownianMotion.integral_eval`,
  `Papers.«arxiv-2406.16373».isGeometricBrownianMotion_exp_brownian`.
* `Papers.«arxiv-2406.16373».fbm_covariance_eq`,
  `Papers.«arxiv-2406.16373».fbm_half_iff_isBrownianReal`.
* `Papers.«arxiv-2406.16373».geomMixedFBM`,
  `Papers.«arxiv-2406.16373».hasLaw_mixedFBM_linear`,
  `Papers.«arxiv-2406.16373».integral_geomMixedFBM`,
  `Papers.«arxiv-2406.16373».yuYanD1`, `Papers.«arxiv-2406.16373».yuYanD2`,
  `Papers.«arxiv-2406.16373».yuYanCallPrice`,
  `Papers.«arxiv-2406.16373».yuYanCallPrice_eq_discounted_call_integral`.

## Source correspondence

* Section 2b (`arXiv:2406.16373v1`, lines 252–270): `IsGeometricBrownianMotion`,
  `IsGeometricBrownianMotion.integral_eval`, `isGeometricBrownianMotion_exp_brownian`,
  `fbm_covariance_eq`, `fbm_half_iff_isBrownianReal`, `geomMixedFBM`,
  `hasLaw_mixedFBM_linear`, `integral_geomMixedFBM`, `yuYanD1`, `yuYanD2`, `yuYanCallPrice`,
  `yuYanCallPrice_eq_discounted_call_integral`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_16373

private lemma memLp_id_logNormalMeasure (m : ℝ) (v : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (id : ℝ → ℝ) p (logNormalMeasure m v) := by
  by_cases hp0 : p = 0
  · rw [hp0]
    exact memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  · rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp aestronglyMeasurable_id]
    have hint : Integrable (fun x : ℝ ↦ |x| ^ p.toReal) (logNormalMeasure m v) := by
      refine (integrable_rpow_logNormalMeasure m v p.toReal).congr ?_
      filter_upwards [ae_pos_logNormalMeasure m v] with x hx
      rw [abs_of_pos hx]
    have heq : (fun x : ℝ ↦ ‖id x‖ₑ ^ p.toReal) =ᵐ[logNormalMeasure m v]
        fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p.toReal) := by
      filter_upwards [ae_pos_logNormalMeasure m v] with x _
      rw [id_eq, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) ENNReal.toReal_nonneg]
    rw [lintegral_congr_ae heq,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top

/-! ### Geometric Brownian motion and fractional Brownian motion -/

section GeometricAndFractionalBrownian

/-- A positive real-valued stochastic process `S : ℝ≥0 → Ω → ℝ` is a **geometric Brownian
motion** with drift parameter `μ` and volatility parameter `σ` under `P` if for all `y, t ≥ 0`,
the ratio `S (t + y) / S y` is independent of the past values `(S u : u ≤ y)` and
`log (S (t + y) / S y)` has the Gaussian law `N(μ t, σ² t)`. -/
structure IsGeometricBrownianMotion {Ω : Type*} [MeasurableSpace Ω]
    (μ σ : ℝ) (S : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Every value `S t ω` is strictly positive. -/
  pos : ∀ t ω, 0 < S t ω
  /-- Future ratios `S (t + y) / S y` are independent of the price path up to time `y`. -/
  indep_ratio : ∀ y t : ℝ≥0,
    IndepFun (fun ω ↦ S (t + y) ω / S y ω) (fun ω (u : Set.Iic y) ↦ S u.1 ω) P
  /-- Log-ratios `log (S (t + y) / S y)` have law `N(μ t, σ² t)`. -/
  hasLaw_log_ratio : ∀ y t : ℝ≥0,
    HasLaw (fun ω ↦ Real.log (S (t + y) ω / S y ω))
      (gaussianReal (μ * (t : ℝ)) ((σ ^ 2 * (t : ℝ)).toNNReal)) P

/-- Unfolding characterization of `IsGeometricBrownianMotion`. -/
theorem isGeometricBrownianMotion_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ σ : ℝ) (S : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsGeometricBrownianMotion μ σ S P ↔
      (∀ t ω, 0 < S t ω) ∧
      (∀ y t : ℝ≥0,
        IndepFun (fun ω ↦ S (t + y) ω / S y ω) (fun ω (u : Set.Iic y) ↦ S u.1 ω) P) ∧
      (∀ y t : ℝ≥0,
        HasLaw (fun ω ↦ Real.log (S (t + y) ω / S y ω))
          (gaussianReal (μ * (t : ℝ)) ((σ ^ 2 * (t : ℝ)).toNNReal)) P) :=
  ⟨fun h ↦ ⟨h.pos, h.indep_ratio, h.hasLaw_log_ratio⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsGeometricBrownianMotion

variable {Ω : Type*} [MeasurableSpace Ω] {μ σ : ℝ} {S : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a geometric Brownian motion is a probability measure. -/
theorem isProbabilityMeasure (hS : IsGeometricBrownianMotion μ σ S P) :
    IsProbabilityMeasure P :=
  (hS.hasLaw_log_ratio 0 0).isProbabilityMeasure

/-- With deterministic initial price `S 0 = s₀`, the marginal `S t` has the log-normal law
with log-mean `log s₀ + μ t` and log-variance `σ² t`. -/
theorem hasLaw_eval (hS : IsGeometricBrownianMotion μ σ S P) {s₀ : ℝ}
    (h0 : ∀ ω, S 0 ω = s₀) (t : ℝ≥0) :
    HasLaw (S t)
      (logNormalMeasure (Real.log s₀ + μ * (t : ℝ)) ((σ ^ 2 * (t : ℝ)).toNNReal)) P := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hs₀ : 0 < s₀ := h0 ω₀ ▸ hS.pos 0 ω₀
  have hlog := hS.hasLaw_log_ratio 0 t
  have hshift := gaussianReal_const_add hlog (Real.log s₀)
  have heq : (fun ω ↦ Real.exp (Real.log s₀ + Real.log (S (t + 0) ω / S 0 ω))) = S t := by
    ext ω
    rw [add_zero, h0 ω, Real.exp_add, Real.exp_log hs₀,
      Real.exp_log (div_pos (hS.pos t ω) hs₀), mul_div_cancel₀ _ hs₀.ne']
  have hexp :
      HasLaw (fun ω ↦ Real.exp (Real.log s₀ + Real.log (S (t + 0) ω / S 0 ω)))
        (logNormalMeasure (Real.log s₀ + μ * (t : ℝ)) ((σ ^ 2 * (t : ℝ)).toNNReal)) P := by
    rw [logNormalMeasure_map_exp, add_comm (Real.log s₀) (μ * (t : ℝ))]
    exact (hasLaw_map measurable_exp.aemeasurable).fun_comp hshift
  simpa only [heq] using hexp

/-- With deterministic initial price `S 0 = s₀`, every marginal `S t` belongs to `L^p(P)` for
every finite `p ≠ ∞`. -/
theorem memLp_eval (hS : IsGeometricBrownianMotion μ σ S P) {s₀ : ℝ}
    (h0 : ∀ ω, S 0 ω = s₀) (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (S t) p P :=
  (hS.hasLaw_eval h0 t).memLp (memLp_id_logNormalMeasure _ _ hp)

/-- With deterministic initial price `S 0 = s₀`, every marginal `S t` is integrable under `P`. -/
theorem integrable_eval (hS : IsGeometricBrownianMotion μ σ S P) {s₀ : ℝ}
    (h0 : ∀ ω, S 0 ω = s₀) (t : ℝ≥0) : Integrable (S t) P := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  exact (hS.memLp_eval h0 t ENNReal.one_ne_top).integrable le_rfl

/-- **Expectation of a geometric Brownian motion**: given deterministic initial price `S 0 = s₀`,
`∫ ω, S t ω ∂P = s₀ * exp (μ t + (1 / 2) σ² t)`. -/
theorem integral_eval (hS : IsGeometricBrownianMotion μ σ S P) {s₀ : ℝ}
    (h0 : ∀ ω, S 0 ω = s₀) (t : ℝ≥0) :
    ∫ ω, S t ω ∂P = s₀ * Real.exp (μ * (t : ℝ) + (1 / 2) * σ ^ 2 * (t : ℝ)) := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hs₀ : 0 < s₀ := h0 ω₀ ▸ hS.pos 0 ω₀
  rw [(hS.hasLaw_eval h0 t).integral_eq, integral_id_logNormalMeasure,
    Real.coe_toNNReal _ (by positivity), add_assoc, Real.exp_add, Real.exp_log hs₀]
  congr 2
  ring

/-- **Variance of a geometric Brownian motion**: given deterministic initial price `S 0 = s₀`,
`Var[S t; P] = s₀² (exp (σ² t) - 1) exp (2 μ t + σ² t)`. -/
theorem variance_eval (hS : IsGeometricBrownianMotion μ σ S P) {s₀ : ℝ}
    (h0 : ∀ ω, S 0 ω = s₀) (t : ℝ≥0) :
    Var[S t; P] =
      s₀ ^ 2 * (Real.exp (σ ^ 2 * (t : ℝ)) - 1) *
        Real.exp (2 * μ * (t : ℝ) + σ ^ 2 * (t : ℝ)) := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hs₀ : 0 < s₀ := h0 ω₀ ▸ hS.pos 0 ω₀
  rw [(hS.hasLaw_eval h0 t).variance_eq, variance_id_logNormalMeasure,
    Real.coe_toNNReal _ (by positivity)]
  have h2log : 2 * Real.log s₀ = Real.log (s₀ ^ 2) := by
    rw [Real.log_pow]; norm_num
  have hexp :
      Real.exp (2 * (Real.log s₀ + μ * (t : ℝ)) + σ ^ 2 * (t : ℝ)) =
        s₀ ^ 2 * Real.exp (2 * μ * (t : ℝ) + σ ^ 2 * (t : ℝ)) := by
    rw [show 2 * (Real.log s₀ + μ * (t : ℝ)) + σ ^ 2 * (t : ℝ) =
        2 * Real.log s₀ + (2 * μ * (t : ℝ) + σ ^ 2 * (t : ℝ)) by ring,
      Real.exp_add, h2log, Real.exp_log (sq_pos_of_pos hs₀)]
  rw [hexp]
  ring

end IsGeometricBrownianMotion

/-- Any exponential process `t ↦ s₀ * exp (μ t + σ W t)` built from a pre-Brownian motion `W`
and positive initial spot `s₀ > 0` is a geometric Brownian motion with drift `μ` and volatility
`σ`. -/
theorem isGeometricBrownianMotion_exp_preBrownian {Ω : Type*} [MeasurableSpace Ω]
    {μ σ s₀ : ℝ} (hs₀ : 0 < s₀) {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsPreBrownianReal W P) :
    IsGeometricBrownianMotion μ σ (fun t ω ↦ s₀ * Real.exp (μ * (t : ℝ) + σ * W t ω)) P where
  pos _ _ := mul_pos hs₀ (Real.exp_pos _)
  indep_ratio y t := by
    have hshift := hW.indepFun_shift y
    have hφ : Measurable fun f : ℝ≥0 → ℝ ↦ Real.exp (μ * (t : ℝ) + σ * f t) :=
      (measurable_const.add (measurable_const.mul (measurable_pi_apply t))).exp
    have hψ : Measurable fun g : Set.Iic y → ℝ ↦
        fun u : Set.Iic y ↦ s₀ * Real.exp (μ * (u.1 : ℝ) + σ * g u) :=
      measurable_pi_iff.mpr fun u ↦
        (measurable_const.add (measurable_const.mul (measurable_pi_apply u))).exp.const_mul s₀
    have hcomp := hshift.comp hφ hψ
    refine hcomp.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    dsimp only [Function.comp_apply]
    rw [mul_div_mul_left _ _ hs₀.ne', ← Real.exp_sub, add_comm t y]
    congr 1
    simp only [NNReal.coe_add]
    ring
  hasLaw_log_ratio y t := by
    have hsub := hW.hasLaw_sub (t + y) y
    have hdist : nndist ((t + y : ℝ≥0) : ℝ) (y : ℝ) = t := by
      apply NNReal.coe_injective
      simp [Real.nndist_eq]
    have hsub' : HasLaw (W (t + y) - W y) (gaussianReal 0 t) P := by
      convert hsub
      exact hdist.symm
    have haff := gaussianReal_const_add (gaussianReal_const_mul hsub' σ) (μ * (t : ℝ))
    have hvar : NNReal.mk (σ ^ 2) (sq_nonneg σ) * t = (σ ^ 2 * (t : ℝ)).toNNReal := by
      apply NNReal.coe_injective
      have hnonneg : 0 ≤ σ ^ 2 * (t : ℝ) := by positivity
      simp [Real.coe_toNNReal _ hnonneg]
    rw [mul_zero, zero_add, hvar] at haff
    refine haff.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [mul_div_mul_left _ _ hs₀.ne', ← Real.exp_sub, Real.log_exp]
    simp only [NNReal.coe_add, Pi.sub_apply]
    ring

/-- Any exponential process `t ↦ s₀ * exp (μ t + σ W t)` built from a Brownian motion `W` and
positive initial spot `s₀ > 0` is a geometric Brownian motion with drift `μ` and volatility `σ`. -/
theorem isGeometricBrownianMotion_exp_brownian {Ω : Type*} [MeasurableSpace Ω]
    {μ σ s₀ : ℝ} (hs₀ : 0 < s₀) {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianReal W P) :
    IsGeometricBrownianMotion μ σ (fun t ω ↦ s₀ * Real.exp (μ * (t : ℝ) + σ * W t ω)) P :=
  isGeometricBrownianMotion_exp_preBrownian hs₀ hW.toIsPreBrownianReal

/-- Sample paths of `t ↦ s₀ * exp (μ t + σ W t)` are `P`-almost surely continuous when `W` is a
Brownian motion. -/
theorem ae_continuous_exp_brownian {Ω : Type*} [MeasurableSpace Ω]
    (s₀ μ σ : ℝ) {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ s₀ * Real.exp (μ * (t : ℝ) + σ * W t ω) := by
  filter_upwards [hW.cont] with ω hω
  exact continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hω)))

/-- Non-tautology witness: the identically zero process is never a geometric Brownian motion. -/
theorem not_isGeometricBrownianMotion_const_zero {Ω : Type*} [MeasurableSpace Ω]
    [Nonempty Ω] (μ σ : ℝ) (P : Measure Ω) :
    ¬ IsGeometricBrownianMotion μ σ (fun _ _ ↦ (0 : ℝ)) P := fun hS ↦
  lt_irrefl (0 : ℝ) (hS.pos 0 (Classical.arbitrary Ω))

/-- Non-tautology witness: the constant process `1` is not a geometric Brownian motion whenever
`(μ, σ) ≠ (0, 0)`. -/
theorem not_isGeometricBrownianMotion_const_one_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ σ : ℝ} (hμσ : (μ, σ) ≠ (0, 0)) (P : Measure Ω) :
    ¬ IsGeometricBrownianMotion μ σ (fun _ _ ↦ (1 : ℝ)) P := fun hS ↦ by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  have hlaw := hS.hasLaw_log_ratio 0 1
  simp only [div_one, Real.log_one, NNReal.coe_one, mul_one] at hlaw
  have hdirac : (P.map fun _ : Ω ↦ (0 : ℝ)) = gaussianReal 0 0 := by
    rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
  have heq : gaussianReal μ (σ ^ 2).toNNReal = gaussianReal 0 0 :=
    hlaw.map_eq.symm.trans hdirac
  rcases gaussianReal_ext_iff.mp heq with ⟨rfl, hv⟩
  have hσ2 : σ ^ 2 = 0 := by
    have hcoe := congrArg NNReal.toReal hv
    simpa [Real.coe_toNNReal _ (sq_nonneg σ)] using hcoe
  exact hμσ (Prod.ext rfl (sq_eq_zero_iff.mp hσ2))

/-- **Fractional Brownian motion covariance formula**: for a fractional Brownian motion `B` with
Hurst exponent `H`, `cov[B t, B s; P] = (1 / 2) * (t ^ (2 H) + s ^ (2 H) - |t - s| ^ (2 H))`. -/
theorem fbm_covariance_eq {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P) (t s : ℝ≥0) :
    cov[B t, B s; P] =
      (1 / 2 : ℝ) *
        ((t : ℝ) ^ (2 * H) + (s : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) := by
  rw [hB.covariance_eval t s, fbmCov_apply, abs_sub_comm]

/-- **Reduction to Brownian motion at `H = 1 / 2`**: a fractional Brownian motion with Hurst
parameter `1 / 2` is equivalent to a standard Brownian motion `IsBrownianReal`. -/
theorem fbm_half_iff_isBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsFractionalBrownianMotion (1 / 2) B P ↔ IsBrownianReal B P :=
  isBrownianReal_iff_isFractionalBrownianMotion_half.symm

/-- Canonical existence of an everywhere-continuous fractional Brownian motion on `ℝ≥0 → ℝ` for
every Hurst exponent `0 < H ≤ 1`. -/
theorem exists_continuous_fbm {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion H B P ∧ (∀ ω, Continuous (B · ω)) := by
  obtain ⟨P, hP, B, hB, hcont, _, _⟩ := exists_continuous_isFractionalBrownianMotion hH0 hH1
  exact ⟨P, hP, B, hB, hcont⟩

end GeometricAndFractionalBrownian

/-! ### Geometric mixed fractional Brownian motion and Yu–Yan (2008) call price -/

section MixedFBMAndYuYan

/-- The **geometric mixed fractional Brownian motion** with initial price `s₀`, deterministic
exponent drift function `g`, fractional Brownian volatility `σ` (driving `W_H`), and Brownian
volatility `ε` (driving `W`): `s₀ * exp (g t + σ * W_H t ω + ε * W t ω)`. -/
def geomMixedFBM {Ω : Type*} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    (W_H W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  s₀ * Real.exp (g t + σ * W_H t ω + ε * W t ω)

/-- Defining equation for `geomMixedFBM`. -/
theorem geomMixedFBM_def {Ω : Type*} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    (W_H W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    geomMixedFBM s₀ g σ ε W_H W t ω = s₀ * Real.exp (g t + σ * W_H t ω + ε * W t ω) :=
  geomMixedFBM.eq_def s₀ g σ ε W_H W t ω

/-- Pointwise evaluation formula for `geomMixedFBM`. -/
@[simp, grind =]
theorem geomMixedFBM_apply {Ω : Type*} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    (W_H W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    geomMixedFBM s₀ g σ ε W_H W t ω = s₀ * Real.exp (g t + σ * W_H t ω + ε * W t ω) :=
  geomMixedFBM.eq_def s₀ g σ ε W_H W t ω

/-- Whenever `0 < s₀`, `geomMixedFBM` takes strictly positive values everywhere. -/
theorem geomMixedFBM_pos {Ω : Type*} {s₀ : ℝ} (hs₀ : 0 < s₀) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    (W_H W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < geomMixedFBM s₀ g σ ε W_H W t ω := by
  rw [geomMixedFBM_apply]
  exact mul_pos hs₀ (Real.exp_pos _)

/-- When `g` is continuous, `W_H` is a fractional Brownian motion, and `W` is a Brownian motion,
the sample paths of `geomMixedFBM` are `P`-almost surely continuous. -/
theorem ae_continuous_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} {s₀ σ ε : ℝ} {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ geomMixedFBM s₀ g σ ε W_H W t ω := by
  filter_upwards [hWH.ae_continuous, hW.cont] with ω h1 h2
  simp_rw [geomMixedFBM_apply]
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  exact (hg.add (continuous_const.mul h1)).add (continuous_const.mul h2)

/-- Almost-everywhere measurability of `geomMixedFBM` at a fixed time `t`. -/
theorem aemeasurable_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ) {W_H W : ℝ≥0 → Ω → ℝ}
    (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P) (t : ℝ≥0) :
    AEMeasurable (geomMixedFBM s₀ g σ ε W_H W t) P := by
  have heq : geomMixedFBM s₀ g σ ε W_H W t =
      fun ω ↦ s₀ * Real.exp (g t + σ * W_H t ω + ε * W t ω) :=
    funext fun ω ↦ geomMixedFBM_apply s₀ g σ ε W_H W t ω
  rw [heq]
  have h1 : AEMeasurable (W_H t) P := hWH.aemeasurable t
  have h2 : AEMeasurable (W t) P := hW.aemeasurable t
  exact (((h1.const_mul σ).const_add (g t)).add (h2.const_mul ε)).exp.const_mul s₀

/-- **Gaussian law of the mixed-fBM exponent**: for an independent pair `(W_H t, W t)` with
`W_H` fractional Brownian (`0 < H`) and `W` Brownian, `g t + σ W_H t + ε W t` has law
`N(g t, σ² t^{2 H} + ε² t)`. -/
theorem hasLaw_mixedFBM_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (g : ℝ≥0 → ℝ) (σ ε : ℝ) {W_H W : ℝ≥0 → Ω → ℝ}
    (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) :
    HasLaw (fun ω ↦ g t + σ * W_H t ω + ε * W t ω)
      (gaussianReal (g t) ((σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal)) P := by
  have hlaw1 : HasLaw (fun ω ↦ σ * W_H t ω)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * ((t : ℝ) ^ (2 * H)).toNNReal)) P := by
    simpa only [mul_zero] using gaussianReal_const_mul (hWH.hasLaw_eval hH.ne' t) σ
  have hlaw2 : HasLaw (fun ω ↦ ε * W t ω)
      (gaussianReal 0 (NNReal.mk (ε ^ 2) (sq_nonneg ε) * t)) P := by
    simpa only [mul_zero] using gaussianReal_const_mul (hW.hasLaw_eval t) ε
  have hindep_mul : IndepFun (fun ω ↦ σ * W_H t ω) (fun ω ↦ ε * W t ω) P :=
    hindep.comp (measurable_const_mul σ) (measurable_const_mul ε)
  have hsum := hindep_mul.hasLaw_add hlaw1 hlaw2
  rw [gaussianReal_conv_gaussianReal] at hsum
  have hshift := gaussianReal_const_add hsum (g t)
  have hvar :
      NNReal.mk (σ ^ 2) (sq_nonneg σ) * ((t : ℝ) ^ (2 * H)).toNNReal +
        NNReal.mk (ε ^ 2) (sq_nonneg ε) * t =
      (σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal := by
    apply NNReal.coe_injective
    have hnonneg : 0 ≤ σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ) := by positivity
    simp [Real.coe_toNNReal _ (Real.rpow_nonneg t.coe_nonneg _), Real.coe_toNNReal _ hnonneg]
  rw [add_zero, zero_add, hvar] at hshift
  refine hshift.congr (ae_of_all _ fun ω ↦ ?_)
  simp [add_assoc]

/-- Corollary of `hasLaw_mixedFBM_linear` under process-level independence of `W_H` and `W`. -/
theorem hasLaw_mixedFBM_linear_of_indepFun_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : ℝ} (hH : 0 < H) (g : ℝ≥0 → ℝ) (σ ε : ℝ) {W_H W : ℝ≥0 → Ω → ℝ}
    (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    (hindep : IndepFun (fun ω u ↦ W_H u ω) (fun ω u ↦ W u ω) P) (t : ℝ≥0) :
    HasLaw (fun ω ↦ g t + σ * W_H t ω + ε * W t ω)
      (gaussianReal (g t) ((σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal)) P :=
  hasLaw_mixedFBM_linear hH g σ ε hWH hW
    (hindep.comp (measurable_pi_apply t) (measurable_pi_apply t))

/-- For `0 < s₀`, the log-return `log (geomMixedFBM s₀ g σ ε W_H W t / s₀)` has law
`N(g t, σ² t^{2 H} + ε² t)`. -/
theorem hasLaw_log_div_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) :
    HasLaw (fun ω ↦ Real.log (geomMixedFBM s₀ g σ ε W_H W t ω / s₀))
      (gaussianReal (g t) ((σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal)) P := by
  refine (hasLaw_mixedFBM_linear hH g σ ε hWH hW hindep).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [geomMixedFBM_apply, mul_div_cancel_left₀ _ hs₀.ne', Real.log_exp]

/-- For `0 < s₀`, `geomMixedFBM s₀ g σ ε W_H W t` has the log-normal law with log-mean
`log s₀ + g t` and log-variance `σ² t^{2 H} + ε² t`. -/
theorem hasLaw_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) :
    HasLaw (geomMixedFBM s₀ g σ ε W_H W t)
      (logNormalMeasure (Real.log s₀ + g t)
        ((σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal)) P := by
  have hlin := gaussianReal_const_add (hasLaw_mixedFBM_linear hH g σ ε hWH hW hindep)
    (Real.log s₀)
  have hexp :
      HasLaw (fun ω ↦ Real.exp (Real.log s₀ + (g t + σ * W_H t ω + ε * W t ω)))
        (logNormalMeasure (Real.log s₀ + g t)
          ((σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal)) P := by
    rw [logNormalMeasure_map_exp, add_comm (Real.log s₀) (g t)]
    exact (hasLaw_map measurable_exp.aemeasurable).fun_comp hlin
  refine hexp.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [geomMixedFBM_apply]
  conv_rhs => rw [Real.exp_add, Real.exp_log hs₀]

private theorem hasLaw_exp_mixedFBM_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (g : ℝ≥0 → ℝ) (σ ε : ℝ) {W_H W : ℝ≥0 → Ω → ℝ}
    (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) :
    HasLaw (fun ω ↦ Real.exp (g t + σ * W_H t ω + ε * W t ω))
      (logNormalMeasure (g t) ((σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)).toNNReal)) P := by
  rw [logNormalMeasure_map_exp]
  exact (hasLaw_map measurable_exp.aemeasurable).fun_comp
    (hasLaw_mixedFBM_linear hH g σ ε hWH hW hindep)

/-- For every finite `p ≠ ∞`, `geomMixedFBM s₀ g σ ε W_H W t` belongs to `L^p(P)`. -/
theorem memLp_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (geomMixedFBM s₀ g σ ε W_H W t) p P := by
  have hexp : MemLp (fun ω ↦ Real.exp (g t + σ * W_H t ω + ε * W t ω)) p P :=
    (hasLaw_exp_mixedFBM_linear hH g σ ε hWH hW hindep).memLp (memLp_id_logNormalMeasure _ _ hp)
  have heq : geomMixedFBM s₀ g σ ε W_H W t =
      fun ω ↦ s₀ * Real.exp (g t + σ * W_H t ω + ε * W t ω) :=
    funext fun ω ↦ geomMixedFBM_apply s₀ g σ ε W_H W t ω
  rw [heq]
  exact hexp.const_mul s₀

/-- `geomMixedFBM s₀ g σ ε W_H W t` belongs to `L^2(P)`. -/
theorem memLp_two_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) :
    MemLp (geomMixedFBM s₀ g σ ε W_H W t) 2 P :=
  memLp_geomMixedFBM hH s₀ g σ ε hWH hW hindep ENNReal.ofNat_ne_top

/-- `geomMixedFBM s₀ g σ ε W_H W t` is integrable under `P`. -/
theorem integrable_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) :
    Integrable (geomMixedFBM s₀ g σ ε W_H W t) P := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  exact (memLp_geomMixedFBM hH s₀ g σ ε hWH hW hindep ENNReal.one_ne_top).integrable le_rfl

/-- **Expectation of geometric mixed fractional Brownian motion**:
`∫ ω, geomMixedFBM s₀ g σ ε W_H W t ω ∂P = s₀ * exp (g t + (1 / 2) σ² t^{2 H} + (1 / 2) ε² t)`. -/
theorem integral_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) :
    ∫ ω, geomMixedFBM s₀ g σ ε W_H W t ω ∂P =
      s₀ * Real.exp (g t + (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) + (1 / 2) * ε ^ 2 * (t : ℝ)) := by
  have hlaw := hasLaw_exp_mixedFBM_linear hH g σ ε hWH hW hindep
  simp only [geomMixedFBM_apply, integral_const_mul]
  rw [hlaw.integral_eq, integral_id_logNormalMeasure, Real.coe_toNNReal _ (by positivity)]
  congr 2
  ring

/-- **Second raw moment of geometric mixed fractional Brownian motion**:
`∫ ω, (geomMixedFBM s₀ g σ ε W_H W t ω) ^ 2 ∂P =`
`s₀² * exp (2 g t + 2 σ² t^{2 H} + 2 ε² t)`. -/
theorem integral_sq_geomMixedFBM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (s₀ : ℝ) (g : ℝ≥0 → ℝ) (σ ε : ℝ)
    {W_H W : ℝ≥0 → Ω → ℝ} (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    {t : ℝ≥0} (hindep : IndepFun (W_H t) (W t) P) :
    ∫ ω, (geomMixedFBM s₀ g σ ε W_H W t ω) ^ 2 ∂P =
      s₀ ^ 2 * Real.exp (2 * g t + 2 * σ ^ 2 * (t : ℝ) ^ (2 * H) + 2 * ε ^ 2 * (t : ℝ)) := by
  have hlaw := hasLaw_exp_mixedFBM_linear hH g σ ε hWH hW hindep
  have hsq :
      (fun ω ↦ (geomMixedFBM s₀ g σ ε W_H W t ω) ^ 2) =
        fun ω ↦ s₀ ^ 2 * ((fun x : ℝ ↦ x ^ 2) ∘
          fun ω ↦ Real.exp (g t + σ * W_H t ω + ε * W t ω)) ω := by
    ext ω; simp [geomMixedFBM_apply, mul_pow]
  rw [hsq, integral_const_mul,
    hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
    integral_sq_logNormalMeasure, Real.coe_toNNReal _ (by positivity)]
  congr 2
  ring

/-- The Yu–Yan (2008) standardized call parameter `d₁` for geometric mixed fBM. -/
def yuYanD1 (s K r σ ε H : ℝ) (t : ℝ≥0) : ℝ :=
  (Real.log (s / K) + r * (t : ℝ) + (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) +
      (1 / 2) * ε ^ 2 * (t : ℝ)) /
    √(σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ))

/-- Defining equation for `yuYanD1`. -/
theorem yuYanD1_def (s K r σ ε H : ℝ) (t : ℝ≥0) :
    yuYanD1 s K r σ ε H t =
      (Real.log (s / K) + r * (t : ℝ) + (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) +
          (1 / 2) * ε ^ 2 * (t : ℝ)) /
        √(σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)) :=
  yuYanD1.eq_def s K r σ ε H t

/-- Evaluation formula for `yuYanD1`. -/
@[simp, grind =]
theorem yuYanD1_apply (s K r σ ε H : ℝ) (t : ℝ≥0) :
    yuYanD1 s K r σ ε H t =
      (Real.log (s / K) + r * (t : ℝ) + (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) +
          (1 / 2) * ε ^ 2 * (t : ℝ)) /
        √(σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)) :=
  yuYanD1.eq_def s K r σ ε H t

/-- The Yu–Yan (2008) standardized call parameter `d₂` for geometric mixed fBM. -/
def yuYanD2 (s K r σ ε H : ℝ) (t : ℝ≥0) : ℝ :=
  (Real.log (s / K) + r * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) -
      (1 / 2) * ε ^ 2 * (t : ℝ)) /
    √(σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ))

/-- Defining equation for `yuYanD2`. -/
theorem yuYanD2_def (s K r σ ε H : ℝ) (t : ℝ≥0) :
    yuYanD2 s K r σ ε H t =
      (Real.log (s / K) + r * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) -
          (1 / 2) * ε ^ 2 * (t : ℝ)) /
        √(σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)) :=
  yuYanD2.eq_def s K r σ ε H t

/-- Evaluation formula for `yuYanD2`. -/
@[simp, grind =]
theorem yuYanD2_apply (s K r σ ε H : ℝ) (t : ℝ≥0) :
    yuYanD2 s K r σ ε H t =
      (Real.log (s / K) + r * (t : ℝ) - (1 / 2) * σ ^ 2 * (t : ℝ) ^ (2 * H) -
          (1 / 2) * ε ^ 2 * (t : ℝ)) /
        √(σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)) :=
  yuYanD2.eq_def s K r σ ε H t

/-- The closed-form Yu–Yan (2008) European call option price under geometric mixed fractional
Brownian motion: `s Φ(d₁) - K e^{-r t} Φ(d₂)`. -/
def yuYanCallPrice (s K r σ ε H : ℝ) (t : ℝ≥0) : ℝ :=
  s * cdf (gaussianReal 0 1) (yuYanD1 s K r σ ε H t) -
    K * Real.exp (-r * (t : ℝ)) * cdf (gaussianReal 0 1) (yuYanD2 s K r σ ε H t)

/-- Defining equation for `yuYanCallPrice`. -/
theorem yuYanCallPrice_def (s K r σ ε H : ℝ) (t : ℝ≥0) :
    yuYanCallPrice s K r σ ε H t =
      s * cdf (gaussianReal 0 1) (yuYanD1 s K r σ ε H t) -
        K * Real.exp (-r * (t : ℝ)) * cdf (gaussianReal 0 1) (yuYanD2 s K r σ ε H t) :=
  yuYanCallPrice.eq_def s K r σ ε H t

/-- Evaluation formula for `yuYanCallPrice`. -/
@[simp, grind =]
theorem yuYanCallPrice_apply (s K r σ ε H : ℝ) (t : ℝ≥0) :
    yuYanCallPrice s K r σ ε H t =
      s * cdf (gaussianReal 0 1) (yuYanD1 s K r σ ε H t) -
        K * Real.exp (-r * (t : ℝ)) * cdf (gaussianReal 0 1) (yuYanD2 s K r σ ε H t) :=
  yuYanCallPrice.eq_def s K r σ ε H t

/-- Positivity of the effective mixed-fBM variance `σ² t^{2H} + ε² t` when `0 < t` and
`(σ, ε) ≠ (0, 0)`. -/
lemma mixed_eff_var_pos {σ ε H : ℝ} {t : ℝ≥0} (ht : 0 < t) (hσε : (σ, ε) ≠ (0, 0)) :
    0 < σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hpow_pos : (0 : ℝ) < (t : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos ht_pos _
  by_cases hσ : σ = 0
  · have hε : ε ≠ 0 := fun hε ↦ hσε (Prod.ext hσ hε)
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (sq_pos_of_ne_zero hε) ht_pos)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hσ) hpow_pos) (by positivity)

/-- **Yu–Yan (2008) European call formula**: under the risk-neutral drift
`g u = r u - (1 / 2) σ² u^{2 H} - (1 / 2) ε² u`, the discounted expectation
`e^{-r t} E[(S(t) - K)_+]` equals `yuYanCallPrice s K r σ ε H t`. -/
theorem yuYanCallPrice_eq_discounted_call_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s K r σ ε H : ℝ} {t : ℝ≥0} (hs : 0 < s) (hK : 0 < K) (ht : 0 < t)
    (hσε : (σ, ε) ≠ (0, 0)) (hH : 0 < H) {W_H W : ℝ≥0 → Ω → ℝ}
    (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    (hindep : IndepFun (W_H t) (W t) P) :
    let g : ℝ≥0 → ℝ := fun u ↦
      r * (u : ℝ) - (1 / 2) * σ ^ 2 * (u : ℝ) ^ (2 * H) - (1 / 2) * ε ^ 2 * (u : ℝ)
    Real.exp (-r * (t : ℝ)) * ∫ ω, max (geomMixedFBM s g σ ε W_H W t ω - K) 0 ∂P =
      yuYanCallPrice s K r σ ε H t := by
  intro g
  set v : ℝ := σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)
  have hv_pos : 0 < v := mixed_eff_var_pos ht hσε
  set σeff : ℝ := √v
  have hσeff_pos : 0 < σeff := Real.sqrt_pos.mpr hv_pos
  have hσeff_sq : σeff ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hlin := hasLaw_mixedFBM_linear hH g σ ε hWH hW hindep
  have hmap :
      (gaussianReal 0 1).map (fun z : ℝ ↦ g t + σeff * z) =
        gaussianReal (g t) v.toNNReal := by
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
    congr 1
    apply NNReal.coe_injective
    simp [hσeff_sq, Real.coe_toNNReal _ hv_pos.le]
  have hint_eq :
      ∫ ω, max (geomMixedFBM s g σ ε W_H W t ω - K) 0 ∂P =
        ∫ z, (TauCeti.BlackScholes.terminalSpot s (r * (t : ℝ)) σeff 1 z - K)⁺
          ∂gaussianReal 0 1 := by
    have hcomp1 :
        ∫ ω, max (geomMixedFBM s g σ ε W_H W t ω - K) 0 ∂P =
          ∫ x, max (s * Real.exp x - K) 0 ∂gaussianReal (g t) v.toNNReal := by
      have hsub : (fun ω ↦ max (geomMixedFBM s g σ ε W_H W t ω - K) 0) =
          (fun x : ℝ ↦ max (s * Real.exp x - K) 0) ∘
            (fun ω ↦ g t + σ * W_H t ω + ε * W t ω) := by
        ext ω; simp [geomMixedFBM_apply]
      rw [hsub, hlin.integral_comp (by fun_prop)]
    rw [hcomp1, ← hmap, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [TauCeti.BlackScholes.terminalSpot_def, Real.sqrt_one, mul_one, mul_one, posPart_def]
    congr 4
    dsimp only [g]
    linear_combination (1 / 2 : ℝ) * hσeff_sq
  have hRN := TauCeti.BlackScholes.riskNeutralPrice_call hs hσeff_pos hK zero_lt_one
    (r := r * (t : ℝ))
  rw [TauCeti.BlackScholes.riskNeutralPrice_def, TauCeti.BlackScholes.callPrice_def,
    neg_mul, mul_one, ← neg_mul] at hRN
  rw [hint_eq, hRN, yuYanCallPrice_def]
  have hd1 : TauCeti.BlackScholes.dPlus s (r * (t : ℝ)) σeff K 1 = yuYanD1 s K r σ ε H t := by
    rw [TauCeti.BlackScholes.dPlus_def, yuYanD1_def, Real.sqrt_one, mul_one, mul_one, hσeff_sq]
    dsimp only [v, σeff]
    ring
  have hd2 : TauCeti.BlackScholes.dMinus s (r * (t : ℝ)) σeff K 1 = yuYanD2 s K r σ ε H t := by
    rw [TauCeti.BlackScholes.dMinus_eq, yuYanD2_def, Real.sqrt_one, mul_one, mul_one, hσeff_sq]
    dsimp only [v, σeff]
    ring
  rw [hd1, hd2]

/-- Process-level independence corollary of `yuYanCallPrice_eq_discounted_call_integral`. -/
theorem yuYanCallPrice_eq_discounted_call_integral_of_indepFun_process {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {s K r σ ε H : ℝ} {t : ℝ≥0} (hs : 0 < s) (hK : 0 < K)
    (ht : 0 < t) (hσε : (σ, ε) ≠ (0, 0)) (hH : 0 < H) {W_H W : ℝ≥0 → Ω → ℝ}
    (hWH : IsFractionalBrownianMotion H W_H P) (hW : IsBrownianReal W P)
    (hindep : IndepFun (fun ω u ↦ W_H u ω) (fun ω u ↦ W u ω) P) :
    let g : ℝ≥0 → ℝ := fun u ↦
      r * (u : ℝ) - (1 / 2) * σ ^ 2 * (u : ℝ) ^ (2 * H) - (1 / 2) * ε ^ 2 * (u : ℝ)
    Real.exp (-r * (t : ℝ)) * ∫ ω, max (geomMixedFBM s g σ ε W_H W t ω - K) 0 ∂P =
      yuYanCallPrice s K r σ ε H t :=
  yuYanCallPrice_eq_discounted_call_integral hs hK ht hσε hH hWH hW
    (hindep.comp (measurable_pi_apply t) (measurable_pi_apply t))

/-- Nonnegativity of `yuYanCallPrice`. -/
theorem yuYanCallPrice_nonneg {s K r σ ε H : ℝ} {t : ℝ≥0} (hs : 0 < s) (hK : 0 < K) (ht : 0 < t)
    (hσε : (σ, ε) ≠ (0, 0)) : 0 ≤ yuYanCallPrice s K r σ ε H t := by
  have _ := hK
  set v : ℝ := σ ^ 2 * (t : ℝ) ^ (2 * H) + ε ^ 2 * (t : ℝ)
  have hv_pos : 0 < v := mixed_eff_var_pos ht hσε
  set σeff : ℝ := √v
  have hσeff_pos : 0 < σeff := Real.sqrt_pos.mpr hv_pos
  have hσeff_sq : σeff ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hcall : 0 ≤ TauCeti.BlackScholes.callPrice s (r * (t : ℝ)) σeff K 1 :=
    TauCeti.BlackScholes.callPrice_nonneg hs hσeff_pos zero_lt_one
  rw [TauCeti.BlackScholes.callPrice_def, TauCeti.BlackScholes.dPlus_def,
    TauCeti.BlackScholes.dMinus_eq] at hcall
  simp only [Real.sqrt_one, mul_one, hσeff_sq, ← neg_mul] at hcall
  rw [yuYanCallPrice_def]
  convert hcall using 4
  · rw [yuYanD1_def]; dsimp only [v, σeff]; ring
  · rw [yuYanD2_def]; dsimp only [v, σeff]; ring

/-- Upper bound `yuYanCallPrice s K r σ ε H t ≤ s`. -/
theorem yuYanCallPrice_le {s K r σ ε H : ℝ} {t : ℝ≥0} (hs : 0 ≤ s) (hK : 0 ≤ K) :
    yuYanCallPrice s K r σ ε H t ≤ s := by
  rw [yuYanCallPrice_def]
  have h1 := mul_le_mul_of_nonneg_left (cdf_le_one (gaussianReal 0 1) (yuYanD1 s K r σ ε H t)) hs
  have h2 := mul_nonneg (mul_nonneg hK (Real.exp_pos (-r * (t : ℝ))).le)
    (cdf_nonneg (gaussianReal 0 1) (yuYanD2 s K r σ ε H t))
  linarith

end MixedFBMAndYuYan

end Papers.arxiv_2406_16373
