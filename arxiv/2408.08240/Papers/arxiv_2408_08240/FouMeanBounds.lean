module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2408_08240.Defs
public import Papers.arxiv_2408_08240.FbmEntropyBounds
public import Papers.arxiv_2408_08240.HittingCounterexamples

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Running-Maximum Expectation Bounds for Fractional Ornstein–Uhlenbeck Processes

This module formalizes Proposition `\label{est_e_sup}` (lines 232–279) of
`main.tex` (arXiv:2408.08240v1) under standard Lean axioms:

1. **Exact `L¹` fractional Brownian motion marginal and integral moments**: proves
   `E[|B_u|] = √(2 / π) * u^H` (`integral_abs_fbm_eval`) and, via Tonelli–Fubini interchange on
   `volume.restrict (Ioc 0 T) × P`, `E[∫_0^T |B_u| du] = √(2 / π) * T^(H + 1) / (H + 1)`
   (`integral_intervalIntegral_abs_fbm`).
2. **Integrability of the fOU running maximum and absolute running maximum**: proves
   `integrable_processAbsRunningMax_fracOrnsteinUhlenbeckStd` and
   `integrable_processRunningMax_fracOrnsteinUhlenbeckStd` for all `H ∈ (0, 1]`, `0 ≤ ε`, and
   `T : ℝ≥0`.
3. **Proposition 1(a) (`\label{est_e_sup}`(a), lines 235–236)**: for all `H ∈ [1 / 2, 1]`,
   `0 ≤ ε`, and `T : ℝ≥0`, proves `E[sup_{t ∈ [0, T]} |X^ε_t|] ≤ fouMeanBoundHigh H T ε`
   (`prop_one_a_abs_le`), `E[sup_{t ∈ [0, T]} X^ε_t] ≤ fouMeanBoundHigh H T ε` (`prop_one_a_le`),
   and strict inequality when `0 < ε` and `0 < T` (`prop_one_a_lt`).
4. **Proposition 1(b) (`\label{est_e_sup}`(b), lines 237–238, repaired)**: defines the
   `1 / √H`-repaired mean upper bound `fouMeanBoundAllRepaired H T ε` and proves
   `E[sup_{t ∈ [0, T]} |X^ε_t|] ≤ fouMeanBoundAllRepaired H T ε` (`prop_one_b_repaired_abs_le`) and
   `E[sup_{t ∈ [0, T]} X^ε_t] ≤ fouMeanBoundAllRepaired H T ε` (`prop_one_b_repaired_le`) for all
   `H ∈ (0, 1]`, `0 ≤ ε`, and `T : ℝ≥0`, together with the completing-the-square exponent
   bridge `exp_fouExponentAllRepaired_le_of_mean_var_le`.

## Main declarations

* `Papers.«arxiv-2408.08240».fouMeanBoundAllRepaired`
* `Papers.«arxiv-2408.08240».fouCoeffBAllRepaired`
* `Papers.«arxiv-2408.08240».fouCoeffCAllRepaired`
* `Papers.«arxiv-2408.08240».exp_fouExponentAllRepaired_le_of_mean_var_le`
* `Papers.«arxiv-2408.08240».integral_abs_fbm_eval`
* `Papers.«arxiv-2408.08240».integral_intervalIntegral_abs_fbm`
* `Papers.«arxiv-2408.08240».integrable_processAbsRunningMax_fracOrnsteinUhlenbeckStd`
* `Papers.«arxiv-2408.08240».integrable_processRunningMax_fracOrnsteinUhlenbeckStd`
* `Papers.«arxiv-2408.08240».prop_one_a_abs_le`
* `Papers.«arxiv-2408.08240».prop_one_a_le`
* `Papers.«arxiv-2408.08240».prop_one_a_lt`
* `Papers.«arxiv-2408.08240».prop_one_b_repaired_abs_le`
* `Papers.«arxiv-2408.08240».prop_one_b_repaired_le`

## Source correspondence

* `main.tex` (arXiv:2408.08240v1):
  * Proposition `\label{est_e_sup}`(a) (lines 235–236) and proof (lines 243–270):
    `integral_abs_fbm_eval`, `integral_intervalIntegral_abs_fbm`, `prop_one_a_abs_le`,
    `prop_one_a_le`, `prop_one_a_lt`.
  * Proposition `\label{est_e_sup}`(b) (lines 237–238) and proof (lines 273–278):
    `fouMeanBoundAllRepaired`, `prop_one_b_repaired_abs_le`, `prop_one_b_repaired_le`.

-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08240

/-! ### 1. Repaired `H ∈ (0, 1]` Mean Bound and Exponential Coefficients -/

section RepairedAllHCoefficients

/-- Repaired mean upper bound `(16 / √H + √(2 / π) * T / (H + 1)) * T ^ H * ε` for the
running maximum of the standard fractional Ornstein–Uhlenbeck process across all `H ∈ (0, 1]`. -/
noncomputable def fouMeanBoundAllRepaired (H T ε : ℝ) : ℝ :=
  (16 / √H + √(2 / Real.pi) * T / (H + 1)) * T ^ H * ε

/-- Definitional function equality for `fouMeanBoundAllRepaired`. -/
theorem fouMeanBoundAllRepaired_def :
    fouMeanBoundAllRepaired =
      fun H T ε ↦ (16 / √H + √(2 / Real.pi) * T / (H + 1)) * T ^ H * ε := rfl

/-- Pointwise evaluation formula for `fouMeanBoundAllRepaired`. -/
@[simp, grind =]
theorem fouMeanBoundAllRepaired_apply (H T ε : ℝ) :
    fouMeanBoundAllRepaired H T ε =
      (16 / √H + √(2 / Real.pi) * T / (H + 1)) * T ^ H * ε := rfl

/-- Repaired linear exponent coefficient
`(16 / √H + √(2 / π) * T / (H + 1)) / T ^ (H + 1)` for all `H ∈ (0, 1]`. -/
noncomputable def fouCoeffBAllRepaired (H T : ℝ) : ℝ :=
  (16 / √H + √(2 / Real.pi) * T / (H + 1)) / T ^ (H + 1)

/-- Definitional function equality for `fouCoeffBAllRepaired`. -/
theorem fouCoeffBAllRepaired_def :
    fouCoeffBAllRepaired =
      fun H T ↦ (16 / √H + √(2 / Real.pi) * T / (H + 1)) / T ^ (H + 1) := rfl

/-- Pointwise evaluation formula for `fouCoeffBAllRepaired`. -/
@[simp, grind =]
theorem fouCoeffBAllRepaired_apply (H T : ℝ) :
    fouCoeffBAllRepaired H T =
      (16 / √H + √(2 / Real.pi) * T / (H + 1)) / T ^ (H + 1) := rfl

/-- Repaired constant exponent term `(16 / √H + √(2 / π) * T / (H + 1)) ^ 2 / (2 * T)` for all
`H ∈ (0, 1]`. -/
noncomputable def fouCoeffCAllRepaired (H T : ℝ) : ℝ :=
  (16 / √H + √(2 / Real.pi) * T / (H + 1)) ^ 2 / (2 * T)

/-- Definitional function equality for `fouCoeffCAllRepaired`. -/
theorem fouCoeffCAllRepaired_def :
    fouCoeffCAllRepaired =
      fun H T ↦ (16 / √H + √(2 / Real.pi) * T / (H + 1)) ^ 2 / (2 * T) := rfl

/-- Pointwise evaluation formula for `fouCoeffCAllRepaired`. -/
@[simp, grind =]
theorem fouCoeffCAllRepaired_apply (H T : ℝ) :
    fouCoeffCAllRepaired H T =
      (16 / √H + √(2 / Real.pi) * T / (H + 1)) ^ 2 / (2 * T) := rfl

/-- Positivity of `fouMeanBoundAllRepaired` when `0 < H`, `0 < T`, and `0 < ε`. -/
theorem fouMeanBoundAllRepaired_pos {H T ε : ℝ} (hH : 0 < H) (hT : 0 < T) (hε : 0 < ε) :
    0 < fouMeanBoundAllRepaired H T ε := by
  rw [fouMeanBoundAllRepaired_apply]
  have h1 : 0 < 16 / √H := by positivity
  have h2 : 0 ≤ √(2 / Real.pi) * T / (H + 1) := by positivity
  have h3 : 0 < T ^ H := Real.rpow_pos_of_pos hT H
  exact mul_pos (mul_pos (by linarith) h3) hε

/-- Completing-the-square identity for the repaired `H ∈ (0, 1]` quadratic exponent. -/
theorem fouExponentAllRepaired_eq {H T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (u : ℝ) :
    -((u - fouMeanBoundAllRepaired H T ε) ^ 2) / (2 * ε ^ 2 * T ^ (2 * H + 1)) =
      -(u ^ 2 / ε ^ 2) * fouCoeffA H T + (u / ε) * fouCoeffBAllRepaired H T -
        fouCoeffCAllRepaired H T := by
  rw [fouMeanBoundAllRepaired_apply, fouCoeffA_apply, fouCoeffBAllRepaired_apply,
    fouCoeffCAllRepaired_apply]
  have hTH : T ^ H ≠ 0 := (Real.rpow_pos_of_pos hT H).ne'
  have hT1 : T ^ (H + 1) = T ^ H * T := Real.rpow_add_one hT.ne' H
  have hT21 : T ^ (2 * H + 1) = (T ^ H) ^ 2 * T := by
    rw [Real.rpow_add_one hT.ne' (2 * H), two_mul, Real.rpow_add hT, sq]
  rw [hT1, hT21]
  have hTne : T ≠ 0 := hT.ne'
  have hεne : ε ≠ 0 := hε.ne'
  field_simp
  ring

/-- Exponential Borell–TIS monotonicity bridge for `fouMeanBoundAllRepaired`. -/
theorem exp_fouExponentAllRepaired_le_of_mean_var_le {H T ε v M u : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hv_pos : 0 < v) (hv_le : v ≤ ε ^ 2 * T ^ (2 * H + 1))
    (hM_le : M ≤ fouMeanBoundAllRepaired H T ε)
    (hu_ge : fouMeanBoundAllRepaired H T ε ≤ u) :
    Real.exp (-(u - M) ^ 2 / (2 * v)) ≤
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H T + (u / ε) * fouCoeffBAllRepaired H T -
        fouCoeffCAllRepaired H T) := by
  rw [← fouExponentAllRepaired_eq hT hε u]
  refine Real.exp_le_exp.mpr ?_
  have hU_le_M : 0 ≤ u - fouMeanBoundAllRepaired H T ε := sub_nonneg.mpr hu_ge
  have hsq : (u - fouMeanBoundAllRepaired H T ε) ^ 2 ≤ (u - M) ^ 2 := by nlinarith
  have hden1 : 0 < 2 * v := by positivity
  have hden2 : 0 < 2 * ε ^ 2 * T ^ (2 * H + 1) := by
    have : 0 < T ^ (2 * H + 1) := Real.rpow_pos_of_pos hT _
    positivity
  have hstep1 : -((u - M) ^ 2) / (2 * v) ≤ -((u - fouMeanBoundAllRepaired H T ε) ^ 2) / (2 * v) :=
    div_le_div_of_nonneg_right (neg_le_neg hsq) hden1.le
  have hstep2 : -((u - fouMeanBoundAllRepaired H T ε) ^ 2) / (2 * v) ≤
      -((u - fouMeanBoundAllRepaired H T ε) ^ 2) / (2 * ε ^ 2 * T ^ (2 * H + 1)) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden1 (by linarith)
  linarith

end RepairedAllHCoefficients

/-! ### 2. `L¹` Marginal and Integrated Moments of Fractional Brownian Motion -/

section FbmAbsMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

private lemma memLp_two_of_hasGaussianLaw_fou {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    MemLp X 2 P := by
  have hmv := hX.isGaussian_map.map_eq_gaussianReal (.id ℝ ℝ)
  change Measure.map id (Measure.map X P) = _ at hmv
  rw [Measure.map_id] at hmv
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX.aemeasurable).mp
    (by rw [hmv]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

private lemma integrable_of_hasGaussianLaw_fou {X : Ω → ℝ} [IsFiniteMeasure P]
    (hX : HasGaussianLaw X P) :
    Integrable X P :=
  (memLp_two_of_hasGaussianLaw_fou hX).integrable one_le_two

/-- Exact first absolute moment `E[|B_u|] = √(2 / π) * u ^ H` of fractional Brownian motion. -/
theorem integral_abs_fbm_eval (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (u : ℝ≥0) :
    ∫ ω, |B u ω| ∂P = √(2 / Real.pi) * (u : ℝ) ^ H := by
  have hlaw := hB.hasLaw_eval hH.1.ne' u
  change ∫ x, (abs ∘ B u) x ∂P = _
  rw [hlaw.integral_comp continuous_abs.aestronglyMeasurable,
    TauCeti.Probability.integral_abs_gaussianReal,
    Real.coe_toNNReal _ (Real.rpow_nonneg u.coe_nonneg _)]
  have h_eq : 2 * (u : ℝ) ^ (2 * H) / Real.pi =
      (2 / Real.pi) * ((u : ℝ) ^ H) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul u.coe_nonneg, Nat.cast_ofNat]
    ring_nf
  rw [h_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg u.coe_nonneg H)]

private lemma integrable_prod_abs_fbm (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    Integrable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ |B u.toNNReal ω|)
      ((volume.restrict (Ioc 0 (T : ℝ))).prod P) := by
  have := hB.isProbabilityMeasure
  let μT : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
  let approx (n : ℕ) (u : ℝ) : ℝ≥0 :=
    ((⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n)
  have hmeas_n (n : ℕ) :
      AEMeasurable (fun p : ℝ × Ω ↦ |B (approx n p.1) p.2|) (μT.prod P) := by
    let g (k : ℕ) : Ω → ℝ := |B ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)|
    have hg (k : ℕ) : AEMeasurable (g k) P :=
      continuous_abs.measurable.comp_aemeasurable
        (hB.isGaussianProcess.hasGaussianLaw_eval _).aemeasurable
    choose gm hgm_meas hgm_ae using fun k : ℕ ↦ hg k
    have hidx : Measurable (fun u : ℝ ↦ ⌊(2 : ℝ) ^ n * max 0 u⌋₊) :=
      Monotone.measurable fun u v huv ↦
        Nat.floor_mono (mul_le_mul_of_nonneg_left (max_le_max le_rfl huv) (by positivity))
    have hpair : Measurable (fun q : ℕ × Ω ↦ gm q.1 q.2) := by
      refine measurable_of_Ioi fun c ↦ ?_
      have heq : (fun q : ℕ × Ω ↦ gm q.1 q.2) ⁻¹' Ioi c =
          ⋃ k : ℕ, ({k} ×ˢ ((gm k) ⁻¹' Ioi c)) := by
        ext ⟨k, ω⟩; simp
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        (measurableSet_singleton k).prod (hgm_meas k measurableSet_Ioi)
    have hcomp_meas : Measurable (fun p : ℝ × Ω ↦ gm (⌊(2 : ℝ) ^ n * max 0 p.1⌋₊) p.2) :=
      hpair.comp ((hidx.comp measurable_fst).prodMk measurable_snd)
    have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, gm k ω = g k ω :=
      ae_all_iff.mpr fun k ↦ (hgm_ae k).symm
    have hae_prod_all : ∀ᵐ p : ℝ × Ω ∂(μT.prod P), ∀ k : ℕ, gm k p.2 = g k p.2 := by
      rw [ae_iff]
      have hset : {p : ℝ × Ω | ¬ ∀ k : ℕ, gm k p.2 = g k p.2} =
          Set.univ ×ˢ {ω | ¬ ∀ k : ℕ, gm k ω = g k ω} := by
        ext ⟨u, ω⟩; simp
      rw [hset, Measure.prod_prod, ae_iff.mp hae_all, mul_zero]
    refine hcomp_meas.aemeasurable.congr ?_
    filter_upwards [hae_prod_all] with ⟨u, ω⟩ hω
    exact hω _
  have htend : ∀ᵐ p ∂(μT.prod P),
      Tendsto (fun n ↦ |B (approx n p.1) p.2|) atTop
        (𝓝 (Function.uncurry (fun (u : ℝ) (ω : Ω) ↦ |B u.toNNReal ω|) p)) := by
    have hae_prod : ∀ᵐ p : ℝ × Ω ∂(μT.prod P), Continuous (B · p.2) := by
      rw [ae_iff]
      have hset : {p : ℝ × Ω | ¬ Continuous (B · p.2)} =
          Set.univ ×ˢ {ω | ¬ Continuous (B · ω)} := by
        ext ⟨u, ω⟩; simp
      rw [hset, Measure.prod_prod, ae_iff.mp hB.ae_continuous, mul_zero]
    refine hae_prod.mono fun ⟨u, ω⟩ hω ↦ ?_
    refine (continuous_abs.continuousAt.comp (hω.continuousAt)).tendsto.comp
      (NNReal.tendsto_coe.mp ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n : ℕ, ‖(approx n u : ℝ) - (u.toNNReal : ℝ)‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl_le : (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * max 0 u :=
        Nat.floor_le (by positivity)
      have hlt_fl : (2 : ℝ) ^ n * max 0 u < (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hcoe_approx : (approx n u : ℝ) = (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) / (2 : ℝ) ^ n := by
        simp [approx]
      have hcoe_nn : (u.toNNReal : ℝ) = max 0 u := by rw [Real.coe_toNNReal', max_comm]
      rw [hcoe_approx, hcoe_nn]
      have hupper : (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) / (2 : ℝ) ^ n - max 0 u ≤ (1 / 2 : ℝ) ^ n := by
        rw [div_sub' h2n_pos.ne', div_le_iff₀ h2n_pos]
        nlinarith [one_div_pow (2 : ℝ) n, show (1 : ℝ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 by
          field_simp]
      have hlower :
          -((1 / 2 : ℝ) ^ n) ≤ (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) / (2 : ℝ) ^ n - max 0 u := by
        rw [div_sub' h2n_pos.ne', le_div_iff₀ h2n_pos]
        have h1 : -((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n = -1 := by rw [one_div_pow]; field_simp
        nlinarith
      exact ⟨hlower, hupper⟩
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have haes : AEStronglyMeasurable
      (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ |B u.toNNReal ω|) (μT.prod P) :=
    (aemeasurable_of_tendsto_metrizable_ae' hmeas_n htend).aestronglyMeasurable
  rw [integrable_prod_iff haes]
  refine ⟨.of_forall fun u ↦
    (integrable_of_hasGaussianLaw_fou
      (hB.isGaussianProcess.hasGaussianLaw_eval u.toNNReal)).abs, ?_⟩
  have heq : (fun u : ℝ ↦ ∫ ω, ‖|B u.toNNReal ω|‖ ∂P) =
      fun u : ℝ ↦ √(2 / Real.pi) * (u.toNNReal : ℝ) ^ H := funext fun u ↦ by
    simp only [Real.norm_eq_abs, abs_abs]
    exact integral_abs_fbm_eval hB hH u.toNNReal
  change Integrable (fun u : ℝ ↦ ∫ ω, ‖|B u.toNNReal ω|‖ ∂P) μT
  rw [heq]
  have h_int : IntervalIntegrable (fun u : ℝ ↦ √(2 / Real.pi) * u ^ H) volume 0 (T : ℝ) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [hH.1] : -1 < H)).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg] at h_int
  refine h_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
  rw [Real.coe_toNNReal u hu.1.le]

private lemma integrable_intervalIntegral_abs_fbm_fn (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω|) P := by
  have := hB.isProbabilityMeasure
  have h_int := (integrable_prod_abs_fbm hB hH T).integral_prod_right
  refine h_int.congr (.of_forall fun ω ↦ ?_)
  dsimp only [Function.uncurry_apply_pair]
  rw [intervalIntegral.integral_of_le T.coe_nonneg]

/-- Exact expectation of the time integral of `|B_u|` on `[0, T]`:
`E[∫_0^T |B_u| du] = √(2 / π) * T^(H + 1) / (H + 1)`. -/
theorem integral_intervalIntegral_abs_fbm (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    ∫ ω, (∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω|) ∂P =
      √(2 / Real.pi) * ((T : ℝ) ^ (H + 1) / (H + 1)) := by
  have := hB.isProbabilityMeasure
  let μT : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
  have hH1_pos : 0 < H + 1 := by linarith [hH.1]
  have hswap := integral_integral_swap (integrable_prod_abs_fbm hB hH T)
  have h_lhs : ∫ ω, (∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω|) ∂P =
      ∫ ω, (∫ u, |B u.toNNReal ω| ∂μT) ∂P :=
    integral_congr_ae (.of_forall fun _ ↦ intervalIntegral.integral_of_le T.coe_nonneg)
  rw [h_lhs, ← hswap]
  have h_rhs_eq : ∫ u, (∫ ω, |B u.toNNReal ω| ∂P) ∂μT =
      ∫ u in (0 : ℝ)..(T : ℝ), √(2 / Real.pi) * u ^ H := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [integral_abs_fbm_eval hB hH u.toNNReal, Real.coe_toNNReal u hu.1.le]
  rw [h_rhs_eq, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [hH.1])),
    Real.zero_rpow hH1_pos.ne', sub_zero]

end FbmAbsMoments

/-! ### 3. Integrability and Proposition 1 (`\label{est_e_sup}`) for fOU Processes -/

section PropositionOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

private lemma integrable_processAbsRunningMax_fbm (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (T : ℝ≥0) :
    Integrable (processAbsRunningMax B T) P := by
  have := hB.isProbabilityMeasure
  have hB0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH.1
  have hM_int := (sudakov_dudley_fbm_Icc hB hH T).1
  have hnegB : IsGaussianProcess (-B) P :=
    hB.isGaussianProcess.of_isGaussianProcess fun t ↦
      ⟨{t}, -ContinuousLinearMap.proj ⟨t, Finset.mem_singleton_self t⟩,
        fun ω ↦ by simp [Finset.restrict_def]⟩
  have hneg_int : Integrable (ProbabilityTheory.processRunningMax (-B) T) P :=
    integrable_processRunningMax_of_isGaussianProcess hnegB
      (fun t _ ↦ by change ∫ ω, -B t ω ∂P = 0; rw [integral_neg, hB.integral_eval t, neg_zero])
      (hB.ae_continuous.mono fun _ hω ↦ hω.continuousOn.neg)
  have haes : AEStronglyMeasurable (processAbsRunningMax B T) P := by
    have htend : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ |B t ω|)) atTop
        (𝓝 (processAbsRunningMax B T ω)) :=
      hB.ae_continuous.mono fun _ hω ↦ by
        rw [processAbsRunningMax_def]
        exact tendsto_sup'_dyadicGrid_processRunningMax hω.abs.continuousOn
    exact (aemeasurable_of_tendsto_metrizable_ae'
      (fun n ↦ aemeasurable_sup' (dyadicGrid_nonempty T n) fun t _ ↦
        continuous_abs.measurable.comp_aemeasurable
          (hB.isGaussianProcess.hasGaussianLaw_eval t).aemeasurable)
      htend).aestronglyMeasurable
  refine (hM_int.add hneg_int).mono' haes ?_
  filter_upwards [hB.ae_continuous, hB0] with ω hω h0ω
  simp only [Pi.zero_apply] at h0ω
  have hM_nn : 0 ≤ ProbabilityTheory.processRunningMax B T ω :=
    h0ω.symm.trans_le (ProbabilityTheory.le_processRunningMax_of_mem_Icc hω ⟨le_rfl, zero_le⟩)
  have hneg_nn : 0 ≤ ProbabilityTheory.processRunningMax (-B) T ω := by
    have h0neg : (-B) 0 ω = 0 := by simp [h0ω]
    exact h0neg.symm.trans_le
      (ProbabilityTheory.le_processRunningMax_of_mem_Icc (X := -B) hω.neg ⟨le_rfl, zero_le⟩)
  rw [Real.norm_of_nonneg (processAbsRunningMax_nonneg hω T),
    processAbsRunningMax_def, ProbabilityTheory.processRunningMax_def]
  refine csSup_le ((Set.nonempty_Icc.mpr bot_le).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have h1 : B t ω ≤ ProbabilityTheory.processRunningMax B T ω :=
    ProbabilityTheory.le_processRunningMax_of_mem_Icc hω ht
  have h2 : -B t ω ≤ ProbabilityTheory.processRunningMax (-B) T ω :=
    ProbabilityTheory.le_processRunningMax_of_mem_Icc (X := -B) hω.neg ht
  change |B t ω| ≤ ProbabilityTheory.processRunningMax B T ω +
    ProbabilityTheory.processRunningMax (-B) T ω
  rcases abs_cases (B t ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- Integrability of `processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T` for every
fractional Brownian motion `B` with `0 < H ≤ 1` and `0 ≤ ε`. -/
theorem integrable_processAbsRunningMax_fracOrnsteinUhlenbeckStd
    (hB : IsFractionalBrownianMotion H B P) (hH : H ∈ Ioc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) (T : ℝ≥0) :
    Integrable (processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T) P := by
  have := hB.isProbabilityMeasure
  have hB0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH.1
  have hAbsB_int := integrable_processAbsRunningMax_fbm hB hH T
  have hintB_int := integrable_intervalIntegral_abs_fbm_fn hB hH T
  have haes_X : AEStronglyMeasurable
      (processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T) P := by
    have htend : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ (dyadicGrid T n).sup' (dyadicGrid_nonempty T n)
          (fun t ↦ |fracOrnsteinUhlenbeckStd ε B t ω|)) atTop
        (𝓝 (processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω)) :=
      hB.ae_continuous.mono fun _ hω ↦ by
        rw [processAbsRunningMax_def]
        exact tendsto_sup'_dyadicGrid_processRunningMax
          (continuous_fracOrnsteinUhlenbeckStd ε hω).abs.continuousOn
    refine (aemeasurable_of_tendsto_metrizable_ae'
      (fun n ↦ aemeasurable_sup' (dyadicGrid_nonempty T n) fun t _ ↦ ?_)
      htend).aestronglyMeasurable
    have hX_gauss : IsGaussianProcess (fracOrnsteinUhlenbeckStd ε B) P :=
      isGaussianProcess_fracOrnsteinUhlenbeckStd hB hH.1 ε
    exact continuous_abs.measurable.comp_aemeasurable (hX_gauss.hasGaussianLaw_eval t).aemeasurable
  refine ((hAbsB_int.const_mul ε).add (hintB_int.const_mul ε)).mono' haes_X ?_
  filter_upwards [hB.ae_continuous, hB0] with ω hω h0ω
  rw [Real.norm_of_nonneg
    (processAbsRunningMax_nonneg (continuous_fracOrnsteinUhlenbeckStd ε hω) T)]
  exact processAbsRunningMax_fracOrnsteinUhlenbeckStd_le hε hω h0ω T

/-- Integrability of `ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T` for
every fractional Brownian motion `B` with `0 < H ≤ 1` and `0 ≤ ε`. -/
theorem integrable_processRunningMax_fracOrnsteinUhlenbeckStd
    (hB : IsFractionalBrownianMotion H B P) (hH : H ∈ Ioc (0 : ℝ) 1)
    (ε : ℝ) {hε : 0 ≤ ε} (T : ℝ≥0) :
    Integrable (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T) P := by
  have _ := hε
  have hX_gauss : IsGaussianProcess (fracOrnsteinUhlenbeckStd ε B) P :=
    isGaussianProcess_fracOrnsteinUhlenbeckStd hB hH.1 ε
  exact integrable_processRunningMax_of_isGaussianProcess hX_gauss
    (fun t _ ↦ integral_fracOrnsteinUhlenbeckStd_eq_zero hB hH.1 ε t)
    (hB.ae_continuous.mono fun _ hω ↦ (continuous_fracOrnsteinUhlenbeckStd ε hω).continuousOn)

/-- **Proposition 1(a) (`\label{est_e_sup}`(a), absolute running maximum)**:
for `H ∈ [1 / 2, 1]` and `0 ≤ ε`,
`E[sup_{t ∈ [0, T]} |X^ε_t|] ≤ √(2 / π) * T^H * (2 + T / (H + 1)) * ε`. -/
theorem prop_one_a_abs_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Icc (1 / 2 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (T : ℝ≥0) :
    ∫ ω, processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P ≤
      fouMeanBoundHigh H (T : ℝ) ε := by
  have := hB.isProbabilityMeasure
  have hH_ioc : H ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hH.1], hH.2⟩
  have hB0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH_ioc.1
  have hX_int := integrable_processAbsRunningMax_fracOrnsteinUhlenbeckStd hB hH_ioc hε T
  have hAbsB_int := integrable_processAbsRunningMax_fbm hB hH_ioc T
  have hintB_int := integrable_intervalIntegral_abs_fbm_fn hB hH_ioc T
  have hae : ∀ᵐ ω ∂P,
      processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ≤
        ε * processAbsRunningMax B T ω + ε * ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| := by
    filter_upwards [hB.ae_continuous, hB0] with ω hω h0ω
    exact processAbsRunningMax_fracOrnsteinUhlenbeckStd_le hε hω h0ω T
  have hmono := integral_mono_ae hX_int ((hAbsB_int.const_mul ε).add (hintB_int.const_mul ε)) hae
  have hadd_eq : ∫ ω, ((fun x ↦ ε * processAbsRunningMax B T x) +
      fun x ↦ ε * ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal x|) ω ∂P =
      ε * ∫ ω, processAbsRunningMax B T ω ∂P +
        ε * ∫ ω, (∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω|) ∂P := by
    simp only [Pi.add_apply]
    rw [integral_add (hAbsB_int.const_mul ε) (hintB_int.const_mul ε),
      integral_const_mul, integral_const_mul]
  rw [hadd_eq, integral_intervalIntegral_abs_fbm hB hH_ioc T] at hmono
  have hAbsB_le := integral_processAbsRunningMax_fbm_le_of_half_le hB hH.1 hH.2 T
  have hterm1 : ε * ∫ ω, processAbsRunningMax B T ω ∂P ≤
      ε * (2 * √(2 / Real.pi) * (T : ℝ) ^ H) :=
    mul_le_mul_of_nonneg_left hAbsB_le hε
  rw [fouMeanBoundHigh_apply]
  have h_alg : ε * (2 * √(2 / Real.pi) * (T : ℝ) ^ H) +
      ε * (√(2 / Real.pi) * ((T : ℝ) ^ (H + 1) / (H + 1))) =
      √(2 / Real.pi) * (T : ℝ) ^ H * (2 + (T : ℝ) / (H + 1)) * ε := by
    rw [Real.rpow_add_one' (by positivity) (by linarith [hH_ioc.1])]
    ring
  linarith

/-- **Proposition 1(a) (`\label{est_e_sup}`(a), lines 235–236)**:
for `H ∈ [1 / 2, 1]` and `0 ≤ ε`,
`E[sup_{t ∈ [0, T]} X^ε_t] ≤ √(2 / π) * T^H * (2 + T / (H + 1)) * ε`. -/
theorem prop_one_a_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Icc (1 / 2 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (T : ℝ≥0) :
    ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P ≤
      fouMeanBoundHigh H (T : ℝ) ε := by
  have := hB.isProbabilityMeasure
  have hH_ioc : H ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hH.1], hH.2⟩
  have h1 := integral_mono_ae
    (integrable_processRunningMax_fracOrnsteinUhlenbeckStd hB hH_ioc ε (hε := hε) T)
    (integrable_processAbsRunningMax_fracOrnsteinUhlenbeckStd hB hH_ioc hε T)
    (hB.ae_continuous.mono fun _ hω ↦
      processRunningMax_le_processAbsRunningMax (continuous_fracOrnsteinUhlenbeckStd ε hω) T)
  exact h1.trans (prop_one_a_abs_le hB hH hε T)

/-- **Strict form of Proposition 1(a)** when `0 < ε` and `0 < T`:
`E[sup_{t ∈ [0, T]} X^ε_t] < √(2 / π) * T^H * (2 + T / (H + 1)) * ε`. -/
theorem prop_one_a_lt (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Icc (1 / 2 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0} (hT : 0 < T) :
    ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P <
      fouMeanBoundHigh H (T : ℝ) ε := by
  have := hB.isProbabilityMeasure
  have hH_ioc : H ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hH.1], hH.2⟩
  have hB0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH_ioc.1
  have hX_int := integrable_processRunningMax_fracOrnsteinUhlenbeckStd hB hH_ioc ε (hε := hε.le) T
  have hB_int := (sudakov_dudley_fbm_Icc hB hH_ioc T).1
  have hintB_int := integrable_intervalIntegral_abs_fbm_fn hB hH_ioc T
  have hae : ∀ᵐ ω ∂P,
      ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ≤
        ε * ProbabilityTheory.processRunningMax B T ω +
          ε * ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| := by
    filter_upwards [hB.ae_continuous, hB0] with ω hω h0ω
    rw [ProbabilityTheory.processRunningMax_le_iff
      (continuous_fracOrnsteinUhlenbeckStd ε hω) T]
    intro t ht
    rw [fracOrnsteinUhlenbeckStd_eq_ibp ε h0ω t]
    have hBt : B t ω ≤ ProbabilityTheory.processRunningMax B T ω :=
      ProbabilityTheory.le_processRunningMax_of_mem_Icc hω ht
    have hcont_abs : Continuous fun s : ℝ ↦ |B s.toNNReal ω| :=
      (hω.comp continuous_real_toNNReal).abs
    have hint_le :
        Real.exp (-(t : ℝ)) * |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω| ≤
          ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| := by
      have h1 : |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω| ≤
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (t : ℝ) * |B s.toNNReal ω| := by
        refine (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans
          (intervalIntegral.integral_mono_on t.coe_nonneg
            ((Real.continuous_exp.mul (hω.comp continuous_real_toNNReal)).abs.intervalIntegrable
              _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_)
        rw [abs_mul, abs_of_pos (Real.exp_pos s)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2) (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 : Real.exp (-(t : ℝ)) * (Real.exp (t : ℝ) *
          ∫ s in (0 : ℝ)..(t : ℝ), |B s.toNNReal ω|) =
          ∫ s in (0 : ℝ)..(t : ℝ), |B s.toNNReal ω| := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      calc Real.exp (-(t : ℝ)) * |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω|
          ≤ Real.exp (-(t : ℝ)) * (Real.exp (t : ℝ) *
              ∫ s in (0 : ℝ)..(t : ℝ), |B s.toNNReal ω|) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = ∫ s in (0 : ℝ)..(t : ℝ), |B s.toNNReal ω| := h2
        _ ≤ ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| :=
            intervalIntegral.integral_mono_interval le_rfl t.coe_nonneg
              (NNReal.coe_le_coe.mpr ht.2) (ae_of_all _ fun _ ↦ abs_nonneg _)
              (hcont_abs.intervalIntegrable _ _)
    have habs_neg : -(Real.exp (-(t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω) ≤
        Real.exp (-(t : ℝ)) * |∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * B s.toNNReal ω| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos (-(t : ℝ))).le
    nlinarith
  have hmono := integral_mono_ae hX_int ((hB_int.const_mul ε).add (hintB_int.const_mul ε)) hae
  have hadd_eq : ∫ ω, ((fun x ↦ ε * ProbabilityTheory.processRunningMax B T x) +
      fun x ↦ ε * ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal x|) ω ∂P =
      ε * ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P +
        ε * ∫ ω, (∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω|) ∂P := by
    simp only [Pi.add_apply]
    rw [integral_add (hB_int.const_mul ε) (hintB_int.const_mul ε),
      integral_const_mul, integral_const_mul]
  rw [hadd_eq, integral_intervalIntegral_abs_fbm hB hH_ioc T] at hmono
  have hB_le := integral_processRunningMax_fbm_le_of_half_le hB hH.1 hH.2 T
  have hterm1 : ε * ∫ ω, ProbabilityTheory.processRunningMax B T ω ∂P ≤
      ε * (√(2 / Real.pi) * (T : ℝ) ^ H) :=
    mul_le_mul_of_nonneg_left (hB_le.trans_eq (mul_comm _ _)) hε.le
  rw [fouMeanBoundHigh_apply]
  have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hTH : 0 < (T : ℝ) ^ H := Real.rpow_pos_of_pos hTpos H
  have hsqrt_pos : 0 < √(2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h_alg : ε * (√(2 / Real.pi) * (T : ℝ) ^ H) +
      ε * (√(2 / Real.pi) * ((T : ℝ) ^ (H + 1) / (H + 1))) =
      √(2 / Real.pi) * (T : ℝ) ^ H * (1 + (T : ℝ) / (H + 1)) * ε := by
    rw [Real.rpow_add_one' (by positivity) (by linarith [hH_ioc.1])]
    ring
  have h_strict : √(2 / Real.pi) * (T : ℝ) ^ H * (1 + (T : ℝ) / (H + 1)) * ε <
      √(2 / Real.pi) * (T : ℝ) ^ H * (2 + (T : ℝ) / (H + 1)) * ε := by
    have h1 : 0 < √(2 / Real.pi) * (T : ℝ) ^ H := mul_pos hsqrt_pos hTH
    nlinarith
  linarith

/-- **Repaired Proposition 1(b) (`\label{est_e_sup}`(b), absolute running maximum)**:
for all `H ∈ (0, 1]` and `0 ≤ ε`,
`E[sup_{t ∈ [0, T]} |X^ε_t|] ≤ (16 / √H + √(2 / π) * T / (H + 1)) * T^H * ε`. -/
theorem prop_one_b_repaired_abs_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (T : ℝ≥0) :
    ∫ ω, processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P ≤
      fouMeanBoundAllRepaired H (T : ℝ) ε := by
  have := hB.isProbabilityMeasure
  have hB0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH.1
  have hX_int := integrable_processAbsRunningMax_fracOrnsteinUhlenbeckStd hB hH hε T
  have hAbsB_int := integrable_processAbsRunningMax_fbm hB hH T
  have hintB_int := integrable_intervalIntegral_abs_fbm_fn hB hH T
  have hae : ∀ᵐ ω ∂P,
      processAbsRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ≤
        ε * processAbsRunningMax B T ω + ε * ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω| := by
    filter_upwards [hB.ae_continuous, hB0] with ω hω h0ω
    exact processAbsRunningMax_fracOrnsteinUhlenbeckStd_le hε hω h0ω T
  have hmono := integral_mono_ae hX_int ((hAbsB_int.const_mul ε).add (hintB_int.const_mul ε)) hae
  have hadd_eq : ∫ ω, ((fun x ↦ ε * processAbsRunningMax B T x) +
      fun x ↦ ε * ∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal x|) ω ∂P =
      ε * ∫ ω, processAbsRunningMax B T ω ∂P +
        ε * ∫ ω, (∫ u in (0 : ℝ)..(T : ℝ), |B u.toNNReal ω|) ∂P := by
    simp only [Pi.add_apply]
    rw [integral_add (hAbsB_int.const_mul ε) (hintB_int.const_mul ε),
      integral_const_mul, integral_const_mul]
  rw [hadd_eq, integral_intervalIntegral_abs_fbm hB hH T] at hmono
  have hAbsB_le := integral_processAbsRunningMax_fbm_le hB hH T
  have hterm1 : ε * ∫ ω, processAbsRunningMax B T ω ∂P ≤ ε * ((16 / √H) * (T : ℝ) ^ H) :=
    mul_le_mul_of_nonneg_left hAbsB_le hε
  rw [fouMeanBoundAllRepaired_apply]
  have h_alg : ε * ((16 / √H) * (T : ℝ) ^ H) +
      ε * (√(2 / Real.pi) * ((T : ℝ) ^ (H + 1) / (H + 1))) =
      (16 / √H + √(2 / Real.pi) * (T : ℝ) / (H + 1)) * (T : ℝ) ^ H * ε := by
    rw [Real.rpow_add_one' (by positivity) (by linarith [hH.1])]
    ring
  linarith

/-- **Repaired Proposition 1(b) (`\label{est_e_sup}`(b), lines 237–238)**:
for all `H ∈ (0, 1]` and `0 ≤ ε`,
`E[sup_{t ∈ [0, T]} X^ε_t] ≤ (16 / √H + √(2 / π) * T / (H + 1)) * T^H * ε`. -/
theorem prop_one_b_repaired_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (T : ℝ≥0) :
    ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P ≤
      fouMeanBoundAllRepaired H (T : ℝ) ε := by
  have := hB.isProbabilityMeasure
  have h1 := integral_mono_ae
    (integrable_processRunningMax_fracOrnsteinUhlenbeckStd hB hH ε (hε := hε) T)
    (integrable_processAbsRunningMax_fracOrnsteinUhlenbeckStd hB hH hε T)
    (hB.ae_continuous.mono fun _ hω ↦
      processRunningMax_le_processAbsRunningMax (continuous_fracOrnsteinUhlenbeckStd ε hω) T)
  exact h1.trans (prop_one_b_repaired_abs_le hB hH hε T)

end PropositionOne

end Papers.arxiv_2408_08240
