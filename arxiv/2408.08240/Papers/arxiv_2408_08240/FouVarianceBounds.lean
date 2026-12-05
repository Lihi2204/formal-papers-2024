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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Second-Moment Identity and Variance Upper Bounds for Fractional Ornstein–Uhlenbeck Processes

This module formalizes Proposition 2 (lines 298–438) of
`main.tex` (arXiv:2408.08240v1) under standard Lean axioms:

1. **Exact fBM covariance and cross-integral identities**: proves `integral_fbm_mul`
   (`E[B_t B_s] = (1 / 2) (t^(2H) + s^(2H) - |t - s|^(2H))`),
   `integral_fbm_mul_intervalIntegral_exp` (`\eqref{eq3_26_4}`), and
   `integral_sq_intervalIntegral_exp_fbm` (`\eqref{eq2_26_04}`).
2. **Exact fOU second-moment formula (`\label{eq1_01_05}`, line 301)**: proves
   `E[(X^ε_t)^2] = ε^2 * (t^(2H) * exp (-t) +`
   `(1 / 2) * ∫_0^t u^(2H) * (exp (-u) - exp (u - 2t)) du)`
   (`integral_sq_fracOrnsteinUhlenbeckStd`) and `\eqref{e2_01_05}`
   (`integral_sq_fracOrnsteinUhlenbeckStd_le_exp`).
3. **All-horizon and large-horizon variance bounds**:
   - Proves `E[(X^ε_t)^2] ≤ ε^2 * (T^(2H) + T^(2H + 1) / (2 * (2H + 1)))` for **all** `T ≥ 0`
     and all `t ∈ [0, T]` (`integral_sq_fracOrnsteinUhlenbeckStd_le_all_time`).
   - Proves `E[(X^ε_t)^2] ≤ ε^2 * T^(2H + 1)` whenever `(4 * H + 2) / (4 * H + 1) ≤ T`
     (`integral_sq_fracOrnsteinUhlenbeckStd_le_rpow`).
4. **Small-horizon (`T < 1`) counterexample to `\sigma_T^2 ≤ ε^2 * T^(2H + 1)`**: proves
   `exists_small_time_variance_counterexample` at `H = 1, T = 1 / 4, ε = 1`, showing that line 436
   of `arXiv:2408.08240v1` requires the large-horizon condition `(4 * H + 2) / (4 * H + 1) ≤ T`.

## Main declarations

* `Papers.«arxiv-2408.08240».integral_fbm_mul`
* `Papers.«arxiv-2408.08240».integral_fbm_mul_intervalIntegral_exp`
* `Papers.«arxiv-2408.08240».integral_sq_intervalIntegral_exp_fbm`
* `Papers.«arxiv-2408.08240».integral_sq_fracOrnsteinUhlenbeckStd`
* `Papers.«arxiv-2408.08240».integral_sq_fracOrnsteinUhlenbeckStd_le_exp`
* `Papers.«arxiv-2408.08240».integral_sq_fracOrnsteinUhlenbeckStd_le_all_time`
* `Papers.«arxiv-2408.08240».integral_sq_fracOrnsteinUhlenbeckStd_le_rpow`
* `Papers.«arxiv-2408.08240».exists_small_time_variance_counterexample`

## Source correspondence

* `main.tex` (arXiv:2408.08240v1):
  * Proposition 2, exact variance identity (lines 300–302, 321–423):
    `integral_fbm_mul`, `integral_fbm_mul_intervalIntegral_exp`,
    `integral_sq_intervalIntegral_exp_fbm`, `integral_sq_fracOrnsteinUhlenbeckStd`.
  * Proposition 2, upper-bound estimates (lines 307–309, 425–437):
    `integral_sq_fracOrnsteinUhlenbeckStd_le_exp`,
    `integral_sq_fracOrnsteinUhlenbeckStd_le_all_time`,
    `integral_sq_fracOrnsteinUhlenbeckStd_le_rpow`.

-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08240

section FouSecondMoment

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

private lemma memLp_two_of_hasGaussianLaw_var {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    MemLp X 2 P := by
  have hmv := hX.isGaussian_map.map_eq_gaussianReal (.id ℝ ℝ)
  change Measure.map id (Measure.map X P) = _ at hmv
  rw [Measure.map_id] at hmv
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX.aemeasurable).mp
    (by rw [hmv]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

private lemma integrable_sq_fbm_eval (hB : IsFractionalBrownianMotion H B P) (t : ℝ≥0) :
    Integrable (fun ω ↦ (B t ω) ^ 2) P :=
  (memLp_two_of_hasGaussianLaw_var (hB.isGaussianProcess.hasGaussianLaw_eval t)).integrable_sq

private lemma integral_sq_fbm_eval (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (t : ℝ≥0) :
    ∫ ω, (B t ω) ^ 2 ∂P = (t : ℝ) ^ (2 * H) := by
  have h0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH.1
  have hsub := hB.integral_sub_sq hH.1.ne' 0 t
  have hae : (fun ω ↦ (B t ω - B 0 ω) ^ 2) =ᵐ[P] (fun ω ↦ (B t ω) ^ 2) :=
    h0.mono fun ω h0ω ↦ by simp [h0ω]
  rw [integral_congr_ae hae] at hsub
  simpa using hsub

/-- Exact covariance `E[B_t B_s] = (1 / 2) * (t^(2H) + s^(2H) - |t - s|^(2H))` of fractional
Brownian motion. -/
theorem integral_fbm_mul (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (s t : ℝ≥0) :
    ∫ ω, B t ω * B s ω ∂P =
      (1 / 2 : ℝ) * ((t : ℝ) ^ (2 * H) + (s : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) := by
  have ht2 := integrable_sq_fbm_eval hB t
  have hs2 := integrable_sq_fbm_eval hB s
  have hsub2 : Integrable (fun ω ↦ (B t ω - B s ω) ^ 2) P :=
    ((memLp_two_of_hasGaussianLaw_var (hB.isGaussianProcess.hasGaussianLaw_eval t)).sub
      (memLp_two_of_hasGaussianLaw_var (hB.isGaussianProcess.hasGaussianLaw_eval s))).integrable_sq
  have hpol : (fun ω ↦ B t ω * B s ω) =
      fun ω ↦ (1 / 2 : ℝ) * ((B t ω) ^ 2 + (B s ω) ^ 2 - (B t ω - B s ω) ^ 2) :=
    funext fun ω ↦ by ring
  rw [hpol, integral_const_mul,
    integral_sub (f := fun ω ↦ (B t ω) ^ 2 + (B s ω) ^ 2) (ht2.add hs2) hsub2,
    integral_add (f := fun ω ↦ (B t ω) ^ 2) (g := fun ω ↦ (B s ω) ^ 2) ht2 hs2,
    integral_sq_fbm_eval hB hH t, integral_sq_fbm_eval hB hH s,
    hB.integral_sub_sq hH.1.ne' s t]

private lemma aemeasurable_prod_fbm (hB : IsFractionalBrownianMotion H B P) (t : ℝ≥0) :
    AEMeasurable (fun p : ℝ × Ω ↦ B p.1.toNNReal p.2)
      ((volume.restrict (Ioc 0 (t : ℝ))).prod P) := by
  have := hB.isProbabilityMeasure
  let μt : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  let approx (n : ℕ) (u : ℝ) : ℝ≥0 :=
    ((⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n)
  have hmeas_n (n : ℕ) : AEMeasurable (fun p : ℝ × Ω ↦ B (approx n p.1) p.2) (μt.prod P) := by
    let g (k : ℕ) : Ω → ℝ := B ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)
    have hg (k : ℕ) : AEMeasurable (g k) P :=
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
    have hae_prod_all : ∀ᵐ p : ℝ × Ω ∂(μt.prod P), ∀ k : ℕ, gm k p.2 = g k p.2 := by
      rw [ae_iff]
      have hset : {p : ℝ × Ω | ¬ ∀ k : ℕ, gm k p.2 = g k p.2} =
          Set.univ ×ˢ {ω | ¬ ∀ k : ℕ, gm k ω = g k ω} := by
        ext ⟨u, ω⟩; simp
      rw [hset, Measure.prod_prod, ae_iff.mp hae_all, mul_zero]
    refine hcomp_meas.aemeasurable.congr ?_
    filter_upwards [hae_prod_all] with ⟨u, ω⟩ hω
    exact hω _
  have htend : ∀ᵐ p ∂(μt.prod P),
      Tendsto (fun n ↦ B (approx n p.1) p.2) atTop (𝓝 (B p.1.toNNReal p.2)) := by
    have hae_prod : ∀ᵐ p : ℝ × Ω ∂(μt.prod P), Continuous (B · p.2) := by
      rw [ae_iff]
      have hset : {p : ℝ × Ω | ¬ Continuous (B · p.2)} =
          Set.univ ×ˢ {ω | ¬ Continuous (B · ω)} := by
        ext ⟨u, ω⟩; simp
      rw [hset, Measure.prod_prod, ae_iff.mp hB.ae_continuous, mul_zero]
    refine hae_prod.mono fun ⟨u, ω⟩ hω ↦ ?_
    refine (hω.continuousAt).tendsto.comp (NNReal.tendsto_coe.mp ?_)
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
  exact aemeasurable_of_tendsto_metrizable_ae' hmeas_n htend

private lemma integrable_prod_fbm_mul (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (s t : ℝ≥0) :
    Integrable
      (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ B s ω * (Real.exp u * B u.toNNReal ω))
      ((volume.restrict (Ioc 0 (t : ℝ))).prod P) := by
  have := hB.isProbabilityMeasure
  let μt : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  have haes : AEStronglyMeasurable
      (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ B s ω * (Real.exp u * B u.toNNReal ω))
      (μt.prod P) :=
    (((hB.isGaussianProcess.hasGaussianLaw_eval s).aemeasurable.comp_snd).mul
      ((Real.measurable_exp.comp measurable_fst).aemeasurable.mul
        (aemeasurable_prod_fbm hB t))).aestronglyMeasurable
  rw [integrable_prod_iff haes]
  refine ⟨.of_forall fun u ↦ ?_, ?_⟩
  · have hprod : Integrable (fun ω ↦ B s ω * B u.toNNReal ω) P :=
      (memLp_two_of_hasGaussianLaw_var (hB.isGaussianProcess.hasGaussianLaw_eval s)).integrable_mul
        (memLp_two_of_hasGaussianLaw_var (hB.isGaussianProcess.hasGaussianLaw_eval u.toNNReal))
    have heq : (fun ω ↦ B s ω * (Real.exp u * B u.toNNReal ω)) =
        fun ω ↦ Real.exp u * (B s ω * B u.toNNReal ω) := funext fun ω ↦ by ring
    dsimp only [Function.uncurry_apply_pair]
    rw [heq]
    exact hprod.const_mul (Real.exp u)
  · have hdom : Integrable (fun u : ℝ ↦ Real.exp (t : ℝ) *
        ((1 / 2 : ℝ) * ((s : ℝ) ^ (2 * H) + (u.toNNReal : ℝ) ^ (2 * H)))) μt := by
      have h_int : IntervalIntegrable (fun u : ℝ ↦
          Real.exp (t : ℝ) * ((1 / 2 : ℝ) * ((s : ℝ) ^ (2 * H) + u ^ (2 * H))))
          volume 0 (t : ℝ) :=
        ((intervalIntegrable_const).add
          (intervalIntegral.intervalIntegrable_rpow' (by linarith [hH.1] : -1 < 2 * H))).const_mul
          _ |>.const_mul _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg] at h_int
      refine h_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
      rw [Real.coe_toNNReal u hu.1.le]
    refine hdom.mono' haes.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hpt : Integrable (fun ω ↦
        Real.exp (t : ℝ) * ((1 / 2 : ℝ) * ((B s ω) ^ 2 + (B u.toNNReal ω) ^ 2))) P :=
      ((integrable_sq_fbm_eval hB s).add (integrable_sq_fbm_eval hB u.toNNReal)).const_mul
        _ |>.const_mul _
    have hint_slice : Integrable (fun ω ↦ B s ω * (Real.exp u * B u.toNNReal ω)) P := by
      have hprod : Integrable (fun ω ↦ B s ω * B u.toNNReal ω) P :=
        (memLp_two_of_hasGaussianLaw_var
          (hB.isGaussianProcess.hasGaussianLaw_eval s)).integrable_mul
          (memLp_two_of_hasGaussianLaw_var (hB.isGaussianProcess.hasGaussianLaw_eval u.toNNReal))
      exact (hprod.const_mul (Real.exp u)).congr (.of_forall fun ω ↦ by ring)
    have hmono := integral_mono hint_slice.norm hpt fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos u)]
      have hexp_le : Real.exp u ≤ Real.exp (t : ℝ) := Real.exp_le_exp.mpr hu.2
      have hsq : |B s ω| * |B u.toNNReal ω| ≤
          (1 / 2 : ℝ) * ((B s ω) ^ 2 + (B u.toNNReal ω) ^ 2) := by
        nlinarith [sq_nonneg (|B s ω| - |B u.toNNReal ω|), sq_abs (B s ω), sq_abs (B u.toNNReal ω)]
      calc |B s ω| * (Real.exp u * |B u.toNNReal ω|)
          = Real.exp u * (|B s ω| * |B u.toNNReal ω|) := by ring
        _ ≤ Real.exp (t : ℝ) * ((1 / 2 : ℝ) * ((B s ω) ^ 2 + (B u.toNNReal ω) ^ 2)) :=
            mul_le_mul hexp_le hsq (by positivity) (Real.exp_pos _).le
    rw [integral_const_mul, integral_const_mul,
      integral_add (f := fun ω ↦ (B s ω) ^ 2) (g := fun ω ↦ (B u.toNNReal ω) ^ 2)
        (integrable_sq_fbm_eval hB s) (integrable_sq_fbm_eval hB u.toNNReal),
      integral_sq_fbm_eval hB hH s, integral_sq_fbm_eval hB hH u.toNNReal] at hmono
    exact hmono

/-- Equation `\eqref{eq3_26_4}` (lines 346–353): exact evaluation of
`E[B_t * ∫_0^t e^u B_u du]`. -/
theorem integral_fbm_mul_intervalIntegral_exp (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (t : ℝ≥0) :
    ∫ ω, B t ω * (∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω) ∂P =
      (1 / 2 : ℝ) * (t : ℝ) ^ (2 * H) * (Real.exp (t : ℝ) - 1) +
        (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u) -
        (1 / 2 : ℝ) * Real.exp (t : ℝ) *
          (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u)) := by
  have := hB.isProbabilityMeasure
  let μt : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  have hswap := integral_integral_swap (integrable_prod_fbm_mul hB hH t t)
  have h_lhs : ∫ ω, B t ω * (∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω) ∂P =
      ∫ ω, (∫ u, B t ω * (Real.exp u * B u.toNNReal ω) ∂μt) ∂P :=
    integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_const_mul])
  rw [h_lhs, ← hswap]
  have h_inner : ∫ u, (∫ ω, B t ω * (Real.exp u * B u.toNNReal ω) ∂P) ∂μt =
      ∫ u in (0 : ℝ)..(t : ℝ),
        ((1 / 2 : ℝ) * (t : ℝ) ^ (2 * H) * Real.exp u +
          (1 / 2 : ℝ) * u ^ (2 * H) * Real.exp u -
          (1 / 2 : ℝ) * ((t : ℝ) - u) ^ (2 * H) * Real.exp u) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have heq : (fun ω ↦ B t ω * (Real.exp u * B u.toNNReal ω)) =
        fun ω ↦ Real.exp u * (B t ω * B u.toNNReal ω) := funext fun ω ↦ by ring
    rw [heq, integral_const_mul, integral_fbm_mul hB hH u.toNNReal t,
      Real.coe_toNNReal u hu.1.le, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    ring
  rw [h_inner]
  have h2H_nn : 0 ≤ 2 * H := by linarith [hH.1]
  have hcont1 : Continuous (fun u : ℝ ↦ (1 / 2 : ℝ) * (t : ℝ) ^ (2 * H) * Real.exp u) := by
    fun_prop
  have hcont2 : Continuous (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (2 * H) * Real.exp u) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn)).mul Real.continuous_exp
  have hcont3 : Continuous (fun u : ℝ ↦ (1 / 2 : ℝ) * ((t : ℝ) - u) ^ (2 * H) * Real.exp u) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr h2H_nn)).mul Real.continuous_exp
  rw [intervalIntegral.integral_sub ((hcont1.intervalIntegrable _ _).add
      (hcont2.intervalIntegrable _ _)) (hcont3.intervalIntegrable _ _),
    intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hi1 : ∫ u in (0 : ℝ)..(t : ℝ), (1 / 2 : ℝ) * (t : ℝ) ^ (2 * H) * Real.exp u =
      (1 / 2 : ℝ) * (t : ℝ) ^ (2 * H) * (Real.exp (t : ℝ) - 1) := by
    rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
  have hi2 : ∫ u in (0 : ℝ)..(t : ℝ), (1 / 2 : ℝ) * u ^ (2 * H) * Real.exp u =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  have hi3 : ∫ u in (0 : ℝ)..(t : ℝ), (1 / 2 : ℝ) * ((t : ℝ) - u) ^ (2 * H) * Real.exp u =
      (1 / 2 : ℝ) * Real.exp (t : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ (2 * H) * Real.exp ((t : ℝ) - v)) (t : ℝ)
      (a := (0 : ℝ)) (b := (t : ℝ))
    simp only [sub_self, sub_zero] at hsub
    have heq_l : (∫ u in (0 : ℝ)..(t : ℝ), (1 / 2 : ℝ) * ((t : ℝ) - u) ^ (2 * H) *
        Real.exp ((t : ℝ) - ((t : ℝ) - u))) =
        ∫ u in (0 : ℝ)..(t : ℝ), (1 / 2 : ℝ) * ((t : ℝ) - u) ^ (2 * H) * Real.exp u :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [sub_sub_cancel]
    rw [heq_l] at hsub
    rw [hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [hi1, hi2, hi3]

/-- Equation `\eqref{eq2_26_04}` (lines 356–414): exact evaluation of
`E[(∫_0^t e^u B_u du)^2]`. -/
theorem integral_sq_intervalIntegral_exp_fbm (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (t : ℝ≥0) :
    ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω) ^ 2 ∂P =
      (Real.exp (t : ℝ) - 1 / 2) * (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u) -
        (1 / 2 : ℝ) * Real.exp (2 * (t : ℝ)) *
          (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u)) := by
  have := hB.isProbabilityMeasure
  let F (ω : Ω) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, Real.exp u * B u.toNNReal ω
  have hF_sq_path : ∀ᵐ ω ∂P, (F ω (t : ℝ)) ^ 2 =
      ∫ s in (0 : ℝ)..(t : ℝ), 2 * Real.exp s * (B s.toNNReal ω * F ω s) := by
    filter_upwards [hB.ae_continuous] with ω hω
    have hcont_g : Continuous (fun u : ℝ ↦ Real.exp u * B u.toNNReal ω) :=
      Real.continuous_exp.mul (hω.comp continuous_real_toNNReal)
    have hderiv (s : ℝ) :
        HasDerivAt (fun r ↦ (F ω r) ^ 2) (2 * Real.exp s * (B s.toNNReal ω * F ω s)) s := by
      have hd1 : HasDerivAt (F ω) (Real.exp s * B s.toNNReal ω) s :=
        intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 s)
          (hcont_g.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_g.continuousAt
      convert hd1.pow 2 using 1
      ring
    have hcont_int : Continuous (fun s ↦ 2 * Real.exp s * (B s.toNNReal ω * F ω s)) :=
      (continuous_const.mul Real.continuous_exp).mul
        ((hω.comp continuous_real_toNNReal).mul
          (intervalIntegral.continuous_primitive (fun a b ↦ hcont_g.intervalIntegrable a b) 0))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hcont_int.intervalIntegrable 0 (t : ℝ))
    simp only [F, intervalIntegral.integral_same, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hftc
    exact hftc.symm
  rw [integral_congr_ae hF_sq_path]
  let μt : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
  let fB : ℝ × Ω → ℝ := fun p ↦ B p.1.toNNReal p.2
  have hfB : AEMeasurable fB (μt.prod P) := aemeasurable_prod_fbm hB t
  have haes_B : AEStronglyMeasurable
      (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ B u.toNNReal ω) (μt.prod P) :=
    hfB.aestronglyMeasurable
  have haes_F : AEStronglyMeasurable (fun p : ℝ × Ω ↦ F p.2 p.1) (μt.prod P) := by
    let G (q : (ℝ × Ω) × ℝ) : ℝ :=
      if q.2 ≤ q.1.1 then Real.exp q.2 * B q.2.toNNReal q.1.2 else 0
    have hG_aes : AEStronglyMeasurable G ((μt.prod P).prod μt) := by
      have hset : MeasurableSet {q : (ℝ × Ω) × ℝ | q.2 ≤ q.1.1} :=
        measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
      have haes_B2 : AEStronglyMeasurable
          (fun q : (ℝ × Ω) × ℝ ↦ B q.2.toNNReal q.1.2) ((μt.prod P).prod μt) := by
        let approx (n : ℕ) (u : ℝ) : ℝ≥0 := (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ≥0) / 2 ^ n
        have hmeas_n : ∀ n : ℕ,
            AEMeasurable (fun q : (ℝ × Ω) × ℝ ↦ B (approx n q.2) q.1.2) ((μt.prod P).prod μt) := by
          intro n
          let g (k : ℕ) (ω : Ω) : ℝ := B ((k : ℝ≥0) / 2 ^ n) ω
          have hg (k : ℕ) : AEMeasurable (g k) P :=
            (hB.isGaussianProcess.hasGaussianLaw_eval _).aemeasurable
          choose gm hgm_meas hgm_ae using fun k : ℕ ↦ hg k
          have hidx : Measurable (fun u : ℝ ↦ ⌊(2 : ℝ) ^ n * max 0 u⌋₊) :=
            Monotone.measurable fun u v huv ↦
              Nat.floor_mono (mul_le_mul_of_nonneg_left (max_le_max le_rfl huv) (by positivity))
          have hpair : Measurable (fun r : ℕ × Ω ↦ gm r.1 r.2) := by
            refine measurable_of_Ioi fun c ↦ ?_
            have heq : (fun r : ℕ × Ω ↦ gm r.1 r.2) ⁻¹' Ioi c =
                ⋃ k : ℕ, ({k} ×ˢ ((gm k) ⁻¹' Ioi c)) := by
              ext ⟨k, ω⟩; simp
            rw [heq]
            exact MeasurableSet.iUnion fun k ↦
              (measurableSet_singleton k).prod (hgm_meas k measurableSet_Ioi)
          have hcomp : Measurable
              (fun q : (ℝ × Ω) × ℝ ↦ gm (⌊(2 : ℝ) ^ n * max 0 q.2⌋₊) q.1.2) :=
            hpair.comp ((hidx.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))
          have hae_all : ∀ᵐ ω ∂P, ∀ k : ℕ, gm k ω = g k ω :=
            ae_all_iff.mpr fun k ↦ (hgm_ae k).symm
          have hae_q : ∀ᵐ q : (ℝ × Ω) × ℝ ∂((μt.prod P).prod μt),
              ∀ k : ℕ, gm k q.1.2 = g k q.1.2 := by
            rw [ae_iff]
            have hset_q : {q : (ℝ × Ω) × ℝ | ¬ ∀ k : ℕ, gm k q.1.2 = g k q.1.2} =
                (Set.univ ×ˢ {ω | ¬ ∀ k : ℕ, gm k ω = g k ω}) ×ˢ Set.univ := by
              ext ⟨⟨s, ω⟩, u⟩; simp
            rw [hset_q, Measure.prod_prod, Measure.prod_prod, ae_iff.mp hae_all,
              mul_zero, zero_mul]
          refine hcomp.aemeasurable.congr ?_
          filter_upwards [hae_q] with ⟨⟨s, ω⟩, u⟩ hω
          exact hω _
        have htend_q : ∀ᵐ q : (ℝ × Ω) × ℝ ∂((μt.prod P).prod μt),
            Tendsto (fun n ↦ B (approx n q.2) q.1.2) atTop (𝓝 (B q.2.toNNReal q.1.2)) := by
          have hae_cont_q : ∀ᵐ q : (ℝ × Ω) × ℝ ∂((μt.prod P).prod μt),
              Continuous (B · q.1.2) := by
            rw [ae_iff]
            have hset_q : {q : (ℝ × Ω) × ℝ | ¬ Continuous (B · q.1.2)} =
                (Set.univ ×ˢ {ω | ¬ Continuous (B · ω)}) ×ˢ Set.univ := by
              ext ⟨⟨s, ω⟩, u⟩; simp
            rw [hset_q, Measure.prod_prod, Measure.prod_prod, ae_iff.mp hB.ae_continuous,
              mul_zero, zero_mul]
          refine hae_cont_q.mono fun ⟨⟨s, ω⟩, u⟩ hω ↦ ?_
          refine (hω.continuousAt).tendsto.comp (NNReal.tendsto_coe.mp ?_)
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hbound : ∀ n : ℕ, ‖(approx n u : ℝ) - (u.toNNReal : ℝ)‖ ≤ (1 / 2 : ℝ) ^ n :=
            fun n ↦ by
              rw [Real.norm_eq_abs, abs_le]
              have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              have hfl_le : (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * max 0 u :=
                Nat.floor_le (by positivity)
              have hlt_fl : (2 : ℝ) ^ n * max 0 u < (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              have hcoe_approx :
                  (approx n u : ℝ) = (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) / (2 : ℝ) ^ n := by
                simp [approx]
              have hcoe_nn : (u.toNNReal : ℝ) = max 0 u := by rw [Real.coe_toNNReal', max_comm]
              rw [hcoe_approx, hcoe_nn]
              have hupper :
                  (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) / (2 : ℝ) ^ n - max 0 u ≤ (1 / 2 : ℝ) ^ n := by
                rw [div_sub' h2n_pos.ne', div_le_iff₀ h2n_pos]
                nlinarith [one_div_pow (2 : ℝ) n,
                  show (1 : ℝ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 by field_simp]
              have hlower :
                  -((1 / 2 : ℝ) ^ n) ≤
                    (⌊(2 : ℝ) ^ n * max 0 u⌋₊ : ℝ) / (2 : ℝ) ^ n - max 0 u := by
                rw [div_sub' h2n_pos.ne', le_div_iff₀ h2n_pos]
                have h1 : -((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n = -1 := by rw [one_div_pow]; field_simp
                nlinarith
              exact ⟨hlower, hupper⟩
          exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        exact (aemeasurable_of_tendsto_metrizable_ae' hmeas_n htend_q).aestronglyMeasurable
      have haes_body : AEStronglyMeasurable
          (fun q : (ℝ × Ω) × ℝ ↦ Real.exp q.2 * B q.2.toNNReal q.1.2) ((μt.prod P).prod μt) :=
        (Real.measurable_exp.comp measurable_snd).aestronglyMeasurable.mul haes_B2
      exact haes_body.indicator hset
    have hs_ae : ∀ᵐ p : ℝ × Ω ∂(μt.prod P), p.1 ∈ Ioc 0 (t : ℝ) := by
      have hset_eq : {a : ℝ × Ω | a.1 ∉ Ioc 0 (t : ℝ)} = (Ioc 0 (t : ℝ))ᶜ ×ˢ Set.univ := by
        ext ⟨s, ω⟩; simp
      rw [ae_iff, hset_eq, Measure.prod_prod]
      have h0 : μt (Ioc 0 (t : ℝ))ᶜ = 0 := by
        dsimp [μt]
        rw [Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty]
      rw [h0, zero_mul]
    refine hG_aes.integral_prod_right'.congr ?_
    filter_upwards [hs_ae] with ⟨s, ω⟩ hs
    dsimp only [F, G]
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    simp only [Set.indicator_apply, Set.mem_Ioc]
    split_ifs with h1 h2 h3 <;> simp_all; linarith [hs.1, hs.2]
  have haes_prod : AEStronglyMeasurable
      (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ 2 * Real.exp s * (B s.toNNReal ω * F ω s))
      (μt.prod P) :=
    ((measurable_const.mul (Real.measurable_exp.comp measurable_fst)).aestronglyMeasurable.mul
      (haes_B.mul haes_F))
  have hint_slice (s : ℝ) :
      Integrable (fun ω ↦ 2 * Real.exp s * (B s.toNNReal ω * F ω s)) P := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have h_int_right := (integrable_prod_fbm_mul hB hH s.toNNReal s.toNNReal).integral_prod_right
      have heq : (fun ω ↦ ∫ u in Ioc (0 : ℝ) (s.toNNReal : ℝ),
            Function.uncurry (fun (u : ℝ) (ω : Ω) ↦ B s.toNNReal ω * (Real.exp u * B u.toNNReal ω))
              (u, ω)) =
          fun ω ↦ B s.toNNReal ω * F ω s := funext fun ω ↦ by
        dsimp only [F, Function.uncurry_apply_pair]
        rw [intervalIntegral.integral_of_le hs0, integral_const_mul, Real.coe_toNNReal s hs0]
      rw [heq] at h_int_right
      exact h_int_right.const_mul (2 * Real.exp s)
    · have hs_eq : s.toNNReal = 0 := Real.toNNReal_of_nonpos hs0.le
      have h0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH.1
      refine (integrable_zero Ω ℝ P).congr ?_
      filter_upwards [h0] with ω h0ω
      simp only [Pi.zero_apply] at h0ω
      simp [hs_eq, h0ω]
  have h2H_nn : 0 ≤ 2 * H := by linarith [hH.1]
  have hcont_I1 : Continuous (fun u : ℝ ↦ u ^ (2 * H) * Real.exp u) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul Real.continuous_exp
  have hcont_I2 : Continuous (fun u : ℝ ↦ u ^ (2 * H) * Real.exp (-u)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul (Real.continuous_exp.comp continuous_neg)
  have h_inner_eval (s : ℝ) (hs : 0 ≤ s) :
      ∫ ω, 2 * Real.exp s * (B s.toNNReal ω * F ω s) ∂P =
        2 * Real.exp s *
          ((1 / 2 : ℝ) * s ^ (2 * H) * (Real.exp s - 1) +
            (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u) -
            (1 / 2 : ℝ) * Real.exp s * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u))) := by
    rw [integral_const_mul]
    have hF_eq : (fun ω ↦ B s.toNNReal ω * F ω s) =
        fun ω ↦ B s.toNNReal ω * ∫ u in (0 : ℝ)..(s.toNNReal : ℝ), Real.exp u * B u.toNNReal ω :=
      funext fun ω ↦ by simp [F, Real.coe_toNNReal s hs]
    rw [hF_eq, integral_fbm_mul_intervalIntegral_exp hB hH s.toNNReal, Real.coe_toNNReal s hs]
  have hint_sq_prod : Integrable
      (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ (B u.toNNReal ω) ^ 2) (μt.prod P) := by
    have haes_sq : AEStronglyMeasurable
        (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ (B u.toNNReal ω) ^ 2) (μt.prod P) :=
      ((aemeasurable_prod_fbm hB t).pow_const 2).aestronglyMeasurable
    rw [integrable_prod_iff haes_sq]
    refine ⟨.of_forall fun u ↦ integrable_sq_fbm_eval hB u.toNNReal, ?_⟩
    have heq : (fun u : ℝ ↦ ∫ ω, ‖(B u.toNNReal ω) ^ 2‖ ∂P) =
        fun u : ℝ ↦ (u.toNNReal : ℝ) ^ (2 * H) := funext fun u ↦ by
      simp only [Real.norm_eq_abs, abs_sq]
      exact integral_sq_fbm_eval hB hH u.toNNReal
    dsimp only [Function.uncurry_apply_pair]
    rw [heq]
    have h_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * H)) volume 0 (t : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [hH.1] : -1 < 2 * H)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg] at h_int
    refine h_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    rw [Real.coe_toNNReal u hu.1.le]
  have hint_s_fn :
      Integrable (fun s : ℝ ↦ ∫ ω, ‖2 * Real.exp s * (B s.toNNReal ω * F ω s)‖ ∂P) μt := by
    let C : ℝ := 2 * Real.exp (t : ℝ) *
      (Real.exp (t : ℝ) * (t : ℝ) * ((t : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)))
    have hdom : Integrable (fun _ : ℝ ↦ C) μt := integrableOn_const (hs := by simp)
    refine hdom.mono' haes_prod.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hF_bound : ∀ᵐ ω ∂P,
        ‖2 * Real.exp s * (B s.toNNReal ω * F ω s)‖ ≤
          2 * Real.exp (t : ℝ) * (Real.exp (t : ℝ) *
            ((t : ℝ) * (B s.toNNReal ω) ^ 2 + ∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal ω) ^ 2)) := by
      filter_upwards [hB.ae_continuous] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp s)]
      have hF_abs : |F ω s| ≤ Real.exp (t : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ), |B u.toNNReal ω| := by
        dsimp only [F]
        have h1 := intervalIntegral.abs_integral_le_integral_abs
          (μ := volume) (f := fun u ↦ Real.exp u * B u.toNNReal ω) hs.1.le
        have h2 : ∫ u in (0 : ℝ)..s, |Real.exp u * B u.toNNReal ω| ≤
            ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (t : ℝ) * |B u.toNNReal ω| := by
          have hsub_int : ∫ u in (0 : ℝ)..s, |Real.exp u * B u.toNNReal ω| ≤
              ∫ u in (0 : ℝ)..(t : ℝ), |Real.exp u * B u.toNNReal ω| :=
            intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2
              (ae_of_all _ fun _ ↦ abs_nonneg _)
              ((Real.continuous_exp.mul (hω.comp continuous_real_toNNReal)).abs.intervalIntegrable
                _ _)
          refine hsub_int.trans (intervalIntegral.integral_mono_on t.coe_nonneg
            ((Real.continuous_exp.mul (hω.comp continuous_real_toNNReal)).abs.intervalIntegrable
              _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu ↦ ?_)
          rw [abs_mul, abs_of_pos (Real.exp_pos u)]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.2) (abs_nonneg _)
        rw [intervalIntegral.integral_const_mul] at h2
        exact h1.trans h2
      have h_amgm : |B s.toNNReal ω| * ∫ u in (0 : ℝ)..(t : ℝ), |B u.toNNReal ω| ≤
          (t : ℝ) * (B s.toNNReal ω) ^ 2 + ∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal ω) ^ 2 := by
        have h_int_le : |B s.toNNReal ω| * ∫ u in (0 : ℝ)..(t : ℝ), |B u.toNNReal ω| =
            ∫ u in (0 : ℝ)..(t : ℝ), |B s.toNNReal ω| * |B u.toNNReal ω| := by
          rw [← intervalIntegral.integral_const_mul]
        rw [h_int_le]
        have h_rhs :
            (t : ℝ) * (B s.toNNReal ω) ^ 2 + ∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal ω) ^ 2 =
            ∫ u in (0 : ℝ)..(t : ℝ), ((B s.toNNReal ω) ^ 2 + (B u.toNNReal ω) ^ 2) := by
          rw [intervalIntegral.integral_add
            (f := fun _ : ℝ ↦ (B s.toNNReal ω) ^ 2)
            (g := fun u : ℝ ↦ (B u.toNNReal ω) ^ 2)
            intervalIntegrable_const
            (((hω.comp continuous_real_toNNReal).pow 2).intervalIntegrable _ _),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [h_rhs]
        refine intervalIntegral.integral_mono_on t.coe_nonneg
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ ↦ ?_
        nlinarith [sq_nonneg (|B s.toNNReal ω| - |B u.toNNReal ω|), sq_abs (B s.toNNReal ω),
          sq_abs (B u.toNNReal ω)]
      calc 2 * Real.exp s * |B s.toNNReal ω * F ω s|
          = 2 * Real.exp s * (|B s.toNNReal ω| * |F ω s|) := by rw [abs_mul]
        _ ≤ 2 * Real.exp (t : ℝ) * (|B s.toNNReal ω| * (Real.exp (t : ℝ) *
              ∫ u in (0 : ℝ)..(t : ℝ), |B u.toNNReal ω|)) := by
            gcongr
            exact hs.2
        _ = 2 * Real.exp (t : ℝ) * (Real.exp (t : ℝ) *
              (|B s.toNNReal ω| * ∫ u in (0 : ℝ)..(t : ℝ), |B u.toNNReal ω|)) := by ring
        _ ≤ 2 * Real.exp (t : ℝ) * (Real.exp (t : ℝ) *
              ((t : ℝ) * (B s.toNNReal ω) ^ 2 +
                ∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal ω) ^ 2)) := by
            gcongr
    have hint_int_sq : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal ω) ^ 2) P := by
      refine hint_sq_prod.integral_prod_right.congr (.of_forall fun ω ↦ ?_)
      dsimp only [Function.uncurry_apply_pair]
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have h_rhs_int : Integrable (fun ω ↦
        2 * Real.exp (t : ℝ) * (Real.exp (t : ℝ) *
          ((t : ℝ) * (B s.toNNReal ω) ^ 2 + ∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal ω) ^ 2))) P :=
      (((integrable_sq_fbm_eval hB s.toNNReal).const_mul (t : ℝ)).add hint_int_sq).const_mul
        _ |>.const_mul _
    have hmono := integral_mono_ae (hint_slice s).norm h_rhs_int hF_bound
    rw [integral_const_mul, integral_const_mul,
      integral_add (f := fun ω ↦ (t : ℝ) * (B s.toNNReal ω) ^ 2)
        ((integrable_sq_fbm_eval hB s.toNNReal).const_mul (t : ℝ)) hint_int_sq,
      integral_const_mul, integral_sq_fbm_eval hB hH s.toNNReal, hs_coe] at hmono
    have h_int_eval : ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal ω) ^ 2) ∂P =
        ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) := by
      have hsw := integral_integral_swap hint_sq_prod
      have hl : ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), (B u.toNNReal ω) ^ 2) ∂P =
          ∫ ω, (∫ u, (B u.toNNReal ω) ^ 2 ∂μt) ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ intervalIntegral.integral_of_le t.coe_nonneg)
      rw [hl, ← hsw, intervalIntegral.integral_of_le t.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [integral_sq_fbm_eval hB hH u.toNNReal, Real.coe_toNNReal u hu.1.le]
    rw [h_int_eval] at hmono
    have hs_pow : s ^ (2 * H) ≤ (t : ℝ) ^ (2 * H) :=
      Real.rpow_le_rpow hs.1.le hs.2 h2H_nn
    have hint_pow_le : ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) ≤ (t : ℝ) * (t : ℝ) ^ (2 * H) := by
      have h1 := intervalIntegral.integral_mono_on t.coe_nonneg
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hH.1] : -1 < 2 * H))
        intervalIntegrable_const fun u hu ↦ Real.rpow_le_rpow hu.1 hu.2 h2H_nn
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1
    have h_inner_le : (t : ℝ) * s ^ (2 * H) + ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) ≤
        (t : ℝ) * ((t : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)) := by
      have hts : (t : ℝ) * s ^ (2 * H) ≤ (t : ℝ) * (t : ℝ) ^ (2 * H) :=
        mul_le_mul_of_nonneg_left hs_pow t.coe_nonneg
      linarith
    have h_scale_le : 2 * Real.exp (t : ℝ) *
        (Real.exp (t : ℝ) * ((t : ℝ) * s ^ (2 * H) + ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H))) ≤
        C := by
      dsimp only [C]
      have h1 : Real.exp (t : ℝ) *
          ((t : ℝ) * s ^ (2 * H) + ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H)) ≤
          Real.exp (t : ℝ) * ((t : ℝ) * ((t : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H))) :=
        mul_le_mul_of_nonneg_left h_inner_le (Real.exp_pos _).le
      calc 2 * Real.exp (t : ℝ) *
            (Real.exp (t : ℝ) * ((t : ℝ) * s ^ (2 * H) + ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H)))
          ≤ 2 * Real.exp (t : ℝ) *
              (Real.exp (t : ℝ) * ((t : ℝ) * ((t : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H)))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * Real.exp (t : ℝ) *
              (Real.exp (t : ℝ) * (t : ℝ) * ((t : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H))) := by ring
    exact hmono.trans h_scale_le
  have hprod_int : Integrable
      (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ 2 * Real.exp s * (B s.toNNReal ω * F ω s))
      (μt.prod P) := by
    rw [integrable_prod_iff haes_prod]
    exact ⟨.of_forall hint_slice, hint_s_fn⟩
  have h_lhs : ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), 2 * Real.exp s * (B s.toNNReal ω * F ω s)) ∂P =
      ∫ ω, (∫ s, 2 * Real.exp s * (B s.toNNReal ω * F ω s) ∂μt) ∂P :=
    integral_congr_ae (.of_forall fun _ ↦ intervalIntegral.integral_of_le t.coe_nonneg)
  rw [h_lhs, ← integral_integral_swap hprod_int]
  have h_outer_eq : ∫ s, (∫ ω, 2 * Real.exp s * (B s.toNNReal ω * F ω s) ∂P) ∂μt =
      ∫ s in (0 : ℝ)..(t : ℝ),
        ((s ^ (2 * H) * Real.exp (2 * s) - s ^ (2 * H) * Real.exp s) +
          Real.exp s * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u) -
          Real.exp (2 * s) * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u))) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [h_inner_eval s hs.1.le]
    have hexp2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [two_mul, Real.exp_add]
    rw [hexp2]
    ring
  rw [h_outer_eq]
  have hcont_p1 :
      Continuous (fun s : ℝ ↦ s ^ (2 * H) * Real.exp (2 * s) - s ^ (2 * H) * Real.exp s) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub hcont_I1
  have hcont_p2 :
      Continuous (fun s : ℝ ↦ Real.exp s * ∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u) :=
    Real.continuous_exp.mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hcont_I1.intervalIntegrable a b) 0)
  have hcont_p3 : Continuous
      (fun s : ℝ ↦ Real.exp (2 * s) * ∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hcont_I2.intervalIntegrable a b) 0)
  have hsplit1 : ∫ s in (0 : ℝ)..(t : ℝ),
      ((s ^ (2 * H) * Real.exp (2 * s) - s ^ (2 * H) * Real.exp s) +
        Real.exp s * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u) -
        Real.exp (2 * s) * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u))) =
      (∫ s in (0 : ℝ)..(t : ℝ),
        ((s ^ (2 * H) * Real.exp (2 * s) - s ^ (2 * H) * Real.exp s) +
          Real.exp s * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u))) -
      (∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (2 * s) * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u))) :=
    intervalIntegral.integral_sub
      ((hcont_p1.intervalIntegrable 0 (t : ℝ)).add (hcont_p2.intervalIntegrable 0 (t : ℝ)))
      (hcont_p3.intervalIntegrable 0 (t : ℝ))
  have hsplit2 : ∫ s in (0 : ℝ)..(t : ℝ),
      ((s ^ (2 * H) * Real.exp (2 * s) - s ^ (2 * H) * Real.exp s) +
        Real.exp s * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u)) =
      (∫ s in (0 : ℝ)..(t : ℝ), s ^ (2 * H) * Real.exp (2 * s) - s ^ (2 * H) * Real.exp s) +
      (∫ s in (0 : ℝ)..(t : ℝ), Real.exp s * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u)) :=
    intervalIntegral.integral_add
      (hcont_p1.intervalIntegrable 0 (t : ℝ)) (hcont_p2.intervalIntegrable 0 (t : ℝ))
  rw [hsplit1, hsplit2]
  have h_ftc2 : ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp s * ∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u =
      Real.exp (t : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u) -
        ∫ s in (0 : ℝ)..(t : ℝ), s ^ (2 * H) * Real.exp (2 * s) := by
    have hd (s : ℝ) :
        HasDerivAt (fun r ↦ Real.exp r * ∫ u in (0 : ℝ)..r, u ^ (2 * H) * Real.exp u)
          (Real.exp s * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u) +
            s ^ (2 * H) * Real.exp (2 * s)) s := by
      have hd_int : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, u ^ (2 * H) * Real.exp u)
          (s ^ (2 * H) * Real.exp s) s :=
        intervalIntegral.integral_hasDerivAt_right (hcont_I1.intervalIntegrable 0 s)
          (hcont_I1.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_I1.continuousAt
      convert (Real.hasDerivAt_exp s).mul hd_int using 1
      have hexp2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [two_mul, Real.exp_add]
      rw [hexp2]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((hcont_p2.add ((continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable
        0 (t : ℝ))
    simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at hftc
    rw [intervalIntegral.integral_add
      (f := fun s : ℝ ↦ Real.exp s * ∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp u)
      (g := fun s : ℝ ↦ s ^ (2 * H) * Real.exp (2 * s))
      (hcont_p2.intervalIntegrable _ _)
      (((continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
      at hftc
    linarith
  have h_ftc3 : ∫ s in (0 : ℝ)..(t : ℝ),
      Real.exp (2 * s) * ∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u) =
      (1 / 2 : ℝ) * Real.exp (2 * (t : ℝ)) *
        (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u)) -
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), s ^ (2 * H) * Real.exp s := by
    have hd (s : ℝ) :
        HasDerivAt (fun r ↦ (1 / 2 : ℝ) * Real.exp (2 * r) *
            ∫ u in (0 : ℝ)..r, u ^ (2 * H) * Real.exp (-u))
          (Real.exp (2 * s) * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u)) +
            (1 / 2 : ℝ) * (s ^ (2 * H) * Real.exp s)) s := by
      have hd_exp : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * Real.exp (2 * r)) (Real.exp (2 * s)) s := by
        convert ((Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).const_mul
          (1 / 2 : ℝ) using 1
        · simp
        · ring
      have hd_int : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, u ^ (2 * H) * Real.exp (-u))
          (s ^ (2 * H) * Real.exp (-s)) s :=
        intervalIntegral.integral_hasDerivAt_right (hcont_I2.intervalIntegrable 0 s)
          (hcont_I2.stronglyMeasurableAtFilter volume (𝓝 s)) hcont_I2.continuousAt
      have hexp_s : Real.exp (2 * s) * Real.exp (-s) = Real.exp s := by
        rw [← Real.exp_add]; congr 1; ring
      convert hd_exp.mul hd_int using 1
      calc (Real.exp (2 * s) * ∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u)) +
            (1 / 2 : ℝ) * (s ^ (2 * H) * Real.exp s)
          = (Real.exp (2 * s) * ∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u)) +
              (1 / 2 : ℝ) * (s ^ (2 * H) * (Real.exp (2 * s) * Real.exp (-s))) := by rw [hexp_s]
        _ = Real.exp (2 * s) * (∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u)) +
              (1 / 2 : ℝ) * Real.exp (2 * s) * (s ^ (2 * H) * Real.exp (-s)) := by ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((hcont_p3.add (continuous_const.mul hcont_I1)).intervalIntegrable 0 (t : ℝ))
    simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at hftc
    rw [intervalIntegral.integral_add
      (f := fun s : ℝ ↦ Real.exp (2 * s) * ∫ u in (0 : ℝ)..s, u ^ (2 * H) * Real.exp (-u))
      (g := fun s : ℝ ↦ (1 / 2 : ℝ) * (s ^ (2 * H) * Real.exp s))
      (hcont_p3.intervalIntegrable _ _)
      ((continuous_const.mul hcont_I1).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hftc
    linarith
  rw [intervalIntegral.integral_sub
    (f := fun s : ℝ ↦ s ^ (2 * H) * Real.exp (2 * s))
    (g := fun s : ℝ ↦ s ^ (2 * H) * Real.exp s)
    (((continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    (hcont_I1.intervalIntegrable _ _), h_ftc2, h_ftc3]
  ring

/-- **Proposition 2 (exact second moment, line 301)**: for any fractional Brownian motion `B`
with Hurst parameter `H ∈ (0, 1]`,
`E[(X^ε_t)^2] = ε^2 * (t^(2H) * exp (-t) +`
`(1 / 2) * ∫_0^t u^(2H) * (exp (-u) - exp (u - 2t)) du)`
(`integral_sq_fracOrnsteinUhlenbeckStd`). -/
theorem integral_sq_fracOrnsteinUhlenbeckStd (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (ε : ℝ) (t : ℝ≥0) :
    ∫ ω, (fracOrnsteinUhlenbeckStd ε B t ω) ^ 2 ∂P =
      ε ^ 2 * ((t : ℝ) ^ (2 * H) * Real.exp (-(t : ℝ)) +
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ),
          u ^ (2 * H) * (Real.exp (-u) - Real.exp (u - 2 * (t : ℝ)))) := by
  have := hB.isProbabilityMeasure
  have h0 : B 0 =ᵐ[P] 0 := hB.eval_zero_ae_eq_zero hH.1
  let F (ω : Ω) : ℝ := ∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω
  have h_expand : (fun ω ↦ (fracOrnsteinUhlenbeckStd ε B t ω) ^ 2) =ᵐ[P]
      fun ω ↦ ε ^ 2 * (B t ω) ^ 2 +
        (-2 * ε ^ 2 * Real.exp (-(t : ℝ))) * (B t ω * F ω) +
        (ε ^ 2 * Real.exp (-2 * (t : ℝ))) * (F ω) ^ 2 := by
    filter_upwards [h0] with ω h0ω
    rw [fracOrnsteinUhlenbeckStd_eq_ibp ε h0ω t]
    dsimp only [F]
    have hexp2 : Real.exp (-2 * (t : ℝ)) = Real.exp (-(t : ℝ)) * Real.exp (-(t : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp2]
    ring
  have h_cross_int : Integrable (fun ω ↦ B t ω * F ω) P := by
    have hX_gauss : IsGaussianProcess (fracOrnsteinUhlenbeckStd 1 B) P :=
      isGaussianProcess_fracOrnsteinUhlenbeckStd hB hH.1 1
    have hBt_mem := memLp_two_of_hasGaussianLaw_var (hB.isGaussianProcess.hasGaussianLaw_eval t)
    have hX1_mem := memLp_two_of_hasGaussianLaw_var (hX_gauss.hasGaussianLaw_eval t)
    have hae_F : (fun ω ↦ B t ω * F ω) =ᵐ[P]
        fun ω ↦ Real.exp (t : ℝ) * (B t ω * (B t ω - fracOrnsteinUhlenbeckStd 1 B t ω)) := by
      filter_upwards [h0] with ω h0ω
      rw [fracOrnsteinUhlenbeckStd_eq_ibp 1 h0ω t]
      dsimp only [F]
      have h1 : Real.exp (t : ℝ) * Real.exp (-(t : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      calc B t ω * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω
          = B t ω * ((Real.exp (t : ℝ) * Real.exp (-(t : ℝ))) *
              ∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω) := by rw [h1, one_mul]
        _ = Real.exp (t : ℝ) * (B t ω * (B t ω - 1 * (B t ω - Real.exp (-(t : ℝ)) *
              ∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω))) := by ring
    exact ((hBt_mem.integrable_mul (hBt_mem.sub hX1_mem)).const_mul
      (Real.exp (t : ℝ))).congr hae_F.symm
  have h_Fsq_int : Integrable (fun ω ↦ (F ω) ^ 2) P := by
    have hX_gauss : IsGaussianProcess (fracOrnsteinUhlenbeckStd 1 B) P :=
      isGaussianProcess_fracOrnsteinUhlenbeckStd hB hH.1 1
    have hBt_mem := memLp_two_of_hasGaussianLaw_var (hB.isGaussianProcess.hasGaussianLaw_eval t)
    have hX1_mem := memLp_two_of_hasGaussianLaw_var (hX_gauss.hasGaussianLaw_eval t)
    have hae_Fsq : (fun ω ↦ (F ω) ^ 2) =ᵐ[P]
        fun ω ↦ (Real.exp (t : ℝ)) ^ 2 * (B t ω - fracOrnsteinUhlenbeckStd 1 B t ω) ^ 2 := by
      filter_upwards [h0] with ω h0ω
      rw [fracOrnsteinUhlenbeckStd_eq_ibp 1 h0ω t]
      dsimp only [F]
      have h1 : Real.exp (t : ℝ) * Real.exp (-(t : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      calc (∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω) ^ 2
          = ((Real.exp (t : ℝ) * Real.exp (-(t : ℝ))) *
              ∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω) ^ 2 := by rw [h1, one_mul]
        _ = (Real.exp (t : ℝ)) ^ 2 * (B t ω - 1 * (B t ω - Real.exp (-(t : ℝ)) *
              ∫ u in (0 : ℝ)..(t : ℝ), Real.exp u * B u.toNNReal ω)) ^ 2 := by ring
    exact ((hBt_mem.sub hX1_mem).integrable_sq.const_mul
      ((Real.exp (t : ℝ)) ^ 2)).congr hae_Fsq.symm
  rw [integral_congr_ae h_expand,
    integral_add
      (f := fun ω ↦ ε ^ 2 * (B t ω) ^ 2 + (-2 * ε ^ 2 * Real.exp (-(t : ℝ))) * (B t ω * F ω))
      (((integrable_sq_fbm_eval hB t).const_mul _).add (h_cross_int.const_mul _))
      (h_Fsq_int.const_mul _),
    integral_add (f := fun ω ↦ ε ^ 2 * (B t ω) ^ 2)
      ((integrable_sq_fbm_eval hB t).const_mul _) (h_cross_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sq_fbm_eval hB hH t,
    integral_fbm_mul_intervalIntegral_exp hB hH t,
    integral_sq_intervalIntegral_exp_fbm hB hH t]
  have h2H_nn : 0 ≤ 2 * H := by linarith [hH.1]
  have hcont_I1 : Continuous (fun u : ℝ ↦ u ^ (2 * H) * Real.exp u) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul Real.continuous_exp
  have hcont_I2 : Continuous (fun u : ℝ ↦ u ^ (2 * H) * Real.exp (-u)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul (Real.continuous_exp.comp continuous_neg)
  have h_split_rhs : ∫ u in (0 : ℝ)..(t : ℝ),
      u ^ (2 * H) * (Real.exp (-u) - Real.exp (u - 2 * (t : ℝ))) =
      (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u)) -
        Real.exp (-2 * (t : ℝ)) * ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u := by
    have heq : (fun u : ℝ ↦ u ^ (2 * H) * (Real.exp (-u) - Real.exp (u - 2 * (t : ℝ)))) =
        fun u : ℝ ↦ u ^ (2 * H) * Real.exp (-u) -
          Real.exp (-2 * (t : ℝ)) * (u ^ (2 * H) * Real.exp u) := funext fun u ↦ by
      rw [show u - 2 * (t : ℝ) = -2 * (t : ℝ) + u by ring, Real.exp_add]; ring
    rw [heq, intervalIntegral.integral_sub (hcont_I2.intervalIntegrable _ _)
      ((hcont_I1.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul]
  rw [h_split_rhs]
  have he1 : Real.exp (-(t : ℝ)) * Real.exp (t : ℝ) = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp (-2 * (t : ℝ)) * Real.exp (t : ℝ) = Real.exp (-(t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-2 * (t : ℝ)) * Real.exp (2 * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  calc ε ^ 2 * (t : ℝ) ^ (2 * H) +
        -2 * ε ^ 2 * Real.exp (-(t : ℝ)) *
          ((1 / 2 : ℝ) * (t : ℝ) ^ (2 * H) * (Real.exp (t : ℝ) - 1) +
            (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u) -
            (1 / 2 : ℝ) * Real.exp (t : ℝ) *
              (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u))) +
        ε ^ 2 * Real.exp (-2 * (t : ℝ)) *
          ((Real.exp (t : ℝ) - 1 / 2) * (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u) -
            (1 / 2 : ℝ) * Real.exp (2 * (t : ℝ)) *
              (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u)))
      = ε ^ 2 * ((t : ℝ) ^ (2 * H) *
          (1 - Real.exp (-(t : ℝ)) * Real.exp (t : ℝ) + Real.exp (-(t : ℝ))) +
          ((Real.exp (-2 * (t : ℝ)) * Real.exp (t : ℝ) - Real.exp (-(t : ℝ))) -
            (1 / 2 : ℝ) * Real.exp (-2 * (t : ℝ))) *
            (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u) +
          (Real.exp (-(t : ℝ)) * Real.exp (t : ℝ) -
            (1 / 2 : ℝ) * (Real.exp (-2 * (t : ℝ)) * Real.exp (2 * (t : ℝ)))) *
            (∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u))) := by ring
    _ = ε ^ 2 * ((t : ℝ) ^ (2 * H) * Real.exp (-(t : ℝ)) +
          (1 / 2 : ℝ) * ((∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp (-u)) -
            Real.exp (-2 * (t : ℝ)) * ∫ u in (0 : ℝ)..(t : ℝ), u ^ (2 * H) * Real.exp u)) := by
        rw [he1, he2, he3]; ring

/-- Intermediate second-moment bound `\eqref{e2_01_05}` (line 427):
`E[(X^ε_t)^2] ≤ ε^2 * (t^(2H) * exp (-t) + (1 / 2) * (1 - exp (-2t)) * t^(2H + 1) / (2H + 1))`. -/
theorem integral_sq_fracOrnsteinUhlenbeckStd_le_exp (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (ε : ℝ) (t : ℝ≥0) :
    ∫ ω, (fracOrnsteinUhlenbeckStd ε B t ω) ^ 2 ∂P ≤
      ε ^ 2 * ((t : ℝ) ^ (2 * H) * Real.exp (-(t : ℝ)) +
        (1 / 2 : ℝ) * (1 - Real.exp (-2 * (t : ℝ))) * ((t : ℝ) ^ (2 * H + 1) / (2 * H + 1))) := by
  rw [integral_sq_fracOrnsteinUhlenbeckStd hB hH ε t]
  refine mul_le_mul_of_nonneg_left
    (add_le_add_right ?_ ((t : ℝ) ^ (2 * H) * Real.exp (-(t : ℝ)))) (sq_nonneg ε)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2H_nn : 0 ≤ 2 * H := by linarith [hH.1]
  have h2H1_pos : 0 < 2 * H + 1 := by linarith [hH.1]
  have hcont_l :
      Continuous (fun u : ℝ ↦ u ^ (2 * H) * (Real.exp (-u) - Real.exp (u - 2 * (t : ℝ)))) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn).mul
      ((Real.continuous_exp.comp continuous_neg).sub
        (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
  have hcont_r : Continuous (fun u : ℝ ↦ (1 - Real.exp (-2 * (t : ℝ))) * u ^ (2 * H)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h2H_nn)
  have hmono := intervalIntegral.integral_mono_on t.coe_nonneg
    (hcont_l.intervalIntegrable (μ := volume) 0 (t : ℝ))
    (hcont_r.intervalIntegrable (μ := volume) 0 (t : ℝ)) fun u hu ↦ by
    have h_u_nn : 0 ≤ u ^ (2 * H) := Real.rpow_nonneg hu.1 (2 * H)
    have hphi : Real.exp (-u) - Real.exp (u - 2 * (t : ℝ)) ≤ 1 - Real.exp (-2 * (t : ℝ)) := by
      have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)
      have h2 : Real.exp (-2 * (t : ℝ)) ≤ Real.exp (u - 2 * (t : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith [hu.1])
      linarith
    calc u ^ (2 * H) * (Real.exp (-u) - Real.exp (u - 2 * (t : ℝ)))
        ≤ u ^ (2 * H) * (1 - Real.exp (-2 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hphi h_u_nn
      _ = (1 - Real.exp (-2 * (t : ℝ))) * u ^ (2 * H) := by ring
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith [hH.1] : -1 < 2 * H)),
    Real.zero_rpow h2H1_pos.ne', sub_zero] at hmono
  exact hmono

/-- **Repaired all-horizon variance upper bound (line 435)**: for every `H ∈ (0, 1]`, every
`T : ℝ≥0`, and every `t ∈ [0, T]`,
`E[(X^ε_t)^2] ≤ ε^2 * (T^(2H) + T^(2H + 1) / (2 * (2H + 1)))`. -/
theorem integral_sq_fracOrnsteinUhlenbeckStd_le_all_time (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (ε : ℝ) {t T : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (fracOrnsteinUhlenbeckStd ε B t ω) ^ 2 ∂P ≤
      ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1))) := by
  refine (integral_sq_fracOrnsteinUhlenbeckStd_le_exp hB hH ε t).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
  have h2H_nn : 0 ≤ 2 * H := by linarith [hH.1]
  have h2H1_pos : 0 < 2 * H + 1 := by linarith [hH.1]
  have htT : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
  have h1 : (t : ℝ) ^ (2 * H) * Real.exp (-(t : ℝ)) ≤ (T : ℝ) ^ (2 * H) := by
    have he : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    calc (t : ℝ) ^ (2 * H) * Real.exp (-(t : ℝ))
        ≤ (t : ℝ) ^ (2 * H) * 1 := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg t.coe_nonneg _)
      _ = (t : ℝ) ^ (2 * H) := mul_one _
      _ ≤ (T : ℝ) ^ (2 * H) := Real.rpow_le_rpow t.coe_nonneg htT h2H_nn
  have h2 : (1 / 2 : ℝ) * (1 - Real.exp (-2 * (t : ℝ))) * ((t : ℝ) ^ (2 * H + 1) / (2 * H + 1)) ≤
      (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1)) := by
    have he2 : 1 - Real.exp (-2 * (t : ℝ)) ≤ 1 := by
      linarith [Real.exp_pos (-2 * (t : ℝ))]
    have ht_pow : (t : ℝ) ^ (2 * H + 1) / (2 * H + 1) ≤ (T : ℝ) ^ (2 * H + 1) / (2 * H + 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow t.coe_nonneg htT h2H1_pos.le) h2H1_pos.le
    calc (1 / 2 : ℝ) * (1 - Real.exp (-2 * (t : ℝ))) * ((t : ℝ) ^ (2 * H + 1) / (2 * H + 1))
        ≤ (1 / 2 : ℝ) * 1 * ((T : ℝ) ^ (2 * H + 1) / (2 * H + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he2 (by norm_num)) ht_pow
            (div_nonneg (Real.rpow_nonneg t.coe_nonneg _) h2H1_pos.le) (by norm_num)
      _ = (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1)) := by
          have : 2 * H + 1 ≠ 0 := h2H1_pos.ne'
          field_simp
  linarith

/-- **Repaired Proposition 2 variance upper bound (lines 307–309)**: for `H ∈ (0, 1]` and
`T ≥ (4 * H + 2) / (4 * H + 1)` (in particular for all `T ≥ 6 / 5`),
`E[(X^ε_t)^2] ≤ ε^2 * T^(2 * H + 1)` for all `t ∈ [0, T]`. -/
theorem integral_sq_fracOrnsteinUhlenbeckStd_le_rpow (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) (ε : ℝ) {t T : ℝ≥0} (ht : t ≤ T)
    (hT : (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ)) :
    ∫ ω, (fracOrnsteinUhlenbeckStd ε B t ω) ^ 2 ∂P ≤ ε ^ 2 * (T : ℝ) ^ (2 * H + 1) := by
  refine (integral_sq_fracOrnsteinUhlenbeckStd_le_all_time hB hH ε ht).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
  have h4H1 : 0 < 4 * H + 1 := by linarith [hH.1]
  have h4H2 : 0 < 4 * H + 2 := by linarith [hH.1]
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hTH_nn : 0 ≤ (T : ℝ) ^ (2 * H) := Real.rpow_nonneg T.coe_nonneg _
  rw [Real.rpow_add_one hT_pos.ne' (2 * H)]
  have h_lin : 1 + (T : ℝ) / (2 * (2 * H + 1)) ≤ (T : ℝ) := by
    rw [div_le_iff₀ h4H1] at hT
    have h_div_le : (T : ℝ) / (2 * (2 * H + 1)) ≤ (T : ℝ) - 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  calc (T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H) * (T : ℝ) / (2 * (2 * H + 1))
      = (T : ℝ) ^ (2 * H) * (1 + (T : ℝ) / (2 * (2 * H + 1))) := by ring
    _ ≤ (T : ℝ) ^ (2 * H) * (T : ℝ) := mul_le_mul_of_nonneg_left h_lin hTH_nn

/-- **Small-horizon (`T < 1`) counterexample to `sup_{t ≤ T} E[(X^ε_t)^2] ≤ ε^2 * T^(2H + 1)`**:
at `H = 1, T = 1 / 4, ε = 1` on `linearFbm`, `1^2 * (1 / 4)^3 < E[(X^1_{1 / 4})^2]`. -/
theorem exists_small_time_variance_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ε : ℝ),
      IsFractionalBrownianMotion H B P ∧
      H ∈ Ioc (0 : ℝ) 1 ∧
      0 < T ∧ (T : ℝ) < 1 ∧ 0 < ε ∧
      ε ^ 2 * (T : ℝ) ^ (2 * H + 1) < ∫ ω, (fracOrnsteinUhlenbeckStd ε B T ω) ^ 2 ∂P := by
  refine ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance, 1, linearFbm, 1 / 4, 1,
    isFractionalBrownianMotion_linearFbm, by norm_num, by norm_num, by simp; norm_num, one_pos, ?_⟩
  rw [integral_sq_fracOrnsteinUhlenbeckStd isFractionalBrownianMotion_linearFbm
    (by norm_num) 1 (1 / 4)]
  have hT_coe : (((1 / 4 : ℝ≥0) : ℝ)) = 1 / 4 := by simp
  rw [hT_coe, show 2 * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show ((2 : ℕ) : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  simp only [Real.rpow_natCast]
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4 : ℝ),
      u ^ 2 * (Real.exp (-u) - Real.exp (u - 2 * (1 / 4 : ℝ))) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ ?_
    have h_diff : 0 ≤ Real.exp (-u) - Real.exp (u - 2 * (1 / 4 : ℝ)) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hu.2]))
    exact mul_nonneg (sq_nonneg u) h_diff
  have hexp_qtr : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  nlinarith

end FouSecondMoment

end Papers.arxiv_2408_08240
