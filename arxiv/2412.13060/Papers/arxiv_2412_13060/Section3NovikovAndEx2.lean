module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2412_13060.Section2LampertiGirsanov
public import Papers.arxiv_2412_13060.Section3LinearAndEx1

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.InverseGaussian.Transforms

/-!
# Section 3 (Part II): Example 1 Novikov Threshold, Dominated Convergence, and Example 2

This module formalizes the sharp Novikov criterion and counterexamples for Example 1, dominated
convergence for approximate stopping-time weights $\eta^\varepsilon \to \eta$ (Section 3.1),
and the exponential-threshold analysis of Example 2 in Section 3 of Khurana, Desmettre, and Buckwar
(`arXiv:2412.13060v1`).

## Main declarations

* `Papers.«arxiv-2412.13060».integral_ex1Drift_sq_le`,
  `integrable_exp_mul_of_hasLaw_linearIG_iff`, `integrable_ex1Novikov_of_sq_le`,
  `ex1Novikov_pathwise_counterexample_neg_K`, `not_integrable_ex1Novikov_bound_fig1`,
  `not_integrable_ex1Novikov_of_K_three`, `exists_gluedWiener_ex1Novikov_witness`: sharp Example 1
  Novikov criterion `(|K| + 1) ^ 2 ≤ a ^ 2` and counterexamples.
* `Papers.«arxiv-2412.13060».continuous_pathExpWeight`, `measurable_pathExpWeight`,
  `tendsto_integral_mul_pathExpWeight_of_ae_tendsto`: continuity, measurability, and dominated
  convergence of `pathExpWeight` expectations along a.e.-convergent stopping times.
* `Papers.«arxiv-2412.13060».ex2Threshold`, `ex2Gamma1`, `ex2Gamma1_eq_gamma1`,
  `ex2Gamma1_nonneg`, `ex2Gamma1_not_antitone_counterexample`, `ex2Gamma1_le_of_nonneg`,
  `antitoneOn_ex2Gamma1_Ici`, `sSup_ex2Gamma1_Ici_eq_zero`: Example 2 exponential threshold and
  monotonicity bounds.

## Source correspondence

* `arXiv:2412.13060v1`, Section 3 (lines 436–577).

## Formalization notes

1. Section 3, Example 1 (`main.tex` lines 444, 448): `∫_0^T (K + sin X_s)^2 ≤ (K + 1)^2 T` needs
   `K ≥ 0` (`K = -2`); for `τ ~ IG(-b/a, b^2)`, `E[exp (((|K|+1)^2 / 2) τ)] < ∞` iff
   `(|K| + 1)^2 ≤ a^2` (diverging at `(8/5, -1, 1/2)` and `(3, -1, 1/2)`).
2. Section 3.1, Example 2 (`main.tex` line 536): `ex2Gamma1 K a b` need not be decreasing on
   `[0, ∞)` when `b ≥ 0` (`(8/5, 3π/2, 1)`); it is antitone for `0 ≤ a ≤ π/2, 0 ≤ b, 1 ≤ K` and
   bounded above by `|a * b| * (|K| + 1)` on `[0, ∞)` for `b ≥ 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_13060

section Example1Novikov

/-- **Pathwise quadratic drift-energy bound for `ex1Drift K`**: for any `K : ℝ`, `0 ≤ T`, and
continuous path `X : ℝ → ℝ`, `∫ s in 0..T, (K + sin (X s)) ^ 2 ≤ (|K| + 1) ^ 2 * T`. -/
theorem integral_ex1Drift_sq_le (K : ℝ) {T : ℝ} (hT : 0 ≤ T) {X : ℝ → ℝ} (hX : Continuous X) :
    ∫ s in (0 : ℝ)..T, (ex1Drift K (X s)) ^ 2 ≤ (|K| + 1) ^ 2 * T := by
  have hcont : Continuous (fun s ↦ (ex1Drift K (X s)) ^ 2) :=
    ((contDiff_ex1Drift K).continuous.comp hX).pow 2
  calc ∫ s in (0 : ℝ)..T, (ex1Drift K (X s)) ^ 2
      ≤ ∫ _ in (0 : ℝ)..T, (|K| + 1) ^ 2 :=
        intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable 0 T)
          intervalIntegrable_const fun s _ ↦ by
            have habs : |ex1Drift K (X s)| ≤ |K| + 1 :=
              (abs_add_le K _).trans (add_le_add_right (Real.abs_sin_le_one _) |K|)
            nlinarith [sq_abs (ex1Drift K (X s)), abs_nonneg (ex1Drift K (X s)), abs_nonneg K]
    _ = (|K| + 1) ^ 2 * T := by simp [mul_comm]

/-- **Sharp exponential-moment threshold for `(|K| + 1) ^ 2 / 2` under a linear-boundary inverse
Gaussian law**: for `a < 0`, `b > 0`, and `τ ~ inverseGaussianMeasure (-b / a) (b ^ 2)`,
`exp (((|K| + 1) ^ 2 / 2) * τ)` is integrable iff `(|K| + 1) ^ 2 ≤ a ^ 2`. -/
theorem integrable_exp_mul_of_hasLaw_linearIG_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {a b : ℝ} (K : ℝ) (ha : a < 0) (hb : 0 < b)
    (hτ : HasLaw τ (inverseGaussianMeasure (-b / a) (b ^ 2)) P) :
    Integrable (fun ω ↦ Real.exp (((|K| + 1) ^ 2 / 2) * τ ω)) P ↔ (|K| + 1) ^ 2 ≤ a ^ 2 := by
  rw [integrable_exp_mul_of_hasLaw_inverseGaussianMeasure_iff
    (div_pos_of_neg_of_neg (neg_lt_zero.mpr hb) ha) (sq_pos_of_pos hb) hτ,
    show b ^ 2 / (2 * (-b / a) ^ 2) = a ^ 2 / 2 by field_simp [ha.ne, hb.ne']]
  constructor <;> intro h <;> linarith

private lemma measurable_indicator_prod_integral {Ω : Type*} [MeasurableSpace Ω]
    {g : ℝ × Ω → ℝ} (hg : Measurable g) {τ : Ω → ℝ} (hτ : Measurable τ) :
    Measurable (fun ω ↦ ∫ s : ℝ, {p : ℝ × Ω | 0 < p.1 ∧ p.1 ≤ τ p.2}.indicator g (s, ω)) ∧
      ∀ {ω : Ω}, 0 ≤ τ ω → ∫ s in (0 : ℝ)..(τ ω), g (s, ω) =
        ∫ s : ℝ, {p : ℝ × Ω | 0 < p.1 ∧ p.1 ≤ τ p.2}.indicator g (s, ω) := by
  have hset : MeasurableSet {p : ℝ × Ω | 0 < p.1 ∧ p.1 ≤ τ p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hτ.comp measurable_snd))
  refine ⟨(hg.indicator hset).stronglyMeasurable.integral_prod_left'.measurable, fun {ω} hω ↦ ?_⟩
  rw [intervalIntegral.integral_of_le hω, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only
  by_cases hs : s ∈ Ioc 0 (τ ω)
  · rw [indicator_of_mem hs, indicator_of_mem (show (s, ω) ∈ _ from hs)]
  · rw [indicator_of_notMem hs, indicator_of_notMem (show (s, ω) ∉ _ from hs)]

/-- **Sufficient Novikov integrability condition for `ex1Drift K`**: if `a < 0`, `b > 0`,
`(|K| + 1) ^ 2 ≤ a ^ 2`, `τ ~ inverseGaussianMeasure (-b / a) (b ^ 2)`, and `X` has measurable
marginals and continuous sample paths, then
`exp ((1 / 2) * ∫ s in 0..(τ ω), (K + sin (X s ω)) ^ 2)` is `P`-integrable. -/
theorem integrable_ex1Novikov_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {a b : ℝ} (K : ℝ) (ha : a < 0) (hb : 0 < b)
    (hK : (|K| + 1) ^ 2 ≤ a ^ 2) (hτ_meas : Measurable τ)
    (hτ : HasLaw τ (inverseGaussianMeasure (-b / a) (b ^ 2)) P)
    (hX_meas : ∀ t, Measurable (X t)) (hX_cont : ∀ ω, Continuous (X · ω)) :
    Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      ∫ s in (0 : ℝ)..(τ ω), (ex1Drift K (X s.toNNReal ω)) ^ 2)) P := by
  have hjoint : Measurable (fun p : ℝ × Ω ↦ (ex1Drift K (X p.1.toNNReal p.2)) ^ 2) :=
    (((contDiff_ex1Drift K).continuous.measurable.comp
      ((measurable_uncurry_of_continuous_of_measurable hX_cont hX_meas).comp
        (continuous_real_toNNReal.measurable.prodMap measurable_id))).pow_const 2)
  obtain ⟨hint_meas, hint_eq⟩ := measurable_indicator_prod_integral hjoint hτ_meas
  have hae_pos : ∀ᵐ ω ∂P, 0 < τ ω := by
    rw [ae_iff, show {ω | ¬ 0 < τ ω} = τ ⁻¹' Iic 0 by ext; simp,
      ← Measure.map_apply_of_aemeasurable hτ.aemeasurable measurableSet_Iic, hτ.map_eq]
    simpa only [ae_iff, not_lt, ← Iic_def] using ae_pos_inverseGaussianMeasure (-b / a) (b ^ 2)
  have hm : Measurable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      ∫ s : ℝ, {p : ℝ × Ω | 0 < p.1 ∧ p.1 ≤ τ p.2}.indicator
        (fun p ↦ (ex1Drift K (X p.1.toNNReal p.2)) ^ 2) (s, ω))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hint_meas)
  refine ((integrable_exp_mul_of_hasLaw_linearIG_iff K ha hb hτ).mpr hK).mono'
    (hm.aestronglyMeasurable.congr (hae_pos.mono fun _ hω ↦
      congrArg (fun v ↦ Real.exp ((1 / 2 : ℝ) * v)) (hint_eq hω.le).symm))
    (hae_pos.mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hbd : ∫ s in (0 : ℝ)..(τ ω), (ex1Drift K (X s.toNNReal ω)) ^ 2 ≤ (|K| + 1) ^ 2 * τ ω :=
    integral_ex1Drift_sq_le K hω.le ((hX_cont ω).comp continuous_real_toNNReal)
  linarith

/-- **Counterexample to `(K + 1) ^ 2 * T` as a pathwise bound on `∫ (ex1Drift K) ^ 2` for `K < 0`**:
`∫_0^1 (-2 + sin(-π / 2))^2 = 9 > 1 = (-2 + 1)^2 * 1`. -/
theorem ex1Novikov_pathwise_counterexample_neg_K :
    ((-2 : ℝ) + 1) ^ 2 * 1 < ∫ _ in (0 : ℝ)..1, (ex1Drift (-2) (-(Real.pi / 2))) ^ 2 := by
  simp [ex1Drift_apply, Real.sin_neg, Real.sin_pi_div_two]; norm_num

/-- **Non-integrability of the quadratic upper-bound exponential at `(K, a, b) = (8/5, -1, 1/2)`**:
`exp (((8 / 5 + 1) ^ 2 / 2) * τ)` is not integrable for
`τ ~ inverseGaussianMeasure (-(1 / 2) / (-1)) ((1 / 2) ^ 2)`. -/
theorem not_integrable_ex1Novikov_bound_fig1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ}
    (hτ : HasLaw τ (inverseGaussianMeasure (-(1 / 2 : ℝ) / (-1)) ((1 / 2 : ℝ) ^ 2)) P) :
    ¬ Integrable (fun ω ↦ Real.exp (((8 / 5 + 1 : ℝ) ^ 2 / 2) * τ ω)) P := by
  have hiff := integrable_exp_mul_of_hasLaw_linearIG_iff (8 / 5 : ℝ) (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2) hτ
  rw [show |(8 / 5 : ℝ)| = 8 / 5 by norm_num] at hiff; rw [hiff]; norm_num

/-- **Non-integrability of the `ex1Drift 3` Novikov functional at `(a, b) = (-1, 1 / 2)`**:
`exp ((1 / 2) * ∫_0^τ (3 + sin (X_s)) ^ 2 ds)` is not `P`-integrable for any continuous `X`. -/
theorem not_integrable_ex1Novikov_of_K_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hτ : HasLaw τ (inverseGaussianMeasure (-(1 / 2 : ℝ) / (-1)) ((1 / 2 : ℝ) ^ 2)) P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    ¬ Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
      ∫ s in (0 : ℝ)..(τ ω), (ex1Drift 3 (X s.toNNReal ω)) ^ 2)) P := by
  intro hint
  have hae_pos : ∀ᵐ ω ∂P, 0 < τ ω := by
    rw [ae_iff, show {ω | ¬ 0 < τ ω} = τ ⁻¹' Iic 0 by ext; simp,
      ← Measure.map_apply_of_aemeasurable hτ.aemeasurable measurableSet_Iic, hτ.map_eq]
    simpa only [ae_iff, not_lt, ← Iic_def] using
      ae_pos_inverseGaussianMeasure (-(1 / 2 : ℝ) / (-1)) ((1 / 2 : ℝ) ^ 2)
  have hlow : Integrable (fun ω ↦ Real.exp (2 * τ ω)) P := by
    refine hint.mono' (((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).comp_aemeasurable
      hτ.aemeasurable).aestronglyMeasurable) (hae_pos.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hcont : Continuous (fun s : ℝ ↦ (ex1Drift 3 (X s.toNNReal ω)) ^ 2) :=
      (((contDiff_ex1Drift 3).continuous.comp (hX_cont ω)).comp continuous_real_toNNReal).pow 2
    have hge4 : ∫ _ in (0 : ℝ)..(τ ω), (4 : ℝ) ≤
        ∫ s in (0 : ℝ)..(τ ω), (ex1Drift 3 (X s.toNNReal ω)) ^ 2 :=
      intervalIntegral.integral_mono_on hω.le intervalIntegrable_const
        (hcont.intervalIntegrable 0 (τ ω)) fun s _ ↦ by
          rw [ex1Drift_apply]; nlinarith [Real.neg_one_le_sin (X s.toNNReal ω)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge4; linarith
  have hcrit := (integrable_exp_mul_of_hasLaw_inverseGaussianMeasure_iff (by norm_num)
    (by norm_num) hτ).mp hlow
  norm_num at hcrit

/-- **Canonical Wiener-space witness for `ex1Drift` Novikov integrability and divergence**:
on `stdWienerInfinitePi` with `gluedWienerProcess`, `(a, b) = (-3, 1 / 2)` and `K = 8 / 5` yield an
integrable Novikov functional, while at `(a, b) = (-1, 1 / 2)` both the `K = 8 / 5` upper bound and
the `K = 3` Novikov functional fail to be integrable. -/
theorem exists_gluedWiener_ex1Novikov_witness :
    let τ3 := fun ω ↦ (((movingBoundaryPassageTime 0 (fun t ↦ -3 * t + 1 / 2)
      gluedWienerProcess ω).untopD 0 : ℝ≥0) : ℝ)
    let τ1 := fun ω ↦ (((movingBoundaryPassageTime 0 (fun t ↦ -1 * t + 1 / 2)
      gluedWienerProcess ω).untopD 0 : ℝ≥0) : ℝ)
    Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
        ∫ s in (0 : ℝ)..(τ3 ω), (ex1Drift (8 / 5) (gluedWienerProcess s.toNNReal ω)) ^ 2))
      stdWienerInfinitePi ∧
      ¬ Integrable (fun ω ↦ Real.exp (((8 / 5 + 1 : ℝ) ^ 2 / 2) * τ1 ω)) stdWienerInfinitePi ∧
      ¬ Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
        ∫ s in (0 : ℝ)..(τ1 ω), (ex1Drift 3 (gluedWienerProcess s.toNNReal ω)) ^ 2))
        stdWienerInfinitePi := by
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hlaw3 := hasLaw_movingBoundaryPassageTime_linear_inverseGaussianMeasure hfilt
    continuous_gluedWienerProcess gluedWienerProcess_zero (by norm_num : (-3 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hlaw1 := hasLaw_movingBoundaryPassageTime_linear_inverseGaussianMeasure hfilt
    continuous_gluedWienerProcess gluedWienerProcess_zero (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨integrable_ex1Novikov_of_sq_le (8 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    (NNReal.continuous_coe.measurable.comp ((measurable_movingBoundaryPassageTime
      measurable_gluedWienerProcess continuous_gluedWienerProcess (by fun_prop)).untopD 0))
    hlaw3 measurable_gluedWienerProcess continuous_gluedWienerProcess,
    not_integrable_ex1Novikov_bound_fig1 hlaw1,
    not_integrable_ex1Novikov_of_K_three hlaw1 continuous_gluedWienerProcess⟩

end Example1Novikov

section Section31AndExample2

private lemma tendsto_integral_mul_of_ae_tendsto_unit {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Ψ : ℝ → ℝ} {τ : Ω → ℝ} {η : Ω → ℝ}
    {ηn : ℕ → Ω → ℝ} {C : ℝ}
    (hΨτ : AEStronglyMeasurable (fun ω ↦ Ψ (τ ω)) Q) (hC : ∀ x, |Ψ x| ≤ C)
    (hηn_meas : ∀ n, AEStronglyMeasurable (ηn n) Q)
    (hηn_unit : ∀ n, ∀ᵐ ω ∂Q, 0 ≤ ηn n ω ∧ ηn n ω ≤ 1)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ ηn n ω) atTop (𝓝 (η ω))) :
    Tendsto (fun n ↦ ∫ ω, Ψ (τ ω) * ηn n ω ∂Q) atTop (𝓝 (∫ ω, Ψ (τ ω) * η ω ∂Q)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ hΨτ.mul (hηn_meas n)) (integrable_const C)
    (fun n ↦ (hηn_unit n).mono fun ω ⟨h0, h1⟩ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hC (τ ω)))
    (hlim.mono fun _ hω ↦ tendsto_const_nhds.mul hω)

private lemma continuous_exp_neg_intervalIntegral {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun t : ℝ ↦ Real.exp (-(∫ s in (0 : ℝ)..t, g s))) :=
  Real.continuous_exp.comp ((continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt).continuousAt).neg)

/-- **Pathwise time continuity of `pathExpWeight (gamma1 α β) (gamma2 α) X · ω`** for $C^1$ drift
`α`, $C^1$ boundary `β`, and a continuous sample path `X · ω`. -/
theorem continuous_pathExpWeight {Ω : Type*} {α β : ℝ → ℝ}
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : Continuous (X · ω)) :
    Continuous (fun t : ℝ≥0 ↦ pathExpWeight (gamma1 α β) (gamma2 α) X t ω) := by
  have hxt : Continuous (fun t : ℝ ↦ X t.toNNReal ω) := hX.comp continuous_real_toNNReal
  exact (continuous_exp_neg_intervalIntegral
    ((((hα.continuous.comp hβ.continuous).mul (hβ.continuous_deriv le_rfl)).neg).add
      ((((hα.continuous_deriv le_rfl).comp hxt).add
        ((hα.continuous.comp hxt).pow 2)).div_const 2))).comp NNReal.continuous_coe

/-- Measurability of `pathExpWeight (gamma1 α β) (gamma2 α) X (σ ω) ω` for $C^1$ `α`, `β`,
measurable marginals `X`, continuous sample paths, and a measurable stopping variable `σ`. -/
theorem measurable_pathExpWeight {Ω : Type*} [MeasurableSpace Ω]
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {X : ℝ≥0 → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_cont : ∀ ω, Continuous (X · ω))
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Measurable (fun ω ↦ pathExpWeight (gamma1 α β) (gamma2 α) X (σ ω) ω) := by
  have hg_meas : Measurable (fun p : ℝ × Ω ↦ gamma1 α β p.1 + gamma2 α (X p.1.toNNReal p.2)) :=
    ((((hα.continuous.comp hβ.continuous).mul
      (hβ.continuous_deriv le_rfl)).neg).measurable.comp measurable_fst).add
      (((((hα.continuous_deriv le_rfl).add (hα.continuous.pow 2)).div_const 2).measurable).comp
        ((measurable_uncurry_of_continuous_of_measurable hX_cont hX_meas).comp
          (continuous_real_toNNReal.measurable.prodMap measurable_id)))
  have hσ_meas : Measurable (fun ω ↦ (σ ω : ℝ)) := by fun_prop
  obtain ⟨hint_meas, hint_eq⟩ := measurable_indicator_prod_integral hg_meas hσ_meas
  have heq : (fun ω ↦ pathExpWeight (gamma1 α β) (gamma2 α) X (σ ω) ω) =
      fun ω ↦ Real.exp (-(∫ s : ℝ, {p : ℝ × Ω | 0 < p.1 ∧ p.1 ≤ (σ p.2 : ℝ)}.indicator
        (fun p ↦ gamma1 α β p.1 + gamma2 α (X p.1.toNNReal p.2)) (s, ω))) := by
    ext ω; rw [pathExpWeight_apply]
    exact congrArg (fun v ↦ Real.exp (-v)) (hint_eq (σ ω).coe_nonneg)
  rw [heq]; exact Real.continuous_exp.measurable.comp hint_meas.neg

private lemma aestronglyMeasurable_pathExpWeight {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {X : ℝ≥0 → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_cont : ∀ᵐ ω ∂Q, Continuous (X · ω))
    {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    AEStronglyMeasurable (fun ω ↦ pathExpWeight (gamma1 α β) (gamma2 α) X (σ ω) ω) Q := by
  classical
  let N : Set Ω := toMeasurable Q {ω | ¬ Continuous (X · ω)}
  have hN_zero : Q N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hX_cont)
  let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else X t ω
  have hX'_cont (ω : Ω) : Continuous (X' · ω) := by
    by_cases hω : ω ∈ N
    · simpa [X', hω] using continuous_const
    · simpa [X', hω] using (by by_contra hnc; exact hω (subset_toMeasurable Q _ hnc))
  refine (measurable_pathExpWeight hα hβ
    (fun t ↦ Measurable.ite (measurableSet_toMeasurable Q _) measurable_const (hX_meas t))
    hX'_cont hσ).aestronglyMeasurable.congr ?_
  refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Nᶜ, compl_mem_ae_iff.mpr hN_zero,
    fun ω (hω : ω ∉ N) ↦ ?_⟩
  have hX'_eq (s : ℝ) : X' s.toNNReal ω = X s.toNNReal ω := ite_eq_right hω
  change pathExpWeight (gamma1 α β) (gamma2 α) X' (σ ω) ω =
    pathExpWeight (gamma1 α β) (gamma2 α) X (σ ω) ω
  rw [pathExpWeight_apply, pathExpWeight_apply]; congr 2
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [hX'_eq s]

/-- **Dominated convergence of `pathExpWeight` expectations along a.e.-convergent stopping-time
approximations**: when `τn · ω → τ ω` `Q`-a.e. and `0 ≤ gamma1 α β + gamma2 α ∘ X` `Q`-a.e.,
`∫ ω, Ψ (τ ω) * pathExpWeight (gamma1 α β) (gamma2 α) X (τn n ω) ω ∂Q` converges to
`∫ ω, Ψ (τ ω) * pathExpWeight (gamma1 α β) (gamma2 α) X (τ ω) ω ∂Q`. -/
theorem tendsto_integral_mul_pathExpWeight_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {α β : ℝ → ℝ}
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {X : ℝ≥0 → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t)) (hX_cont : ∀ᵐ ω ∂Q, Continuous (X · ω))
    (hnn : ∀ᵐ ω ∂Q, ∀ s : ℝ, 0 ≤ s → 0 ≤ gamma1 α β s + gamma2 α (X s.toNNReal ω))
    {τ : Ω → ℝ≥0} (hτ_meas : Measurable τ) {τn : ℕ → Ω → ℝ≥0} (hτn_meas : ∀ n, Measurable (τn n))
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ τn n ω) atTop (𝓝 (τ ω)))
    {Ψ : ℝ → ℝ} {C : ℝ} (hΨ_meas : Measurable Ψ) (hC : ∀ x, |Ψ x| ≤ C) :
    Tendsto (fun n ↦ ∫ ω, Ψ (τ ω : ℝ) * pathExpWeight (gamma1 α β) (gamma2 α) X (τn n ω) ω ∂Q)
      atTop (𝓝 (∫ ω, Ψ (τ ω : ℝ) * pathExpWeight (gamma1 α β) (gamma2 α) X (τ ω) ω ∂Q)) := by
  refine tendsto_integral_mul_of_ae_tendsto_unit
    (hΨ_meas.comp (NNReal.continuous_coe.measurable.comp hτ_meas)).aestronglyMeasurable hC
    (fun n ↦ aestronglyMeasurable_pathExpWeight hα hβ hX_meas hX_cont (hτn_meas n))
    (fun n ↦ hnn.mono fun _ hω ↦ ⟨(pathExpWeight_pos _ _ _ _ _).le,
      pathExpWeight_le_one_of_nonneg fun s hs ↦ hω s hs.1⟩) ?_
  filter_upwards [hX_cont, hlim] with ω hω_cont hω_lim
  exact ((continuous_pathExpWeight hα hβ hω_cont).tendsto (τ ω)).comp hω_lim

/-- Exponentially decaying moving threshold `β(t) = a * exp (-b * t)`. -/
def ex2Threshold (a b t : ℝ) : ℝ := a * Real.exp (-b * t)
/-- Boundary drift-rate `γ₁(t) = a * b * exp (-b * t) * (K + sin (a * exp (-b * t)))`. -/
def ex2Gamma1 (K a b t : ℝ) : ℝ :=
  a * b * Real.exp (-b * t) * (K + Real.sin (a * Real.exp (-b * t)))
/-- Function-level unfolding of `ex2Threshold`. -/
theorem ex2Threshold_def (a b : ℝ) : ex2Threshold a b = fun t ↦ a * Real.exp (-b * t) := rfl
/-- Function-level unfolding of `ex2Gamma1`. -/
theorem ex2Gamma1_def (K a b : ℝ) :
    ex2Gamma1 K a b =
      fun t ↦ a * b * Real.exp (-b * t) * (K + Real.sin (a * Real.exp (-b * t))) := rfl
@[simp, grind =]
theorem ex2Threshold_apply (a b t : ℝ) : ex2Threshold a b t = a * Real.exp (-b * t) := rfl
@[simp, grind =]
theorem ex2Gamma1_apply (K a b t : ℝ) :
    ex2Gamma1 K a b t = a * b * Real.exp (-b * t) * (K + Real.sin (a * Real.exp (-b * t))) := rfl
/-- The exponential threshold `ex2Threshold a b` is $C^1$ on `ℝ`. -/
theorem contDiff_ex2Threshold (a b : ℝ) : ContDiff ℝ 1 (ex2Threshold a b) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
/-- `ex2Gamma1` matches the Girsanov boundary rate `-(ex1Drift K (ex2Threshold a b t) * β'(t))`. -/
theorem ex2Gamma1_eq_neg_mul_deriv (K a b t : ℝ) :
    ex2Gamma1 K a b t = -(ex1Drift K (ex2Threshold a b t) * deriv (ex2Threshold a b) t) := by
  have hderiv : HasDerivAt (ex2Threshold a b) (a * (Real.exp (-b * t) * (-b))) t :=
    (((hasDerivAt_id t).const_mul (-b)).congr_deriv (mul_one (-b))).exp.const_mul a
  rw [hderiv.deriv, ex2Gamma1_apply, ex1Drift_apply, ex2Threshold_apply]; ring
/-- Identification of `ex2Gamma1 K a b` with `gamma1 (ex1Drift K) (ex2Threshold a b)`. -/
theorem ex2Gamma1_eq_gamma1 (K a b : ℝ) :
    ex2Gamma1 K a b = gamma1 (ex1Drift K) (ex2Threshold a b) := by
  ext t; rw [gamma1_apply, ex2Gamma1_eq_neg_mul_deriv]
/-- Nonnegativity of `ex2Gamma1` whenever `(0 ≤ a * b ∧ 1 ≤ K) ∨ (a * b ≤ 0 ∧ K ≤ -1)`. -/
theorem ex2Gamma1_nonneg {K a b : ℝ} (h : (0 ≤ a * b ∧ 1 ≤ K) ∨ (a * b ≤ 0 ∧ K ≤ -1)) (t : ℝ) :
    0 ≤ ex2Gamma1 K a b t := by
  rw [ex2Gamma1_apply]
  have hexp := (Real.exp_pos (-b * t)).le
  have hlo := Real.neg_one_le_sin (a * Real.exp (-b * t))
  have hhi := Real.sin_le_one (a * Real.exp (-b * t))
  rcases h with ⟨hab, hK⟩ | ⟨hab, hK⟩
  · exact mul_nonneg (mul_nonneg hab hexp) (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hab hexp) (by linarith)
/-- **Non-monotonicity of `ex2Gamma1` on `[0, ∞)` for general `b ≥ 0`**:
at `(K, a, b) = (8 / 5, 3 * π / 2, 1)`, `0 < log 3` and `γ₁(0) < γ₁(log 3)`. -/
theorem ex2Gamma1_not_antitone_counterexample :
    0 < Real.log 3 ∧
      ex2Gamma1 (8 / 5) (3 * Real.pi / 2) 1 0 <
        ex2Gamma1 (8 / 5) (3 * Real.pi / 2) 1 (Real.log 3) ∧
      ¬ AntitoneOn (ex2Gamma1 (8 / 5) (3 * Real.pi / 2) 1) (Ici 0) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h0 : ex2Gamma1 (8 / 5) (3 * Real.pi / 2) 1 0 = 9 * Real.pi / 10 := by
    rw [ex2Gamma1_apply]; simp only [mul_zero, Real.exp_zero, mul_one]
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]; ring
  have h1 : ex2Gamma1 (8 / 5) (3 * Real.pi / 2) 1 (Real.log 3) = 13 * Real.pi / 10 := by
    rw [ex2Gamma1_apply, show Real.exp (-(1 : ℝ) * Real.log 3) = (3 : ℝ)⁻¹ by
      rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)],
      show 3 * Real.pi / 2 * (3 : ℝ)⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
  have hlt : ex2Gamma1 (8 / 5) (3 * Real.pi / 2) 1 0 <
      ex2Gamma1 (8 / 5) (3 * Real.pi / 2) 1 (Real.log 3) := by rw [h0, h1]; nlinarith [Real.pi_pos]
  exact ⟨hlog, hlt, fun hanti ↦ hlt.not_ge (hanti self_mem_Ici hlog.le hlog.le)⟩
/-- **Global upper bound on `ex2Gamma1` for `0 ≤ b` and `0 ≤ t`**:
`ex2Gamma1 K a b t ≤ |a * b| * (|K| + 1)`. -/
theorem ex2Gamma1_le_of_nonneg (K a : ℝ) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ex2Gamma1 K a b t ≤ |a * b| * (|K| + 1) := by
  have hexp_le : Real.exp (-b * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsin_le : |K + Real.sin (a * Real.exp (-b * t))| ≤ |K| + 1 :=
    (abs_add_le K _).trans (add_le_add_right (Real.abs_sin_le_one _) |K|)
  calc ex2Gamma1 K a b t ≤ |ex2Gamma1 K a b t| := le_abs_self _
    _ = |a * b| * Real.exp (-b * t) * |K + Real.sin (a * Real.exp (-b * t))| := by
        rw [ex2Gamma1_apply, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ |a * b| * 1 * (|K| + 1) := mul_le_mul
        (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) hsin_le (abs_nonneg _) (by positivity)
    _ = |a * b| * (|K| + 1) := by ring
/-- **Sufficient monotonicity condition for `ex2Gamma1` on `[0, ∞)`** (`0 ≤ a ≤ π / 2`). -/
theorem antitoneOn_ex2Gamma1_Ici {K a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi / 2)
    (hb : 0 ≤ b) (hK : 1 ≤ K) :
    AntitoneOn (ex2Gamma1 K a b) (Ici 0) := by
  intro t₁ ht₁ t₂ _ hle; rw [ex2Gamma1_apply, ex2Gamma1_apply]
  have hexp_le : Real.exp (-b * t₂) ≤ Real.exp (-b * t₁) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp1_le_one : Real.exp (-b * t₁) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht₁])
  have hsin_le : Real.sin (a * Real.exp (-b * t₂)) ≤ Real.sin (a * Real.exp (-b * t₁)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, mul_nonneg ha0 (Real.exp_pos (-b * t₂)).le])
      ((mul_le_of_le_one_right ha0 hexp1_le_one).trans ha1) (mul_le_mul_of_nonneg_left hexp_le ha0)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg ha0 hb))
    (add_le_add_right hsin_le K) (by linarith [Real.neg_one_le_sin (a * Real.exp (-b * t₂))])
    (mul_nonneg (mul_nonneg ha0 hb) (Real.exp_pos _).le)
/-- Under `0 ≤ a ≤ π / 2`, `0 ≤ b`, and `1 ≤ K`, `sSup (ex2Gamma1 K a b '' Ici 0)` occurs at `0`. -/
theorem sSup_ex2Gamma1_Ici_eq_zero {K a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi / 2)
    (hb : 0 ≤ b) (hK : 1 ≤ K) :
    sSup (ex2Gamma1 K a b '' Ici 0) = ex2Gamma1 K a b 0 := by
  have hanti := antitoneOn_ex2Gamma1_Ici ha0 ha1 hb hK
  exact le_antisymm (csSup_le ((nonempty_Ici (a := (0 : ℝ))).image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact hanti self_mem_Ici ht ht))
    (le_csSup ⟨ex2Gamma1 K a b 0, by rintro _ ⟨t, ht, rfl⟩; exact hanti self_mem_Ici ht ht⟩
      ⟨0, self_mem_Ici, rfl⟩)
end Section31AndExample2

end Papers.arxiv_2412_13060

end
