module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Balashankar, Ziteng Sun, Jonathan
   Berant, Jacob Eisenstein, Michael Collins, Adrian Hutter, Jong Lee, Chirag Nagpal, Flavien
   Prost, Aradhana Sinha, Ananda Theertha Suresh, Ahmad Beirami, "InfAlign: Inference-aware
   language model alignment", arXiv:2412.19792 (v5), https://arxiv.org/abs/2412.19792. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2412_19792.Defs

import PaperLib.InformationTheory.Divergence.CrossStackInterop.HellingerKLConversions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# KL-Regularized RL, Existence & Obstruction, and Characterization of InfAlign Solutions

This module formalizes the core RLHF and InfAlign characterization results (`sec:setup`,
`sec:calibration`, `app:proofs`) from Balashankar et al.,
*InfAlign: Inference-aware language model alignment* (`arXiv:2412.19792v5`):

## Main results

- `Papers.arxiv_2412_19792.klDiv_eq_sub_klRegRLObj`, `klRegRL_gibbs_maximizer`,
  `klRegRL_gibbs_unique`, `klRegRL_gibbs_maximizer_of_bounded`,
  `klRegRL_gibbs_unique_of_bounded`: Gibbs variational optimality and uniqueness for
  KL-regularized RL (`lem:kl_rl`, `app_proof.tex:13-18`).
- `Papers.arxiv_2412_19792.cor_no_inference_procedure`: when no inference-time procedure is
  applied (`T = fun _ μ ↦ μ`), the Gibbs policy under `calibratedReward r μ_ref` is the unique
  InfAlign maximizer (`cor:no_inference_procedure`, `main.tex:579-581`).
- `Papers.arxiv_2412_19792.disproof_existence_reward_transform_unrestricted`: counterexample
  refuting the unrestricted reward-transformation existence claim (`thm:exisitence_informal`,
  `main.tex:542-549`) via a continuous inference-time procedure on `Bool` whose unique InfAlign
  maximizer is `Measure.dirac true`, which cannot solve KL-regularized RL for any real-valued
  reward.
- `Papers.arxiv_2412_19792.exists_reward_transform_of_fullSupport`: full-support
  reward-transformation theorem (`thm:exisitence_informal`, `app_proof.tex:20-26`), constructing
  `R x' y := β * llr μStar μ_ref y` whenever `μ_ref ≪ μStar`.
- `Papers.arxiv_2412_19792.discreteKLDiv`, `discreteCalibratedReward`, `discreteWinRate`,
  `discreteInfAlignObj`, `thm_coupled_infAlign_solution`,
  `exists_reward_transform_of_differentiable`, `nonvacuity_thm_coupled_infAlign_solution`:
  finite-simplex characterization of InfAlign solutions proving strict interiority
  `∀ y, 0 < pStar y` and the coupled reward-policy equations (`lem:coupled`, `main.tex:552-561`,
  `app_proof.tex:51-82`).
-/

public section

namespace Papers.arxiv_2412_19792

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology BigOperators

section KLRegularizedRL

variable {X Y : Type*} [MeasurableSpace Y]

/-- The Gibbs policy `gibbsPolicy μ_ref r β x` coincides with Mathlib's exponential tilt
`μ_ref.tilted (fun y ↦ r x y / β)` whenever `exp (r x · / β)` is `μ_ref`-integrable. -/
theorem gibbsPolicy_eq_tilted (μ_ref : Measure Y) [IsProbabilityMeasure μ_ref]
    (r : X → Y → ℝ) (β : ℝ) (x : X)
    (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref) :
    gibbsPolicy μ_ref r β x = μ_ref.tilted (fun y ↦ r x y / β) := by
  rw [gibbsPolicy_eq_withDensity (gibbsPartition_pos hint), Measure.tilted, gibbsPartition_def]

/-- Finiteness of `klDiv μ (gibbsPolicy μ_ref r β x)` whenever `klDiv μ μ_ref ≠ ⊤` and
`r x` is `μ`-integrable. -/
theorem klDiv_gibbsPolicy_right_ne_top {μ_ref μ : Measure Y}
    [IsProbabilityMeasure μ_ref] [IsProbabilityMeasure μ] {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref)
    (hkl : klDiv μ μ_ref ≠ ⊤) (hrmu : Integrable (r x) μ) :
    klDiv μ (gibbsPolicy μ_ref r β x) ≠ ⊤ := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hkl
  rw [gibbsPolicy_eq_tilted μ_ref r β x hint]
  exact klDiv_ne_top (hμν.trans (absolutelyContinuous_tilted hint))
    (integrable_llr_tilted_right hμν (hrmu.div_const β) hllr hint)

/-- **Gibbs Variational Identity** (`lem:kl_rl`, `app_proof.tex:13-18`): for `β > 0`,
`μ_ref`-integrable `exp (r x · / β)`, finite `D_KL(μ ‖ μ_ref)`, and `μ`-integrable `r x`,
`β * D_KL(μ ‖ π*_{r, β}) = β * log Z_{μ_ref, r, β}(x) - L_{μ_ref, r, β}(μ)`. -/
theorem klDiv_eq_sub_klRegRLObj {μ_ref μ : Measure Y}
    [IsProbabilityMeasure μ_ref] [IsProbabilityMeasure μ] {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hβ : 0 < β) (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref)
    (hkl : klDiv μ μ_ref ≠ ⊤) (hrmu : Integrable (r x) μ) :
    β * (klDiv μ (gibbsPolicy μ_ref r β x)).toReal =
      β * Real.log (gibbsPartition μ_ref r β x) - klRegRLObj μ_ref r β x μ := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have : IsProbabilityMeasure (gibbsPolicy μ_ref r β x) :=
    isProbabilityMeasure_gibbsPolicy hint
  have hμt : μ ≪ μ_ref.tilted (fun y ↦ r x y / β) :=
    hμν.trans (absolutelyContinuous_tilted hint)
  have hmeas : μ Set.univ = (μ_ref.tilted (fun y ↦ r x y / β)) Set.univ := by
    rw [← gibbsPolicy_eq_tilted μ_ref r β x hint, measure_univ, measure_univ]
  rw [gibbsPolicy_eq_tilted μ_ref r β x hint, toReal_klDiv_of_measure_eq hμt hmeas,
    integral_llr_tilted_right hμν (hrmu.div_const β) hint hllr,
    ← toReal_klDiv_of_measure_eq hμν (by simp), integral_div, ← gibbsPartition_def μ_ref r β x,
    klRegRLObj_def]
  have hβ0 : β ≠ 0 := hβ.ne'
  rw [mul_add, mul_sub, mul_div_cancel₀ _ hβ0]
  ring

/-- Finiteness of `klDiv (gibbsPolicy μ_ref r β x) μ_ref` when `r x` is integrable under the Gibbs
policy. -/
theorem klDiv_gibbsPolicy_self_ne_top {μ_ref : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref)
    (hrstar : Integrable (r x) (gibbsPolicy μ_ref r β x)) :
    klDiv (gibbsPolicy μ_ref r β x) μ_ref ≠ ⊤ := by
  have hac : gibbsPolicy μ_ref r β x ≪ μ_ref := gibbsPolicy_absolutelyContinuous hint
  have hlog : llr (gibbsPolicy μ_ref r β x) μ_ref =ᵐ[gibbsPolicy μ_ref r β x]
      fun y ↦ r x y / β - Real.log (gibbsPartition μ_ref r β x) := by
    have h := hac.ae_eq (log_rnDeriv_tilted_left_self (μ := μ_ref) (f := fun y ↦ r x y / β) hint)
    rw [← gibbsPolicy_eq_tilted μ_ref r β x hint] at h
    filter_upwards [h] with y hy
    simpa [llr_def, gibbsPartition_def] using hy
  have : IsProbabilityMeasure (gibbsPolicy μ_ref r β x) := isProbabilityMeasure_gibbsPolicy hint
  exact klDiv_ne_top hac ((integrable_congr hlog).mpr ((hrstar.div_const β).sub
    (integrable_const _)))

/-- Value of the KL-regularized RL objective at the Gibbs policy: `β * log Z`. -/
theorem klRegRLObj_gibbsPolicy {μ_ref : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hβ : 0 < β) (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref)
    (hrstar : Integrable (r x) (gibbsPolicy μ_ref r β x)) :
    klRegRLObj μ_ref r β x (gibbsPolicy μ_ref r β x) =
      β * Real.log (gibbsPartition μ_ref r β x) := by
  have : IsProbabilityMeasure (gibbsPolicy μ_ref r β x) := isProbabilityMeasure_gibbsPolicy hint
  have h := klDiv_eq_sub_klRegRLObj hβ hint (klDiv_gibbsPolicy_self_ne_top hint hrstar) hrstar
  rw [klDiv_self, ENNReal.toReal_zero, mul_zero] at h
  linarith

/-- **Gibbs Optimality** (`lem:kl_rl`, `app_proof.tex:13-18`): for `β > 0`, when
`exp (r x · / β)` is `μ_ref`-integrable and `r x` is integrable under `gibbsPolicy μ_ref r β x`,
the Gibbs policy maximizes the KL-regularized RL objective `klRegRLObj μ_ref r β x`. -/
theorem klRegRL_gibbs_maximizer {μ_ref : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hβ : 0 < β) (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref)
    (hrstar : Integrable (r x) (gibbsPolicy μ_ref r β x)) :
    IsKLRegRLMaximizer μ_ref r β x (gibbsPolicy μ_ref r β x) := by
  rw [isKLRegRLMaximizer_iff]
  refine ⟨isProbabilityMeasure_gibbsPolicy hint, klDiv_gibbsPolicy_self_ne_top hint hrstar,
    hrstar, fun μ hμ hkl hrmu ↦ ?_⟩
  have hid := klDiv_eq_sub_klRegRLObj hβ hint hkl hrmu
  have hself := klRegRLObj_gibbsPolicy hβ hint hrstar
  have hnn : 0 ≤ β * (klDiv μ (gibbsPolicy μ_ref r β x)).toReal :=
    mul_nonneg hβ.le ENNReal.toReal_nonneg
  linarith

/-- **Gibbs Uniqueness** (`lem:kl_rl`, `app_proof.tex:13-18`): for `β > 0`, when
`exp (r x · / β)` is `μ_ref`-integrable and `r x` is integrable under `gibbsPolicy μ_ref r β x`,
any maximizer of `IsKLRegRLMaximizer μ_ref r β x` equals `gibbsPolicy μ_ref r β x`. -/
theorem klRegRL_gibbs_unique {μ_ref μStar : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hβ : 0 < β) (hint : Integrable (fun y ↦ Real.exp (r x y / β)) μ_ref)
    (hrstar : Integrable (r x) (gibbsPolicy μ_ref r β x))
    (hmax : IsKLRegRLMaximizer μ_ref r β x μStar) :
    μStar = gibbsPolicy μ_ref r β x := by
  rw [isKLRegRLMaximizer_iff] at hmax
  obtain ⟨hprob, hkl, hrmu, hopt⟩ := hmax
  have hgibbs := klRegRL_gibbs_maximizer hβ hint hrstar
  rw [isKLRegRLMaximizer_iff] at hgibbs
  have hle := hopt (gibbsPolicy μ_ref r β x) hgibbs.1 hgibbs.2.1 hgibbs.2.2.1
  have hid := klDiv_eq_sub_klRegRLObj hβ hint hkl hrmu
  have hself := klRegRLObj_gibbsPolicy hβ hint hrstar
  have hle0 : β * (klDiv μStar (gibbsPolicy μ_ref r β x)).toReal ≤ 0 := by linarith
  have hge0 : 0 ≤ β * (klDiv μStar (gibbsPolicy μ_ref r β x)).toReal :=
    mul_nonneg hβ.le ENNReal.toReal_nonneg
  have hzero_real : (klDiv μStar (gibbsPolicy μ_ref r β x)).toReal = 0 :=
    (mul_eq_zero.mp (le_antisymm hle0 hge0)).resolve_left hβ.ne'
  have hne_top := klDiv_gibbsPolicy_right_ne_top hint hkl hrmu
  have hzero : klDiv μStar (gibbsPolicy μ_ref r β x) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hzero_real).resolve_right hne_top
  have : IsProbabilityMeasure (gibbsPolicy μ_ref r β x) := isProbabilityMeasure_gibbsPolicy hint
  exact klDiv_eq_zero_iff.mp hzero

private lemma integrable_exp_div_of_bounded {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} {β : ℝ} (hβ : 0 < β) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    Integrable (fun y ↦ Real.exp (f y / β)) μ := by
  obtain ⟨C, hC⟩ := hbdd
  refine Integrable.of_bound ((hf.div_const β).exp.aestronglyMeasurable) (Real.exp (C / β)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self _).trans (hC y)) hβ.le)

/-- For bounded measurable `r x`, `gibbsPolicy μ_ref r β x` maximizes `IsKLRegRLMaximizer`. -/
theorem klRegRL_gibbs_maximizer_of_bounded {μ_ref : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hβ : 0 < β) (hr : Measurable (r x)) (hbdd : ∃ C : ℝ, ∀ y, |r x y| ≤ C) :
    IsKLRegRLMaximizer μ_ref r β x (gibbsPolicy μ_ref r β x) := by
  have hint := integrable_exp_div_of_bounded (μ := μ_ref) hβ hr hbdd
  have : IsProbabilityMeasure (gibbsPolicy μ_ref r β x) := isProbabilityMeasure_gibbsPolicy hint
  obtain ⟨C, hC⟩ := hbdd
  have hrstar : Integrable (r x) (gibbsPolicy μ_ref r β x) :=
    Integrable.of_bound hr.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact klRegRL_gibbs_maximizer hβ hint hrstar

/-- For bounded measurable `r x`, any maximizer of `IsKLRegRLMaximizer μ_ref r β x` equals
`gibbsPolicy μ_ref r β x`. -/
theorem klRegRL_gibbs_unique_of_bounded {μ_ref μStar : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hβ : 0 < β) (hr : Measurable (r x)) (hbdd : ∃ C : ℝ, ∀ y, |r x y| ≤ C)
    (hmax : IsKLRegRLMaximizer μ_ref r β x μStar) :
    μStar = gibbsPolicy μ_ref r β x := by
  have hint := integrable_exp_div_of_bounded (μ := μ_ref) hβ hr hbdd
  have : IsProbabilityMeasure (gibbsPolicy μ_ref r β x) := isProbabilityMeasure_gibbsPolicy hint
  obtain ⟨C, hC⟩ := hbdd
  have hrstar : Integrable (r x) (gibbsPolicy μ_ref r β x) :=
    Integrable.of_bound hr.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact klRegRL_gibbs_unique hβ hint hrstar hmax

end KLRegularizedRL

section NoInferenceProcedure

/-- **Identity Inference-Time Optimality** (`cor:no_inference_procedure`, `main.tex:579-581`):
when no inference-time procedure is applied (`T = fun _ μ ↦ μ`), `β > 0`, and `r x` is
measurable, `gibbsPolicy μ_ref (calibratedReward r μ_ref) β x` is the unique maximizer of
`IsInfAlignMaximizer (fun _ μ ↦ μ) μ_ref r β x`. -/
theorem cor_no_inference_procedure {X Y : Type*} [MeasurableSpace Y]
    {μ_ref : Measure Y} [IsProbabilityMeasure μ_ref] {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hβ : 0 < β) (hr : Measurable (r x)) :
    IsInfAlignMaximizer (fun _ μ ↦ μ) μ_ref r β x
      (gibbsPolicy μ_ref (fun x' y ↦ calibratedReward r μ_ref x' y) β x) ∧
      ∀ μ : Measure Y, IsInfAlignMaximizer (fun _ μ ↦ μ) μ_ref r β x μ →
        μ = gibbsPolicy μ_ref (fun x' y ↦ calibratedReward r μ_ref x' y) β x := by
  let R : X → Y → ℝ := fun x' y ↦ calibratedReward r μ_ref x' y
  have hR_meas : Measurable (R x) := measurable_calibratedReward hr μ_ref
  have hR_bdd : ∃ C : ℝ, ∀ y, |R x y| ≤ C := ⟨1, fun y ↦ by
    rw [abs_of_nonneg (calibratedReward_nonneg r μ_ref x y)]
    exact calibratedReward_le_one hr μ_ref y⟩
  have h_iff : ∀ μ : Measure Y,
      IsInfAlignMaximizer (fun _ ν ↦ ν) μ_ref r β x μ ↔ IsKLRegRLMaximizer μ_ref R β x μ := by
    intro μ
    rw [isInfAlignMaximizer_iff, isKLRegRLMaximizer_iff]
    constructor
    · rintro ⟨hprob, hkl, hopt⟩
      refine ⟨hprob, hkl, integrable_calibratedReward hr μ μ_ref, fun ν hν hklν _ ↦ ?_⟩
      have h1 : klRegRLObj μ_ref R β x ν = infAlignObj (fun _ ρ ↦ ρ) μ_ref r β x ν := by
        rw [klRegRLObj_def, infAlignObj_def, inferenceWinRate_def,
          winRate_eq_integral_calibratedReward hr ν μ_ref]
      have h2 : klRegRLObj μ_ref R β x μ = infAlignObj (fun _ ρ ↦ ρ) μ_ref r β x μ := by
        rw [klRegRLObj_def, infAlignObj_def, inferenceWinRate_def,
          winRate_eq_integral_calibratedReward hr μ μ_ref]
      rw [h1, h2]
      exact hopt ν hν hklν
    · rintro ⟨hprob, hkl, _, hopt⟩
      refine ⟨hprob, hkl, fun ν hν hklν ↦ ?_⟩
      have h1 : infAlignObj (fun _ ρ ↦ ρ) μ_ref r β x ν = klRegRLObj μ_ref R β x ν := by
        rw [infAlignObj_def, klRegRLObj_def, inferenceWinRate_def,
          winRate_eq_integral_calibratedReward hr ν μ_ref]
      have h2 : infAlignObj (fun _ ρ ↦ ρ) μ_ref r β x μ = klRegRLObj μ_ref R β x μ := by
        rw [infAlignObj_def, klRegRLObj_def, inferenceWinRate_def,
          winRate_eq_integral_calibratedReward hr μ μ_ref]
      rw [h1, h2]
      exact hopt ν hν hklν (integrable_calibratedReward hr ν μ_ref)
  refine ⟨(h_iff _).mpr (klRegRL_gibbs_maximizer_of_bounded hβ hR_meas hR_bdd), fun μ hμ ↦ ?_⟩
  exact klRegRL_gibbs_unique_of_bounded hβ hR_meas hR_bdd ((h_iff μ).mp hμ)

end NoInferenceProcedure

section Lemma1DisproofAndRepair

private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]

private lemma fairBoolMeasure_apply_false : fairBoolMeasure {false} = (1 / 2 : ℝ≥0∞) := by
  simp [fairBoolMeasure, Measure.dirac_apply' _ (measurableSet_singleton false)]

private lemma fairBoolMeasure_apply_true : fairBoolMeasure {true} = (1 / 2 : ℝ≥0∞) := by
  simp [fairBoolMeasure, Measure.dirac_apply' _ (measurableSet_singleton true)]

private noncomputable def sqrtBoolProc : Unit → Measure Bool → Measure Bool :=
  fun _ μ ↦
    ENNReal.ofReal (Real.sqrt (μ.real {false})) • Measure.dirac false +
      ENNReal.ofReal (1 - Real.sqrt (μ.real {false})) • Measure.dirac true

private def boolReward : Unit → Bool → ℝ := fun _ b ↦ if b then 1 else 0

private lemma negMulLog_add_negMulLog_one_sub_le_three_sqrt {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.negMulLog p + Real.negMulLog (1 - p) ≤ 3 * Real.sqrt p := by
  have h1 : Real.negMulLog (1 - p) ≤ p := by
    linarith [Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hp1)]
  have hsqrt_le_one : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  have h2 : p ≤ Real.sqrt p := by
    calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0).symm
      _ ≤ 1 * Real.sqrt p := mul_le_mul_of_nonneg_right hsqrt_le_one (Real.sqrt_nonneg p)
      _ = Real.sqrt p := one_mul _
  have h3 : Real.negMulLog p ≤ 2 * Real.sqrt p := by
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      have hmul : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
      have hlog : Real.log p = 2 * Real.log (Real.sqrt p) := by
        nth_rw 1 [← hmul]
        rw [Real.log_mul hs_pos.ne' hs_pos.ne']
        ring
      have hneg : Real.negMulLog p = 2 * Real.sqrt p * Real.negMulLog (Real.sqrt p) := by
        simp only [Real.negMulLog_def]
        rw [hlog]
        nth_rw 1 [← hmul]
        ring
      have hle1 : Real.negMulLog (Real.sqrt p) ≤ 1 := by
        linarith [Real.negMulLog_le_one_sub_self hs_pos.le]
      rw [hneg]
      nlinarith [hs_pos.le]
  linarith

private lemma rnDeriv_apply_eq_div {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) (y : Y)
    (hνy : 0 < ν.real {y}) :
    (μ.rnDeriv ν y).toReal = μ.real {y} / ν.real {y} := by
  have hdens : μ {y} = (ν.withDensity (μ.rnDeriv ν)) {y} := by
    rw [Measure.withDensity_rnDeriv_eq μ ν hμν]
  rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac' _ (Measure.measurable_rnDeriv μ ν),
    smul_eq_mul] at hdens
  have hreal := congrArg ENNReal.toReal hdens
  rw [← measureReal_def, ENNReal.toReal_mul, ← measureReal_def] at hreal
  exact eq_div_of_mul_eq hνy.ne' (by linarith)

private lemma bool_measureReal_true {μ : Measure Bool} [IsProbabilityMeasure μ] :
    μ.real {true} = 1 - μ.real {false} := by
  have hcompl : ({true} : Set Bool) = ({false} : Set Bool)ᶜ := by
    ext b; cases b <;> simp
  rw [hcompl]
  have hadd := measureReal_add_measureReal_compl (μ := μ) (measurableSet_singleton false)
  rw [probReal_univ] at hadd
  linarith

private lemma bool_ac_fair (μ : Measure Bool) : μ ≪ fairBoolMeasure := by
  intro s hs
  have hemp : s = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro b hb
    have hle : fairBoolMeasure {b} ≤ fairBoolMeasure s :=
      measure_mono (Set.singleton_subset_iff.mpr hb)
    rw [hs] at hle
    cases b
    · rw [fairBoolMeasure_apply_false] at hle; norm_num at hle
    · rw [fairBoolMeasure_apply_true] at hle; norm_num at hle
  simp [hemp]

private lemma toReal_klDiv_fairBoolMeasure (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (klDiv μ fairBoolMeasure).toReal =
      Real.log 2 - (Real.negMulLog (μ.real {false}) + Real.negMulLog (1 - μ.real {false})) := by
  have := isProbabilityMeasure_fairBoolMeasure
  have hac := bool_ac_fair μ
  rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul, llr_def]
  have hf_real : fairBoolMeasure.real {false} = 1 / 2 := by
    rw [measureReal_def, fairBoolMeasure_apply_false]; norm_num
  have ht_real : fairBoolMeasure.real {true} = 1 / 2 := by
    rw [measureReal_def, fairBoolMeasure_apply_true]; norm_num
  rw [rnDeriv_apply_eq_div hac true (by rw [ht_real]; norm_num),
    rnDeriv_apply_eq_div hac false (by rw [hf_real]; norm_num),
    bool_measureReal_true, hf_real, ht_real]
  set p := μ.real {false}
  have hp_mul_div : ∀ q : ℝ, 0 ≤ q →
      q * Real.log (q / (1 / 2)) = Real.log 2 * q - Real.negMulLog q := by
    intro q hq
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      rw [div_div_eq_mul_div, div_one, Real.log_mul hq_pos.ne' (by norm_num),
        Real.negMulLog_def]
      ring
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [hp_mul_div p hp0, hp_mul_div (1 - p) (sub_nonneg.mpr hp1)]
  ring

private lemma sqrtBoolProc_prob (μ : Measure Bool) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sqrtBoolProc () μ) := by
  constructor
  have hp1 : μ.real {false} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hs0 : 0 ≤ Real.sqrt (μ.real {false}) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ 1 - Real.sqrt (μ.real {false}) :=
    sub_nonneg.mpr (Real.sqrt_le_one.mpr hp1)
  rw [sqrtBoolProc, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hs0 hs1]
  simp

private lemma sqrtBoolProc_real_false (μ : Measure Bool) :
    (sqrtBoolProc () μ).real {false} = Real.sqrt (μ.real {false}) := by
  rw [measureReal_def, sqrtBoolProc, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Measure.dirac_apply' _ (measurableSet_singleton false)]
  simp [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma sqrtBoolProc_real_true (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (sqrtBoolProc () μ).real {true} = 1 - Real.sqrt (μ.real {false}) := by
  have := sqrtBoolProc_prob μ
  rw [bool_measureReal_true, sqrtBoolProc_real_false]

private lemma inferenceWinRate_sqrtBoolProc (μ : Measure Bool) [IsProbabilityMeasure μ] :
    inferenceWinRate sqrtBoolProc boolReward μ fairBoolMeasure () =
      (1 + Real.sqrt (1 / 2)) / 2 - (1 / 2 : ℝ) * Real.sqrt (μ.real {false}) := by
  have := isProbabilityMeasure_fairBoolMeasure
  have := sqrtBoolProc_prob μ
  have := sqrtBoolProc_prob fairBoolMeasure
  have hr : Measurable (boolReward ()) := Measurable.of_discrete
  rw [inferenceWinRate_eq_sum_calibratedReward sqrtBoolProc hr μ fairBoolMeasure]
  simp only [Fintype.sum_bool]
  have href_f : (sqrtBoolProc () fairBoolMeasure).real {false} = Real.sqrt (1 / 2) := by
    rw [sqrtBoolProc_real_false, measureReal_def, fairBoolMeasure_apply_false]
    norm_num
  have href_t : (sqrtBoolProc () fairBoolMeasure).real {true} = 1 - Real.sqrt (1 / 2) := by
    rw [sqrtBoolProc_real_true, measureReal_def, fairBoolMeasure_apply_false]
    norm_num
  have hcal_f : calibratedReward boolReward (sqrtBoolProc () fairBoolMeasure) () false =
      Real.sqrt (1 / 2) / 2 := by
    rw [calibratedReward_def, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, smul_eq_mul, winIndicator_def, boolReward,
      Bool.false_eq_true, ↓reduceIte]
    rw [href_f, href_t]
    norm_num
    ring
  have hcal_t : calibratedReward boolReward (sqrtBoolProc () fairBoolMeasure) () true =
      (1 + Real.sqrt (1 / 2)) / 2 := by
    rw [calibratedReward_def, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, smul_eq_mul, winIndicator_def, boolReward,
      Bool.false_eq_true, ↓reduceIte]
    rw [href_f, href_t]
    norm_num
    ring
  rw [hcal_f, hcal_t, sqrtBoolProc_real_false, sqrtBoolProc_real_true]
  ring

private lemma eq_dirac_true_of_isInfAlignMax_sqrtBoolProc {μ : Measure Bool}
    (hμ : IsInfAlignMaximizer sqrtBoolProc fairBoolMeasure boolReward (1 / 10) () μ) :
    μ = Measure.dirac true := by
  have := isProbabilityMeasure_fairBoolMeasure
  rw [isInfAlignMaximizer_iff] at hμ
  obtain ⟨hprob, _, hopt⟩ := hμ
  have hle := hopt (Measure.dirac true) inferInstance
    (klDiv_ne_top (bool_ac_fair _) Integrable.of_finite)
  rw [infAlignObj_def, infAlignObj_def, inferenceWinRate_sqrtBoolProc,
    inferenceWinRate_sqrtBoolProc, toReal_klDiv_fairBoolMeasure, toReal_klDiv_fairBoolMeasure]
    at hle
  have hdirac_f : (Measure.dirac true : Measure Bool).real {false} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton false)]
    simp
  rw [hdirac_f, Real.sqrt_zero, sub_zero, Real.negMulLog_zero, Real.negMulLog_one] at hle
  have hp0 : 0 ≤ μ.real {false} := measureReal_nonneg
  have hp1 : μ.real {false} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hbd := negMulLog_add_negMulLog_one_sub_le_three_sqrt hp0 hp1
  have hp_zero : μ.real {false} = 0 := by
    by_contra hne
    have hp_pos : 0 < μ.real {false} := lt_of_le_of_ne hp0 (Ne.symm hne)
    have hs_pos : 0 < Real.sqrt (μ.real {false}) := Real.sqrt_pos.mpr hp_pos
    linarith
  have hμf0 : μ {false} = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {false}), ← measureReal_def, hp_zero,
      ENNReal.ofReal_zero]
  have hμt1 : μ {true} = 1 := by
    have ht_real : μ.real {true} = 1 := by rw [bool_measureReal_true, hp_zero, sub_zero]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {true}), ← measureReal_def, ht_real,
      ENNReal.ofReal_one]
  ext s _
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hs_univ : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [hs_univ, measure_univ]
    simp
  · have hs_t : s = {true} := by ext b; cases b <;> simp [ht, hf]
    simp [hs_t, hμt1]
  · have hs_f : s = {false} := by ext b; cases b <;> simp [ht, hf]
    simp [hs_f, hμf0]
  · have hs_empty : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [hs_empty]

/-- **Counterexample to Unrestricted Reward-Transformation Existence** (`thm:exisitence_informal`,
`main.tex:542-549`): there exist a full-support probability prior `μ_ref`, measurable bounded reward
`r`, parameter `β > 0`, and continuous probability-preserving inference-time procedure `T` on
`Bool` such that `Measure.dirac true` is the unique `IsInfAlignMaximizer`, while no real-valued
reward function `R` can make a KL-regularized RL maximizer solve the InfAlign problem. -/
theorem disproof_existence_reward_transform_unrestricted :
    ∃ (μ_ref : Measure Bool) (r : Unit → Bool → ℝ)
      (T : Unit → Measure Bool → Measure Bool) (β : ℝ),
      IsProbabilityMeasure μ_ref ∧
      (∀ x μ, IsProbabilityMeasure μ → IsProbabilityMeasure (T x μ)) ∧
      Measurable (r ()) ∧
      0 < β ∧
      Continuous (fun p : ℝ ↦ (T () (ENNReal.ofReal p • Measure.dirac false +
        ENNReal.ofReal (1 - p) • Measure.dirac true)).real {false}) ∧
      IsInfAlignMaximizer T μ_ref r β () (Measure.dirac true) ∧
      (∀ μ : Measure Bool, IsInfAlignMaximizer T μ_ref r β () μ → μ = Measure.dirac true) ∧
      (∀ R : Unit → Bool → ℝ, ∀ μStar : Measure Bool,
        IsKLRegRLMaximizer μ_ref R β () μStar → ¬ IsInfAlignMaximizer T μ_ref r β () μStar) := by
  have := isProbabilityMeasure_fairBoolMeasure
  refine ⟨fairBoolMeasure, boolReward, sqrtBoolProc, (1 / 10 : ℝ),
    isProbabilityMeasure_fairBoolMeasure, fun _ μ _ ↦ sqrtBoolProc_prob μ,
    Measurable.of_discrete, by norm_num, ?_, ?_, ?_, ?_⟩
  · have hcont_eq : (fun p : ℝ ↦ (sqrtBoolProc () (ENNReal.ofReal p • Measure.dirac false +
        ENNReal.ofReal (1 - p) • Measure.dirac true)).real {false}) =
        fun p : ℝ ↦ Real.sqrt (max 0 p) := by
      ext p
      have hm : (ENNReal.ofReal p • Measure.dirac false +
          ENNReal.ofReal (1 - p) • Measure.dirac true).real {false} = max 0 p := by
        rw [measureReal_def, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (measurableSet_singleton false),
          Measure.dirac_apply' _ (measurableSet_singleton false)]
        simp [ENNReal.toReal_ofReal', max_comm]
      rw [measureReal_def, sqrtBoolProc, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton false),
        Measure.dirac_apply' _ (measurableSet_singleton false)]
      simp [hm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [hcont_eq]
    exact (continuous_const.max continuous_id).sqrt
  · rw [isInfAlignMaximizer_iff]
    refine ⟨inferInstance, klDiv_ne_top (bool_ac_fair _) Integrable.of_finite, ?_⟩
    intro μ hμ _
    rw [infAlignObj_def, infAlignObj_def, inferenceWinRate_sqrtBoolProc,
      inferenceWinRate_sqrtBoolProc, toReal_klDiv_fairBoolMeasure, toReal_klDiv_fairBoolMeasure]
    have hdirac_f : (Measure.dirac true : Measure Bool).real {false} = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton false)]
      simp
    rw [hdirac_f, Real.sqrt_zero, sub_zero, Real.negMulLog_zero, Real.negMulLog_one]
    have hp0 : 0 ≤ μ.real {false} := measureReal_nonneg
    have hp1 : μ.real {false} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hbd := negMulLog_add_negMulLog_one_sub_le_three_sqrt hp0 hp1
    have hs0 : 0 ≤ Real.sqrt (μ.real {false}) := Real.sqrt_nonneg _
    linarith
  · exact fun _ hμ ↦ eq_dirac_true_of_isInfAlignMax_sqrtBoolProc hμ
  · intro R μStar hkl hinf
    have hμ_eq := eq_dirac_true_of_isInfAlignMax_sqrtBoolProc hinf
    have hR_bdd : ∃ C : ℝ, ∀ b, |R () b| ≤ C :=
      ⟨max |R () false| |R () true|, fun b ↦ by cases b <;> simp⟩
    have hgibbs_eq := klRegRL_gibbs_unique_of_bounded (by norm_num) Measurable.of_discrete
      hR_bdd hkl
    have hint := integrable_exp_div_of_bounded (μ := fairBoolMeasure) (β := 1 / 10)
      (by norm_num) Measurable.of_discrete hR_bdd
    have hfalse_pos : 0 < gibbsPolicy fairBoolMeasure R (1 / 10) () {false} := by
      rw [gibbsPolicy_eq_withDensity (gibbsPartition_pos hint),
        withDensity_apply _ (measurableSet_singleton false), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete,
        smul_eq_mul, fairBoolMeasure_apply_false]
      exact ENNReal.mul_pos (by norm_num)
        (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (gibbsPartition_pos hint))).ne'
    rw [← hgibbs_eq, hμ_eq] at hfalse_pos
    simp at hfalse_pos

/-- **Full-Support Reward-Transformation Theorem** (`thm:exisitence_informal`,
`app_proof.tex:20-26`): for `β > 0`, given an InfAlign maximizer `μStar` with full support
relative to `μ_ref` (`μ_ref ≪ μStar`), taking `R x' y := β * llr μStar μ_ref y` yields
`gibbsPolicy μ_ref R β x = μStar` and makes `μStar` the unique maximizer of KL-regularized RL
under `R`. -/
theorem exists_reward_transform_of_fullSupport {X Y : Type*} [MeasurableSpace Y]
    {T : X → Measure Y → Measure Y} {μ_ref μStar : Measure Y} [IsProbabilityMeasure μ_ref]
    {r : X → Y → ℝ} {β : ℝ} {x : X}
    (hβ : 0 < β) (hmax : IsInfAlignMaximizer T μ_ref r β x μStar) (hsupp : μ_ref ≪ μStar) :
    ∃ R : X → Y → ℝ,
      IsKLRegRLMaximizer μ_ref R β x μStar ∧
        gibbsPolicy μ_ref R β x = μStar ∧
        ∀ μ : Measure Y, IsKLRegRLMaximizer μ_ref R β x μ →
          μ = μStar ∧ IsInfAlignMaximizer T μ_ref r β x μ := by
  have hmax' := hmax
  rw [isInfAlignMaximizer_iff] at hmax'
  obtain ⟨hprob, hkl, _⟩ := hmax'
  have : IsProbabilityMeasure μStar := hprob
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  let R : X → Y → ℝ := fun _ y ↦ β * llr μStar μ_ref y
  have hexp_ae : (fun y ↦ Real.exp (R x y / β)) =ᵐ[μ_ref]
      fun y ↦ (μStar.rnDeriv μ_ref y).toReal := by
    filter_upwards [exp_llr_of_ac' μStar μ_ref hsupp] with y hy
    simpa [R, mul_div_cancel_left₀ _ hβ.ne'] using hy
  have hint : Integrable (fun y ↦ Real.exp (R x y / β)) μ_ref :=
    (integrable_congr hexp_ae).mpr Measure.integrable_toReal_rnDeriv
  have hZ : gibbsPartition μ_ref R β x = 1 := by
    rw [gibbsPartition_def, integral_congr_ae hexp_ae, Measure.integral_toReal_rnDeriv hac,
      probReal_univ]
  have hgibbs : gibbsPolicy μ_ref R β x = μStar := by
    rw [gibbsPolicy_eq_withDensity (gibbsPartition_pos hint), hZ]
    have hdens : (fun y ↦ ENNReal.ofReal (Real.exp (R x y / β) / 1)) =ᵐ[μ_ref]
        μStar.rnDeriv μ_ref := by
      filter_upwards [hexp_ae, Measure.rnDeriv_lt_top μStar μ_ref] with y hy hlt
      rw [div_one, hy, ENNReal.ofReal_toReal hlt.ne]
    rw [withDensity_congr_ae hdens, Measure.withDensity_rnDeriv_eq μStar μ_ref hac]
  have hR_int : Integrable (R x) (gibbsPolicy μ_ref R β x) := by
    rw [hgibbs]
    exact hllr.const_mul β
  have hKLmax : IsKLRegRLMaximizer μ_ref R β x μStar := by
    rw [← hgibbs]
    exact klRegRL_gibbs_maximizer hβ hint hR_int
  refine ⟨R, hKLmax, hgibbs, fun μ hμ ↦ ?_⟩
  have heq : μ = μStar := by
    rw [← hgibbs]
    exact klRegRL_gibbs_unique hβ hint hR_int hμ
  exact ⟨heq, heq ▸ hmax⟩

end Lemma1DisproofAndRepair

section CoupledCharacterization

/-- Discrete KL divergence `D_KL(p ‖ q) = ∑ y, if p y = 0 then 0 else p y * log (p y / q y)` on a
finite type `Y`, recalling canonical `InformationTheory.discreteKLDiv`. -/
noncomputable abbrev discreteKLDiv {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv p q

theorem discreteKLDiv_def {Y : Type*} [Fintype Y] (p q : Y → ℝ) :
    discreteKLDiv p q = ∑ y : Y, if p y = 0 then 0 else p y * Real.log (p y / q y) :=
  InformationTheory.discreteKLDiv_def p q

theorem discreteKLDiv_eq_sum {Y : Type*} [Fintype Y] (p q : Y → ℝ) :
    discreteKLDiv p q = ∑ y : Y, p y * Real.log (p y / q y) :=
  InformationTheory.discreteKLDiv_eq_sum p q

/-- Discrete calibrated reward `C_{r, q}(x, y) = ∑ z, q z * w_r(y, z | x)`. -/
noncomputable def discreteCalibratedReward {X Y : Type*} [Fintype Y]
    (r : X → Y → ℝ) (q : Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ z : Y, q z * winIndicator r x y z

theorem discreteCalibratedReward_def {X Y : Type*} [Fintype Y]
    (r : X → Y → ℝ) (q : Y → ℝ) (x : X) (y : Y) :
    discreteCalibratedReward r q x y = ∑ z : Y, q z * winIndicator r x y z := by
  rfl

/-- Discrete win rate `W_r(p ≻ q | x) = ∑ y, p y * C_{r, q}(x, y)`. -/
noncomputable def discreteWinRate {X Y : Type*} [Fintype Y]
    (r : X → Y → ℝ) (x : X) (p q : Y → ℝ) : ℝ :=
  ∑ y : Y, p y * discreteCalibratedReward r q x y

theorem discreteWinRate_def {X Y : Type*} [Fintype Y]
    (r : X → Y → ℝ) (x : X) (p q : Y → ℝ) :
    discreteWinRate r x p q = ∑ y : Y, p y * discreteCalibratedReward r q x y := by
  rfl

/-- Discrete InfAlign objective `W_r(T p ≻ T p_ref | x) - β D_KL(p ‖ p_ref)`. -/
noncomputable def discreteInfAlignObj {X Y : Type*} [Fintype Y]
    (T : (Y → ℝ) → (Y → ℝ)) (p_ref : Y → ℝ) (r : X → Y → ℝ) (x : X) (β : ℝ)
    (p : Y → ℝ) : ℝ :=
  discreteWinRate r x (T p) (T p_ref) - β * discreteKLDiv p p_ref

theorem discreteInfAlignObj_def {X Y : Type*} [Fintype Y]
    (T : (Y → ℝ) → (Y → ℝ)) (p_ref : Y → ℝ) (r : X → Y → ℝ) (x : X) (β : ℝ)
    (p : Y → ℝ) :
    discreteInfAlignObj T p_ref r x β p =
      discreteWinRate r x (T p) (T p_ref) - β * discreteKLDiv p p_ref := by
  rfl

section Bridges

variable {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma toPMF_toMeasure_real_singleton {p : Y → ℝ} (hp : IsProbDist p) (y : Y) :
    hp.toPMF.toMeasure.real {y} = p y := by
  rw [measureReal_def, hp.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y),
    hp.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg y)]

private lemma toPMF_toMeasure_ac_of_pos {p q : Y → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ y, 0 < q y) :
    hp.toPMF.toMeasure ≪ hq.toPMF.toMeasure := by
  intro s hs
  have hemp : s = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hle : hq.toPMF.toMeasure {y} ≤ hq.toPMF.toMeasure s :=
      measure_mono (Set.singleton_subset_iff.mpr hy)
    rw [hs, hq.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y),
      hq.toPMF_apply] at hle
    exact (ENNReal.ofReal_pos.mpr (hq_pos y)).not_ge hle
  simp [hemp]

/-- Bridge between `discreteKLDiv` and measure-theoretic `InformationTheory.klDiv`. -/
theorem discreteKLDiv_eq_toReal_klDiv {p q : Y → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ y, 0 < q y) :
    klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure ≠ ⊤ ∧
      discreteKLDiv p q = (klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure).toReal := by
  have hac := toPMF_toMeasure_ac_of_pos hp hq hq_pos
  refine ⟨klDiv_ne_top hac Integrable.of_finite, ?_⟩
  have hbridge := InformationTheory.DivergenceInterop.discreteKLDiv_eq_toReal_klDiv
    (μ := hp.toPMF.toMeasure) (ν := hq.toPMF.toMeasure) hac
  have hp_eq : (fun y ↦ hp.toPMF.toMeasure.real {y}) = p :=
    funext (toPMF_toMeasure_real_singleton hp)
  have hq_eq : (fun y ↦ hq.toPMF.toMeasure.real {y}) = q :=
    funext (toPMF_toMeasure_real_singleton hq)
  rw [hp_eq, hq_eq] at hbridge
  exact hbridge

/-- Bridge between `discreteCalibratedReward` and `calibratedReward`. -/
theorem discreteCalibratedReward_eq_calibratedReward (r : X → Y → ℝ) {q : Y → ℝ}
    (hq : IsProbDist q) (x : X) (y : Y) :
    discreteCalibratedReward r q x y = calibratedReward r hq.toPMF.toMeasure x y := by
  rw [discreteCalibratedReward_def, calibratedReward_def, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul, toPMF_toMeasure_real_singleton hq z]

/-- Bridge between `discreteWinRate` and `winRate`. -/
theorem discreteWinRate_eq_winRate (r : X → Y → ℝ) (x : X) {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    discreteWinRate r x p q = winRate r hp.toPMF.toMeasure hq.toPMF.toMeasure x := by
  rw [discreteWinRate_def,
    winRate_eq_integral_calibratedReward Measurable.of_discrete
      hp.toPMF.toMeasure hq.toPMF.toMeasure,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, toPMF_toMeasure_real_singleton hp y,
    discreteCalibratedReward_eq_calibratedReward r hq x y]

/-- Bridge between `discreteInfAlignObj` and `infAlignObj`. -/
theorem discreteInfAlignObj_eq_infAlignObj (TM : X → Measure Y → Measure Y)
    (T : (Y → ℝ) → (Y → ℝ)) (r : X → Y → ℝ) (x : X) (β : ℝ)
    {p p_ref : Y → ℝ} (hp : IsProbDist p) (hp_ref : IsProbDist p_ref)
    (hp_ref_pos : ∀ y, 0 < p_ref y)
    (hTp : IsProbDist (T p)) (hTp_ref : IsProbDist (T p_ref))
    (hTMp : TM x hp.toPMF.toMeasure = hTp.toPMF.toMeasure)
    (hTMref : TM x hp_ref.toPMF.toMeasure = hTp_ref.toPMF.toMeasure) :
    discreteInfAlignObj T p_ref r x β p =
      infAlignObj TM hp_ref.toPMF.toMeasure r β x hp.toPMF.toMeasure := by
  rw [discreteInfAlignObj_def, infAlignObj_def, inferenceWinRate_def, hTMp, hTMref,
    discreteWinRate_eq_winRate r x hTp hTp_ref,
    (discreteKLDiv_eq_toReal_klDiv hp hp_ref hp_ref_pos).2]

end Bridges

private lemma perturb_isProbDist {Y : Type*} [Fintype Y] [DecidableEq Y]
    {pStar : Y → ℝ} (hpStar : IsProbDist pStar) (y y₀ : Y) (t : ℝ)
    (hy : 0 ≤ pStar y + t) (hy₀ : 0 ≤ pStar y₀ - t) :
    IsProbDist (pStar + t • (Pi.single y (1 : ℝ) - Pi.single y₀ (1 : ℝ))) := by
  rw [isProbDist_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    by_cases hzy : z = y <;> by_cases hzy₀ : z = y₀
    · subst hzy; subst hzy₀; simp [hpStar.nonneg z]
    · subst hzy; simpa [hzy₀] using hy
    · subst hzy₀; simpa [hzy, sub_eq_add_neg] using hy₀
    · simp [hzy, hzy₀, hpStar.nonneg z]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, hpStar.sum_eq_one, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp

private lemma hasDerivAt_mul_log_div {q u₀ : ℝ} (hq : q ≠ 0) (hu₀ : 0 < u₀) :
    HasDerivAt (fun u : ℝ ↦ u * Real.log (u / q)) (Real.log (u₀ / q) + 1) u₀ := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u * Real.log q)
      (Real.log u₀ + 1 - Real.log q) u₀ :=
    (Real.hasDerivAt_mul_log hu₀.ne').sub
      (by simpa using (hasDerivAt_id u₀).mul_const (Real.log q))
  have h2 : (fun u : ℝ ↦ u * Real.log (u / q)) =ᶠ[𝓝 u₀]
      fun u : ℝ ↦ u * Real.log u - u * Real.log q := by
    filter_upwards [eventually_gt_nhds hu₀] with u hu
    rw [Real.log_div hu.ne' hq]
    ring
  have heq : Real.log u₀ + 1 - Real.log q = Real.log (u₀ / q) + 1 := by
    rw [Real.log_div hu₀.ne' hq]
    ring
  rw [← heq]
  exact h1.congr_of_eventuallyEq h2

private lemma hasFDerivAt_discreteWinRate {X Y : Type*} [Fintype Y]
    {T : (Y → ℝ) → (Y → ℝ)} {p_ref pStar : Y → ℝ} {r : X → Y → ℝ} {x : X}
    (hdiff : ∀ z, DifferentiableAt ℝ (fun p ↦ T p z) pStar) :
    HasFDerivAt (fun p ↦ discreteWinRate r x (T p) (T p_ref))
      (∑ z : Y, discreteCalibratedReward r (T p_ref) x z • fderiv ℝ (fun p ↦ T p z) pStar)
      pStar := by
  have hfun : (fun p ↦ discreteWinRate r x (T p) (T p_ref)) =
      ∑ z : Y, fun p ↦ discreteCalibratedReward r (T p_ref) x z * T p z := by
    ext p
    simp [discreteWinRate_def, mul_comm]
  rw [hfun]
  exact HasFDerivAt.sum fun z _ ↦ ((hdiff z).hasFDerivAt).const_mul _

private lemma strict_interiority_of_infAlignMax {X Y : Type*} [Fintype Y]
    {T : (Y → ℝ) → (Y → ℝ)} {p_ref pStar : Y → ℝ} {r : X → Y → ℝ} {x : X} {β : ℝ}
    (hβ : 0 < β) (hp_ref_pos : ∀ y, 0 < p_ref y) (hpStar : IsProbDist pStar)
    (hmax : ∀ p, IsProbDist p →
      discreteInfAlignObj T p_ref r x β p ≤ discreteInfAlignObj T p_ref r x β pStar)
    (hdiff : ∀ z, DifferentiableAt ℝ (fun p ↦ T p z) pStar) :
    ∀ y, 0 < pStar y := by
  classical
  intro y
  by_contra hle
  have hy0 : pStar y = 0 := le_antisymm (not_lt.mp hle) (hpStar.nonneg y)
  obtain ⟨y₀, hy₀_pos⟩ := hpStar.exists_pos
  have hy_ne : y ≠ y₀ := fun h ↦ by subst h; linarith
  let v : Y → ℝ := Pi.single y (1 : ℝ) - Pi.single y₀ (1 : ℝ)
  let γ : ℝ → Y → ℝ := fun t ↦ pStar + t • v
  let φ : (Y → ℝ) → ℝ := fun p ↦ discreteWinRate r x (T p) (T p_ref)
  have hφ := hasFDerivAt_discreteWinRate (r := r) (x := x) (p_ref := p_ref) hdiff
  have hγ : HasDerivAt γ v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add pStar
    simpa [γ] using h
  have hγ0 : γ 0 = pStar := by simp [γ]
  have hφ_at : HasFDerivAt φ
      (∑ z : Y, discreteCalibratedReward r (T p_ref) x z • fderiv ℝ (fun p ↦ T p z) pStar)
      (γ 0) := by
    rw [hγ0]
    exact hφ
  have hφγ : HasDerivAt (fun t ↦ φ (γ t))
      ((∑ z : Y, discreteCalibratedReward r (T p_ref) x z •
        fderiv ℝ (fun p ↦ T p z) pStar) v) 0 :=
    hφ_at.comp_hasDerivAt 0 hγ
  have hslope_φ : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (γ t) - φ pStar)) (𝓝[>] 0)
      (𝓝 ((∑ z : Y, discreteCalibratedReward r (T p_ref) x z •
        fderiv ℝ (fun p ↦ T p z) pStar) v)) := by
    simpa [hγ0] using hφγ.tendsto_slope_zero_right
  let f₀ : ℝ → ℝ := fun u ↦ u * Real.log (u / p_ref y₀)
  have hf₀ : HasDerivAt f₀ (Real.log (pStar y₀ / p_ref y₀) + 1) (pStar y₀) :=
    hasDerivAt_mul_log_div (hp_ref_pos y₀).ne' hy₀_pos
  have hsub_deriv : HasDerivAt (fun t : ℝ ↦ pStar y₀ - t) (-1 : ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (pStar y₀)
  have hf₀_at : HasDerivAt f₀ (Real.log (pStar y₀ / p_ref y₀) + 1) (pStar y₀ - 0) := by
    rw [sub_zero]
    exact hf₀
  have hf₀_comp : HasDerivAt (fun t ↦ f₀ (pStar y₀ - t))
      (-(Real.log (pStar y₀ / p_ref y₀) + 1)) 0 := by
    have hcomp := hf₀_at.comp 0 hsub_deriv
    rwa [mul_neg_one] at hcomp
  have hslope_f₀ : Tendsto (fun t : ℝ ↦ t⁻¹ * (f₀ (pStar y₀ - t) - f₀ (pStar y₀))) (𝓝[>] 0)
      (𝓝 (-(Real.log (pStar y₀ / p_ref y₀) + 1))) := by
    simpa using hf₀_comp.tendsto_slope_zero_right
  have hRHS_lim : Tendsto (fun t : ℝ ↦
      β * (Real.log t - Real.log (p_ref y) +
        t⁻¹ * (f₀ (pStar y₀ - t) - f₀ (pStar y₀)))) (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun t : ℝ ↦
        Real.log t - Real.log (p_ref y) + t⁻¹ * (f₀ (pStar y₀ - t) - f₀ (pStar y₀)))
        (𝓝[>] 0) atBot :=
      ((Real.tendsto_log_nhdsGT_zero.atBot_add tendsto_const_nhds).atBot_add hslope_f₀)
    exact Filter.Tendsto.const_mul_atBot hβ h1
  have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (φ (γ t) - φ pStar) ≤
        β * (Real.log t - Real.log (p_ref y) +
          t⁻¹ * (f₀ (pStar y₀ - t) - f₀ (pStar y₀))) := by
    have hmem : Set.Ioo (0 : ℝ) (pStar y₀) ∈ 𝓝[>] 0 :=
      Ioo_mem_nhdsGT hy₀_pos
    filter_upwards [hmem] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < pStar y₀ := ht.2
    have hp_prob : IsProbDist (γ t) :=
      perturb_isProbDist hpStar y y₀ t (by linarith) (by linarith)
    have hopt := hmax (γ t) hp_prob
    rw [discreteInfAlignObj_def, discreteInfAlignObj_def] at hopt
    have hkl_diff : discreteKLDiv (γ t) p_ref - discreteKLDiv pStar p_ref =
        t * (Real.log t - Real.log (p_ref y)) + (f₀ (pStar y₀ - t) - f₀ (pStar y₀)) := by
      rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ z : Y, z ≠ y → z ≠ y₀ →
          γ t z * Real.log (γ t z / p_ref z) - pStar z * Real.log (pStar z / p_ref z) = 0 := by
        intro z hzy hzy₀
        have hγz : γ t z = pStar z := by simp [γ, v, hzy, hzy₀]
        rw [hγz, sub_self]
      rw [Finset.sum_eq_add y y₀ hy_ne (fun z _ h ↦ hterm z h.1 h.2) (by simp) (by simp)]
      have hγy : γ t y = t := by simp [γ, v, hy0, hy_ne]
      have hγy₀ : γ t y₀ = pStar y₀ - t := by simp [γ, v, hy_ne.symm, sub_eq_add_neg]
      rw [hγy, hγy₀, hy0, zero_mul, sub_zero,
        Real.log_div ht_pos.ne' (hp_ref_pos y).ne', mul_sub]
    have h1 : φ (γ t) - φ pStar ≤ β * (discreteKLDiv (γ t) p_ref - discreteKLDiv pStar p_ref) := by
      change φ (γ t) - β * discreteKLDiv (γ t) p_ref ≤ φ pStar - β * discreteKLDiv pStar p_ref
        at hopt
      linarith
    rw [hkl_diff] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos.le)
    have hid_rhs : t⁻¹ * (β * (t * (Real.log t - Real.log (p_ref y)) +
        (f₀ (pStar y₀ - t) - f₀ (pStar y₀)))) =
        β * (Real.log t - Real.log (p_ref y) +
          t⁻¹ * (f₀ (pStar y₀ - t) - f₀ (pStar y₀))) := by
      have ht0 : t ≠ 0 := ht_pos.ne'
      field_simp
    rwa [hid_rhs] at hmul
  set L := (∑ z : Y, discreteCalibratedReward r (T p_ref) x z •
    fderiv ℝ (fun p ↦ T p z) pStar) v
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, L - 1 < t⁻¹ * (φ (γ t) - φ pStar) :=
    hslope_φ.eventually (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0,
      β * (Real.log t - Real.log (p_ref y) +
        t⁻¹ * (f₀ (pStar y₀ - t) - f₀ (pStar y₀))) < L - 1 :=
    hRHS_lim.eventually (Filter.eventually_lt_atBot (L - 1))
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and hineq)).exists
  linarith

/-- **Characterization of Differentiable Discrete InfAlign Solutions** (`lem:coupled`,
`main.tex:552-561`, `app_proof.tex:51-82`): for `β > 0` and strictly positive prior `p_ref`,
assuming `pStar` maximizes the discrete InfAlign objective over `IsProbDist` and each coordinate
`p ↦ T p z` is Fréchet differentiable at `pStar`:
1. `pStar` has strict full support (`∀ y, 0 < pStar y`);
2. the optimal reward transform `R y := fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref))
   pStar (Pi.single y 1)` expands as `∑ z, discreteCalibratedReward r (T p_ref) x z *
   fderiv ℝ (fun p ↦ T p z) pStar (Pi.single y 1)` (`eqn:reward_expand`);
3. `pStar y = p_ref y * exp (R y / β) / ∑ z, p_ref z * exp (R z / β)` (`eqn:pi_update`). -/
theorem thm_coupled_infAlign_solution {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {T : (Y → ℝ) → (Y → ℝ)} {p_ref pStar : Y → ℝ} {r : X → Y → ℝ} {x : X} {β : ℝ}
    (hβ : 0 < β) (hp_ref_pos : ∀ y, 0 < p_ref y) (hpStar : IsProbDist pStar)
    (hmax : ∀ p, IsProbDist p →
      discreteInfAlignObj T p_ref r x β p ≤ discreteInfAlignObj T p_ref r x β pStar)
    (hdiff : ∀ z, DifferentiableAt ℝ (fun p ↦ T p z) pStar) :
    (∀ y, 0 < pStar y) ∧
      let R : Y → ℝ := fun y ↦
        fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref)) pStar (Pi.single y 1)
      (∀ y, R y = ∑ z : Y, discreteCalibratedReward r (T p_ref) x z *
        fderiv ℝ (fun p ↦ T p z) pStar (Pi.single y 1)) ∧
      (∀ y, pStar y =
        p_ref y * Real.exp (R y / β) / ∑ z : Y, p_ref z * Real.exp (R z / β)) := by
  have hpStar_pos : ∀ y, 0 < pStar y :=
    strict_interiority_of_infAlignMax hβ hp_ref_pos hpStar hmax hdiff
  have hφ := hasFDerivAt_discreteWinRate (r := r) (x := x) (p_ref := p_ref) hdiff
  have hφ_fderiv : fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref)) pStar =
      ∑ z : Y, discreteCalibratedReward r (T p_ref) x z • fderiv ℝ (fun p ↦ T p z) pStar :=
    hφ.fderiv
  have hR_expand : ∀ y,
      fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref)) pStar (Pi.single y 1) =
        ∑ z : Y, discreteCalibratedReward r (T p_ref) x z *
          fderiv ℝ (fun p ↦ T p z) pStar (Pi.single y 1) := by
    intro y
    rw [hφ_fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  let R : Y → ℝ := fun y ↦
    fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref)) pStar (Pi.single y 1)
  have hlog_eq : ∀ y y₀ : Y,
      Real.log (pStar y / p_ref y) - R y / β = Real.log (pStar y₀ / p_ref y₀) - R y₀ / β := by
    intro y y₀
    let v : Y → ℝ := Pi.single y (1 : ℝ) - Pi.single y₀ (1 : ℝ)
    let γ : ℝ → Y → ℝ := fun t ↦ pStar + t • v
    let δ : ℝ := min (pStar y) (pStar y₀)
    have hδ : 0 < δ := lt_min (hpStar_pos y) (hpStar_pos y₀)
    have hloc : IsLocalMax (fun t ↦ discreteInfAlignObj T p_ref r x β (γ t)) 0 := by
      refine Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun t ht ↦ ?_
      have hty : 0 ≤ pStar y + t := by
        have := ht.1
        have := min_le_left (pStar y) (pStar y₀)
        linarith
      have hty₀ : 0 ≤ pStar y₀ - t := by
        have := ht.2
        have := min_le_right (pStar y) (pStar y₀)
        linarith
      simpa [γ] using hmax (γ t) (perturb_isProbDist hpStar y y₀ t hty hty₀)
    have hγ : HasDerivAt γ v 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add pStar
      simpa [γ] using h
    have hγ0 : γ 0 = pStar := by simp [γ]
    have hφ_at : HasFDerivAt (fun p ↦ discreteWinRate r x (T p) (T p_ref))
        (fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref)) pStar) (γ 0) := by
      rw [hγ0, hφ_fderiv]
      exact hφ
    have hφγ : HasDerivAt (fun t ↦ discreteWinRate r x (T (γ t)) (T p_ref))
        (fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref)) pStar v) 0 :=
      hφ_at.comp_hasDerivAt 0 hγ
    have hkl_deriv : HasDerivAt (fun t ↦ discreteKLDiv (γ t) p_ref)
        (∑ z : Y, v z * (Real.log (pStar z / p_ref z) + 1)) 0 := by
      have hfun : (fun t ↦ discreteKLDiv (γ t) p_ref) =
          ∑ z : Y, fun t ↦ (pStar z + t * v z) * Real.log ((pStar z + t * v z) / p_ref z) := by
        ext t
        simp [discreteKLDiv_eq_sum, γ]
      rw [hfun]
      refine HasDerivAt.sum fun z _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ pStar z + t * v z) (v z) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).mul_const (v z)).const_add (pStar z)
        simpa using h
      have hf_at : HasDerivAt (fun u : ℝ ↦ u * Real.log (u / p_ref z))
          (Real.log (pStar z / p_ref z) + 1) (pStar z + 0 * v z) := by
        rw [zero_mul, add_zero]
        exact hasDerivAt_mul_log_div (hp_ref_pos z).ne' (hpStar_pos z)
      have hcomp := hf_at.comp 0 hlin
      rw [mul_comm (Real.log (pStar z / p_ref z) + 1) (v z)] at hcomp
      exact hcomp
    have hobj_deriv : HasDerivAt (fun t ↦ discreteInfAlignObj T p_ref r x β (γ t))
        (fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref)) pStar v -
          β * ∑ z : Y, v z * (Real.log (pStar z / p_ref z) + 1)) 0 := by
      simp only [discreteInfAlignObj_def]
      exact hφγ.sub (hkl_deriv.const_mul β)
    have hzero := hloc.hasDerivAt_eq_zero hobj_deriv
    have hv_sum : ∑ z : Y, v z * (Real.log (pStar z / p_ref z) + 1) =
        Real.log (pStar y / p_ref y) - Real.log (pStar y₀ / p_ref y₀) := by
      simp only [v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hv_fderiv : fderiv ℝ (fun p ↦ discreteWinRate r x (T p) (T p_ref)) pStar v =
        R y - R y₀ := by
      simp [R, v, map_sub]
    rw [hv_sum, hv_fderiv] at hzero
    have heq : β * (Real.log (pStar y / p_ref y) - R y / β) =
        β * (Real.log (pStar y₀ / p_ref y₀) - R y₀ / β) := by
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hβ.ne', mul_div_cancel₀ _ hβ.ne']
      linarith
    exact mul_left_cancel₀ hβ.ne' heq
  obtain ⟨y₀⟩ := hpStar.nonempty
  let c : ℝ := (pStar y₀ / p_ref y₀) * Real.exp (-(R y₀ / β))
  have hc_eq : ∀ y : Y, pStar y = c * (p_ref y * Real.exp (R y / β)) := by
    intro y
    have hexp := congrArg Real.exp (hlog_eq y y₀)
    have hy_pos : 0 < pStar y / p_ref y := div_pos (hpStar_pos y) (hp_ref_pos y)
    have hy₀_pos : 0 < pStar y₀ / p_ref y₀ := div_pos (hpStar_pos y₀) (hp_ref_pos y₀)
    rw [Real.exp_sub, Real.exp_log hy_pos, Real.exp_sub, Real.exp_log hy₀_pos] at hexp
    have hc_mul : (pStar y / p_ref y) / Real.exp (R y / β) = c := by
      simpa [c, div_eq_mul_inv, Real.exp_neg] using hexp
    have heq : pStar y = ((pStar y / p_ref y) / Real.exp (R y / β)) *
        (p_ref y * Real.exp (R y / β)) := by
      field_simp [(hp_ref_pos y).ne', (Real.exp_pos (R y / β)).ne']
    rw [heq, hc_mul]
  have hc_val : c = (∑ z : Y, p_ref z * Real.exp (R z / β))⁻¹ := by
    have h1 : 1 = c * ∑ z : Y, p_ref z * Real.exp (R z / β) := by
      rw [← hpStar.sum_eq_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ hc_eq z
    exact eq_inv_of_mul_eq_one_left (by linarith)
  refine ⟨hpStar_pos, hR_expand, fun y ↦ ?_⟩
  rw [hc_eq y, hc_val, inv_mul_eq_div]

/-- Under the coordinatewise Fréchet differentiability assumption (`lem:coupled`), for `β > 0`,
strictly positive `p_ref`, and a probability-preserving measure procedure `TM` compatible with
`T`, any discrete InfAlign maximizer `pStar` automatically has full support (`∀ y, 0 < pStar y`),
so the full-support hypothesis of the full-support reward-transformation theorem
(`exists_reward_transform_of_fullSupport`) holds automatically and produces a reward transform `R`
making `pStar`'s measure the unique KL-regularized RL maximizer. -/
theorem exists_reward_transform_of_differentiable
    {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {TM : X → Measure Y → Measure Y} {T : (Y → ℝ) → (Y → ℝ)}
    {p_ref pStar : Y → ℝ} {r : X → Y → ℝ} {x : X} {β : ℝ}
    (hβ : 0 < β) (hp_ref : IsProbDist p_ref) (hp_ref_pos : ∀ y, 0 < p_ref y)
    (hT : ∀ p, IsProbDist p → IsProbDist (T p))
    (hTM : ∀ (p : Y → ℝ) (hp : IsProbDist p),
      TM x hp.toPMF.toMeasure = (hT p hp).toPMF.toMeasure)
    (hpStar : IsProbDist pStar)
    (hmax : ∀ p, IsProbDist p →
      discreteInfAlignObj T p_ref r x β p ≤ discreteInfAlignObj T p_ref r x β pStar)
    (hdiff : ∀ z, DifferentiableAt ℝ (fun p ↦ T p z) pStar) :
    (∀ y, 0 < pStar y) ∧
      hp_ref.toPMF.toMeasure ≪ hpStar.toPMF.toMeasure ∧
      IsInfAlignMaximizer TM hp_ref.toPMF.toMeasure r β x hpStar.toPMF.toMeasure ∧
      ∃ R : X → Y → ℝ,
        IsKLRegRLMaximizer hp_ref.toPMF.toMeasure R β x hpStar.toPMF.toMeasure ∧
          gibbsPolicy hp_ref.toPMF.toMeasure R β x = hpStar.toPMF.toMeasure := by
  classical
  have hpStar_pos : ∀ y, 0 < pStar y :=
    (thm_coupled_infAlign_solution hβ hp_ref_pos hpStar hmax hdiff).1
  have hsupp : hp_ref.toPMF.toMeasure ≪ hpStar.toPMF.toMeasure :=
    toPMF_toMeasure_ac_of_pos hp_ref hpStar hpStar_pos
  have hInfMax :
      IsInfAlignMaximizer TM hp_ref.toPMF.toMeasure r β x hpStar.toPMF.toMeasure := by
    rw [isInfAlignMaximizer_iff]
    refine ⟨inferInstance, (discreteKLDiv_eq_toReal_klDiv hpStar hp_ref hp_ref_pos).1,
      fun μ hμ _ ↦ ?_⟩
    let p : Y → ℝ := μ.toPMF.toProbDist
    have hp : IsProbDist p := μ.toPMF.isProbDist_toProbDist
    have hμ_eq : hp.toPMF.toMeasure = μ := by
      simp [p, PMF.toPMF_toProbDist]
    have h1 := discreteInfAlignObj_eq_infAlignObj TM T r x β hp hp_ref hp_ref_pos
      (hT p hp) (hT p_ref hp_ref) (hTM p hp) (hTM p_ref hp_ref)
    have h2 := discreteInfAlignObj_eq_infAlignObj TM T r x β hpStar hp_ref hp_ref_pos
      (hT pStar hpStar) (hT p_ref hp_ref) (hTM pStar hpStar) (hTM p_ref hp_ref)
    rw [hμ_eq] at h1
    rw [← h1, ← h2]
    exact hmax p hp
  obtain ⟨R, hKLmax, hgibbs, _⟩ := exists_reward_transform_of_fullSupport hβ hInfMax hsupp
  exact ⟨hpStar_pos, hsupp, hInfMax, R, hKLmax, hgibbs⟩

/-- Non-vacuity witness for `thm_coupled_infAlign_solution`: on `Y = Bool` with uniform prior
`p_ref`, identity inference procedure `T = id`, reward `r () b = if b then 1 else 0`, and `β = 1`,
the Gibbs distribution induced by `calibratedReward` is a valid probability distribution globally
maximizing `discreteInfAlignObj id p_ref r () 1` at which `T` is Fréchet differentiable. -/
theorem nonvacuity_thm_coupled_infAlign_solution :
    ∃ (T : (Bool → ℝ) → (Bool → ℝ)) (p_ref pStar : Bool → ℝ) (r : Unit → Bool → ℝ) (β : ℝ),
      0 < β ∧
      (∀ y, 0 < p_ref y) ∧
      IsProbDist pStar ∧
      (∀ p, IsProbDist p →
        discreteInfAlignObj T p_ref r () β p ≤ discreteInfAlignObj T p_ref r () β pStar) ∧
      (∀ z, DifferentiableAt ℝ (fun p ↦ T p z) pStar) := by
  have := isProbabilityMeasure_fairBoolMeasure
  let p_ref : Bool → ℝ := fun _ ↦ 1 / 2
  have hp_ref : IsProbDist p_ref := by
    rw [isProbDist_iff, Fintype.sum_bool]
    refine ⟨fun _ ↦ by dsimp [p_ref]; norm_num, ?_⟩
    dsimp [p_ref]
    norm_num
  have hp_ref_meas : hp_ref.toPMF.toMeasure = fairBoolMeasure := by
    ext s hs
    rw [hp_ref.toPMF.toMeasure_apply hs]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs' : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
      subst hs'
      simp [p_ref, fairBoolMeasure, ENNReal.inv_two_add_inv_two,
        ENNReal.mul_inv_cancel]
    · have hs' : s = {true} := by ext b; cases b <;> simp [ht, hf]
      subst hs'
      simp [p_ref, fairBoolMeasure_apply_true]
    · have hs' : s = {false} := by ext b; cases b <;> simp [ht, hf]
      subst hs'
      simp [p_ref, fairBoolMeasure_apply_false]
    · have hs' : s = ∅ := by ext b; cases b <;> simp [ht, hf]
      subst hs'
      simp
  let μStar : Measure Bool :=
    gibbsPolicy fairBoolMeasure (fun x' y ↦ calibratedReward boolReward fairBoolMeasure x' y) 1 ()
  have hInfMax : IsInfAlignMaximizer (fun _ μ ↦ μ) fairBoolMeasure boolReward 1 () μStar :=
    (cor_no_inference_procedure zero_lt_one Measurable.of_discrete).1
  have hInfMax' := (isInfAlignMaximizer_iff _ _ _ _ _ _).mp hInfMax
  have : IsProbabilityMeasure μStar := hInfMax'.1
  let pStar : Bool → ℝ := μStar.toPMF.toProbDist
  have hpStar : IsProbDist pStar := μStar.toPMF.isProbDist_toProbDist
  have hpStar_meas : hpStar.toPMF.toMeasure = μStar := by
    simp [pStar, PMF.toPMF_toProbDist]
  refine ⟨id, p_ref, pStar, boolReward, 1, zero_lt_one, fun _ ↦ by dsimp [p_ref]; norm_num,
    hpStar, fun p hp ↦ ?_, fun z ↦ differentiableAt_pi.mp differentiableAt_id z⟩
  have h1 := discreteInfAlignObj_eq_infAlignObj (fun _ μ ↦ μ) id boolReward () 1 hp hp_ref
    (fun _ ↦ by dsimp [p_ref]; norm_num) hp hp_ref rfl rfl
  have h2 := discreteInfAlignObj_eq_infAlignObj (fun _ μ ↦ μ) id boolReward () 1 hpStar hp_ref
    (fun _ ↦ by dsimp [p_ref]; norm_num) hpStar hp_ref rfl rfl
  rw [h1, h2, hp_ref_meas, hpStar_meas]
  exact hInfMax'.2.2 hp.toPMF.toMeasure inferInstance
    (klDiv_ne_top (bool_ac_fair _) Integrable.of_finite)

end CoupledCharacterization

end Papers.arxiv_2412_19792

end
