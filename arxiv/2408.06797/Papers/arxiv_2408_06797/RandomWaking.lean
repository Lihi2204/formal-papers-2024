module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurens Walleghem,
"Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon
their fateful encounter", arXiv:2408.06797 (v1),
https://arxiv.org/abs/2408.06797. Original paper copyright (c) 2024 Laurens
Walleghem, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2408.06797/README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2408_06797.ContinuousProtocol

import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.StrongLaw

/-!
# Random Waking Devices and Repeated-Runs Frequentist Limits

This module formalizes two probabilistic analyses of the Sleeping Beauty problem from Laurens
Walleghem, *"Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon their
fateful encounter"* (`arXiv:2408.06797v1`), under standard Lean axioms:

1. **White's generalized random-waking-device protocol**: Each scheduled awakening of the two-day
   fair-coin protocol uses an independent random waking device that triggers with probability
   `c ∈ (0, 1]`. On the product sample space `Bool × Bool × Bool × ℝ` (pairing the fair coin
   outcome, Monday's device indicator, Tuesday's device indicator, and the uniformly distributed
   observation time in `[0, 48)`), conditioning on `whiteWokenAtLeastOnce` yields posterior Heads
   probability `1 / (3 - c)`, which tends to `1 / 2` as `c → 1` because `whiteWokenAtLeastOnce`
   attains full probability `1` at `c = 1`. By contrast, conditioning on the self-locating event
   `whiteAwakeNow z` (`0 < z ≤ 24`) yields posterior Heads probability `1 / 3` for every
   `c ∈ (0, 1]` and `z ∈ (0, 24]`, strictly below `1 / (3 - c)`, and pushforward along the
   coin-and-time projection recovers the two-day continuous-time model
   `continuousSBMeasure (1 / 2) 2` at `c = 1`.
2. **Groisman's repeated-runs bowl-of-notes frequentist limit**: Across independent repeated runs
   of the `N`-day protocol with coin bias `h` modeled on `ℕ → Bool` via `groismanRunsMeasure h`, an
   experimenter places a `'Heads'` note in a bowl on each awakening under Heads (`1` note per Heads
   run) and a `'Tails'` note on each awakening under Tails (`N` notes per Tails run). By the strong
   law of large numbers on `Measure.infinitePi`, while the per-run fraction of Heads tosses
   converges almost surely to `h` (`1 / 2` for a fair coin), the fraction of `'Heads'` notes in the
   bowl converges almost surely to `1 / (N * ((1 - h) / h) + 1)` (`1 / 3` for `N = 2` and
   `h = 1 / 2`), agreeing with the Bayesian posterior given `sbAwakeEvent N z`.

## Main declarations

* `Papers.arxiv_2408_06797.whiteSBMeasure`: joint measure on `Bool × Bool × Bool × ℝ` for White's
  random-waking-device protocol, with `Papers.arxiv_2408_06797.isProbabilityMeasure_whiteSBMeasure`.
* `Papers.arxiv_2408_06797.whiteHeadsEvent`, `Papers.arxiv_2408_06797.whiteTailsEvent`,
  `Papers.arxiv_2408_06797.whiteWokenAtLeastOnce`, `Papers.arxiv_2408_06797.whiteAwakeNow`:
  measurable events on `Bool × Bool × Bool × ℝ`.
* `Papers.arxiv_2408_06797.cond_whiteHeadsEvent_real_whiteWokenAtLeastOnce`,
  `Papers.arxiv_2408_06797.cond_whiteTailsEvent_real_whiteWokenAtLeastOnce`,
  `Papers.arxiv_2408_06797.whiteSBMeasure_real_whiteWokenAtLeastOnce`,
  `Papers.arxiv_2408_06797.cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent`: likelihoods, marginal
  probability, and posterior credence `1 / (3 - c)` given at least one awakening.
* `Papers.arxiv_2408_06797.whiteSBMeasure_one_real_whiteWokenAtLeastOnce`,
  `Papers.arxiv_2408_06797.cond_whiteSBMeasure_one_whiteWokenAtLeastOnce`,
  `Papers.arxiv_2408_06797.cond_whiteWokenAtLeastOnce_one_real_whiteHeadsEvent`,
  `Papers.arxiv_2408_06797.tendsto_cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent_one`: triviality
  of `whiteWokenAtLeastOnce` at `c = 1` and recovery of the `1 / 2` prior as `c → 1`.
* `Papers.arxiv_2408_06797.cond_whiteHeadsEvent_real_whiteAwakeNow`,
  `Papers.arxiv_2408_06797.cond_whiteTailsEvent_real_whiteAwakeNow`,
  `Papers.arxiv_2408_06797.cond_whiteAwakeNow_real_whiteHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_whiteAwakeNow_lt_cond_whiteWokenAtLeastOnce`: invariance of the
  `1 / 3` awake-now posterior across `c ∈ (0, 1]` and `z ∈ (0, 24]`, and strict inequality
  `1 / 3 < 1 / (3 - c)`.
* `Papers.arxiv_2408_06797.map_coin_time_whiteSBMeasure_one`,
  `Papers.arxiv_2408_06797.map_coin_time_cond_whiteAwakeNow_one`,
  `Papers.arxiv_2408_06797.cond_whiteAwakeNow_one_eq_continuousSB`: exact measure-theoretic bridge
  from White's model at `c = 1` to `continuousSBMeasure (1 / 2) 2` and `sbAwakeEvent 2 z`.
* `Papers.arxiv_2408_06797.groismanRunsMeasure`, `Papers.arxiv_2408_06797.bowlHeadsCount`,
  `Papers.arxiv_2408_06797.bowlTailsCount`, `Papers.arxiv_2408_06797.bowlTotalCount`,
  `Papers.arxiv_2408_06797.bowlTotalCount_pos`: countable-product measure and note-counting
  functions for Groisman's repeated-runs bowl-of-notes experiment.
* `Papers.arxiv_2408_06797.ae_tendsto_runHeadsRatio_half`,
  `Papers.arxiv_2408_06797.ae_tendsto_bowlHeadsRatio`,
  `Papers.arxiv_2408_06797.ae_tendsto_bowlHeadsRatio_two_half`,
  `Papers.arxiv_2408_06797.ae_tendsto_bowlHeadsRatio_cond_sbAwakeEvent`: strong-law almost-sure
  limits contrasting the `1 / 2` per-run Heads frequency with the `1 / (N * ((1 - h) / h) + 1)`
  (`1 / 3` for `N = 2, h = 1 / 2`) per-awakening bowl ratio and matching the continuous-time awake
  posterior.

## Source correspondence

* Laurens Walleghem, *Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon
  their fateful encounter*, `arXiv:2408.06797v1` (`main.tex`),
  Section 4.2 (`\label{sec:literature}`, `main.tex:472–491`):
  * White's generalized random-waking-device model and Equation (21) (`main.tex:472–479`):
    `whiteSBMeasure`, `whiteWokenAtLeastOnce`,
    `cond_whiteHeadsEvent_real_whiteWokenAtLeastOnce`,
    `cond_whiteTailsEvent_real_whiteWokenAtLeastOnce`,
    `whiteSBMeasure_real_whiteWokenAtLeastOnce`,
    `cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent_eq_bayes`,
    `cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent`.
  * Limit `c → 1`, triviality of `W` at `c = 1`, and contrast between `SB awake at least once` and
    `SB awake now` (`main.tex:473, 479–481`):
    `whiteSBMeasure_one_real_whiteWokenAtLeastOnce`,
    `cond_whiteSBMeasure_one_whiteWokenAtLeastOnce`,
    `cond_whiteWokenAtLeastOnce_one_real_whiteHeadsEvent`,
    `tendsto_cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent_one`,
    `whiteAwakeNow`, `cond_whiteHeadsEvent_real_whiteAwakeNow`,
    `cond_whiteTailsEvent_real_whiteAwakeNow`,
    `cond_whiteAwakeNow_real_whiteHeadsEvent`,
    `cond_whiteAwakeNow_lt_cond_whiteWokenAtLeastOnce`,
    `map_coin_time_whiteSBMeasure_one`,
    `map_coin_time_cond_whiteAwakeNow_one`,
    `cond_whiteAwakeNow_one_eq_continuousSB`.
  * Groisman's repeated-runs bowl-of-notes statistical argument (`main.tex:490–491`):
    `groismanRunsMeasure`, `bowlHeadsCount`, `bowlTailsCount`, `bowlTotalCount`,
    `bowlTotalCount_pos`, `ae_tendsto_runHeadsRatio`, `ae_tendsto_runHeadsRatio_half`,
    `ae_tendsto_bowlHeadsRatio`, `ae_tendsto_bowlTailsRatio`,
    `ae_tendsto_bowlHeadsRatio_two_half`, `ae_tendsto_bowlTailsRatio_two_half`,
    `ae_tendsto_bowlHeadsRatio_cond_sbAwakeEvent`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2408_06797

/-! ### White's generalized random-waking-device measure and events -/

/-- Joint prior measure on `Bool × Bool × Bool × ℝ` for White's generalized two-day Sleeping Beauty
protocol with waking-device trigger parameter `c`: a fair coin toss `ω.1` (`bernoulliCoinMeasure
(1 / 2)`), independent Monday and Tuesday waking-device indicators `ω.2.1` and `ω.2.2.1` (each
distributed as `bernoulliCoinMeasure c`), and an independent observation time `ω.2.2.2` distributed
according to Lebesgue measure conditioned on `experimentInterval 2`. -/
noncomputable def whiteSBMeasure (c : ℝ) : Measure (Bool × Bool × Bool × ℝ) :=
  (bernoulliCoinMeasure (1 / 2)).prod
    ((bernoulliCoinMeasure c).prod
      ((bernoulliCoinMeasure c).prod (MeasureTheory.volume[|experimentInterval 2])))

/-- Explicit unfolding equation for `whiteSBMeasure`. -/
theorem whiteSBMeasure_def (c : ℝ) :
    whiteSBMeasure c =
      (bernoulliCoinMeasure (1 / 2)).prod
        ((bernoulliCoinMeasure c).prod
          ((bernoulliCoinMeasure c).prod (MeasureTheory.volume[|experimentInterval 2]))) := by
  rfl

/-- `whiteSBMeasure c` is a finite measure for every real parameter `c`. -/
instance instIsFiniteMeasureWhiteSBMeasure (c : ℝ) :
    IsFiniteMeasure (whiteSBMeasure c) := by
  rw [whiteSBMeasure_def]
  infer_instance

/-- For `c ∈ [0, 1]`, `whiteSBMeasure c` is a probability measure on `Bool × Bool × Bool × ℝ`. -/
theorem isProbabilityMeasure_whiteSBMeasure {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    IsProbabilityMeasure (whiteSBMeasure c) := by
  have hcoin : IsProbabilityMeasure (bernoulliCoinMeasure (1 / 2)) :=
    isProbabilityMeasure_bernoulliCoinMeasure (by norm_num) (by norm_num)
  have hwake : IsProbabilityMeasure (bernoulliCoinMeasure c) :=
    isProbabilityMeasure_bernoulliCoinMeasure hc₀ hc₁
  have htime : IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval 2]) :=
    isProbabilityMeasure_cond_volume_experimentInterval (by norm_num)
  rw [whiteSBMeasure_def]
  infer_instance

/-- The event in `Bool × Bool × Bool × ℝ` that the coin toss lands Heads (`ω.1 = true`). -/
def whiteHeadsEvent : Set (Bool × Bool × Bool × ℝ) := {ω | ω.1 = true}

/-- Explicit unfolding equation for `whiteHeadsEvent`. -/
theorem whiteHeadsEvent_def : whiteHeadsEvent = {ω | ω.1 = true} := by rfl

@[simp, grind =]
theorem mem_whiteHeadsEvent_iff {ω : Bool × Bool × Bool × ℝ} :
    ω ∈ whiteHeadsEvent ↔ ω.1 = true := by rfl

@[measurability, simp]
theorem measurableSet_whiteHeadsEvent : MeasurableSet whiteHeadsEvent :=
  (measurableSet_singleton true).preimage measurable_fst

/-- The event in `Bool × Bool × Bool × ℝ` that the coin toss lands Tails (`ω.1 = false`). -/
def whiteTailsEvent : Set (Bool × Bool × Bool × ℝ) := {ω | ω.1 = false}

/-- Explicit unfolding equation for `whiteTailsEvent`. -/
theorem whiteTailsEvent_def : whiteTailsEvent = {ω | ω.1 = false} := by rfl

@[simp, grind =]
theorem mem_whiteTailsEvent_iff {ω : Bool × Bool × Bool × ℝ} :
    ω ∈ whiteTailsEvent ↔ ω.1 = false := by rfl

@[measurability, simp]
theorem measurableSet_whiteTailsEvent : MeasurableSet whiteTailsEvent :=
  (measurableSet_singleton false).preimage measurable_fst

@[simp]
theorem compl_whiteHeadsEvent : whiteHeadsEventᶜ = whiteTailsEvent := by
  ext ⟨b, _⟩; cases b <;> simp

@[simp]
theorem compl_whiteTailsEvent : whiteTailsEventᶜ = whiteHeadsEvent := by
  ext ⟨b, _⟩; cases b <;> simp

/-- `whiteHeadsEvent` and `whiteTailsEvent` are disjoint events in `Bool × Bool × Bool × ℝ`. -/
theorem disjoint_whiteHeadsEvent_whiteTailsEvent : Disjoint whiteHeadsEvent whiteTailsEvent := by
  rw [Set.disjoint_left]; intro ω hH hT
  exact Bool.noConfusion
    ((mem_whiteHeadsEvent_iff.mp hH).symm.trans (mem_whiteTailsEvent_iff.mp hT))

/-- The event in `Bool × Bool × Bool × ℝ` that Sleeping Beauty is woken up at least once during the
two-day random-waking-device protocol: Monday's waking device triggers under Heads, or at least one
of Monday's or Tuesday's waking devices triggers under Tails. -/
def whiteWokenAtLeastOnce : Set (Bool × Bool × Bool × ℝ) :=
  {ω | (ω.1 = true ∧ ω.2.1 = true) ∨ (ω.1 = false ∧ (ω.2.1 = true ∨ ω.2.2.1 = true))}

/-- Explicit unfolding equation for `whiteWokenAtLeastOnce`. -/
theorem whiteWokenAtLeastOnce_def :
    whiteWokenAtLeastOnce =
      {ω | (ω.1 = true ∧ ω.2.1 = true) ∨ (ω.1 = false ∧ (ω.2.1 = true ∨ ω.2.2.1 = true))} := by
  rfl

@[simp, grind =]
theorem mem_whiteWokenAtLeastOnce_iff {ω : Bool × Bool × Bool × ℝ} :
    ω ∈ whiteWokenAtLeastOnce ↔
      (ω.1 = true ∧ ω.2.1 = true) ∨ (ω.1 = false ∧ (ω.2.1 = true ∨ ω.2.2.1 = true)) := by
  rfl

@[measurability, simp]
theorem measurableSet_whiteWokenAtLeastOnce : MeasurableSet whiteWokenAtLeastOnce := by
  have hm₁ : Measurable (fun ω : Bool × Bool × Bool × ℝ ↦ ω.2.1) :=
    measurable_fst.comp measurable_snd
  have hm₂ : Measurable (fun ω : Bool × Bool × Bool × ℝ ↦ ω.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact (measurableSet_whiteHeadsEvent.inter ((measurableSet_singleton true).preimage hm₁)).union
    (measurableSet_whiteTailsEvent.inter
      (((measurableSet_singleton true).preimage hm₁).union
        ((measurableSet_singleton true).preimage hm₂)))

/-- The self-locating event in `Bool × Bool × Bool × ℝ` that Sleeping Beauty is awake at the
observation time `ω.2.2.2` during a `z`-hour awakening window: either Monday's device triggers and
`ω.2.2.2 ∈ [0, z)`, or the coin lands Tails, Tuesday's device triggers, and
`ω.2.2.2 ∈ [24, 24 + z)`. -/
def whiteAwakeNow (z : ℝ) : Set (Bool × Bool × Bool × ℝ) :=
  {ω | (ω.2.1 = true ∧ ω.2.2.2 ∈ Set.Ico 0 z) ∨
    (ω.1 = false ∧ ω.2.2.1 = true ∧ ω.2.2.2 ∈ Set.Ico 24 (24 + z))}

/-- Explicit unfolding equation for `whiteAwakeNow`. -/
theorem whiteAwakeNow_def (z : ℝ) :
    whiteAwakeNow z =
      {ω | (ω.2.1 = true ∧ ω.2.2.2 ∈ Set.Ico 0 z) ∨
        (ω.1 = false ∧ ω.2.2.1 = true ∧ ω.2.2.2 ∈ Set.Ico 24 (24 + z))} := by
  rfl

@[simp, grind =]
theorem mem_whiteAwakeNow_iff {z : ℝ} {ω : Bool × Bool × Bool × ℝ} :
    ω ∈ whiteAwakeNow z ↔
      (ω.2.1 = true ∧ ω.2.2.2 ∈ Set.Ico 0 z) ∨
        (ω.1 = false ∧ ω.2.2.1 = true ∧ ω.2.2.2 ∈ Set.Ico 24 (24 + z)) := by
  rfl

@[measurability, simp]
theorem measurableSet_whiteAwakeNow (z : ℝ) : MeasurableSet (whiteAwakeNow z) := by
  have hm₁ : Measurable (fun ω : Bool × Bool × Bool × ℝ ↦ ω.2.1) :=
    measurable_fst.comp measurable_snd
  have hm₂ : Measurable (fun ω : Bool × Bool × Bool × ℝ ↦ ω.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hmt : Measurable (fun ω : Bool × Bool × Bool × ℝ ↦ ω.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact (((measurableSet_singleton true).preimage hm₁).inter
      (measurableSet_Ico.preimage hmt)).union
    (measurableSet_whiteTailsEvent.inter
      (((measurableSet_singleton true).preimage hm₂).inter
        (measurableSet_Ico.preimage hmt)))

/-! ### Private measure helpers for `whiteSBMeasure` -/

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    measureReal_def, measureReal_def, div_eq_inv_mul]

private lemma whiteSBMeasure_prod (c : ℝ) (A B C : Set Bool) (D : Set ℝ) :
    whiteSBMeasure c (A ×ˢ (B ×ˢ (C ×ˢ D))) =
      bernoulliCoinMeasure (1 / 2) A *
        (bernoulliCoinMeasure c B *
          (bernoulliCoinMeasure c C *
            (MeasureTheory.volume[|experimentInterval 2]) D)) := by
  rw [whiteSBMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]

private lemma whiteSBMeasure_real_prod (c : ℝ) (A B C : Set Bool) (D : Set ℝ) :
    (whiteSBMeasure c).real (A ×ˢ (B ×ˢ (C ×ˢ D))) =
      (bernoulliCoinMeasure (1 / 2)).real A *
        ((bernoulliCoinMeasure c).real B *
          ((bernoulliCoinMeasure c).real C *
            (MeasureTheory.volume[|experimentInterval 2]).real D)) := by
  rw [whiteSBMeasure_def, measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod]

private lemma cond_volume_experimentInterval_two_real_Ico {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 48) :
    (MeasureTheory.volume[|experimentInterval 2]).real (Set.Ico a b) = (b - a) / 48 := by
  have hsub : Set.Ico a b ⊆ experimentInterval 2 := by
    rw [experimentInterval_def]
    exact Set.Ico_subset_Ico ha (by norm_num; linarith)
  rw [cond_real_of_subset measurableSet_Ico hsub, volume_real_experimentInterval]
  simp only [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  ring

private lemma whiteHeadsEvent_eq_prod :
    whiteHeadsEvent = ({true} : Set Bool) ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ)) := by
  ext ⟨b, _, _, _⟩; simp

private lemma whiteTailsEvent_eq_prod :
    whiteTailsEvent = ({false} : Set Bool) ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ)) := by
  ext ⟨b, _, _, _⟩; simp

/-! ### Priors, likelihoods, and posterior given `whiteWokenAtLeastOnce` -/

/-- Under `whiteSBMeasure c` with `c ∈ [0, 1]`, the prior probability of Heads is `1 / 2`. -/
theorem whiteSBMeasure_real_whiteHeadsEvent {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (whiteSBMeasure c).real whiteHeadsEvent = 1 / 2 := by
  have hwake : IsProbabilityMeasure (bernoulliCoinMeasure c) :=
    isProbabilityMeasure_bernoulliCoinMeasure hc₀ hc₁
  have htime : IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval 2]) :=
    isProbabilityMeasure_cond_volume_experimentInterval (by norm_num)
  rw [whiteHeadsEvent_eq_prod, whiteSBMeasure_real_prod,
    bernoulliCoinMeasure_real_singleton_true (by norm_num), probReal_univ, probReal_univ]
  ring

/-- Under `whiteSBMeasure c` with `c ∈ [0, 1]`, the prior probability of Tails is `1 / 2`. -/
theorem whiteSBMeasure_real_whiteTailsEvent {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (whiteSBMeasure c).real whiteTailsEvent = 1 / 2 := by
  have hwake : IsProbabilityMeasure (bernoulliCoinMeasure c) :=
    isProbabilityMeasure_bernoulliCoinMeasure hc₀ hc₁
  have htime : IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval 2]) :=
    isProbabilityMeasure_cond_volume_experimentInterval (by norm_num)
  rw [whiteTailsEvent_eq_prod, whiteSBMeasure_real_prod,
    bernoulliCoinMeasure_real_singleton_false (by norm_num), probReal_univ, probReal_univ]
  ring

private lemma whiteSBMeasure_real_whiteHeadsEvent_inter_whiteWokenAtLeastOnce {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (whiteSBMeasure c).real (whiteHeadsEvent ∩ whiteWokenAtLeastOnce) = (1 / 2) * c := by
  have hwake : IsProbabilityMeasure (bernoulliCoinMeasure c) :=
    isProbabilityMeasure_bernoulliCoinMeasure hc₀ hc₁
  have htime : IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval 2]) :=
    isProbabilityMeasure_cond_volume_experimentInterval (by norm_num)
  have hset : whiteHeadsEvent ∩ whiteWokenAtLeastOnce =
      ({true} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ (Set.univ ×ˢ Set.univ)) := by
    ext ⟨b, w₁, w₂, t⟩
    cases b <;> simp
  rw [hset, whiteSBMeasure_real_prod,
    bernoulliCoinMeasure_real_singleton_true (by norm_num),
    bernoulliCoinMeasure_real_singleton_true hc₀, probReal_univ, probReal_univ]
  ring

private lemma whiteSBMeasure_real_whiteTailsEvent_inter_whiteWokenAtLeastOnce {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (whiteSBMeasure c).real (whiteTailsEvent ∩ whiteWokenAtLeastOnce) =
      (1 / 2) * (2 * c * (1 - c) + c ^ 2) := by
  have hwake : IsProbabilityMeasure (bernoulliCoinMeasure c) :=
    isProbabilityMeasure_bernoulliCoinMeasure hc₀ hc₁
  have htime : IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval 2]) :=
    isProbabilityMeasure_cond_volume_experimentInterval (by norm_num)
  let R₁ : Set (Bool × Bool × Bool × ℝ) :=
    ({false} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ (Set.univ ×ˢ Set.univ))
  let R₂ : Set (Bool × Bool × Bool × ℝ) :=
    ({false} : Set Bool) ×ˢ (({false} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ Set.univ))
  have hset : whiteTailsEvent ∩ whiteWokenAtLeastOnce = R₁ ∪ R₂ := by
    ext ⟨b, w₁, w₂, t⟩
    cases b <;> cases w₁ <;> cases w₂ <;> simp [R₁, R₂]
  have hdisj : Disjoint R₁ R₂ := by
    rw [Set.disjoint_left]
    rintro ⟨_, w₁, _, _⟩ h₁ h₂
    simp only [R₁, R₂, Set.mem_prod, Set.mem_singleton_iff] at h₁ h₂
    exact Bool.noConfusion (h₁.2.1.symm.trans h₂.2.1)
  have hmeas₂ : MeasurableSet R₂ :=
    (measurableSet_singleton false).prod
      ((measurableSet_singleton false).prod
        ((measurableSet_singleton true).prod MeasurableSet.univ))
  rw [hset, measureReal_union hdisj hmeas₂]
  simp only [R₁, R₂, whiteSBMeasure_real_prod,
    bernoulliCoinMeasure_real_singleton_false (by norm_num : (1 / 2 : ℝ) ≤ 1),
    bernoulliCoinMeasure_real_singleton_true hc₀,
    bernoulliCoinMeasure_real_singleton_false hc₁, probReal_univ]
  ring

/-- Conditioned on Heads under `whiteSBMeasure c` (`c ∈ [0, 1]`), the probability that Sleeping
Beauty is woken up at least once equals `c`. -/
theorem cond_whiteHeadsEvent_real_whiteWokenAtLeastOnce {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    ((whiteSBMeasure c)[|whiteHeadsEvent]).real whiteWokenAtLeastOnce = c := by
  rw [cond_real_apply _ measurableSet_whiteHeadsEvent,
    whiteSBMeasure_real_whiteHeadsEvent_inter_whiteWokenAtLeastOnce hc₀ hc₁,
    whiteSBMeasure_real_whiteHeadsEvent hc₀ hc₁]
  ring

/-- Conditioned on Tails under `whiteSBMeasure c` (`c ∈ [0, 1]`), the probability that Sleeping
Beauty is woken up at least once equals `2 * c * (1 - c) + c ^ 2`. -/
theorem cond_whiteTailsEvent_real_whiteWokenAtLeastOnce {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    ((whiteSBMeasure c)[|whiteTailsEvent]).real whiteWokenAtLeastOnce =
      2 * c * (1 - c) + c ^ 2 := by
  rw [cond_real_apply _ measurableSet_whiteTailsEvent,
    whiteSBMeasure_real_whiteTailsEvent_inter_whiteWokenAtLeastOnce hc₀ hc₁,
    whiteSBMeasure_real_whiteTailsEvent hc₀ hc₁]
  ring

/-- Law of total probability decomposing the real probability of `whiteWokenAtLeastOnce` across
`whiteHeadsEvent` and `whiteTailsEvent`. -/
theorem whiteSBMeasure_real_whiteWokenAtLeastOnce_eq_total_prob (c : ℝ) :
    (whiteSBMeasure c).real whiteWokenAtLeastOnce =
      (whiteSBMeasure c).real whiteHeadsEvent *
          ((whiteSBMeasure c)[|whiteHeadsEvent]).real whiteWokenAtLeastOnce +
        (whiteSBMeasure c).real whiteTailsEvent *
          ((whiteSBMeasure c)[|whiteTailsEvent]).real whiteWokenAtLeastOnce := by
  have htot := cond_add_cond_compl_eq (t := whiteWokenAtLeastOnce) measurableSet_whiteHeadsEvent
    (whiteSBMeasure c)
  rw [compl_whiteHeadsEvent] at htot
  rw [measureReal_def, ← htot,
    ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, measureReal_def]
  ring

/-- Under `whiteSBMeasure c` (`c ∈ [0, 1]`), the unconditional probability that Sleeping Beauty is
woken up at least once is `(1 / 2) * c + (1 / 2) * (2 * c * (1 - c) + c ^ 2)`. -/
theorem whiteSBMeasure_real_whiteWokenAtLeastOnce {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (whiteSBMeasure c).real whiteWokenAtLeastOnce =
      (1 / 2) * c + (1 / 2) * (2 * c * (1 - c) + c ^ 2) := by
  rw [whiteSBMeasure_real_whiteWokenAtLeastOnce_eq_total_prob,
    whiteSBMeasure_real_whiteHeadsEvent hc₀ hc₁,
    cond_whiteHeadsEvent_real_whiteWokenAtLeastOnce hc₀ hc₁,
    whiteSBMeasure_real_whiteTailsEvent hc₀ hc₁,
    cond_whiteTailsEvent_real_whiteWokenAtLeastOnce hc₀ hc₁]

/-- Bayes' rule for the posterior probability of Heads given `whiteWokenAtLeastOnce` under
`whiteSBMeasure c`. -/
theorem cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent_eq_bayes (c : ℝ) :
    ((whiteSBMeasure c)[|whiteWokenAtLeastOnce]).real whiteHeadsEvent =
      ((whiteSBMeasure c).real whiteHeadsEvent *
          ((whiteSBMeasure c)[|whiteHeadsEvent]).real whiteWokenAtLeastOnce) /
        ((whiteSBMeasure c).real whiteHeadsEvent *
            ((whiteSBMeasure c)[|whiteHeadsEvent]).real whiteWokenAtLeastOnce +
          (whiteSBMeasure c).real whiteTailsEvent *
            ((whiteSBMeasure c)[|whiteTailsEvent]).real whiteWokenAtLeastOnce) := by
  rw [← whiteSBMeasure_real_whiteWokenAtLeastOnce_eq_total_prob,
    cond_real_apply _ measurableSet_whiteWokenAtLeastOnce, Set.inter_comm]
  congr 1
  have hmul := cond_mul_eq_inter (μ := whiteSBMeasure c) measurableSet_whiteHeadsEvent
    whiteWokenAtLeastOnce
  rw [measureReal_def, ← hmul, ENNReal.toReal_mul, measureReal_def, measureReal_def, mul_comm]

/-- For `c ∈ (0, 1]`, conditioning `whiteSBMeasure c` on `whiteWokenAtLeastOnce` yields posterior
probability `1 / (3 - c)` for Heads. -/
theorem cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    ((whiteSBMeasure c)[|whiteWokenAtLeastOnce]).real whiteHeadsEvent = 1 / (3 - c) := by
  rw [cond_real_apply _ measurableSet_whiteWokenAtLeastOnce, Set.inter_comm,
    whiteSBMeasure_real_whiteHeadsEvent_inter_whiteWokenAtLeastOnce hc₀.le hc₁,
    whiteSBMeasure_real_whiteWokenAtLeastOnce hc₀.le hc₁]
  have hden : 3 - c ≠ 0 := by linarith
  have htot : (1 / 2) * c + (1 / 2) * (2 * c * (1 - c) + c ^ 2) =
      (1 / 2) * c * (3 - c) := by ring
  rw [htot]
  field_simp [hc₀.ne', hden]

/-- For `c ∈ (0, 1]`, conditioning `whiteSBMeasure c` on `whiteWokenAtLeastOnce` yields posterior
probability `(2 - c) / (3 - c)` for Tails. -/
theorem cond_whiteWokenAtLeastOnce_real_whiteTailsEvent {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    ((whiteSBMeasure c)[|whiteWokenAtLeastOnce]).real whiteTailsEvent = (2 - c) / (3 - c) := by
  rw [cond_real_apply _ measurableSet_whiteWokenAtLeastOnce, Set.inter_comm,
    whiteSBMeasure_real_whiteTailsEvent_inter_whiteWokenAtLeastOnce hc₀.le hc₁,
    whiteSBMeasure_real_whiteWokenAtLeastOnce hc₀.le hc₁]
  have hden : 3 - c ≠ 0 := by linarith
  have hnum : (1 / 2) * (2 * c * (1 - c) + c ^ 2) = (1 / 2) * c * (2 - c) := by ring
  have htot : (1 / 2) * c + (1 / 2) * c * (2 - c) = (1 / 2) * c * (3 - c) := by ring
  rw [hnum, htot]
  field_simp [hc₀.ne', hden]

/-! ### Recovery of the `1 / 2` prior as `c → 1` and at `c = 1` -/

/-- At `c = 1`, the event `whiteWokenAtLeastOnce` has full probability `1` under
`whiteSBMeasure 1`. -/
theorem whiteSBMeasure_one_real_whiteWokenAtLeastOnce :
    (whiteSBMeasure 1).real whiteWokenAtLeastOnce = 1 := by
  rw [whiteSBMeasure_real_whiteWokenAtLeastOnce zero_le_one le_rfl]
  norm_num

/-- At `c = 1`, conditioning `whiteSBMeasure 1` on `whiteWokenAtLeastOnce` leaves the measure
unchanged because `whiteWokenAtLeastOnce` holds almost everywhere. -/
theorem cond_whiteSBMeasure_one_whiteWokenAtLeastOnce :
    (whiteSBMeasure 1)[|whiteWokenAtLeastOnce] = whiteSBMeasure 1 := by
  have hprob : IsProbabilityMeasure (whiteSBMeasure 1) :=
    isProbabilityMeasure_whiteSBMeasure zero_le_one le_rfl
  have hae : whiteWokenAtLeastOnce =ᵐ[whiteSBMeasure 1] Set.univ := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null
      (t := Set.univ ×ˢ (({false} : Set Bool) ×ˢ (Set.univ ×ˢ Set.univ))) ?_ ?_
    · rintro ⟨b, w₁, w₂, t⟩ hω
      simp only [Set.mem_univ, iff_true, mem_whiteWokenAtLeastOnce_iff] at hω
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, and_true]
      cases b <;> cases w₁ <;> simp at hω ⊢
    · simp [whiteSBMeasure_prod]
  rw [cond_congr_ae hae, cond_univ]

/-- At `c = 1`, conditioning on `whiteWokenAtLeastOnce` recovers the unconditional prior probability
`1 / 2` for Heads. -/
theorem cond_whiteWokenAtLeastOnce_one_real_whiteHeadsEvent :
    ((whiteSBMeasure 1)[|whiteWokenAtLeastOnce]).real whiteHeadsEvent = 1 / 2 := by
  rw [cond_whiteSBMeasure_one_whiteWokenAtLeastOnce,
    whiteSBMeasure_real_whiteHeadsEvent zero_le_one le_rfl]

/-- As the waking-device probability `c` approaches `1` within `(0, 1]`, the conditional probability
of Heads given `whiteWokenAtLeastOnce` converges to `1 / 2`. -/
theorem tendsto_cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent_one :
    Filter.Tendsto
      (fun c : ℝ ↦ ((whiteSBMeasure c)[|whiteWokenAtLeastOnce]).real whiteHeadsEvent)
      (nhdsWithin 1 (Set.Ioc 0 1)) (nhds (1 / 2)) := by
  have hcont : ContinuousAt (fun c : ℝ ↦ 1 / (3 - c)) 1 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have htend : Filter.Tendsto (fun c : ℝ ↦ 1 / (3 - c))
      (nhdsWithin 1 (Set.Ioc 0 1)) (nhds (1 / 2)) := by
    simpa only [(by norm_num : (1 : ℝ) / (3 - 1) = 1 / 2)] using
      tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent hc.1 hc.2).symm

/-! ### Self-locating conditioning on `whiteAwakeNow` and contrast with `whiteWokenAtLeastOnce` -/

private lemma whiteSBMeasure_real_whiteHeadsEvent_inter_whiteAwakeNow {c z : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    (whiteSBMeasure c).real (whiteHeadsEvent ∩ whiteAwakeNow z) =
      (1 / 2) * (c * (z / 48)) := by
  have hwake : IsProbabilityMeasure (bernoulliCoinMeasure c) :=
    isProbabilityMeasure_bernoulliCoinMeasure hc₀ hc₁
  have hset : whiteHeadsEvent ∩ whiteAwakeNow z =
      ({true} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ (Set.univ ×ˢ Set.Ico 0 z)) := by
    ext ⟨b, w₁, w₂, t⟩
    cases b <;> simp
  rw [hset, whiteSBMeasure_real_prod,
    bernoulliCoinMeasure_real_singleton_true (by norm_num),
    bernoulliCoinMeasure_real_singleton_true hc₀, probReal_univ,
    cond_volume_experimentInterval_two_real_Ico le_rfl hz₀ (by linarith)]
  ring

private lemma whiteSBMeasure_real_whiteTailsEvent_inter_whiteAwakeNow {c z : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    (whiteSBMeasure c).real (whiteTailsEvent ∩ whiteAwakeNow z) =
      (1 / 2) * (2 * c * (z / 48)) := by
  have hwake : IsProbabilityMeasure (bernoulliCoinMeasure c) :=
    isProbabilityMeasure_bernoulliCoinMeasure hc₀ hc₁
  let R₁ : Set (Bool × Bool × Bool × ℝ) :=
    ({false} : Set Bool) ×ˢ (({true} : Set Bool) ×ˢ (Set.univ ×ˢ Set.Ico 0 z))
  let R₂ : Set (Bool × Bool × Bool × ℝ) :=
    ({false} : Set Bool) ×ˢ (Set.univ ×ˢ (({true} : Set Bool) ×ˢ Set.Ico 24 (24 + z)))
  have hset : whiteTailsEvent ∩ whiteAwakeNow z = R₁ ∪ R₂ := by
    ext ⟨b, w₁, w₂, t⟩
    cases b <;> simp [R₁, R₂]
  have hdisj : Disjoint R₁ R₂ := by
    rw [Set.disjoint_left]
    rintro ⟨_, _, _, t⟩ h₁ h₂
    simp only [R₁, R₂, Set.mem_prod, Set.mem_Ico] at h₁ h₂
    linarith [h₁.2.2.2.2, h₂.2.2.2.1]
  have hmeas₂ : MeasurableSet R₂ :=
    (measurableSet_singleton false).prod
      (MeasurableSet.univ.prod ((measurableSet_singleton true).prod measurableSet_Ico))
  rw [hset, measureReal_union hdisj hmeas₂]
  simp only [R₁, R₂, whiteSBMeasure_real_prod,
    bernoulliCoinMeasure_real_singleton_false (by norm_num : (1 / 2 : ℝ) ≤ 1),
    bernoulliCoinMeasure_real_singleton_true hc₀, probReal_univ,
    cond_volume_experimentInterval_two_real_Ico le_rfl hz₀ (by linarith : z ≤ 48),
    cond_volume_experimentInterval_two_real_Ico (by norm_num : (0 : ℝ) ≤ 24)
      (by linarith : (24 : ℝ) ≤ 24 + z) (by linarith : 24 + z ≤ 48)]
  ring

/-- Conditioned on Heads under `whiteSBMeasure c` (`c ∈ [0, 1]`, `0 ≤ z ≤ 24`), the probability that
Sleeping Beauty is currently awake equals `c * (z / 48)`. -/
theorem cond_whiteHeadsEvent_real_whiteAwakeNow {c z : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    ((whiteSBMeasure c)[|whiteHeadsEvent]).real (whiteAwakeNow z) = c * (z / 48) := by
  rw [cond_real_apply _ measurableSet_whiteHeadsEvent,
    whiteSBMeasure_real_whiteHeadsEvent_inter_whiteAwakeNow hc₀ hc₁ hz₀ hz₁,
    whiteSBMeasure_real_whiteHeadsEvent hc₀ hc₁]
  ring

/-- Conditioned on Tails under `whiteSBMeasure c` (`c ∈ [0, 1]`, `0 ≤ z ≤ 24`), the probability that
Sleeping Beauty is currently awake equals `2 * c * (z / 48)`. -/
theorem cond_whiteTailsEvent_real_whiteAwakeNow {c z : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    ((whiteSBMeasure c)[|whiteTailsEvent]).real (whiteAwakeNow z) = 2 * c * (z / 48) := by
  rw [cond_real_apply _ measurableSet_whiteTailsEvent,
    whiteSBMeasure_real_whiteTailsEvent_inter_whiteAwakeNow hc₀ hc₁ hz₀ hz₁,
    whiteSBMeasure_real_whiteTailsEvent hc₀ hc₁]
  ring

/-- Under `whiteSBMeasure c` (`c ∈ [0, 1]`, `0 ≤ z ≤ 24`), the unconditional probability that
Sleeping Beauty is currently awake equals `(3 / 2) * c * (z / 48)`. -/
theorem whiteSBMeasure_real_whiteAwakeNow {c z : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    (whiteSBMeasure c).real (whiteAwakeNow z) = (3 / 2) * c * (z / 48) := by
  have hunion : whiteAwakeNow z =
      (whiteHeadsEvent ∩ whiteAwakeNow z) ∪ (whiteTailsEvent ∩ whiteAwakeNow z) := by
    ext ⟨b, _, _, _⟩
    cases b <;> simp
  have hdisj : Disjoint (whiteHeadsEvent ∩ whiteAwakeNow z)
      (whiteTailsEvent ∩ whiteAwakeNow z) :=
    disjoint_whiteHeadsEvent_whiteTailsEvent.mono Set.inter_subset_left Set.inter_subset_left
  rw [hunion,
    measureReal_union hdisj (measurableSet_whiteTailsEvent.inter (measurableSet_whiteAwakeNow z)),
    whiteSBMeasure_real_whiteHeadsEvent_inter_whiteAwakeNow hc₀ hc₁ hz₀ hz₁,
    whiteSBMeasure_real_whiteTailsEvent_inter_whiteAwakeNow hc₀ hc₁ hz₀ hz₁]
  ring

/-- For every waking-device probability `c ∈ (0, 1]` and awakening duration `z ∈ (0, 24]`,
conditioning `whiteSBMeasure c` on `whiteAwakeNow z` yields posterior probability `1 / 3` for Heads,
independent of both `c` and `z`. -/
theorem cond_whiteAwakeNow_real_whiteHeadsEvent {c z : ℝ}
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hz₀ : 0 < z) (hz₁ : z ≤ 24) :
    ((whiteSBMeasure c)[|whiteAwakeNow z]).real whiteHeadsEvent = 1 / 3 := by
  rw [cond_real_apply _ (measurableSet_whiteAwakeNow z), Set.inter_comm,
    whiteSBMeasure_real_whiteHeadsEvent_inter_whiteAwakeNow hc₀.le hc₁ hz₀.le hz₁,
    whiteSBMeasure_real_whiteAwakeNow hc₀.le hc₁ hz₀.le hz₁]
  field_simp [hc₀.ne', hz₀.ne']

/-- For every waking-device probability `c ∈ (0, 1]` and awakening duration `z ∈ (0, 24]`,
conditioning `whiteSBMeasure c` on `whiteAwakeNow z` yields posterior probability `2 / 3` for Tails,
independent of both `c` and `z`. -/
theorem cond_whiteAwakeNow_real_whiteTailsEvent {c z : ℝ}
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hz₀ : 0 < z) (hz₁ : z ≤ 24) :
    ((whiteSBMeasure c)[|whiteAwakeNow z]).real whiteTailsEvent = 2 / 3 := by
  rw [cond_real_apply _ (measurableSet_whiteAwakeNow z), Set.inter_comm,
    whiteSBMeasure_real_whiteTailsEvent_inter_whiteAwakeNow hc₀.le hc₁ hz₀.le hz₁,
    whiteSBMeasure_real_whiteAwakeNow hc₀.le hc₁ hz₀.le hz₁]
  field_simp [hc₀.ne', hz₀.ne']

/-- For every `c ∈ (0, 1]` and `z ∈ (0, 24]`, the posterior probability of Heads given
`whiteAwakeNow z` (`1 / 3`) is strictly smaller than the posterior probability of Heads given
`whiteWokenAtLeastOnce` (`1 / (3 - c)`). -/
theorem cond_whiteAwakeNow_lt_cond_whiteWokenAtLeastOnce {c z : ℝ}
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hz₀ : 0 < z) (hz₁ : z ≤ 24) :
    ((whiteSBMeasure c)[|whiteAwakeNow z]).real whiteHeadsEvent <
      ((whiteSBMeasure c)[|whiteWokenAtLeastOnce]).real whiteHeadsEvent := by
  rw [cond_whiteAwakeNow_real_whiteHeadsEvent hc₀ hc₁ hz₀ hz₁,
    cond_whiteWokenAtLeastOnce_real_whiteHeadsEvent hc₀ hc₁]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- As `c` approaches `1` within `(0, 1]`, the conditional probability of Heads given
`whiteAwakeNow z` (`0 < z ≤ 24`) converges to `1 / 3`, in contrast to the `1 / 2` limit given
`whiteWokenAtLeastOnce`. -/
theorem tendsto_cond_whiteAwakeNow_real_whiteHeadsEvent_one {z : ℝ}
    (hz₀ : 0 < z) (hz₁ : z ≤ 24) :
    Filter.Tendsto
      (fun c : ℝ ↦ ((whiteSBMeasure c)[|whiteAwakeNow z]).real whiteHeadsEvent)
      (nhdsWithin 1 (Set.Ioc 0 1)) (nhds (1 / 3)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (cond_whiteAwakeNow_real_whiteHeadsEvent hc.1 hc.2 hz₀ hz₁).symm

/-! ### Measure-theoretic bridge to `continuousSBMeasure` at `c = 1` -/

private lemma measurable_coin_time :
    Measurable (fun ω : Bool × Bool × Bool × ℝ ↦ (ω.1, ω.2.2.2)) :=
  measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- For any `c ∈ [0, 1]`, pushing `whiteSBMeasure c` forward along the coin-and-time projection
`ω ↦ (ω.1, ω.2.2.2)` recovers the two-day fair-coin continuous-time joint law
`continuousSBMeasure (1 / 2) 2`. -/
theorem map_coin_time_whiteSBMeasure {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (whiteSBMeasure c).map (fun ω ↦ (ω.1, ω.2.2.2)) = continuousSBMeasure (1 / 2) 2 := by
  ext s hs
  rw [Measure.map_apply measurable_coin_time hs]
  let sT : Set ℝ := Prod.mk true ⁻¹' s
  let sF : Set ℝ := Prod.mk false ⁻¹' s
  have hsT : MeasurableSet sT := hs.preimage measurable_prodMk_left
  have hsF : MeasurableSet sF := hs.preimage measurable_prodMk_left
  have hs_eq : s = (({true} : Set Bool) ×ˢ sT) ∪ (({false} : Set Bool) ×ˢ sF) := by
    ext ⟨b, t⟩
    cases b <;> simp [sT, sF]
  have hdisj_s : Disjoint (({true} : Set Bool) ×ˢ sT) (({false} : Set Bool) ×ˢ sF) := by
    rw [Set.disjoint_left]
    rintro ⟨b, _⟩ h₁ h₂
    simp only [Set.mem_prod, Set.mem_singleton_iff] at h₁ h₂
    exact Bool.noConfusion (h₁.1.symm.trans h₂.1)
  have hrect (A : Set Bool) (D : Set ℝ) :
      whiteSBMeasure c ((fun ω : Bool × Bool × Bool × ℝ ↦ (ω.1, ω.2.2.2)) ⁻¹' (A ×ˢ D)) =
        continuousSBMeasure (1 / 2) 2 (A ×ˢ D) := by
    have hpre : (fun ω : Bool × Bool × Bool × ℝ ↦ (ω.1, ω.2.2.2)) ⁻¹' (A ×ˢ D) =
        A ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ D)) := by
      ext ⟨_, _, _, _⟩
      simp
    rw [hpre, whiteSBMeasure_prod, bernoulliCoinMeasure_univ hc₀ hc₁, one_mul, one_mul,
      continuousSBMeasure_def, Measure.prod_prod]
  rw [hs_eq, Set.preimage_union,
    measure_union (hdisj_s.preimage _)
      (((measurableSet_singleton false).prod hsF).preimage measurable_coin_time),
    measure_union hdisj_s ((measurableSet_singleton false).prod hsF),
    hrect, hrect]

/-- At `c = 1`, pushing `whiteSBMeasure 1` forward along `ω ↦ (ω.1, ω.2.2.2)` equals
`continuousSBMeasure (1 / 2) 2`. -/
theorem map_coin_time_whiteSBMeasure_one :
    (whiteSBMeasure 1).map (fun ω ↦ (ω.1, ω.2.2.2)) = continuousSBMeasure (1 / 2) 2 :=
  map_coin_time_whiteSBMeasure zero_le_one le_rfl

/-- At `c = 1`, pushing `whiteSBMeasure 1` conditioned on `whiteAwakeNow z` forward along
`ω ↦ (ω.1, ω.2.2.2)` equals `continuousSBMeasure (1 / 2) 2` conditioned on `sbAwakeEvent 2 z`. -/
theorem map_coin_time_cond_whiteAwakeNow_one (z : ℝ) :
    ((whiteSBMeasure 1)[|whiteAwakeNow z]).map (fun ω ↦ (ω.1, ω.2.2.2)) =
      (continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 z] := by
  let f : Bool × Bool × Bool × ℝ → Bool × ℝ := fun ω ↦ (ω.1, ω.2.2.2)
  have hae : whiteAwakeNow z =ᵐ[whiteSBMeasure 1] f ⁻¹' sbAwakeEvent 2 z := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    let E₁ : Set (Bool × Bool × Bool × ℝ) :=
      Set.univ ×ˢ (({false} : Set Bool) ×ˢ (Set.univ ×ˢ Set.univ))
    let E₂ : Set (Bool × Bool × Bool × ℝ) :=
      Set.univ ×ˢ (Set.univ ×ˢ (({false} : Set Bool) ×ˢ Set.univ))
    refine measure_mono_null (t := E₁ ∪ E₂) ?_ ?_
    · rintro ⟨b, w₁, w₂, t⟩ hω
      by_contra hnot
      simp only [E₁, E₂, Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
        true_and, and_true, not_or] at hnot
      have hw₁ : w₁ = true := Bool.eq_true_of_not_eq_false hnot.1
      have hw₂ : w₂ = true := Bool.eq_true_of_not_eq_false hnot.2
      apply hω
      subst hw₁ hw₂
      cases b
      · simp only [mem_whiteAwakeNow_iff, Set.mem_preimage, f, mem_sbAwakeEvent_iff,
          Bool.false_eq_true, false_and, false_or, true_and, Set.mem_Ico]
        constructor
        · rintro (ht | ht)
          · exact ⟨0, by decide, by norm_num at ht ⊢; exact ht.1, by norm_num at ht ⊢; exact ht.2⟩
          · exact ⟨1, by decide, by norm_num at ht ⊢; exact ht.1, by norm_num at ht ⊢; exact ht.2⟩
        · rintro ⟨d, hd, ht₀, ht₁⟩
          interval_cases d
          · exact Or.inl ⟨by norm_num at ht₀ ⊢; exact ht₀, by norm_num at ht₁ ⊢; exact ht₁⟩
          · exact Or.inr ⟨by norm_num at ht₀ ⊢; exact ht₀, by norm_num at ht₁ ⊢; exact ht₁⟩
      · simp [f]
    · refine measure_union_null ?_ ?_
      · simp [E₁, whiteSBMeasure_prod]
      · simp [E₂, whiteSBMeasure_prod]
  rw [cond_congr_ae hae]
  refine map_cond_preimage measurable_coin_time one_ne_zero ENNReal.one_ne_top ?_
    (measurableSet_sbAwakeEvent 2 z)
  intro A hA
  rw [one_mul, ← Measure.map_apply measurable_coin_time hA, map_coin_time_whiteSBMeasure_one]

/-- At `c = 1` and for any awakening duration `z ∈ (0, 24)`, the posterior probability of Heads
given `whiteAwakeNow z` under `whiteSBMeasure 1` agrees with the posterior probability of
`sbHeadsEvent` given `sbAwakeEvent 2 z` under `continuousSBMeasure (1 / 2) 2`. -/
theorem cond_whiteAwakeNow_one_eq_continuousSB {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((whiteSBMeasure 1)[|whiteAwakeNow z]).real whiteHeadsEvent =
      ((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent := by
  rw [cond_whiteAwakeNow_real_whiteHeadsEvent zero_lt_one le_rfl hz₀ hz₁.le,
    cond_sbAwakeEvent_half_real_sbHeadsEvent (by norm_num) hz₀ hz₁]
  norm_num

/-! ### Groisman's repeated-runs bowl-of-notes frequentist limit -/

/-- Countable-product measure on `ℕ → Bool` modeling independent repeated runs of the Sleeping
Beauty protocol whose coin toss lands Heads (`true`) with probability `h`. -/
noncomputable def groismanRunsMeasure (h : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliCoinMeasure h)

/-- Explicit unfolding equation for `groismanRunsMeasure`. -/
theorem groismanRunsMeasure_def (h : ℝ) :
    groismanRunsMeasure h = Measure.infinitePi (fun _ : ℕ ↦ bernoulliCoinMeasure h) := by rfl

/-- For `h ∈ [0, 1]`, `groismanRunsMeasure h` is a probability measure on `ℕ → Bool`. -/
theorem isProbabilityMeasure_groismanRunsMeasure {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    IsProbabilityMeasure (groismanRunsMeasure h) := by
  have hcoin : IsProbabilityMeasure (bernoulliCoinMeasure h) :=
    isProbabilityMeasure_bernoulliCoinMeasure hh₀ hh₁
  rw [groismanRunsMeasure_def]
  infer_instance

/-- Total number of `'Heads'` notes placed in the bowl across the first `n` runs of the protocol
(`1` note on each run `i < n` with `x i = true`, and `0` notes when `x i = false`). -/
def bowlHeadsCount (x : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if x i then 1 else 0

/-- Explicit unfolding equation for `bowlHeadsCount`. -/
theorem bowlHeadsCount_def (x : ℕ → Bool) (n : ℕ) :
    bowlHeadsCount x n = ∑ i ∈ Finset.range n, if x i then 1 else 0 := by rfl

@[simp, grind =]
theorem bowlHeadsCount_zero (x : ℕ → Bool) : bowlHeadsCount x 0 = 0 := by
  simp [bowlHeadsCount_def]

@[simp, grind =]
theorem bowlHeadsCount_succ (x : ℕ → Bool) (n : ℕ) :
    bowlHeadsCount x (n + 1) = bowlHeadsCount x n + if x n then 1 else 0 := by
  rw [bowlHeadsCount_def, bowlHeadsCount_def, Finset.sum_range_succ]

/-- The count `bowlHeadsCount x n` is nonnegative for every run sequence `x` and horizon `n`. -/
theorem bowlHeadsCount_nonneg (x : ℕ → Bool) (n : ℕ) : 0 ≤ bowlHeadsCount x n := by
  rw [bowlHeadsCount_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- Total number of `'Tails'` notes placed in the bowl across the first `n` runs of the `N`-day
protocol (`0` notes when `x i = true`, and `N` notes when `x i = false`). -/
def bowlTailsCount (N : ℕ) (x : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if x i then 0 else (N : ℝ)

/-- Explicit unfolding equation for `bowlTailsCount`. -/
theorem bowlTailsCount_def (N : ℕ) (x : ℕ → Bool) (n : ℕ) :
    bowlTailsCount N x n = ∑ i ∈ Finset.range n, if x i then 0 else (N : ℝ) := by rfl

@[simp, grind =]
theorem bowlTailsCount_zero (N : ℕ) (x : ℕ → Bool) : bowlTailsCount N x 0 = 0 := by
  simp [bowlTailsCount_def]

@[simp, grind =]
theorem bowlTailsCount_succ (N : ℕ) (x : ℕ → Bool) (n : ℕ) :
    bowlTailsCount N x (n + 1) = bowlTailsCount N x n + if x n then 0 else (N : ℝ) := by
  rw [bowlTailsCount_def, bowlTailsCount_def, Finset.sum_range_succ]

/-- The count `bowlTailsCount N x n` is nonnegative for every `N`, `x`, and `n`. -/
theorem bowlTailsCount_nonneg (N : ℕ) (x : ℕ → Bool) (n : ℕ) : 0 ≤ bowlTailsCount N x n := by
  rw [bowlTailsCount_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> positivity

/-- Total number of notes (`'Heads'` plus `'Tails'`) placed in the bowl across the first `n` runs of
the `N`-day protocol (`1` note when `x i = true`, and `N` notes when `x i = false`). -/
def bowlTotalCount (N : ℕ) (x : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if x i then 1 else (N : ℝ)

/-- Explicit unfolding equation for `bowlTotalCount`. -/
theorem bowlTotalCount_def (N : ℕ) (x : ℕ → Bool) (n : ℕ) :
    bowlTotalCount N x n = ∑ i ∈ Finset.range n, if x i then 1 else (N : ℝ) := by rfl

@[simp, grind =]
theorem bowlTotalCount_zero (N : ℕ) (x : ℕ → Bool) : bowlTotalCount N x 0 = 0 := by
  simp [bowlTotalCount_def]

@[simp, grind =]
theorem bowlTotalCount_succ (N : ℕ) (x : ℕ → Bool) (n : ℕ) :
    bowlTotalCount N x (n + 1) = bowlTotalCount N x n + if x n then 1 else (N : ℝ) := by
  rw [bowlTotalCount_def, bowlTotalCount_def, Finset.sum_range_succ]

/-- Across the first `n` runs, the `'Heads'` and `'Tails'` note counts sum to
`bowlTotalCount N x n`. -/
theorem bowlHeadsCount_add_bowlTailsCount (N : ℕ) (x : ℕ → Bool) (n : ℕ) :
    bowlHeadsCount x n + bowlTailsCount N x n = bowlTotalCount N x n := by
  rw [bowlHeadsCount_def, bowlTailsCount_def, bowlTotalCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> simp

/-- When `0 < N` and `0 < n`, at least one note is placed in the bowl on every run, so
`0 < bowlTotalCount N x n` holds strictly for every sequence `x`. -/
theorem bowlTotalCount_pos {N : ℕ} (hN : 0 < N) (x : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    0 < bowlTotalCount N x n := by
  rw [bowlTotalCount_def]
  refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.nonempty_range_iff.mpr hn.ne')
  split_ifs
  · norm_num
  · exact Nat.cast_pos.mpr hN

/-! ### Strong-law almost-sure convergence of per-run and per-awakening note ratios -/

private lemma integral_bernoulliCoinMeasure_bool {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (f : Bool → ℝ) :
    ∫ y, f y ∂bernoulliCoinMeasure h = h * f true + (1 - h) * f false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
    bernoulliCoinMeasure_real_singleton_true hh₀,
    bernoulliCoinMeasure_real_singleton_false hh₁]
  simp [smul_eq_mul]

private lemma ae_tendsto_average_bernoulliCoinMeasure {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (f : Bool → ℝ) :
    ∀ᵐ x ∂groismanRunsMeasure h,
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i))
        Filter.atTop (nhds (h * f true + (1 - h) * f false)) := by
  have hprob : IsProbabilityMeasure (bernoulliCoinMeasure h) :=
    isProbabilityMeasure_bernoulliCoinMeasure hh₀ hh₁
  rw [groismanRunsMeasure_def, ← integral_bernoulliCoinMeasure_bool hh₀ hh₁ f]
  exact (TauCeti.Probability.strong_law_ae_infinitePi (bernoulliCoinMeasure h)
    Integrable.of_finite).mono fun x hx ↦ hx.congr fun _ ↦ smul_eq_mul _ _

/-- Under `groismanRunsMeasure h` (`h ∈ [0, 1]`), the per-run proportion of Heads outcomes
`bowlHeadsCount x n / n` converges almost surely to `h` as `n → ∞`. -/
theorem ae_tendsto_runHeadsRatio {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    ∀ᵐ x ∂groismanRunsMeasure h,
      Filter.Tendsto (fun n : ℕ ↦ bowlHeadsCount x n / (n : ℝ)) Filter.atTop (nhds h) := by
  filter_upwards [ae_tendsto_average_bernoulliCoinMeasure hh₀ hh₁
      (fun b ↦ if b then (1 : ℝ) else 0)] with x hx
  have hlim :
      h * (if true then (1 : ℝ) else 0) + (1 - h) * (if false then (1 : ℝ) else 0) = h := by
    simp
  rw [hlim] at hx
  refine hx.congr (fun n ↦ ?_)
  rw [bowlHeadsCount_def, div_eq_inv_mul]

/-- Under a fair coin (`h = 1 / 2`), the per-run proportion of Heads outcomes
`bowlHeadsCount x n / n` converges almost surely to `1 / 2`. -/
theorem ae_tendsto_runHeadsRatio_half :
    ∀ᵐ x ∂groismanRunsMeasure (1 / 2),
      Filter.Tendsto (fun n : ℕ ↦ bowlHeadsCount x n / (n : ℝ)) Filter.atTop (nhds (1 / 2)) :=
  ae_tendsto_runHeadsRatio (by norm_num) (by norm_num)

/-- Under `groismanRunsMeasure h` (`0 < h < 1`, `0 < N`), the fraction of `'Heads'` notes in the
bowl `bowlHeadsCount x n / bowlTotalCount N x n` converges almost surely as `n → ∞` to
`1 / (N * ((1 - h) / h) + 1)`. -/
theorem ae_tendsto_bowlHeadsRatio {h : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N) :
    ∀ᵐ x ∂groismanRunsMeasure h,
      Filter.Tendsto (fun n : ℕ ↦ bowlHeadsCount x n / bowlTotalCount N x n)
        Filter.atTop (nhds (1 / ((N : ℝ) * ((1 - h) / h) + 1))) := by
  have hH := ae_tendsto_average_bernoulliCoinMeasure hh₀.le hh₁.le
    (fun b ↦ if b then (1 : ℝ) else 0)
  have hTot := ae_tendsto_average_bernoulliCoinMeasure hh₀.le hh₁.le
    (fun b ↦ if b then (1 : ℝ) else (N : ℝ))
  filter_upwards [hH, hTot] with x hxH hxTot
  simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero] at hxH hxTot
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1h : 0 < 1 - h := sub_pos.mpr hh₁
  have hden : h + (1 - h) * (N : ℝ) ≠ 0 := by positivity
  have hdiv := hxH.div hxTot hden
  have halg : h / (h + (1 - h) * (N : ℝ)) = 1 / ((N : ℝ) * ((1 - h) / h) + 1) := by
    have hden' : (N : ℝ) * (1 - h) + h ≠ 0 := by positivity
    field_simp [hh₀.ne', hden, hden']
    ring
  rw [halg] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn_ne : ((n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  simp only [Pi.div_apply, ← bowlHeadsCount_def, ← bowlTotalCount_def, mul_div_mul_left _ _ hn_ne]

/-- Under `groismanRunsMeasure h` (`0 < h < 1`, `0 < N`), the fraction of `'Tails'` notes in the
bowl `bowlTailsCount N x n / bowlTotalCount N x n` converges almost surely as `n → ∞` to
`(N * (1 - h)) / (N * (1 - h) + h)`. -/
theorem ae_tendsto_bowlTailsRatio {h : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N) :
    ∀ᵐ x ∂groismanRunsMeasure h,
      Filter.Tendsto (fun n : ℕ ↦ bowlTailsCount N x n / bowlTotalCount N x n)
        Filter.atTop (nhds (((N : ℝ) * (1 - h)) / ((N : ℝ) * (1 - h) + h))) := by
  have hT := ae_tendsto_average_bernoulliCoinMeasure hh₀.le hh₁.le
    (fun b ↦ if b then (0 : ℝ) else (N : ℝ))
  have hTot := ae_tendsto_average_bernoulliCoinMeasure hh₀.le hh₁.le
    (fun b ↦ if b then (1 : ℝ) else (N : ℝ))
  filter_upwards [hT, hTot] with x hxT hxTot
  simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, zero_add] at hxT hxTot
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1h : 0 < 1 - h := sub_pos.mpr hh₁
  have hden : h + (1 - h) * (N : ℝ) ≠ 0 := by positivity
  have hdiv := hxT.div hxTot hden
  have halg : (1 - h) * (N : ℝ) / (h + (1 - h) * (N : ℝ)) =
      ((N : ℝ) * (1 - h)) / ((N : ℝ) * (1 - h) + h) := by ring
  rw [halg] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn_ne : ((n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  simp only [Pi.div_apply, ← bowlTailsCount_def, ← bowlTotalCount_def, mul_div_mul_left _ _ hn_ne]

/-- In the canonical two-day fair-coin protocol (`N = 2`, `h = 1 / 2`), the fraction of `'Heads'`
notes in the bowl converges almost surely to `1 / 3` as the number of runs tends to infinity. -/
theorem ae_tendsto_bowlHeadsRatio_two_half :
    ∀ᵐ x ∂groismanRunsMeasure (1 / 2),
      Filter.Tendsto (fun n : ℕ ↦ bowlHeadsCount x n / bowlTotalCount 2 x n)
        Filter.atTop (nhds (1 / 3)) := by
  have h := ae_tendsto_bowlHeadsRatio (h := 1 / 2) (N := 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- In the canonical two-day fair-coin protocol (`N = 2`, `h = 1 / 2`), the fraction of `'Tails'`
notes in the bowl converges almost surely to `2 / 3` as the number of runs tends to infinity. -/
theorem ae_tendsto_bowlTailsRatio_two_half :
    ∀ᵐ x ∂groismanRunsMeasure (1 / 2),
      Filter.Tendsto (fun n : ℕ ↦ bowlTailsCount 2 x n / bowlTotalCount 2 x n)
        Filter.atTop (nhds (2 / 3)) := by
  have h := ae_tendsto_bowlTailsRatio (h := 1 / 2) (N := 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; exact h

/-- For `0 < h < 1`, `0 < N`, and any awakening duration `z ∈ (0, 24)`, the fraction of `'Heads'`
notes in Groisman's bowl converges almost surely to the Bayesian posterior probability of
`sbHeadsEvent` given `sbAwakeEvent N z` under `continuousSBMeasure h N`. -/
theorem ae_tendsto_bowlHeadsRatio_cond_sbAwakeEvent {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ∀ᵐ x ∂groismanRunsMeasure h,
      Filter.Tendsto (fun n : ℕ ↦ bowlHeadsCount x n / bowlTotalCount N x n)
        Filter.atTop
        (nhds (((continuousSBMeasure h N)[|sbAwakeEvent N z]).real sbHeadsEvent)) := by
  rw [cond_sbAwakeEvent_real_sbHeadsEvent hh₀ hh₁ hN hz₀ hz₁]
  exact ae_tendsto_bowlHeadsRatio hh₀ hh₁ hN

/-- In the two-day fair-coin protocol (`N = 2`, `h = 1 / 2`) with any awakening duration
`z ∈ (0, 24)`, the fraction of `'Heads'` notes in the bowl converges almost surely to the Bayesian
awake posterior `((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent`. -/
theorem ae_tendsto_bowlHeadsRatio_two_half_cond_sbAwakeEvent {z : ℝ}
    (hz₀ : 0 < z) (hz₁ : z < 24) :
    ∀ᵐ x ∂groismanRunsMeasure (1 / 2),
      Filter.Tendsto (fun n : ℕ ↦ bowlHeadsCount x n / bowlTotalCount 2 x n)
        Filter.atTop
        (nhds (((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent)) :=
  ae_tendsto_bowlHeadsRatio_cond_sbAwakeEvent (by norm_num) (by norm_num) (by norm_num) hz₀ hz₁

end Papers.arxiv_2408_06797
end
