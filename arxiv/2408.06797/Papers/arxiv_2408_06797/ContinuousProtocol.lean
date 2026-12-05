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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import TauCeti.Probability.ConditionalProbability

/-!
# Continuous-Time Sleeping Beauty Protocol and Prince Probability's Updates

This module formalizes the continuous-time Bayesian probability model of the Sleeping Beauty
problem and its outsider extension (Prince Probability) from Laurens Walleghem,
*"Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon their fateful
encounter"* (`arXiv:2408.06797v1`), under standard Lean axioms.

The experiment runs over `N` consecutive 24-hour days, modeled as the Borel interval
`experimentInterval N = [0, 24 * N) ⊆ ℝ`, paired with an independent coin toss in `Bool`
(`true` for Heads with bias `h`, `false` for Tails with bias `1 - h`). On the product sample
space `Bool × ℝ`, the joint prior law `continuousSBMeasure h N` pairs `bernoulliCoinMeasure h`
with Lebesgue measure conditioned on `experimentInterval N`:

* Under Heads (`ω.1 = true`), Sleeping Beauty is awakened once on day `0` during `[0, z)`.
* Under Tails (`ω.1 = false`), Sleeping Beauty is awakened on each of the `N` days
  `d ∈ {0, ..., N - 1}` during `[24 * d, 24 * d + z)`.

Conditioning on `sbAwakeEvent N z` yields the Bayesian posterior credence
`1 / (N * ((1 - h) / h) + 1)` in Heads, independent of the awakening duration `z ∈ (0, 24)`. For
a fair coin (`h = 1 / 2`) and `N = 2` days, both Sleeping Beauty upon awakening and Prince
Probability upon observing her awake update their credence in Heads from `1 / 2` down to `1 / 3`.
Conversely, conditioning on `sbAsleepEvent 2 x` (`0 < x < 24`) raises the credence in Heads to
`(1 - x / 48) / (2 - 3 * (x / 48)) > 1 / 2`, which depends explicitly on `x`.

## Main declarations

* `Papers.arxiv_2408_06797.bernoulliCoinMeasure`: coin-toss measure on `Bool` with Heads weight `h`
  and Tails weight `1 - h`, bridged to `ProbabilityTheory.bernoulliMeasure` via
  `Papers.arxiv_2408_06797.bernoulliMeasure_eq_bernoulliCoinMeasure`.
* `Papers.arxiv_2408_06797.experimentInterval`, `Papers.arxiv_2408_06797.continuousSBMeasure`: the
  `N`-day time interval `[0, 24 * N)` and product prior measure on `Bool × ℝ`.
* `Papers.arxiv_2408_06797.sbHeadsEvent`, `Papers.arxiv_2408_06797.sbTailsEvent`,
  `Papers.arxiv_2408_06797.sbDayEvent`, `Papers.arxiv_2408_06797.sbAwakeEvent`,
  `Papers.arxiv_2408_06797.sbAsleepEvent`: measurable events on `Bool × ℝ`.
* `Papers.arxiv_2408_06797.cond_sbAwakeEvent_real_sbHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_sbAwakeEvent_real_sbTailsEvent`,
  `Papers.arxiv_2408_06797.cond_sbAwakeEvent_half_real_sbHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_sbAwakeEvent_half_real_sbTailsEvent`: general `N`-day, `z`-hour
  Bayesian posteriors given that Sleeping Beauty is awake, together with duration independence
  `Papers.arxiv_2408_06797.cond_sbAwakeEvent_real_sbHeadsEvent_eq_of_mem_Ioo`.
* `Papers.arxiv_2408_06797.cond_sbAwakeEvent_half_two_one_real_sbHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_sbAwakeEvent_half_two_one_lt_prior`: the `1 / 3` posterior and
  strict downward update from the `1 / 2` prior in the canonical two-day fair-coin protocol.
* `Papers.arxiv_2408_06797.cond_sbAsleepEvent_half_two_real_sbHeadsEvent`,
  `Papers.arxiv_2408_06797.half_lt_cond_sbAsleepEvent_half_two_real_sbHeadsEvent`: posterior
  credence in Heads when Sleeping Beauty is asleep (or dreaming) and strict upward update over
  `1 / 2`.
* `Papers.arxiv_2408_06797.cond_sbAwakeEvent_half_real_sbHeadsEvent_ne_one_div`,
  `Papers.arxiv_2408_06797.tendsto_cond_sbAwakeEvent_half_real_sbHeadsEvent_atTop`: refutation of
  the `1 / N` slip in Footnote 9 and verification of the `N → ∞` limit `0`.

## Source correspondence

* Section 2 (`\label{sec:SB_Thirder}`, `main.tex:175–201`), Equations (1)–(4)
  (`\label{sec:Heads_prob_main}`) and Prince Probability's downward update (`main.tex:228–238`):
  `cond_sbHeadsEvent_two_one_eq_inter_monday`, `cond_sbHeadsEvent_half_two_one_real_sbAwakeEvent`,
  `cond_sbTailsEvent_two_one_eq_add_days`, `cond_sbTailsEvent_half_two_one_real_sbAwakeEvent`,
  `continuousSBMeasure_real_sbAwakeEvent_eq_total_prob`,
  `continuousSBMeasure_half_two_one_real_sbAwakeEvent`,
  `cond_sbAwakeEvent_half_two_one_real_sbHeadsEvent`,
  `cond_sbAwakeEvent_half_two_one_real_sbTailsEvent`,
  `cond_sbAwakeEvent_half_two_one_lt_prior`.
* Section 2, Remark 1 (`main.tex:204–222`), Equations (5)–(7) (`\label{eq:many_awakenings_H}`):
  `cond_sbHeadsEvent_real_sbAwakeEvent`, `cond_sbTailsEvent_real_sbAwakeEvent`,
  `continuousSBMeasure_real_sbAwakeEvent`, `continuousSBMeasure_half_real_sbAwakeEvent`,
  `cond_sbAwakeEvent_half_real_sbHeadsEvent`, `cond_sbAwakeEvent_half_real_sbTailsEvent`,
  `cond_sbAwakeEvent_real_sbHeadsEvent_eq_of_mem_Ioo`,
  `cond_sbAwakeEvent_half_nine_real_sbHeadsEvent`.
* Section 2, dreaming / asleep analysis (`main.tex:243–258`), Equations (8)–(9):
  `cond_sbHeadsEvent_half_two_real_sbAsleepEvent`,
  `cond_sbTailsEvent_half_two_real_sbAsleepEvent`,
  `continuousSBMeasure_half_two_real_sbAsleepEvent`,
  `cond_sbAsleepEvent_half_two_real_sbHeadsEvent`,
  `half_lt_cond_sbAsleepEvent_half_two_real_sbHeadsEvent`,
  `cond_sbAsleepEvent_half_two_twentyThree_real_sbHeadsEvent`,
  `cond_sbAsleepEvent_half_two_one_real_sbHeadsEvent`.
* Section 3.2 (`\label{sec:unfair_coin}`, `main.tex:389`) and Section 4.1 (`\label{sec:literature}`,
  `main.tex:444–449`, Equation (20)): `cond_sbAwakeEvent_real_sbHeadsEvent`,
  `cond_sbAwakeEvent_quarter_two_real_sbHeadsEvent`.
* Section 5 (`\label{sec:SB_and_FR}`, `main.tex:509`), Footnote 9:
  `cond_sbAwakeEvent_half_real_sbHeadsEvent_ne_one_div`,
  `cond_sbAwakeEvent_half_two_one_ne_half`,
  `tendsto_cond_sbAwakeEvent_half_real_sbHeadsEvent_atTop`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06797

/-! ### Bernoulli coin-toss measure on `Bool` -/

/-- The coin-toss measure on `Bool` assigning mass `ENNReal.ofReal h` to `true` (Heads) and
`ENNReal.ofReal (1 - h)` to `false` (Tails). -/
noncomputable def bernoulliCoinMeasure (h : ℝ) : Measure Bool :=
  ENNReal.ofReal h • Measure.dirac true + ENNReal.ofReal (1 - h) • Measure.dirac false

/-- Unfolding equation for `bernoulliCoinMeasure`. -/
theorem bernoulliCoinMeasure_def (h : ℝ) :
    bernoulliCoinMeasure h =
      ENNReal.ofReal h • Measure.dirac true + ENNReal.ofReal (1 - h) • Measure.dirac false := by
  rfl

/-- `bernoulliCoinMeasure h` is a finite measure for every real parameter `h`. -/
instance instIsFiniteMeasureBernoulliCoinMeasure (h : ℝ) :
    IsFiniteMeasure (bernoulliCoinMeasure h) :=
  ⟨by simp [bernoulliCoinMeasure_def, ENNReal.add_lt_top]⟩

@[simp, grind =]
theorem bernoulliCoinMeasure_singleton_true (h : ℝ) :
    bernoulliCoinMeasure h {true} = ENNReal.ofReal h := by
  simp [bernoulliCoinMeasure_def]

@[simp, grind =]
theorem bernoulliCoinMeasure_singleton_false (h : ℝ) :
    bernoulliCoinMeasure h {false} = ENNReal.ofReal (1 - h) := by
  simp [bernoulliCoinMeasure_def]

/-- For `h ∈ [0, 1]`, the total mass of `bernoulliCoinMeasure h` on `Bool` equals `1`. -/
@[grind =]
theorem bernoulliCoinMeasure_univ {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    bernoulliCoinMeasure h Set.univ = 1 := by
  simp only [bernoulliCoinMeasure_def, add_apply, smul_apply, MeasurableSet.univ,
    Measure.dirac_apply', Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hh₀ (sub_nonneg.mpr hh₁), add_sub_cancel, ENNReal.ofReal_one]

@[simp, grind =]
theorem bernoulliCoinMeasure_real_singleton_true {h : ℝ} (hh₀ : 0 ≤ h) :
    (bernoulliCoinMeasure h).real {true} = h := by
  simp [measureReal_def, ENNReal.toReal_ofReal hh₀]

@[simp, grind =]
theorem bernoulliCoinMeasure_real_singleton_false {h : ℝ} (hh₁ : h ≤ 1) :
    (bernoulliCoinMeasure h).real {false} = 1 - h := by
  simp [measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.mpr hh₁)]

/-- For `h ∈ [0, 1]`, `bernoulliCoinMeasure h` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliCoinMeasure {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    IsProbabilityMeasure (bernoulliCoinMeasure h) :=
  ⟨bernoulliCoinMeasure_univ hh₀ hh₁⟩

/-- For `p` in the unit interval `[0, 1]`, Mathlib's `bernoulliMeasure true false p` agrees with
`bernoulliCoinMeasure (p : ℝ)`. -/
theorem bernoulliMeasure_eq_bernoulliCoinMeasure (p : unitInterval) :
    bernoulliMeasure true false p = bernoulliCoinMeasure (p : ℝ) := by
  rw [bernoulliMeasure_def, bernoulliCoinMeasure_def,
    ENNReal.ofReal_eq_coe_nnreal p.2.1,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
  rfl

/-! ### Continuous experiment interval and joint prior measure -/

/-- The continuous time interval `[0, 24 * N)` (in hours) of an `N`-day Sleeping Beauty
experiment. -/
def experimentInterval (N : ℕ) : Set ℝ :=
  Set.Ico 0 (24 * (N : ℝ))

/-- Unfolding equation for `experimentInterval`. -/
theorem experimentInterval_def (N : ℕ) :
    experimentInterval N = Set.Ico 0 (24 * (N : ℝ)) := by
  rfl

@[simp, grind =]
theorem mem_experimentInterval_iff {N : ℕ} {t : ℝ} :
    t ∈ experimentInterval N ↔ 0 ≤ t ∧ t < 24 * (N : ℝ) := by
  rw [experimentInterval_def, Set.mem_Ico]

@[measurability, simp]
theorem measurableSet_experimentInterval (N : ℕ) :
    MeasurableSet (experimentInterval N) :=
  measurableSet_Ico

/-- The Lebesgue measure of `experimentInterval N` is `ENNReal.ofReal (24 * N)`. -/
@[simp, grind =]
theorem volume_experimentInterval (N : ℕ) :
    MeasureTheory.volume (experimentInterval N) = ENNReal.ofReal (24 * (N : ℝ)) := by
  rw [experimentInterval_def, Real.volume_Ico, sub_zero]

/-- The real-valued Lebesgue measure of `experimentInterval N` is `24 * N`. -/
@[simp, grind =]
theorem volume_real_experimentInterval (N : ℕ) :
    MeasureTheory.volume.real (experimentInterval N) = 24 * (N : ℝ) := by
  simp [measureReal_def]

/-- Conditioning Lebesgue measure on `experimentInterval N` produces a probability measure whenever
`0 < N`. -/
theorem isProbabilityMeasure_cond_volume_experimentInterval {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval N]) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [volume_experimentInterval]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [volume_experimentInterval]
    exact ENNReal.ofReal_ne_top

/-- The joint prior measure on `Bool × ℝ` for the `N`-day continuous-time Sleeping Beauty protocol
with Heads bias `h`, defined as the product of `bernoulliCoinMeasure h` and Lebesgue measure
conditioned on `experimentInterval N`. -/
noncomputable def continuousSBMeasure (h : ℝ) (N : ℕ) : Measure (Bool × ℝ) :=
  (bernoulliCoinMeasure h).prod (MeasureTheory.volume[|experimentInterval N])

/-- Unfolding equation for `continuousSBMeasure`. -/
theorem continuousSBMeasure_def (h : ℝ) (N : ℕ) :
    continuousSBMeasure h N =
      (bernoulliCoinMeasure h).prod (MeasureTheory.volume[|experimentInterval N]) := by
  rfl

/-- `continuousSBMeasure h N` is a finite measure for all `h : ℝ` and `N : ℕ`. -/
instance instIsFiniteMeasureContinuousSBMeasure (h : ℝ) (N : ℕ) :
    IsFiniteMeasure (continuousSBMeasure h N) := by
  rw [continuousSBMeasure_def]
  infer_instance

/-- For `h ∈ [0, 1]` and `0 < N`, `continuousSBMeasure h N` is a probability measure on
`Bool × ℝ`. -/
theorem isProbabilityMeasure_continuousSBMeasure {h : ℝ} {N : ℕ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hN : 0 < N) :
    IsProbabilityMeasure (continuousSBMeasure h N) := by
  have hcoin : IsProbabilityMeasure (bernoulliCoinMeasure h) :=
    isProbabilityMeasure_bernoulliCoinMeasure hh₀ hh₁
  have htime : IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval N]) :=
    isProbabilityMeasure_cond_volume_experimentInterval hN
  rw [continuousSBMeasure_def]
  infer_instance

/-! ### Genuine protocol events in `Set (Bool × ℝ)` -/

/-- The event in `Bool × ℝ` that the coin toss lands Heads (`true`). -/
def sbHeadsEvent : Set (Bool × ℝ) :=
  {ω | ω.1 = true}

/-- Unfolding equation for `sbHeadsEvent`. -/
theorem sbHeadsEvent_def : sbHeadsEvent = {ω | ω.1 = true} := by
  rfl

@[simp, grind =]
theorem mem_sbHeadsEvent_iff {ω : Bool × ℝ} : ω ∈ sbHeadsEvent ↔ ω.1 = true := by
  rfl

@[measurability, simp]
theorem measurableSet_sbHeadsEvent : MeasurableSet sbHeadsEvent :=
  (measurableSet_singleton true).preimage measurable_fst

/-- The event in `Bool × ℝ` that the coin toss lands Tails (`false`). -/
def sbTailsEvent : Set (Bool × ℝ) :=
  {ω | ω.1 = false}

/-- Unfolding equation for `sbTailsEvent`. -/
theorem sbTailsEvent_def : sbTailsEvent = {ω | ω.1 = false} := by
  rfl

@[simp, grind =]
theorem mem_sbTailsEvent_iff {ω : Bool × ℝ} : ω ∈ sbTailsEvent ↔ ω.1 = false := by
  rfl

@[measurability, simp]
theorem measurableSet_sbTailsEvent : MeasurableSet sbTailsEvent :=
  (measurableSet_singleton false).preimage measurable_fst

@[simp]
theorem compl_sbHeadsEvent : sbHeadsEventᶜ = sbTailsEvent := by
  ext ⟨b, _⟩
  cases b <;> simp

@[simp]
theorem compl_sbTailsEvent : sbTailsEventᶜ = sbHeadsEvent := by
  ext ⟨b, _⟩
  cases b <;> simp

/-- `sbHeadsEvent` and `sbTailsEvent` are disjoint events in `Bool × ℝ`. -/
theorem disjoint_sbHeadsEvent_sbTailsEvent : Disjoint sbHeadsEvent sbTailsEvent := by
  rw [Set.disjoint_left]
  intro ω hH hT
  rw [mem_sbHeadsEvent_iff] at hH
  rw [mem_sbTailsEvent_iff, hH] at hT
  exact Bool.noConfusion hT

/-- The event in `Bool × ℝ` that the time coordinate lies in day `d` (`[24 * d, 24 * (d + 1))`,
with `d = 0` representing Monday, `d = 1` representing Tuesday, and so on). -/
def sbDayEvent (d : ℕ) : Set (Bool × ℝ) :=
  {ω | ω.2 ∈ Set.Ico (24 * (d : ℝ)) (24 * ((d : ℝ) + 1))}

/-- Unfolding equation for `sbDayEvent`. -/
theorem sbDayEvent_def (d : ℕ) :
    sbDayEvent d = {ω | ω.2 ∈ Set.Ico (24 * (d : ℝ)) (24 * ((d : ℝ) + 1))} := by
  rfl

@[simp, grind =]
theorem mem_sbDayEvent_iff {d : ℕ} {ω : Bool × ℝ} :
    ω ∈ sbDayEvent d ↔ ω.2 ∈ Set.Ico (24 * (d : ℝ)) (24 * ((d : ℝ) + 1)) := by
  rfl

@[measurability, simp]
theorem measurableSet_sbDayEvent (d : ℕ) : MeasurableSet (sbDayEvent d) :=
  measurableSet_Ico.preimage measurable_snd

/-- The event in `Bool × ℝ` that Sleeping Beauty is awake in the `N`-day protocol with `z`-hour
awakenings: on `[0, z)` of day `0` under Heads (when `0 < N`), and on `[24 * d, 24 * d + z)` for
some day `d < N` under Tails. -/
def sbAwakeEvent (N : ℕ) (z : ℝ) : Set (Bool × ℝ) :=
  {ω | (ω.1 = true ∧ 0 < N ∧ ω.2 ∈ Set.Ico 0 z) ∨
    (ω.1 = false ∧ ∃ d < N, ω.2 ∈ Set.Ico (24 * (d : ℝ)) (24 * (d : ℝ) + z))}

/-- Unfolding equation for `sbAwakeEvent`. -/
theorem sbAwakeEvent_def (N : ℕ) (z : ℝ) :
    sbAwakeEvent N z =
      {ω | (ω.1 = true ∧ 0 < N ∧ ω.2 ∈ Set.Ico 0 z) ∨
        (ω.1 = false ∧ ∃ d < N, ω.2 ∈ Set.Ico (24 * (d : ℝ)) (24 * (d : ℝ) + z))} := by
  rfl

@[simp, grind =]
theorem mem_sbAwakeEvent_iff {N : ℕ} {z : ℝ} {ω : Bool × ℝ} :
    ω ∈ sbAwakeEvent N z ↔
      (ω.1 = true ∧ 0 < N ∧ ω.2 ∈ Set.Ico 0 z) ∨
        (ω.1 = false ∧ ∃ d < N, ω.2 ∈ Set.Ico (24 * (d : ℝ)) (24 * (d : ℝ) + z)) := by
  rfl

@[measurability, simp]
theorem measurableSet_sbAwakeEvent (N : ℕ) (z : ℝ) :
    MeasurableSet (sbAwakeEvent N z) := by
  have heq : sbAwakeEvent N z =
      (if 0 < N then ({true} : Set Bool) ×ˢ Set.Ico 0 z else ∅) ∪
        (({false} : Set Bool) ×ˢ
          ⋃ d ∈ Finset.range N, Set.Ico (24 * (d : ℝ)) (24 * (d : ℝ) + z)) := by
    ext ⟨b, t⟩
    by_cases hN : 0 < N <;> cases b <;> simp only [mem_sbAwakeEvent_iff, Set.mem_union,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_Ico,
      Set.mem_empty_iff_false, hN, ↓reduceIte] <;> aesop
  rw [heq]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact (measurableSet_singleton true).prod measurableSet_Ico
    · exact MeasurableSet.empty
  · exact (measurableSet_singleton false).prod
      (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico)

/-- The event in `Bool × ℝ` that Sleeping Beauty is asleep during the `N`-day experiment with
`z`-hour awakenings, defined inside `Set.univ ×ˢ experimentInterval N` as the complement of
`sbAwakeEvent N z`. -/
def sbAsleepEvent (N : ℕ) (z : ℝ) : Set (Bool × ℝ) :=
  (Set.univ ×ˢ experimentInterval N) \ sbAwakeEvent N z

/-- Unfolding equation for `sbAsleepEvent`. -/
theorem sbAsleepEvent_def (N : ℕ) (z : ℝ) :
    sbAsleepEvent N z = (Set.univ ×ˢ experimentInterval N) \ sbAwakeEvent N z := by
  rfl

@[simp, grind =]
theorem mem_sbAsleepEvent_iff {N : ℕ} {z : ℝ} {ω : Bool × ℝ} :
    ω ∈ sbAsleepEvent N z ↔ ω.2 ∈ experimentInterval N ∧ ω ∉ sbAwakeEvent N z := by
  simp [sbAsleepEvent_def]

@[measurability, simp]
theorem measurableSet_sbAsleepEvent (N : ℕ) (z : ℝ) :
    MeasurableSet (sbAsleepEvent N z) :=
  (MeasurableSet.univ.prod (measurableSet_experimentInterval N)).diff
    (measurableSet_sbAwakeEvent N z)

/-- Conditioning `continuousSBMeasure h N` on `sbAsleepEvent N z` agrees with conditioning on the
full-space complement `(sbAwakeEvent N z)ᶜ`, since `continuousSBMeasure h N` is concentrated on
`Set.univ ×ˢ experimentInterval N`. -/
theorem cond_sbAsleepEvent_eq_cond_compl (h : ℝ) (N : ℕ) (z : ℝ) :
    (continuousSBMeasure h N)[|sbAsleepEvent N z] =
      (continuousSBMeasure h N)[|(sbAwakeEvent N z)ᶜ] := by
  apply cond_congr_ae
  rw [Filter.eventuallyEqSet_iff, ae_iff]
  refine measure_mono_null (t := Set.univ ×ˢ (experimentInterval N)ᶜ) ?_ ?_
  · rintro ⟨b, t⟩ ht
    simp only [Set.mem_compl_iff, mem_sbAsleepEvent_iff] at ht
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_compl_iff]
    intro hmem
    exact ht ⟨fun h ↦ h.2, fun h ↦ ⟨hmem, h⟩⟩
  · rw [continuousSBMeasure_def, Measure.prod_prod,
      cond_apply (measurableSet_experimentInterval N), Set.inter_compl_self, measure_empty,
      mul_zero, mul_zero]

/-! ### Private measure and set decomposition helpers -/

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    measureReal_def, measureReal_def, div_eq_inv_mul]

private lemma cond_volume_experimentInterval_real_self {N : ℕ} (hN : 0 < N) :
    (MeasureTheory.volume[|experimentInterval N]).real (experimentInterval N) = 1 := by
  rw [measureReal_def,
    cond_apply_self (by
      rw [volume_experimentInterval]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (by rw [volume_experimentInterval]; exact ENNReal.ofReal_ne_top),
    ENNReal.toReal_one]

private lemma cond_volume_experimentInterval_real_Ico {N : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 24 * (N : ℝ)) :
    (MeasureTheory.volume[|experimentInterval N]).real (Set.Ico a b) =
      (b - a) / (24 * (N : ℝ)) := by
  have hsub : Set.Ico a b ⊆ experimentInterval N := Set.Ico_subset_Ico ha hb
  rw [cond_real_of_subset measurableSet_Ico hsub, volume_real_experimentInterval]
  simp only [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma sbHeadsEvent_eq_prod :
    sbHeadsEvent = ({true} : Set Bool) ×ˢ Set.univ := by
  ext ⟨b, _⟩
  simp

private lemma sbTailsEvent_eq_prod :
    sbTailsEvent = ({false} : Set Bool) ×ˢ Set.univ := by
  ext ⟨b, _⟩
  simp

private lemma sbHeadsEvent_inter_sbAwakeEvent_eq {N : ℕ} (hN : 0 < N) (z : ℝ) :
    sbHeadsEvent ∩ sbAwakeEvent N z = ({true} : Set Bool) ×ˢ Set.Ico 0 z := by
  ext ⟨b, t⟩
  cases b <;> simp [hN]

private lemma sbAwakeEvent_subset_univ_prod_experimentInterval {N : ℕ} {z : ℝ} (hz₁ : z ≤ 24) :
    sbAwakeEvent N z ⊆ Set.univ ×ˢ experimentInterval N := by
  rintro ⟨b, t⟩ hω
  rw [mem_sbAwakeEvent_iff] at hω
  simp only [Set.mem_prod, Set.mem_univ, true_and, mem_experimentInterval_iff]
  rcases hω with ⟨_, hN, ht₀, htz⟩ | ⟨_, d, hd, ht₀, htz⟩
  · have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ⟨ht₀, by linarith⟩
  · have hd' : (d : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hd
    have hd₀ : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    exact ⟨by linarith, by linarith⟩

private lemma pairwiseDisjoint_sbDayEvent :
    (Set.univ : Set ℕ).PairwiseDisjoint sbDayEvent := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨_, t⟩ ht₁ ht₂
  rw [mem_sbDayEvent_iff, Set.mem_Ico] at ht₁ ht₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (d₁ : ℝ) + 1 ≤ (d₂ : ℝ) := by exact_mod_cast hlt
    linarith
  · have hle : (d₂ : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast hgt
    linarith

private lemma sbTailsEvent_inter_sbAwakeEvent_inter_day_eq {N d : ℕ} {z : ℝ}
    (hz₁ : z ≤ 24) (hd : d < N) :
    sbTailsEvent ∩ sbAwakeEvent N z ∩ sbDayEvent d =
      ({false} : Set Bool) ×ˢ Set.Ico (24 * (d : ℝ)) (24 * (d : ℝ) + z) := by
  ext ⟨b, t⟩
  cases b
  · simp only [Set.mem_inter_iff, mem_sbTailsEvent_iff, mem_sbAwakeEvent_iff, mem_sbDayEvent_iff,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ico, Bool.false_eq_true, false_and, false_or,
      true_and]
    constructor
    · rintro ⟨⟨d', _, ht₀, htz⟩, hd₀, hd₁⟩
      rcases lt_trichotomy d' d with hlt | rfl | hgt
      · have hle : (d' : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt
        linarith
      · exact ⟨ht₀, htz⟩
      · have hle : (d : ℝ) + 1 ≤ (d' : ℝ) := by exact_mod_cast hgt
        linarith
    · rintro ⟨ht₀, htz⟩
      exact ⟨⟨d, hd, ht₀, htz⟩, ht₀, by linarith⟩
  · simp

private lemma sbTailsEvent_inter_sbAwakeEvent_eq_biUnion {N : ℕ} {z : ℝ} (hz₁ : z ≤ 24) :
    sbTailsEvent ∩ sbAwakeEvent N z =
      ⋃ d ∈ Finset.range N, (sbTailsEvent ∩ sbAwakeEvent N z ∩ sbDayEvent d) := by
  ext ⟨b, t⟩
  cases b
  · simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, mem_sbTailsEvent_iff,
      mem_sbAwakeEvent_iff, mem_sbDayEvent_iff, Set.mem_Ico, Bool.false_eq_true, false_and,
      false_or, true_and]
    exact ⟨fun ⟨d, hd, ht₀, htz⟩ ↦ ⟨d, hd, ⟨d, hd, ht₀, htz⟩, ht₀, by linarith⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  · simp

/-! ### Prior probabilities and per-day awake intersection masses -/

/-- Under `continuousSBMeasure h N` with `0 ≤ h` and `0 < N`, the prior probability of Heads is
`h`. -/
theorem continuousSBMeasure_real_sbHeadsEvent {h : ℝ} {N : ℕ} (hh₀ : 0 ≤ h) (hN : 0 < N) :
    (continuousSBMeasure h N).real sbHeadsEvent = h := by
  have hprob : IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval N]) :=
    isProbabilityMeasure_cond_volume_experimentInterval hN
  rw [continuousSBMeasure_def, sbHeadsEvent_eq_prod, measureReal_prod_prod,
    bernoulliCoinMeasure_real_singleton_true hh₀, probReal_univ, mul_one]

/-- Under a fair coin (`h = 1 / 2`) and `0 < N`, the prior probability of Heads is `1 / 2`. -/
theorem continuousSBMeasure_half_real_sbHeadsEvent {N : ℕ} (hN : 0 < N) :
    (continuousSBMeasure (1 / 2) N).real sbHeadsEvent = 1 / 2 :=
  continuousSBMeasure_real_sbHeadsEvent (by norm_num) hN

/-- Under `continuousSBMeasure h N` with `h ≤ 1` and `0 < N`, the prior probability of Tails is
`1 - h`. -/
theorem continuousSBMeasure_real_sbTailsEvent {h : ℝ} {N : ℕ} (hh₁ : h ≤ 1) (hN : 0 < N) :
    (continuousSBMeasure h N).real sbTailsEvent = 1 - h := by
  have hprob : IsProbabilityMeasure (MeasureTheory.volume[|experimentInterval N]) :=
    isProbabilityMeasure_cond_volume_experimentInterval hN
  rw [continuousSBMeasure_def, sbTailsEvent_eq_prod, measureReal_prod_prod,
    bernoulliCoinMeasure_real_singleton_false hh₁, probReal_univ, mul_one]

/-- Under a fair coin (`h = 1 / 2`) and `0 < N`, the prior probability of Tails is `1 / 2`. -/
theorem continuousSBMeasure_half_real_sbTailsEvent {N : ℕ} (hN : 0 < N) :
    (continuousSBMeasure (1 / 2) N).real sbTailsEvent = 1 / 2 := by
  rw [continuousSBMeasure_real_sbTailsEvent (by norm_num) hN]
  norm_num

/-- Under `continuousSBMeasure h N` (`0 ≤ h`, `0 < N`, `0 ≤ z ≤ 24`), the joint mass of Heads,
being awake, and day `d` equals `h * (z / 24) / N` on day `d = 0` and `0` on every day `d ≠ 0`. -/
theorem continuousSBMeasure_real_sbHeadsEvent_inter_sbAwake_inter_day {h z : ℝ} {N d : ℕ}
    (hh₀ : 0 ≤ h) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    (continuousSBMeasure h N).real (sbHeadsEvent ∩ sbAwakeEvent N z ∩ sbDayEvent d) =
      if d = 0 then h * (z / 24) / (N : ℝ) else 0 := by
  split_ifs with hd
  · subst hd
    have hset : sbHeadsEvent ∩ sbAwakeEvent N z ∩ sbDayEvent 0 =
        ({true} : Set Bool) ×ˢ Set.Ico 0 z := by
      ext ⟨b, t⟩
      cases b
      · simp
      · simp only [Set.mem_inter_iff, mem_sbHeadsEvent_iff, mem_sbAwakeEvent_iff,
          mem_sbDayEvent_iff, Nat.cast_zero, mul_zero, zero_add, mul_one, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_Ico, Bool.true_eq_false, false_and, or_false, true_and,
          hN]
        exact ⟨fun ⟨ht, _⟩ ↦ ht, fun ⟨ht₀, htz⟩ ↦ ⟨⟨ht₀, htz⟩, ht₀, by linarith⟩⟩
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [hset, continuousSBMeasure_def, measureReal_prod_prod,
      bernoulliCoinMeasure_real_singleton_true hh₀,
      cond_volume_experimentInterval_real_Ico le_rfl hz₀ (by linarith)]
    ring
  · have hempty : sbHeadsEvent ∩ sbAwakeEvent N z ∩ sbDayEvent d = ∅ := by
      ext ⟨b, t⟩
      cases b
      · simp
      · simp only [Set.mem_inter_iff, mem_sbHeadsEvent_iff, mem_sbAwakeEvent_iff,
          mem_sbDayEvent_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, Bool.true_eq_false,
          false_and, or_false, true_and, not_and]
        intro ⟨_, _, htz⟩ hd₀ _
        have hd₁ : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
        linarith
    simp [hempty]

/-- Under `continuousSBMeasure h N` (`h ≤ 1`, `0 ≤ z ≤ 24`, `d < N`), the joint mass of Tails,
being awake, and day `d` equals `(1 - h) * (z / 24) / N`. -/
theorem continuousSBMeasure_real_sbTailsEvent_inter_sbAwake_inter_day {h z : ℝ} {N d : ℕ}
    (hh₁ : h ≤ 1) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) (hd : d < N) :
    (continuousSBMeasure h N).real (sbTailsEvent ∩ sbAwakeEvent N z ∩ sbDayEvent d) =
      (1 - h) * (z / 24) / (N : ℝ) := by
  have hd' : (d : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) ≤ 24 * (d : ℝ) := by positivity
  rw [sbTailsEvent_inter_sbAwakeEvent_inter_day_eq hz₁ hd, continuousSBMeasure_def,
    measureReal_prod_prod, bernoulliCoinMeasure_real_singleton_false hh₁,
    cond_volume_experimentInterval_real_Ico hd₀ (by linarith) (by linarith)]
  ring

private lemma continuousSBMeasure_real_sbHeadsEvent_inter_sbAwakeEvent {h z : ℝ} {N : ℕ}
    (hh₀ : 0 ≤ h) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    (continuousSBMeasure h N).real (sbHeadsEvent ∩ sbAwakeEvent N z) =
      h * ((z / 24) / (N : ℝ)) := by
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [sbHeadsEvent_inter_sbAwakeEvent_eq hN, continuousSBMeasure_def, measureReal_prod_prod,
    bernoulliCoinMeasure_real_singleton_true hh₀,
    cond_volume_experimentInterval_real_Ico le_rfl hz₀ (by linarith)]
  ring

private lemma continuousSBMeasure_real_sbTailsEvent_inter_sbAwakeEvent {h z : ℝ} {N : ℕ}
    (hh₁ : h ≤ 1) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    (continuousSBMeasure h N).real (sbTailsEvent ∩ sbAwakeEvent N z) =
      (1 - h) * (z / 24) := by
  rw [sbTailsEvent_inter_sbAwakeEvent_eq_biUnion hz₁, measureReal_biUnion_finset]
  · have hsum : ∀ d ∈ Finset.range N,
        (continuousSBMeasure h N).real (sbTailsEvent ∩ sbAwakeEvent N z ∩ sbDayEvent d) =
          (1 - h) * (z / 24) / (N : ℝ) := fun d hd ↦
      continuousSBMeasure_real_sbTailsEvent_inter_sbAwake_inter_day hh₁ hz₀ hz₁
        (Finset.mem_range.mp hd)
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN_ne]
  · intro d₁ _ d₂ _ hne
    exact (pairwiseDisjoint_sbDayEvent trivial trivial hne).mono
      Set.inter_subset_right Set.inter_subset_right
  · intro d _
    exact (measurableSet_sbTailsEvent.inter (measurableSet_sbAwakeEvent N z)).inter
      (measurableSet_sbDayEvent d)

/-! ### General `N`-day, `z`-hour conditional and total awake probabilities -/

/-- Conditioned on Heads (`0 < h`, `0 < N`, `0 ≤ z ≤ 24`), the probability that Sleeping Beauty is
awake is `(z / 24) / N`. -/
theorem cond_sbHeadsEvent_real_sbAwakeEvent {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    ((continuousSBMeasure h N)[|sbHeadsEvent]).real (sbAwakeEvent N z) =
      (z / 24) / (N : ℝ) := by
  rw [cond_real_apply _ measurableSet_sbHeadsEvent,
    continuousSBMeasure_real_sbHeadsEvent_inter_sbAwakeEvent hh₀.le hN hz₀ hz₁,
    continuousSBMeasure_real_sbHeadsEvent hh₀.le hN, mul_div_cancel_left₀ _ hh₀.ne']

/-- Conditioned on Tails (`h < 1`, `0 < N`, `0 ≤ z ≤ 24`), the probability that Sleeping Beauty is
awake is `z / 24`. -/
theorem cond_sbTailsEvent_real_sbAwakeEvent {h z : ℝ} {N : ℕ}
    (hh₁ : h < 1) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    ((continuousSBMeasure h N)[|sbTailsEvent]).real (sbAwakeEvent N z) = z / 24 := by
  have hsub : 1 - h ≠ 0 := sub_ne_zero.mpr hh₁.ne'
  rw [cond_real_apply _ measurableSet_sbTailsEvent,
    continuousSBMeasure_real_sbTailsEvent_inter_sbAwakeEvent hh₁.le hN hz₀ hz₁,
    continuousSBMeasure_real_sbTailsEvent hh₁.le hN, mul_div_cancel_left₀ _ hsub]

/-- Law of total probability decomposing the real measure of `sbAwakeEvent N z` across
`sbHeadsEvent` and `sbTailsEvent`. -/
theorem continuousSBMeasure_real_sbAwakeEvent_eq_total_prob (h : ℝ) (N : ℕ) (z : ℝ) :
    (continuousSBMeasure h N).real (sbAwakeEvent N z) =
      (continuousSBMeasure h N).real sbHeadsEvent *
          ((continuousSBMeasure h N)[|sbHeadsEvent]).real (sbAwakeEvent N z) +
        (continuousSBMeasure h N).real sbTailsEvent *
          ((continuousSBMeasure h N)[|sbTailsEvent]).real (sbAwakeEvent N z) := by
  have htot := cond_add_cond_compl_eq (t := sbAwakeEvent N z) measurableSet_sbHeadsEvent
    (continuousSBMeasure h N)
  rw [compl_sbHeadsEvent] at htot
  rw [measureReal_def, ← htot,
    ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, measureReal_def]
  ring

/-- In the `N`-day protocol with coin bias `h ∈ [0, 1]` (`0 < N`, `0 ≤ z ≤ 24`), the total
probability that Sleeping Beauty is awake is `h * ((z / 24) / N) + (1 - h) * (z / 24)`. -/
theorem continuousSBMeasure_real_sbAwakeEvent {h z : ℝ} {N : ℕ}
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    (continuousSBMeasure h N).real (sbAwakeEvent N z) =
      h * ((z / 24) / (N : ℝ)) + (1 - h) * (z / 24) := by
  have hunion : sbAwakeEvent N z =
      (sbHeadsEvent ∩ sbAwakeEvent N z) ∪ (sbTailsEvent ∩ sbAwakeEvent N z) := by
    ext ⟨b, t⟩
    cases b <;> simp
  have hdisj : Disjoint (sbHeadsEvent ∩ sbAwakeEvent N z)
      (sbTailsEvent ∩ sbAwakeEvent N z) :=
    disjoint_sbHeadsEvent_sbTailsEvent.mono Set.inter_subset_left Set.inter_subset_left
  rw [hunion,
    measureReal_union hdisj (measurableSet_sbTailsEvent.inter (measurableSet_sbAwakeEvent N z)),
    continuousSBMeasure_real_sbHeadsEvent_inter_sbAwakeEvent hh₀ hN hz₀ hz₁,
    continuousSBMeasure_real_sbTailsEvent_inter_sbAwakeEvent hh₁ hN hz₀ hz₁]

/-- Under a fair coin (`h = 1 / 2`) in the `N`-day protocol (`0 < N`, `0 ≤ z ≤ 24`), the total
probability that Sleeping Beauty is awake is `(1 / 2) * (z / 24) * ((N + 1) / N)`. -/
theorem continuousSBMeasure_half_real_sbAwakeEvent {z : ℝ} {N : ℕ}
    (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) :
    (continuousSBMeasure (1 / 2) N).real (sbAwakeEvent N z) =
      (1 / 2) * (z / 24) * (((N : ℝ) + 1) / (N : ℝ)) := by
  rw [continuousSBMeasure_real_sbAwakeEvent (by norm_num) (by norm_num) hN hz₀ hz₁]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN_ne]
  ring

/-! ### General Bayesian posteriors given that Sleeping Beauty is awake -/

/-- Conditioned on Sleeping Beauty being awake in the `N`-day protocol (`0 < h < 1`, `0 < N`,
`0 < z < 24`), the Bayesian posterior probability of Heads is `1 / (N * ((1 - h) / h) + 1)`. -/
theorem cond_sbAwakeEvent_real_sbHeadsEvent {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousSBMeasure h N)[|sbAwakeEvent N z]).real sbHeadsEvent =
      1 / ((N : ℝ) * ((1 - h) / h) + 1) := by
  rw [cond_real_apply _ (measurableSet_sbAwakeEvent N z), Set.inter_comm,
    continuousSBMeasure_real_sbHeadsEvent_inter_sbAwakeEvent hh₀.le hN hz₀.le hz₁.le,
    continuousSBMeasure_real_sbAwakeEvent hh₀.le hh₁.le hN hz₀.le hz₁.le]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1h : 0 < 1 - h := sub_pos.mpr hh₁
  have hden1 : h + (N : ℝ) * (1 - h) ≠ 0 := by positivity
  have hden2 : (N : ℝ) * (1 - h) + h ≠ 0 := by positivity
  field_simp [hh₀.ne', hN_pos.ne', hz₀.ne', hden1, hden2]
  ring

/-- Conditioned on Sleeping Beauty being awake in the `N`-day protocol (`0 < h < 1`, `0 < N`,
`0 < z < 24`), the Bayesian posterior probability of Tails is
`(N * (1 - h)) / (N * (1 - h) + h)`. -/
theorem cond_sbAwakeEvent_real_sbTailsEvent {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousSBMeasure h N)[|sbAwakeEvent N z]).real sbTailsEvent =
      ((N : ℝ) * (1 - h)) / ((N : ℝ) * (1 - h) + h) := by
  rw [cond_real_apply _ (measurableSet_sbAwakeEvent N z), Set.inter_comm,
    continuousSBMeasure_real_sbTailsEvent_inter_sbAwakeEvent hh₁.le hN hz₀.le hz₁.le,
    continuousSBMeasure_real_sbAwakeEvent hh₀.le hh₁.le hN hz₀.le hz₁.le]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1h : 0 < 1 - h := sub_pos.mpr hh₁
  have hden1 : h + (N : ℝ) * (1 - h) ≠ 0 := by positivity
  have hden2 : (N : ℝ) * (1 - h) + h ≠ 0 := by positivity
  field_simp [hN_pos.ne', hz₀.ne', hden1, hden2]
  ring

/-- Under a fair coin (`h = 1 / 2`) in the `N`-day protocol (`0 < N`, `0 < z < 24`), the posterior
credence in Heads given that Sleeping Beauty is awake is `1 / (N + 1)`. -/
theorem cond_sbAwakeEvent_half_real_sbHeadsEvent {z : ℝ} {N : ℕ}
    (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousSBMeasure (1 / 2) N)[|sbAwakeEvent N z]).real sbHeadsEvent =
      1 / ((N : ℝ) + 1) := by
  rw [cond_sbAwakeEvent_real_sbHeadsEvent (by norm_num) (by norm_num) hN hz₀ hz₁]
  norm_num

/-- Under a fair coin (`h = 1 / 2`) in the `N`-day protocol (`0 < N`, `0 < z < 24`), the posterior
credence in Tails given that Sleeping Beauty is awake is `N / (N + 1)`. -/
theorem cond_sbAwakeEvent_half_real_sbTailsEvent {z : ℝ} {N : ℕ}
    (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousSBMeasure (1 / 2) N)[|sbAwakeEvent N z]).real sbTailsEvent =
      (N : ℝ) / ((N : ℝ) + 1) := by
  rw [cond_sbAwakeEvent_real_sbTailsEvent (by norm_num) (by norm_num) hN hz₀ hz₁]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  field_simp [hpos.ne']
  ring

/-- The posterior probability of Heads given that Sleeping Beauty is awake (`0 < h < 1`, `0 < N`)
is independent of the awakening duration `z ∈ (0, 24)`. -/
theorem cond_sbAwakeEvent_real_sbHeadsEvent_eq_of_mem_Ioo {h z₁ z₂ : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N)
    (hz₁ : z₁ ∈ Set.Ioo 0 24) (hz₂ : z₂ ∈ Set.Ioo 0 24) :
    ((continuousSBMeasure h N)[|sbAwakeEvent N z₁]).real sbHeadsEvent =
      ((continuousSBMeasure h N)[|sbAwakeEvent N z₂]).real sbHeadsEvent := by
  rw [cond_sbAwakeEvent_real_sbHeadsEvent hh₀ hh₁ hN hz₁.1 hz₁.2,
    cond_sbAwakeEvent_real_sbHeadsEvent hh₀ hh₁ hN hz₂.1 hz₂.2]

/-- In the `9`-day fair-coin Sleeping Beauty protocol (`0 < z < 24`), the posterior credence in
Heads upon awakening is `1 / 10`. -/
theorem cond_sbAwakeEvent_half_nine_real_sbHeadsEvent {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousSBMeasure (1 / 2) 9)[|sbAwakeEvent 9 z]).real sbHeadsEvent = 1 / 10 := by
  rw [cond_sbAwakeEvent_half_real_sbHeadsEvent (by norm_num) hz₀ hz₁]
  norm_num

/-- In the two-day protocol with an unfair coin having Heads bias `h = 1 / 4` (`0 < z < 24`), the
posterior credence in Heads given that Sleeping Beauty is awake is `1 / 7`. -/
theorem cond_sbAwakeEvent_quarter_two_real_sbHeadsEvent {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousSBMeasure (1 / 4) 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent = 1 / 7 := by
  rw [cond_sbAwakeEvent_real_sbHeadsEvent (by norm_num) (by norm_num) (by norm_num) hz₀ hz₁]
  norm_num

/-! ### Canonical two-day, one-hour fair-coin protocol and Prince Probability's update -/

/-- In the two-day, one-hour protocol, conditioned on Heads, the probability of being awake equals
the probability of being awake on Monday (`sbDayEvent 0`). -/
theorem cond_sbHeadsEvent_two_one_eq_inter_monday (h : ℝ) :
    ((continuousSBMeasure h 2)[|sbHeadsEvent]).real (sbAwakeEvent 2 1) =
      ((continuousSBMeasure h 2)[|sbHeadsEvent]).real (sbAwakeEvent 2 1 ∩ sbDayEvent 0) := by
  rw [cond_real_apply _ measurableSet_sbHeadsEvent, cond_real_apply _ measurableSet_sbHeadsEvent]
  congr 2
  ext ⟨b, t⟩
  cases b
  · simp
  · simp only [Set.mem_inter_iff, mem_sbHeadsEvent_iff, mem_sbAwakeEvent_iff, mem_sbDayEvent_iff,
      Nat.cast_zero, mul_zero, zero_add, mul_one, Set.mem_Ico, Bool.true_eq_false, false_and,
      or_false, true_and, Nat.ofNat_pos]
    exact ⟨fun ⟨ht₀, ht₁⟩ ↦ ⟨⟨ht₀, ht₁⟩, ht₀, by linarith⟩, fun ⟨ht, _⟩ ↦ ht⟩

/-- In the canonical two-day, one-hour fair-coin protocol, the conditional probability of being
awake given Heads is `1 / 48`. -/
theorem cond_sbHeadsEvent_half_two_one_real_sbAwakeEvent :
    ((continuousSBMeasure (1 / 2) 2)[|sbHeadsEvent]).real (sbAwakeEvent 2 1) = 1 / 48 := by
  rw [cond_sbHeadsEvent_real_sbAwakeEvent (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- In the two-day, one-hour protocol, conditioned on Tails, the probability of being awake splits
as the sum of the Monday (`sbDayEvent 0`) and Tuesday (`sbDayEvent 1`) awake probabilities. -/
theorem cond_sbTailsEvent_two_one_eq_add_days (h : ℝ) :
    ((continuousSBMeasure h 2)[|sbTailsEvent]).real (sbAwakeEvent 2 1) =
      ((continuousSBMeasure h 2)[|sbTailsEvent]).real (sbAwakeEvent 2 1 ∩ sbDayEvent 0) +
        ((continuousSBMeasure h 2)[|sbTailsEvent]).real (sbAwakeEvent 2 1 ∩ sbDayEvent 1) := by
  have hdisj : Disjoint (sbAwakeEvent 2 1 ∩ sbDayEvent 0) (sbAwakeEvent 2 1 ∩ sbDayEvent 1) :=
    (pairwiseDisjoint_sbDayEvent trivial trivial (by decide : (0 : ℕ) ≠ 1)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas₁ : MeasurableSet (sbAwakeEvent 2 1 ∩ sbDayEvent 1) :=
    (measurableSet_sbAwakeEvent 2 1).inter (measurableSet_sbDayEvent 1)
  rw [← measureReal_union hdisj hmeas₁, cond_real_apply _ measurableSet_sbTailsEvent,
    cond_real_apply _ measurableSet_sbTailsEvent]
  congr 2
  ext ⟨b, t⟩
  cases b
  · simp only [Set.mem_inter_iff, Set.mem_union, mem_sbTailsEvent_iff, mem_sbAwakeEvent_iff,
      mem_sbDayEvent_iff, Set.mem_Ico, Bool.false_eq_true, false_and, false_or, true_and]
    constructor
    · rintro ⟨d, hd, ht₀, ht₁⟩
      interval_cases d
      · exact Or.inl ⟨⟨0, by decide, ht₀, ht₁⟩, by norm_num at ht₀ ⊢; linarith,
          by norm_num at ht₁ ⊢; linarith⟩
      · exact Or.inr ⟨⟨1, by decide, ht₀, ht₁⟩, by norm_num at ht₀ ⊢; linarith,
          by norm_num at ht₁ ⊢; linarith⟩
    · rintro (⟨h', _⟩ | ⟨h', _⟩) <;> exact h'
  · simp

/-- In the canonical two-day, one-hour fair-coin protocol, the conditional probability of being
awake given Tails is `1 / 24`. -/
theorem cond_sbTailsEvent_half_two_one_real_sbAwakeEvent :
    ((continuousSBMeasure (1 / 2) 2)[|sbTailsEvent]).real (sbAwakeEvent 2 1) = 1 / 24 := by
  simpa using cond_sbTailsEvent_real_sbAwakeEvent (h := 1 / 2) (N := 2) (z := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- In the canonical two-day, one-hour fair-coin protocol, the unconditional probability that
Sleeping Beauty is awake is `(1 / 2) * (3 / 48)`. -/
theorem continuousSBMeasure_half_two_one_real_sbAwakeEvent :
    (continuousSBMeasure (1 / 2) 2).real (sbAwakeEvent 2 1) = (1 / 2) * (3 / 48) := by
  rw [continuousSBMeasure_half_real_sbAwakeEvent (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- In the canonical two-day, one-hour fair-coin protocol, the posterior probability of Heads
given that Sleeping Beauty is awake is `1 / 3`. -/
theorem cond_sbAwakeEvent_half_two_one_real_sbHeadsEvent :
    ((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 1]).real sbHeadsEvent = 1 / 3 := by
  rw [cond_sbAwakeEvent_half_real_sbHeadsEvent (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- In the canonical two-day, one-hour fair-coin protocol, the posterior probability of Tails
given that Sleeping Beauty is awake is `2 / 3`. -/
theorem cond_sbAwakeEvent_half_two_one_real_sbTailsEvent :
    ((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 1]).real sbTailsEvent = 2 / 3 := by
  rw [cond_sbAwakeEvent_half_real_sbTailsEvent (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Upon observing Sleeping Beauty awake in the canonical two-day, one-hour fair-coin protocol,
Prince Probability strictly lowers his credence in Heads from the prior `1 / 2` to `1 / 3`. -/
theorem cond_sbAwakeEvent_half_two_one_lt_prior :
    ((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 1]).real sbHeadsEvent <
      (continuousSBMeasure (1 / 2) 2).real sbHeadsEvent := by
  rw [cond_sbAwakeEvent_half_two_one_real_sbHeadsEvent,
    continuousSBMeasure_half_real_sbHeadsEvent (by norm_num)]
  norm_num

/-! ### Dreaming / asleep posteriors in the two-day fair-coin protocol -/

private lemma continuousSBMeasure_real_sbHeadsEvent_inter_sbAsleepEvent {h x : ℝ} {N : ℕ}
    (hh₀ : 0 ≤ h) (hN : 0 < N) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 24) :
    (continuousSBMeasure h N).real (sbHeadsEvent ∩ sbAsleepEvent N x) =
      h * (1 - (x / 24) / (N : ℝ)) := by
  have heq : sbHeadsEvent ∩ sbAsleepEvent N x =
      (({true} : Set Bool) ×ˢ experimentInterval N) \ (sbHeadsEvent ∩ sbAwakeEvent N x) := by
    ext ⟨b, t⟩
    cases b <;> simp [sbAsleepEvent_def]
  have hsub : sbHeadsEvent ∩ sbAwakeEvent N x ⊆ ({true} : Set Bool) ×ˢ experimentInterval N := by
    rintro ⟨b, t⟩ ⟨hb, hA⟩
    exact ⟨mem_sbHeadsEvent_iff.mp hb, (sbAwakeEvent_subset_univ_prod_experimentInterval hx₁ hA).2⟩
  rw [heq,
    measureReal_sdiff hsub (measurableSet_sbHeadsEvent.inter (measurableSet_sbAwakeEvent N x)),
    continuousSBMeasure_real_sbHeadsEvent_inter_sbAwakeEvent hh₀ hN hx₀ hx₁,
    continuousSBMeasure_def, measureReal_prod_prod,
    bernoulliCoinMeasure_real_singleton_true hh₀, cond_volume_experimentInterval_real_self hN]
  ring

private lemma continuousSBMeasure_real_sbTailsEvent_inter_sbAsleepEvent {h x : ℝ} {N : ℕ}
    (hh₁ : h ≤ 1) (hN : 0 < N) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 24) :
    (continuousSBMeasure h N).real (sbTailsEvent ∩ sbAsleepEvent N x) =
      (1 - h) * (1 - x / 24) := by
  have heq : sbTailsEvent ∩ sbAsleepEvent N x =
      (({false} : Set Bool) ×ˢ experimentInterval N) \ (sbTailsEvent ∩ sbAwakeEvent N x) := by
    ext ⟨b, t⟩
    cases b <;> simp [sbAsleepEvent_def]
  have hsub : sbTailsEvent ∩ sbAwakeEvent N x ⊆ ({false} : Set Bool) ×ˢ experimentInterval N := by
    rintro ⟨b, t⟩ ⟨hb, hA⟩
    exact ⟨mem_sbTailsEvent_iff.mp hb, (sbAwakeEvent_subset_univ_prod_experimentInterval hx₁ hA).2⟩
  rw [heq,
    measureReal_sdiff hsub (measurableSet_sbTailsEvent.inter (measurableSet_sbAwakeEvent N x)),
    continuousSBMeasure_real_sbTailsEvent_inter_sbAwakeEvent hh₁ hN hx₀ hx₁,
    continuousSBMeasure_def, measureReal_prod_prod,
    bernoulliCoinMeasure_real_singleton_false hh₁, cond_volume_experimentInterval_real_self hN]
  ring

/-- In the two-day fair-coin protocol with `x`-hour awakenings (`0 ≤ x < 24`), the conditional
probability that Sleeping Beauty is asleep given Heads is `1 - x / 48`. -/
theorem cond_sbHeadsEvent_half_two_real_sbAsleepEvent {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 24) :
    ((continuousSBMeasure (1 / 2) 2)[|sbHeadsEvent]).real (sbAsleepEvent 2 x) = 1 - x / 48 := by
  rw [cond_real_apply _ measurableSet_sbHeadsEvent,
    continuousSBMeasure_real_sbHeadsEvent_inter_sbAsleepEvent (by norm_num) (by norm_num)
      hx₀ hx₁.le,
    continuousSBMeasure_half_real_sbHeadsEvent (by norm_num)]
  ring

/-- In the two-day fair-coin protocol with `x`-hour awakenings (`0 ≤ x < 24`), the conditional
probability that Sleeping Beauty is asleep given Tails is `1 - 2 * (x / 48)`. -/
theorem cond_sbTailsEvent_half_two_real_sbAsleepEvent {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 24) :
    ((continuousSBMeasure (1 / 2) 2)[|sbTailsEvent]).real (sbAsleepEvent 2 x) =
      1 - 2 * (x / 48) := by
  rw [cond_real_apply _ measurableSet_sbTailsEvent,
    continuousSBMeasure_real_sbTailsEvent_inter_sbAsleepEvent (by norm_num) (by norm_num)
      hx₀ hx₁.le,
    continuousSBMeasure_half_real_sbTailsEvent (by norm_num)]
  ring

/-- In the two-day fair-coin protocol with `x`-hour awakenings (`0 ≤ x < 24`), the unconditional
probability that Sleeping Beauty is asleep is `(1 / 2) * (2 - 3 * (x / 48))`. -/
theorem continuousSBMeasure_half_two_real_sbAsleepEvent {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 24) :
    (continuousSBMeasure (1 / 2) 2).real (sbAsleepEvent 2 x) =
      (1 / 2) * (2 - 3 * (x / 48)) := by
  have hself : (continuousSBMeasure (1 / 2) 2).real (Set.univ ×ˢ experimentInterval 2) = 1 := by
    rw [continuousSBMeasure_def, measureReal_prod_prod, measureReal_def,
      bernoulliCoinMeasure_univ (by norm_num) (by norm_num), ENNReal.toReal_one, one_mul,
      cond_volume_experimentInterval_real_self (by norm_num)]
  rw [sbAsleepEvent_def,
    measureReal_sdiff (sbAwakeEvent_subset_univ_prod_experimentInterval hx₁.le)
      (measurableSet_sbAwakeEvent 2 x),
    hself, continuousSBMeasure_half_real_sbAwakeEvent (by norm_num) hx₀ hx₁.le]
  ring

/-- In the two-day fair-coin protocol with `x`-hour awakenings (`0 ≤ x < 24`), the posterior
probability of Heads given that Sleeping Beauty is asleep (or dreaming) is
`(1 - x / 48) / (2 - 3 * (x / 48))`. -/
theorem cond_sbAsleepEvent_half_two_real_sbHeadsEvent {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 24) :
    ((continuousSBMeasure (1 / 2) 2)[|sbAsleepEvent 2 x]).real sbHeadsEvent =
      (1 - x / 48) / (2 - 3 * (x / 48)) := by
  rw [cond_real_apply _ (measurableSet_sbAsleepEvent 2 x), Set.inter_comm,
    continuousSBMeasure_real_sbHeadsEvent_inter_sbAsleepEvent (by norm_num) (by norm_num)
      hx₀ hx₁.le,
    continuousSBMeasure_half_two_real_sbAsleepEvent hx₀ hx₁]
  have hden : 2 - 3 * (x / 48) ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- When `0 < x < 24`, conditioning on Sleeping Beauty being asleep in the two-day fair-coin
protocol strictly increases the credence in Heads above the prior `1 / 2`. -/
theorem half_lt_cond_sbAsleepEvent_half_two_real_sbHeadsEvent {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 24) :
    1 / 2 < ((continuousSBMeasure (1 / 2) 2)[|sbAsleepEvent 2 x]).real sbHeadsEvent := by
  rw [cond_sbAsleepEvent_half_two_real_sbHeadsEvent hx₀.le hx₁]
  have hden : 0 < 2 - 3 * (x / 48) := by linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  linarith

/-- For `x = 23` hours awake per awakening in the two-day fair-coin protocol, the posterior
credence in Heads given that Sleeping Beauty is asleep is `25 / 27`. -/
theorem cond_sbAsleepEvent_half_two_twentyThree_real_sbHeadsEvent :
    ((continuousSBMeasure (1 / 2) 2)[|sbAsleepEvent 2 23]).real sbHeadsEvent = 25 / 27 := by
  rw [cond_sbAsleepEvent_half_two_real_sbHeadsEvent (by norm_num) (by norm_num)]
  norm_num

/-- For `x = 1` hour awake per awakening in the two-day fair-coin protocol, the posterior credence
in Heads given that Sleeping Beauty is asleep is `47 / 93`. -/
theorem cond_sbAsleepEvent_half_two_one_real_sbHeadsEvent :
    ((continuousSBMeasure (1 / 2) 2)[|sbAsleepEvent 2 1]).real sbHeadsEvent = 47 / 93 := by
  rw [cond_sbAsleepEvent_half_two_real_sbHeadsEvent (by norm_num) (by norm_num)]
  norm_num

/-! ### Discrepancy with `1 / N` and asymptotic limit as `N → ∞` -/

/-- For every `0 < N` and `0 < z < 24`, Sleeping Beauty's posterior credence in Heads in the
`N`-day fair-coin protocol (`1 / (N + 1)`) is strictly unequal to `1 / N`. -/
theorem cond_sbAwakeEvent_half_real_sbHeadsEvent_ne_one_div {N : ℕ} {z : ℝ}
    (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousSBMeasure (1 / 2) N)[|sbAwakeEvent N z]).real sbHeadsEvent ≠ 1 / (N : ℝ) := by
  rw [cond_sbAwakeEvent_half_real_sbHeadsEvent hN hz₀ hz₁]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact (one_div_lt_one_div_of_lt hN_pos (by linarith)).ne

/-- Concrete `N = 2, z = 1` counterexample to the `1 / N` formula: the posterior credence in Heads
is `1 / 3 ≠ 1 / 2`. -/
theorem cond_sbAwakeEvent_half_two_one_ne_half :
    ((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 1]).real sbHeadsEvent ≠ 1 / 2 := by
  simpa using cond_sbAwakeEvent_half_real_sbHeadsEvent_ne_one_div (N := 2) (z := 1)
    (by norm_num) (by norm_num) (by norm_num)

/-- As the number of days `N` tends to infinity (with arbitrary daily awakening durations
`z N ∈ (0, 24)` for `0 < N`), Sleeping Beauty's posterior credence in Heads upon awakening in the
fair-coin protocol converges to `0`. -/
theorem tendsto_cond_sbAwakeEvent_half_real_sbHeadsEvent_atTop {z : ℕ → ℝ}
    (hz : ∀ N, 0 < N → 0 < z N ∧ z N < 24) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((continuousSBMeasure (1 / 2) N)[|sbAwakeEvent N (z N)]).real sbHeadsEvent)
      Filter.atTop (nhds 0) := by
  refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  exact (cond_sbAwakeEvent_half_real_sbHeadsEvent hN (hz N hN).1 (hz N hN).2).symm

end Papers.arxiv_2408_06797
end
