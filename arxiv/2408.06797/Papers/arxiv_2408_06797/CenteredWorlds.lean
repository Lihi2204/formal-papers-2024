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

public import Papers.arxiv_2408_06797.ContinuousProtocol
public import Papers.arxiv_2408_06797.CopyProtocol

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.ConditionalProbability

/-!
# Centered-World Self-Locating Belief, Literature Comparisons, and Cross-Protocol Agreement

This module formalizes Elga's centered-world Principle of Indifference argument, the comparison
with Lewis's Halfer position and the Dorr--Arntzenius four-event elimination argument, and the
cross-protocol synthesis connecting the continuous-time and copy-Sleeping-Beauty protocols from
Laurens Walleghem, *"Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon
their fateful encounter"* (`arXiv:2408.06797v1`), under standard Lean axioms.

Across both the continuous-time protocol on `Bool × ℝ` and the `M`-laboratory copy protocol on
`Bool × Finset (Fin M) × Fin M`, an outsider (Prince Probability) holds prior credence `h` in Heads
before interacting with Sleeping Beauty, whereas Sleeping Beauty holds a strictly lower self-located
credence (`1 / (N * ((1 - h) / h) + 1)` in the `N`-day experiment, equal to `h / (h + 2 * (1 - h))`
when `N = 2`). Upon meeting Sleeping Beauty while she is awake (or in an occupied laboratory),
Prince Probability updates his credence to match hers, while prior to meeting their credences
strictly diverge.

To connect this operational Bayesian model with the philosophical literature on self-locating
belief, centered possible worlds during an `N`-day experiment are modeled on the canonical finite
measurable space `Bool × Fin N`, where `(true, d)` represents Heads on day `d` and `(false, d)`
represents Tails on day `d`. Under any probability measure `P` on `Bool × Fin N` assigning zero
mass to Heads after day `0`, satisfying Elga's Principle of Indifference among Tails centered
worlds conditioned on Tails, and assigning coin-toss credence `h` to Heads conditioned on Monday,
the marginal credence in Heads equals `1 / (N * ((1 - h) / h) + 1)`, matching the continuous-time
awake posterior. Pushing forward the conditioned continuous-time awake measure along the day-index
projection `sbToCenteredWorld` produces a concrete probability measure
`continuousAwakeCenteredMeasure` on `Bool × Fin N` satisfying all three centered-world conditions.

## Main declarations

* `Papers.arxiv_2408_06797.cond_sbAwakeEvent_lt_prior`,
  `Papers.arxiv_2408_06797.continuousSB_prior_ne_awake_posterior`,
  `Papers.arxiv_2408_06797.continuousSB_half_two_one_prior_ne_awake_posterior`,
  `Papers.arxiv_2408_06797.copySB_prior_ne_meeting_posterior`,
  `Papers.arxiv_2408_06797.copySB_prior_ne_labOccupied_posterior`: pre-meeting divergence between
  Prince Probability's prior credence and Sleeping Beauty's (or the upon-meeting) posterior
  credence.
* `Papers.arxiv_2408_06797.copySB_posterior_eq_continuousSB_two_posterior`,
  `Papers.arxiv_2408_06797.copySB_half_posterior_eq_continuousSB_two_posterior`,
  `Papers.arxiv_2408_06797.copySB_quarter_posterior_eq_continuousSB_two_posterior`,
  `Papers.arxiv_2408_06797.continuousSB_half_prior_and_tendsto_awake_posterior`: cross-protocol
  identity between the `M`-laboratory copy posterior and the two-day continuous-time awake
  posterior across all coin biases `h ∈ (0, 1)`, fair-coin (`1 / 3`) and unfair-coin (`1 / 7`)
  specializations, and asymptotic divergence as `N → ∞`.
* `Papers.arxiv_2408_06797.centeredHeads`, `Papers.arxiv_2408_06797.centeredTails`,
  `Papers.arxiv_2408_06797.centeredDay`, `Papers.arxiv_2408_06797.centeredMonday`: canonical
  centered-world events in `Set (Bool × Fin N)`.
* `Papers.arxiv_2408_06797.elga_centeredWorld_real_heads_eq_monday`,
  `Papers.arxiv_2408_06797.elga_centeredWorld_real_tails_day_eq`,
  `Papers.arxiv_2408_06797.elga_centeredWorld_real_heads_monday_eq_mul_tails`,
  `Papers.arxiv_2408_06797.elga_centeredWorld_half_real_heads_monday_eq_tails`,
  `Papers.arxiv_2408_06797.elga_centeredWorld_real_heads`,
  `Papers.arxiv_2408_06797.elga_centeredWorld_two_half_real_heads`,
  `Papers.arxiv_2408_06797.elga_centeredWorld_two_quarter_real_heads`,
  `Papers.arxiv_2408_06797.elga_centeredWorld_eq_continuousSB_awake_posterior`: Elga's
  centered-world derivation for `N` days and coin bias `h ∈ (0, 1)` and its agreement with the
  continuous-time awake posterior.
* `Papers.arxiv_2408_06797.sbToCenteredWorld`,
  `Papers.arxiv_2408_06797.continuousAwakeCenteredMeasure`,
  `Papers.arxiv_2408_06797.isProbabilityMeasure_continuousAwakeCenteredMeasure`,
  `Papers.arxiv_2408_06797.continuousAwakeCenteredMeasure_heads_day_eq_zero`,
  `Papers.arxiv_2408_06797.continuousAwakeCenteredMeasure_cond_centeredTails_eq`,
  `Papers.arxiv_2408_06797.continuousAwakeCenteredMeasure_cond_centeredMonday_real_heads`:
  pushforward of the conditioned continuous-time awake law onto `Bool × Fin N` jointly realizing
  Elga's three centered-world hypotheses.
* `Papers.arxiv_2408_06797.lewis_halfer_cond_monday_real_heads`,
  `Papers.arxiv_2408_06797.double_halfer_ne_cond_centeredTails`,
  `Papers.arxiv_2408_06797.lewisHalferMeasure`,
  `Papers.arxiv_2408_06797.dorr_arntzenius_cond_not_heads_tuesday_real_heads`: Lewis's `2 / 3`
  Monday credence consequence for Halfers (with explicit probability measure witness
  `lewisHalferMeasure` and incompatibility of the Double-Halfer position with Tails indifference)
  and the Dorr--Arntzenius `1 / 3` elimination update on `Bool × Fin 2`.

## Source correspondence

* Laurens Walleghem, *Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon
  their fateful encounter*, `arXiv:2408.06797v1` (`main.tex`):
  * Section 3.1 (`\label{sec:copy_SB}`, lines 270, 292, 367--372), Section 3.2
    (`\label{sec:unfair_coin}`, line 389), and Section 5 (`\label{sec:SB_and_FR}`, lines 509--512):
    `cond_sbAwakeEvent_lt_prior`, `continuousSB_prior_ne_awake_posterior`,
    `continuousSB_half_two_one_prior_ne_awake_posterior`, `copySB_prior_ne_meeting_posterior`,
    `copySB_two_half_prior_ne_meeting_posterior`, `copySB_prior_ne_labOccupied_posterior`,
    `copySB_posterior_eq_continuousSB_two_posterior`,
    `copySB_half_posterior_eq_continuousSB_two_posterior`,
    `copySB_quarter_posterior_eq_continuousSB_two_posterior`,
    `continuousSB_half_prior_and_tendsto_awake_posterior`.
  * Section 4.1 (`\label{sec:literature}`, lines 397--450, Equation (20)):
    `centeredHeads`, `centeredTails`, `centeredDay`, `centeredMonday`,
    `elga_centeredWorld_real_heads_eq_monday`, `elga_centeredWorld_real_tails_day_eq`,
    `elga_centeredWorld_real_heads_monday_eq_mul_tails`,
    `elga_centeredWorld_half_real_heads_monday_eq_tails`, `elga_centeredWorld_real_heads`,
    `elga_centeredWorld_half_real_heads`, `elga_centeredWorld_two_half_real_heads`,
    `elga_centeredWorld_two_quarter_real_heads`, `elga_centeredWorld_two_real_heads_ne_one_third`,
    `elga_centeredWorld_eq_continuousSB_awake_posterior`, `sbToCenteredWorld`,
    `continuousAwakeCenteredMeasure`, `isProbabilityMeasure_continuousAwakeCenteredMeasure`,
    `continuousAwakeCenteredMeasure_heads_day_eq_zero`,
    `continuousAwakeCenteredMeasure_cond_centeredTails_eq`,
    `continuousAwakeCenteredMeasure_cond_centeredMonday_real_heads`,
    `continuousAwakeCenteredMeasure_real_centeredHeads`.
  * Section 4.2 (`\label{sec:literature}`, lines 468 and 486):
    `lewis_halfer_cond_monday_real_heads`, `double_halfer_ne_cond_centeredTails`,
    `lewisHalferMeasure`, `instIsProbabilityMeasureLewisHalferMeasure`,
    `lewisHalferMeasure_heads_tuesday`, `lewisHalferMeasure_real_centeredHeads`,
    `lewisHalferMeasure_cond_centeredTails_eq`, `lewisHalferMeasure_cond_monday_real_heads`,
    `dorr_arntzenius_prior_real_singleton`,
    `dorr_arntzenius_cond_not_heads_tuesday_real_singleton`,
    `dorr_arntzenius_cond_not_heads_tuesday_real_heads`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2408_06797

/-! ### Cross-protocol synthesis and pre-meeting vs upon-meeting credences -/

/-- In the `N`-day continuous-time Sleeping Beauty protocol with at least two days (`2 ≤ N`), a
non-degenerate coin (`0 < h < 1`), and awakening duration `z ∈ (0, 24)`, conditioning on Sleeping
Beauty being awake strictly lowers the probability of Heads below the prior `h`. -/
theorem cond_sbAwakeEvent_lt_prior {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 2 ≤ N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousSBMeasure h N)[|sbAwakeEvent N z]).real sbHeadsEvent <
      (continuousSBMeasure h N).real sbHeadsEvent := by
  have hN₀ : 0 < N := by omega
  rw [cond_sbAwakeEvent_real_sbHeadsEvent hh₀ hh₁ hN₀ hz₀ hz₁,
    continuousSBMeasure_real_sbHeadsEvent hh₀.le hN₀]
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1h : 0 < 1 - h := sub_pos.mpr hh₁
  have hden : 0 < (N : ℝ) * ((1 - h) / h) + 1 := by positivity
  rw [div_lt_iff₀ hden]
  have hmul : h * ((N : ℝ) * ((1 - h) / h) + 1) = (N : ℝ) * (1 - h) + h := by
    field_simp [hh₀.ne']
  rw [hmul]
  nlinarith

/-- Before meeting Sleeping Beauty in an `N`-day continuous-time protocol (`2 ≤ N`, `0 < h < 1`,
`0 < z < 24`), Prince Probability's unconditional prior credence in Heads strictly differs from
the posterior credence conditioned on Sleeping Beauty being awake. -/
theorem continuousSB_prior_ne_awake_posterior {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 2 ≤ N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    (continuousSBMeasure h N).real sbHeadsEvent ≠
      ((continuousSBMeasure h N)[|sbAwakeEvent N z]).real sbHeadsEvent :=
  (cond_sbAwakeEvent_lt_prior hh₀ hh₁ hN hz₀ hz₁).ne'

/-- In the canonical two-day, one-hour fair-coin continuous-time protocol, Prince Probability's
prior credence (`1 / 2`) strictly differs from Sleeping Beauty's awake credence (`1 / 3`) before
they meet. -/
theorem continuousSB_half_two_one_prior_ne_awake_posterior :
    (continuousSBMeasure (1 / 2) 2).real sbHeadsEvent ≠
      ((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 1]).real sbHeadsEvent :=
  continuousSB_prior_ne_awake_posterior (by norm_num) (by norm_num) (le_refl 2)
    (by norm_num) (by norm_num)

/-- In the `M`-laboratory copy-Sleeping-Beauty protocol (`2 ≤ M`) with a non-degenerate coin
(`0 < h < 1`), Prince Probability's prior credence in Heads before opening a laboratory strictly
differs from his posterior credence upon finding a Sleeping Beauty. -/
theorem copySB_prior_ne_meeting_posterior {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 < h) (hh₁ : h < 1) :
    (copySBMeasure M h).real (copyHeadsEvent M) ≠
      ((copySBMeasure M h)[|princeFindsSB M]).real (copyHeadsEvent M) :=
  (cond_princeFindsSB_lt_prior hM hh₀ hh₁).ne'

/-- In the two-laboratory fair-coin copy-Sleeping-Beauty protocol (`M = 2`, `h = 1 / 2`), Prince
Probability's `1 / 2` prior credence before opening a laboratory strictly differs from his `1 / 3`
posterior credence upon finding a Sleeping Beauty. -/
theorem copySB_two_half_prior_ne_meeting_posterior :
    (copySBMeasure 2 (1 / 2)).real (copyHeadsEvent 2) ≠
      ((copySBMeasure 2 (1 / 2))[|princeFindsSB 2]).real (copyHeadsEvent 2) :=
  copySB_prior_ne_meeting_posterior (le_refl 2) (by norm_num) (by norm_num)

/-- Before opening any laboratory in the `M`-laboratory copy-Sleeping-Beauty protocol (`2 ≤ M`,
`0 < h < 1`), Prince Probability's prior credence in Heads strictly differs from Sleeping Beauty's
self-located credence conditioned on occupying laboratory `lab`. -/
theorem copySB_prior_ne_labOccupied_posterior {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 < h) (hh₁ : h < 1) (lab : Fin M) :
    (copySBMeasure M h).real (copyHeadsEvent M) ≠
      ((copySBMeasure M h)[|labOccupied M lab]).real (copyHeadsEvent M) := by
  rw [← cond_princeFindsSB_eq_cond_labOccupied_real_copyHeadsEvent hM hh₀.le hh₁.le lab]
  exact copySB_prior_ne_meeting_posterior hM hh₀ hh₁

/-- Across all coin biases `h ∈ (0, 1)`, laboratory counts `M ≥ 2`, and daily awakening durations
`z ∈ (0, 24)`, Prince Probability's posterior credence in Heads upon finding a Sleeping Beauty in
the `M`-laboratory copy protocol equals the awake posterior credence in Heads in the two-day
continuous-time protocol. -/
theorem copySB_posterior_eq_continuousSB_two_posterior {M : ℕ} {h z : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 < h) (hh₁ : h < 1) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((copySBMeasure M h)[|princeFindsSB M]).real (copyHeadsEvent M) =
      ((continuousSBMeasure h 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent := by
  rw [cond_princeFindsSB_real_copyHeadsEvent hM hh₀.le hh₁.le,
    cond_sbAwakeEvent_real_sbHeadsEvent hh₀ hh₁ (by norm_num) hz₀ hz₁]
  have hden : h + 2 * (1 - h) ≠ 0 := by linarith
  field_simp [hh₀.ne', hden]
  ring

/-- Under a fair coin (`h = 1 / 2`), for every `M ≥ 2` and `z ∈ (0, 24)`, the `M`-laboratory copy
posterior upon finding Sleeping Beauty and the two-day continuous-time awake posterior in Heads
both equal `1 / 3`. -/
theorem copySB_half_posterior_eq_continuousSB_two_posterior {M : ℕ} {z : ℝ}
    (hM : 2 ≤ M) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((copySBMeasure M (1 / 2))[|princeFindsSB M]).real (copyHeadsEvent M) =
        ((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent ∧
      ((continuousSBMeasure (1 / 2) 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent = 1 / 3 := by
  refine ⟨copySB_posterior_eq_continuousSB_two_posterior hM (by norm_num) (by norm_num)
    hz₀ hz₁, ?_⟩
  rw [cond_sbAwakeEvent_half_real_sbHeadsEvent (by norm_num) hz₀ hz₁]
  norm_num

/-- Under an unfair coin with Heads bias `h = 1 / 4`, for every `M ≥ 2` and `z ∈ (0, 24)`, the
`M`-laboratory copy posterior upon finding Sleeping Beauty and the two-day continuous-time awake
posterior in Heads both equal `1 / 7`. -/
theorem copySB_quarter_posterior_eq_continuousSB_two_posterior {M : ℕ} {z : ℝ}
    (hM : 2 ≤ M) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((copySBMeasure M (1 / 4))[|princeFindsSB M]).real (copyHeadsEvent M) =
        ((continuousSBMeasure (1 / 4) 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent ∧
      ((continuousSBMeasure (1 / 4) 2)[|sbAwakeEvent 2 z]).real sbHeadsEvent = 1 / 7 :=
  ⟨copySB_posterior_eq_continuousSB_two_posterior hM (by norm_num) (by norm_num) hz₀ hz₁,
    cond_sbAwakeEvent_quarter_two_real_sbHeadsEvent hz₀ hz₁⟩

/-- In the `N`-day fair-coin continuous-time protocol with daily awakening durations
`z N ∈ (0, 24)` (`0 < N`), Prince Probability's unconditional prior credence in Heads remains
constantly `1 / 2` for every `N > 0`, whereas Sleeping Beauty's awake posterior credence converges
to `0` as `N → ∞`. -/
theorem continuousSB_half_prior_and_tendsto_awake_posterior {z : ℕ → ℝ}
    (hz : ∀ N, 0 < N → 0 < z N ∧ z N < 24) :
    (∀ N, 0 < N → (continuousSBMeasure (1 / 2) N).real sbHeadsEvent = 1 / 2) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          ((continuousSBMeasure (1 / 2) N)[|sbAwakeEvent N (z N)]).real sbHeadsEvent)
        Filter.atTop (nhds 0) :=
  ⟨fun _ hN ↦ continuousSBMeasure_half_real_sbHeadsEvent hN,
    tendsto_cond_sbAwakeEvent_half_real_sbHeadsEvent_atTop hz⟩

/-! ### Centered-world events on `Bool × Fin N` -/

/-- The event of Heads centered worlds (`ω.1 = true`) in an `N`-day Sleeping Beauty experiment
modeled on `Bool × Fin N`. -/
def centeredHeads (N : ℕ) : Set (Bool × Fin N) :=
  {ω | ω.1 = true}

/-- Unfolding equation for `centeredHeads`. -/
theorem centeredHeads_def (N : ℕ) : centeredHeads N = {ω | ω.1 = true} := by
  rfl

@[simp, grind =]
theorem mem_centeredHeads_iff {N : ℕ} {ω : Bool × Fin N} :
    ω ∈ centeredHeads N ↔ ω.1 = true := by
  rfl

@[measurability, simp]
theorem measurableSet_centeredHeads (N : ℕ) : MeasurableSet (centeredHeads N) :=
  MeasurableSet.of_discrete

/-- The event of Tails centered worlds (`ω.1 = false`) in an `N`-day Sleeping Beauty experiment
modeled on `Bool × Fin N`. -/
def centeredTails (N : ℕ) : Set (Bool × Fin N) :=
  {ω | ω.1 = false}

/-- Unfolding equation for `centeredTails`. -/
theorem centeredTails_def (N : ℕ) : centeredTails N = {ω | ω.1 = false} := by
  rfl

@[simp, grind =]
theorem mem_centeredTails_iff {N : ℕ} {ω : Bool × Fin N} :
    ω ∈ centeredTails N ↔ ω.1 = false := by
  rfl

@[measurability, simp]
theorem measurableSet_centeredTails (N : ℕ) : MeasurableSet (centeredTails N) :=
  MeasurableSet.of_discrete

@[simp]
theorem compl_centeredHeads (N : ℕ) : (centeredHeads N)ᶜ = centeredTails N := by
  ext ⟨b, _⟩
  cases b <;> simp

@[simp]
theorem compl_centeredTails (N : ℕ) : (centeredTails N)ᶜ = centeredHeads N := by
  ext ⟨b, _⟩
  cases b <;> simp

/-- `centeredHeads N` and `centeredTails N` are disjoint events in `Bool × Fin N`. -/
theorem disjoint_centeredHeads_centeredTails (N : ℕ) :
    Disjoint (centeredHeads N) (centeredTails N) := by
  rw [Set.disjoint_left]
  intro ω hH hT
  rw [mem_centeredHeads_iff] at hH
  rw [mem_centeredTails_iff, hH] at hT
  exact Bool.noConfusion hT

/-- The event of centered worlds occurring on day `d : Fin N` (`ω.2 = d`). -/
def centeredDay (N : ℕ) (d : Fin N) : Set (Bool × Fin N) :=
  {ω | ω.2 = d}

/-- Unfolding equation for `centeredDay`. -/
theorem centeredDay_def (N : ℕ) (d : Fin N) : centeredDay N d = {ω | ω.2 = d} := by
  rfl

@[simp, grind =]
theorem mem_centeredDay_iff {N : ℕ} {d : Fin N} {ω : Bool × Fin N} :
    ω ∈ centeredDay N d ↔ ω.2 = d := by
  rfl

@[measurability, simp]
theorem measurableSet_centeredDay (N : ℕ) (d : Fin N) : MeasurableSet (centeredDay N d) :=
  MeasurableSet.of_discrete

/-- The Monday centered-world event (`H₁ ∪ T₁`), defined as day `⟨0, hN⟩` of an `N`-day
experiment (`0 < N`). -/
def centeredMonday (N : ℕ) (hN : 0 < N) : Set (Bool × Fin N) :=
  centeredDay N ⟨0, hN⟩

/-- Unfolding equation for `centeredMonday`. -/
theorem centeredMonday_def (N : ℕ) (hN : 0 < N) :
    centeredMonday N hN = centeredDay N ⟨0, hN⟩ := by
  rfl

@[simp, grind =]
theorem mem_centeredMonday_iff {N : ℕ} {hN : 0 < N} {ω : Bool × Fin N} :
    ω ∈ centeredMonday N hN ↔ ω.2 = ⟨0, hN⟩ := by
  rfl

@[measurability, simp]
theorem measurableSet_centeredMonday (N : ℕ) (hN : 0 < N) :
    MeasurableSet (centeredMonday N hN) :=
  MeasurableSet.of_discrete

/-! ### Elga's centered-world derivation and Principle of Indifference -/

private lemma measure_eq_zero_of_real_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {s : Set Ω} (h : P.real s = 0) : P s = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
  exact h.resolve_right (measure_ne_top P s)

private lemma centeredMonday_eq_union {N : ℕ} (hN : 0 < N) :
    centeredMonday N hN =
      ({(true, ⟨0, hN⟩)} : Set (Bool × Fin N)) ∪ {(false, ⟨0, hN⟩)} := by
  ext ⟨b, d⟩
  cases b <;> simp [eq_comm]

private lemma centeredTails_eq_biUnion (N : ℕ) :
    centeredTails N =
      ⋃ d ∈ (Finset.univ : Finset (Fin N)), ({(false, d)} : Set (Bool × Fin N)) := by
  ext ⟨b, d⟩
  cases b <;> simp [eq_comm]

/-- For any measure `P` on `Bool × Fin N` (`0 < N`) assigning zero mass to Heads on every day
`d ≠ ⟨0, hN⟩`, the real measure of `centeredHeads N` equals the real mass of Monday-Heads
`{(true, ⟨0, hN⟩)}`. -/
theorem elga_centeredWorld_real_heads_eq_monday {N : ℕ} (hN : 0 < N)
    (P : Measure (Bool × Fin N))
    (hAwake : ∀ d : Fin N, d ≠ ⟨0, hN⟩ → P {(true, d)} = 0) :
    P.real (centeredHeads N) = P.real {(true, ⟨0, hN⟩)} := by
  let S : Set (Fin N) := {d | d ≠ ⟨0, hN⟩}
  have hunion : centeredHeads N =
      (⋃ d ∈ S, ({(true, d)} : Set (Bool × Fin N))) ∪ {(true, ⟨0, hN⟩)} := by
    ext ⟨b, d⟩
    cases b
    · simp
    · simp only [mem_centeredHeads_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, Prod.mk.injEq, true_and, S]
      by_cases hd : d = ⟨0, hN⟩
      · simp [hd]
      · exact iff_of_true trivial (Or.inl ⟨d, hd, rfl⟩)
  have hdisj : Disjoint (⋃ d ∈ S, ({(true, d)} : Set (Bool × Fin N))) {(true, ⟨0, hN⟩)} := by
    simp [S]
  have hnull : P (⋃ d ∈ S, ({(true, d)} : Set (Bool × Fin N))) = 0 := by
    rw [measure_biUnion_null_iff S.toFinite.countable]
    intro d hd
    exact hAwake d hd
  rw [measureReal_def, measureReal_def, hunion,
    measure_union hdisj MeasurableSet.of_discrete, hnull, zero_add]

/-- Under any probability measure `P` on `Bool × Fin N` satisfying the Principle of Indifference
among Tails centered worlds conditioned on `centeredTails N`, all Tails day singletons
`{(false, i)}` and `{(false, j)}` have equal unconditional probability. -/
theorem elga_centeredWorld_real_tails_day_eq {N : ℕ} (P : Measure (Bool × Fin N))
    [IsProbabilityMeasure P]
    (hIndiff : ∀ i j : Fin N,
      (P[|centeredTails N]).real {(false, i)} = (P[|centeredTails N]).real {(false, j)})
    (i j : Fin N) :
    P.real {(false, i)} = P.real {(false, j)} := by
  by_cases hT : P.real (centeredTails N) = 0
  · have hT0 : P (centeredTails N) = 0 := measure_eq_zero_of_real_eq_zero P hT
    have hi : P {(false, i)} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr rfl) hT0
    have hj : P {(false, j)} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr rfl) hT0
    simp [measureReal_def, hi, hj]
  · have hci : (P[|centeredTails N]).real {(false, i)} =
        P.real {(false, i)} / P.real (centeredTails N) :=
      cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr rfl)
    have hcj : (P[|centeredTails N]).real {(false, j)} =
        P.real {(false, j)} / P.real (centeredTails N) :=
      cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr rfl)
    have heq := hIndiff i j
    rw [hci, hcj, div_eq_div_iff hT hT] at heq
    exact mul_right_cancel₀ hT heq

/-- Under any probability measure `P` on `Bool × Fin N` (`0 < N`) whose conditional credence in
Monday-Heads given `centeredMonday N hN` equals `h ∈ (0, 1)`, the Monday-Heads mass equals
`(h / (1 - h)) * P.real {(false, ⟨0, hN⟩)}`. -/
theorem elga_centeredWorld_real_heads_monday_eq_mul_tails {N : ℕ} (hN : 0 < N)
    (P : Measure (Bool × Fin N)) [IsProbabilityMeasure P] {h : ℝ}
    (hh₀ : 0 < h) (hh₁ : h < 1)
    (hMonday : (P[|centeredMonday N hN]).real {(true, ⟨0, hN⟩)} = h) :
    P.real {(true, ⟨0, hN⟩)} = (h / (1 - h)) * P.real {(false, ⟨0, hN⟩)} := by
  have hM_ne : P.real (centeredMonday N hN) ≠ 0 := by
    intro h0
    have hcond0 : P[|centeredMonday N hN] = 0 := by
      rw [cond_eq_zero]
      exact Or.inr (measure_eq_zero_of_real_eq_zero P h0)
    simp only [hcond0, measureReal_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero]
      at hMonday
    linarith
  have hcond : (P[|centeredMonday N hN]).real {(true, ⟨0, hN⟩)} =
      P.real {(true, ⟨0, hN⟩)} / P.real (centeredMonday N hN) :=
    cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr rfl)
  have hdisj : Disjoint ({(true, ⟨0, hN⟩)} : Set (Bool × Fin N)) {(false, ⟨0, hN⟩)} := by
    simp
  have hM_eq : P.real (centeredMonday N hN) =
      P.real {(true, ⟨0, hN⟩)} + P.real {(false, ⟨0, hN⟩)} := by
    rw [centeredMonday_eq_union hN, measureReal_union hdisj MeasurableSet.of_discrete]
  rw [hcond, div_eq_iff hM_ne, hM_eq] at hMonday
  have h1h : 1 - h ≠ 0 := sub_ne_zero.mpr hh₁.ne'
  have hlin : (1 - h) * P.real {(true, ⟨0, hN⟩)} = h * P.real {(false, ⟨0, hN⟩)} := by linarith
  calc
    P.real {(true, ⟨0, hN⟩)} = (h * P.real {(false, ⟨0, hN⟩)}) / (1 - h) := by
      rw [← hlin, mul_div_cancel_left₀ _ h1h]
    _ = (h / (1 - h)) * P.real {(false, ⟨0, hN⟩)} := by ring

/-- Under a fair Monday coin-toss credence (`h = 1 / 2`), Monday-Heads and Monday-Tails have equal
probability `P.real {(true, ⟨0, hN⟩)} = P.real {(false, ⟨0, hN⟩)}`. -/
theorem elga_centeredWorld_half_real_heads_monday_eq_tails {N : ℕ} (hN : 0 < N)
    (P : Measure (Bool × Fin N)) [IsProbabilityMeasure P]
    (hMonday : (P[|centeredMonday N hN]).real {(true, ⟨0, hN⟩)} = 1 / 2) :
    P.real {(true, ⟨0, hN⟩)} = P.real {(false, ⟨0, hN⟩)} := by
  rw [elga_centeredWorld_real_heads_monday_eq_mul_tails hN P (by norm_num) (by norm_num) hMonday]
  norm_num

/-- Elga's centered-world credence formula for an `N`-day experiment (`0 < N`) and coin bias
`h ∈ (0, 1)`: any probability measure `P` on `Bool × Fin N` assigning zero mass to Heads after
Monday, equal conditional probability to all Tails days given Tails, and conditional probability
`h` to Monday-Heads given Monday assigns credence `1 / (N * ((1 - h) / h) + 1)` to Heads. -/
theorem elga_centeredWorld_real_heads {N : ℕ} (hN : 0 < N)
    (P : Measure (Bool × Fin N)) [IsProbabilityMeasure P] {h : ℝ}
    (hh₀ : 0 < h) (hh₁ : h < 1)
    (hAwake : ∀ d : Fin N, d ≠ ⟨0, hN⟩ → P {(true, d)} = 0)
    (hIndiff : ∀ i j : Fin N,
      (P[|centeredTails N]).real {(false, i)} = (P[|centeredTails N]).real {(false, j)})
    (hMonday : (P[|centeredMonday N hN]).real {(true, ⟨0, hN⟩)} = h) :
    P.real (centeredHeads N) = 1 / ((N : ℝ) * ((1 - h) / h) + 1) := by
  have hH : P.real (centeredHeads N) = P.real {(true, ⟨0, hN⟩)} :=
    elga_centeredWorld_real_heads_eq_monday hN P hAwake
  have hHT : P.real {(true, ⟨0, hN⟩)} = (h / (1 - h)) * P.real {(false, ⟨0, hN⟩)} :=
    elga_centeredWorld_real_heads_monday_eq_mul_tails hN P hh₀ hh₁ hMonday
  have hT_sum : P.real (centeredTails N) = (N : ℝ) * P.real {(false, ⟨0, hN⟩)} := by
    rw [centeredTails_eq_biUnion, measureReal_biUnion_finset]
    · have hcongr : ∀ d ∈ (Finset.univ : Finset (Fin N)),
          P.real {(false, d)} = P.real {(false, ⟨0, hN⟩)} := fun d _ ↦
        elga_centeredWorld_real_tails_day_eq P hIndiff d ⟨0, hN⟩
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    · intro d₁ _ d₂ _ hne
      simp [hne]
    · intro _ _
      exact MeasurableSet.of_discrete
  have htot : P.real (centeredHeads N) + P.real (centeredTails N) = 1 := by
    have hc := probReal_compl_eq_one_sub (μ := P) (measurableSet_centeredHeads N)
    rw [compl_centeredHeads] at hc
    linarith
  rw [hH, hHT, hT_sum] at htot
  have h1h : 0 < 1 - h := sub_pos.mpr hh₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : h + (N : ℝ) * (1 - h) ≠ 0 := by positivity
  have ht₀ : P.real {(false, ⟨0, hN⟩)} = (1 - h) / (h + (N : ℝ) * (1 - h)) := by
    apply mul_left_cancel₀ hden
    have hmul : (h + (N : ℝ) * (1 - h)) * P.real {(false, ⟨0, hN⟩)} = 1 - h := by
      have htot' : h * P.real {(false, ⟨0, hN⟩)} +
          (1 - h) * ((N : ℝ) * P.real {(false, ⟨0, hN⟩)}) = 1 - h := by
        have := congr_arg ((1 - h) * ·) htot
        field_simp [h1h.ne'] at this
        linarith
      linarith
    rw [hmul, mul_div_cancel₀ _ hden]
  rw [hH, hHT, ht₀]
  have hden' : (N : ℝ) * (1 - h) + h ≠ 0 := by positivity
  field_simp [hh₀.ne', h1h.ne', hden, hden']
  ring

/-- Under a fair coin (`h = 1 / 2`), Elga's centered-world conditions in an `N`-day experiment
(`0 < N`) yield credence `1 / (N + 1)` in Heads. -/
theorem elga_centeredWorld_half_real_heads {N : ℕ} (hN : 0 < N)
    (P : Measure (Bool × Fin N)) [IsProbabilityMeasure P]
    (hAwake : ∀ d : Fin N, d ≠ ⟨0, hN⟩ → P {(true, d)} = 0)
    (hIndiff : ∀ i j : Fin N,
      (P[|centeredTails N]).real {(false, i)} = (P[|centeredTails N]).real {(false, j)})
    (hMonday : (P[|centeredMonday N hN]).real {(true, ⟨0, hN⟩)} = 1 / 2) :
    P.real (centeredHeads N) = 1 / ((N : ℝ) + 1) := by
  rw [elga_centeredWorld_real_heads hN P (by norm_num) (by norm_num) hAwake hIndiff hMonday]
  norm_num

private lemma finTwo_heads_eq_zero {P : Measure (Bool × Fin 2)} (hAwake : P {(true, 1)} = 0)
    (d : Fin 2) (hd : d ≠ ⟨0, Nat.zero_lt_two⟩) : P {(true, d)} = 0 := by
  fin_cases d
  · exact absurd rfl hd
  · exact hAwake

private lemma finTwo_cond_tails_eq {P : Measure (Bool × Fin 2)}
    (hIndiff : (P[|centeredTails 2]).real {(false, 0)} = (P[|centeredTails 2]).real {(false, 1)})
    (i j : Fin 2) :
    (P[|centeredTails 2]).real {(false, i)} = (P[|centeredTails 2]).real {(false, j)} := by
  fin_cases i <;> fin_cases j <;> simp [hIndiff]

/-- In the canonical two-day fair-coin Sleeping Beauty problem (`N = 2`, `h = 1 / 2`), Elga's
centered-world hypotheses yield `P.real (centeredHeads 2) = 1 / 3` and
`P.real {(true, 0)} = 1 / 3`. -/
theorem elga_centeredWorld_two_half_real_heads (P : Measure (Bool × Fin 2))
    [IsProbabilityMeasure P]
    (hAwake : P {(true, 1)} = 0)
    (hIndiff : (P[|centeredTails 2]).real {(false, 0)} = (P[|centeredTails 2]).real {(false, 1)})
    (hMonday : (P[|centeredMonday 2 Nat.zero_lt_two]).real {(true, 0)} = 1 / 2) :
    P.real (centeredHeads 2) = 1 / 3 ∧ P.real {(true, 0)} = 1 / 3 := by
  have hH : P.real (centeredHeads 2) = 1 / 3 := by
    rw [elga_centeredWorld_half_real_heads Nat.zero_lt_two P (finTwo_heads_eq_zero hAwake)
      (finTwo_cond_tails_eq hIndiff) hMonday]
    norm_num
  have h0 := elga_centeredWorld_real_heads_eq_monday Nat.zero_lt_two P (finTwo_heads_eq_zero hAwake)
  exact ⟨hH, h0.symm.trans hH⟩

/-- In the two-day Sleeping Beauty problem with unfair coin bias `h = 1 / 4`, Elga's
centered-world hypotheses yield `P.real (centeredHeads 2) = 1 / 7` and
`P.real {(true, 0)} = 1 / 7`. -/
theorem elga_centeredWorld_two_quarter_real_heads (P : Measure (Bool × Fin 2))
    [IsProbabilityMeasure P]
    (hAwake : P {(true, 1)} = 0)
    (hIndiff : (P[|centeredTails 2]).real {(false, 0)} = (P[|centeredTails 2]).real {(false, 1)})
    (hMonday : (P[|centeredMonday 2 Nat.zero_lt_two]).real {(true, 0)} = 1 / 4) :
    P.real (centeredHeads 2) = 1 / 7 ∧ P.real {(true, 0)} = 1 / 7 := by
  have hH : P.real (centeredHeads 2) = 1 / 7 := by
    rw [elga_centeredWorld_real_heads Nat.zero_lt_two P (by norm_num) (by norm_num)
      (finTwo_heads_eq_zero hAwake) (finTwo_cond_tails_eq hIndiff) hMonday]
    norm_num
  have h0 := elga_centeredWorld_real_heads_eq_monday Nat.zero_lt_two P (finTwo_heads_eq_zero hAwake)
  exact ⟨hH, h0.symm.trans hH⟩

/-- In the two-day Sleeping Beauty problem with an unfair coin (`0 < h < 1`, `h ≠ 1 / 2`), Elga's
centered-world credence in Heads strictly diverges from `1 / 3`, showing that the Principle of
Indifference does not assign equal `1 / 3` credence across all three centered worlds `H₁, T₁, T₂`
when the coin is biased. -/
theorem elga_centeredWorld_two_real_heads_ne_one_third (P : Measure (Bool × Fin 2))
    [IsProbabilityMeasure P] {h : ℝ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hh_half : h ≠ 1 / 2)
    (hAwake : P {(true, 1)} = 0)
    (hIndiff : (P[|centeredTails 2]).real {(false, 0)} = (P[|centeredTails 2]).real {(false, 1)})
    (hMonday : (P[|centeredMonday 2 Nat.zero_lt_two]).real {(true, 0)} = h) :
    P.real (centeredHeads 2) ≠ 1 / 3 := by
  rw [elga_centeredWorld_real_heads Nat.zero_lt_two P hh₀ hh₁ (finTwo_heads_eq_zero hAwake)
    (finTwo_cond_tails_eq hIndiff) hMonday]
  intro heq
  have h1h : 0 < 1 - h := sub_pos.mpr hh₁
  have hden : (2 : ℝ) * ((1 - h) / h) + 1 ≠ 0 := by positivity
  field_simp [hh₀.ne', hden] at heq
  push_cast at heq
  apply hh_half
  linarith

/-- For every `0 < N`, `h ∈ (0, 1)`, and `z ∈ (0, 24)`, Elga's centered-world credence in Heads
agrees with the Bayesian awake posterior in the `N`-day continuous-time Sleeping Beauty
protocol. -/
theorem elga_centeredWorld_eq_continuousSB_awake_posterior {N : ℕ} (hN : 0 < N)
    (P : Measure (Bool × Fin N)) [IsProbabilityMeasure P] {h z : ℝ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hz₀ : 0 < z) (hz₁ : z < 24)
    (hAwake : ∀ d : Fin N, d ≠ ⟨0, hN⟩ → P {(true, d)} = 0)
    (hIndiff : ∀ i j : Fin N,
      (P[|centeredTails N]).real {(false, i)} = (P[|centeredTails N]).real {(false, j)})
    (hMonday : (P[|centeredMonday N hN]).real {(true, ⟨0, hN⟩)} = h) :
    P.real (centeredHeads N) =
      ((continuousSBMeasure h N)[|sbAwakeEvent N z]).real sbHeadsEvent := by
  rw [elga_centeredWorld_real_heads hN P hh₀ hh₁ hAwake hIndiff hMonday,
    cond_sbAwakeEvent_real_sbHeadsEvent hh₀ hh₁ hN hz₀ hz₁]

/-! ### Concrete centered-world instantiation from the continuous-time awake posterior -/

/-- Projection from the continuous-time sample space `Bool × ℝ` to the `N`-day centered-world
space `Bool × Fin N` (`0 < N`), pairing the coin outcome `ω.1` with the clamped day index
`min ⌊ω.2 / 24⌋₊ (N - 1)`. -/
noncomputable def sbToCenteredWorld {N : ℕ} (hN : 0 < N) (ω : Bool × ℝ) : Bool × Fin N :=
  (ω.1, ⟨min ⌊ω.2 / 24⌋₊ (N - 1),
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩)

/-- Unfolding equation for `sbToCenteredWorld`. -/
theorem sbToCenteredWorld_def {N : ℕ} (hN : 0 < N) (ω : Bool × ℝ) :
    sbToCenteredWorld hN ω =
      (ω.1, ⟨min ⌊ω.2 / 24⌋₊ (N - 1),
        lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩) := by
  rfl

@[simp, grind =]
theorem sbToCenteredWorld_fst {N : ℕ} (hN : 0 < N) (ω : Bool × ℝ) :
    (sbToCenteredWorld hN ω).1 = ω.1 := by
  rfl

@[simp, grind =]
theorem sbToCenteredWorld_val_snd {N : ℕ} (hN : 0 < N) (ω : Bool × ℝ) :
    ((sbToCenteredWorld hN ω).2 : ℕ) = min ⌊ω.2 / 24⌋₊ (N - 1) := by
  rfl

/-- The day-index projection `sbToCenteredWorld hN` is measurable. -/
@[fun_prop]
theorem measurable_sbToCenteredWorld {N : ℕ} (hN : 0 < N) :
    Measurable (sbToCenteredWorld hN) := by
  refine measurable_fst.prodMk ?_
  let clamp : ℕ → Fin N := fun k ↦
    ⟨min k (N - 1), lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩
  exact (measurable_of_countable clamp).comp (measurable_snd.div_const 24).nat_floor

/-- On day `d : Fin N`, `sbToCenteredWorld hN` maps `ω ∈ sbDayEvent d` to `(ω.1, d)`. -/
theorem sbToCenteredWorld_eq_of_mem_sbDayEvent {N : ℕ} (hN : 0 < N) {d : Fin N}
    {ω : Bool × ℝ} (hω : ω ∈ sbDayEvent d) :
    sbToCenteredWorld hN ω = (ω.1, d) := by
  rw [mem_sbDayEvent_iff, Set.mem_Ico] at hω
  have hdiv₀ : (d : ℝ) ≤ ω.2 / 24 := by linarith
  have hdiv₁ : ω.2 / 24 < (d : ℝ) + 1 := by linarith
  have hnn : 0 ≤ ω.2 / 24 := le_trans (Nat.cast_nonneg d) hdiv₀
  have hfl : ⌊ω.2 / 24⌋₊ = (d : ℕ) := (Nat.floor_eq_iff hnn).mpr ⟨hdiv₀, hdiv₁⟩
  ext
  · rfl
  · simp [hfl, Nat.min_eq_left (Nat.le_sub_one_of_lt d.isLt)]

private lemma sbAwakeEvent_inter_preimage_sbToCenteredWorld {N : ℕ} (hN : 0 < N)
    {z : ℝ} (hz₁ : z ≤ 24) (b : Bool) (d : Fin N) :
    sbAwakeEvent N z ∩ sbToCenteredWorld hN ⁻¹' {(b, d)} =
      (if b then sbHeadsEvent else sbTailsEvent) ∩ sbAwakeEvent N z ∩ sbDayEvent d := by
  ext ⟨b', t⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨haw, hmap⟩
    have hb : b' = b := by
      have := congr_arg Prod.fst hmap
      simpa using this
    subst hb
    have hday_ex : ∃ d' : Fin N, (b', t) ∈ sbDayEvent d' := by
      rw [mem_sbAwakeEvent_iff] at haw
      rcases haw with ⟨_, _, ht₀, htz⟩ | ⟨_, d', hd', ht₀, htz⟩
      · exact ⟨⟨0, hN⟩, by simp [mem_sbDayEvent_iff, ht₀]; linarith⟩
      · exact ⟨⟨d', hd'⟩, by simp [mem_sbDayEvent_iff, ht₀]; linarith⟩
    rcases hday_ex with ⟨d', hd'⟩
    have hd_eq : d' = d := by
      have h1 := sbToCenteredWorld_eq_of_mem_sbDayEvent hN hd'
      rw [hmap] at h1
      exact (Prod.mk.inj h1).2.symm
    subst hd_eq
    cases b' <;> simp [haw, hd']
  · rintro ⟨⟨hb, haw⟩, hday⟩
    have h1 := sbToCenteredWorld_eq_of_mem_sbDayEvent hN hday
    cases b <;> cases b' <;> simp_all

/-- Pushforward onto `Bool × Fin N` of the continuous-time Sleeping Beauty measure conditioned on
`sbAwakeEvent N z` along `sbToCenteredWorld hN`. -/
noncomputable def continuousAwakeCenteredMeasure (h : ℝ) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    Measure (Bool × Fin N) :=
  ((continuousSBMeasure h N)[|sbAwakeEvent N z]).map (sbToCenteredWorld hN)

/-- Unfolding equation for `continuousAwakeCenteredMeasure`. -/
theorem continuousAwakeCenteredMeasure_def (h : ℝ) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    continuousAwakeCenteredMeasure h hN z =
      ((continuousSBMeasure h N)[|sbAwakeEvent N z]).map (sbToCenteredWorld hN) := by
  rfl

/-- `continuousAwakeCenteredMeasure h hN z` is a finite measure for all `h`, `N > 0`, and `z`. -/
instance instIsFiniteMeasureContinuousAwakeCenteredMeasure (h : ℝ) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    IsFiniteMeasure (continuousAwakeCenteredMeasure h hN z) := by
  rw [continuousAwakeCenteredMeasure_def]
  exact Measure.isFiniteMeasure_map _ _

private lemma continuousAwakeCenteredMeasure_real_singleton (h : ℝ) {N : ℕ} (hN : 0 < N)
    {z : ℝ} (hz₁ : z ≤ 24) (b : Bool) (d : Fin N) :
    (continuousAwakeCenteredMeasure h hN z).real {(b, d)} =
      (continuousSBMeasure h N).real
        ((if b then sbHeadsEvent else sbTailsEvent) ∩ sbAwakeEvent N z ∩ sbDayEvent d) /
        (continuousSBMeasure h N).real (sbAwakeEvent N z) := by
  rw [measureReal_def, continuousAwakeCenteredMeasure_def,
    Measure.map_apply (measurable_sbToCenteredWorld hN) MeasurableSet.of_discrete,
    cond_apply (measurableSet_sbAwakeEvent N z),
    sbAwakeEvent_inter_preimage_sbToCenteredWorld hN hz₁ b d,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    div_eq_inv_mul]

/-- For `h ∈ (0, 1)`, `0 < N`, and `z ∈ (0, 24)`, `continuousAwakeCenteredMeasure h hN z` is a
probability measure on `Bool × Fin N`. -/
theorem isProbabilityMeasure_continuousAwakeCenteredMeasure {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    IsProbabilityMeasure (continuousAwakeCenteredMeasure h hN z) := by
  have haw_pos : 0 < (continuousSBMeasure h N).real (sbAwakeEvent N z) := by
    rw [continuousSBMeasure_real_sbAwakeEvent hh₀.le hh₁.le hN hz₀.le hz₁.le]
    have h1h : 0 < 1 - h := sub_pos.mpr hh₁
    positivity
  have haw_ne : continuousSBMeasure h N (sbAwakeEvent N z) ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at haw_pos
    exact lt_irrefl 0 haw_pos
  have _ : IsProbabilityMeasure ((continuousSBMeasure h N)[|sbAwakeEvent N z]) :=
    cond_isProbabilityMeasure haw_ne
  refine ⟨?_⟩
  rw [continuousAwakeCenteredMeasure_def,
    Measure.map_apply (measurable_sbToCenteredWorld hN) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- For `0 ≤ h`, `0 < N`, and `0 ≤ z ≤ 24`, `continuousAwakeCenteredMeasure h hN z` assigns zero
mass to Heads on every day `d ≠ ⟨0, hN⟩`, realizing Elga's awake elimination condition. -/
theorem continuousAwakeCenteredMeasure_heads_day_eq_zero {h z : ℝ} {N : ℕ}
    (hh₀ : 0 ≤ h) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24)
    {d : Fin N} (hd : d ≠ ⟨0, hN⟩) :
    continuousAwakeCenteredMeasure h hN z {(true, d)} = 0 := by
  apply measure_eq_zero_of_real_eq_zero
  rw [continuousAwakeCenteredMeasure_real_singleton h hN hz₁ true d]
  have hd_val : (d : ℕ) ≠ 0 := fun h0 ↦ hd (Fin.ext h0)
  simp [continuousSBMeasure_real_sbHeadsEvent_inter_sbAwake_inter_day hh₀ hN hz₀ hz₁, hd_val]

/-- For `h ≤ 1`, `0 < N`, and `0 ≤ z ≤ 24`, `continuousAwakeCenteredMeasure h hN z` assigns the
same unconditional mass `((1 - h) * (z / 24) / N) / P(awake)` to Tails on every day `d : Fin N`. -/
theorem continuousAwakeCenteredMeasure_real_tails_day {h z : ℝ} {N : ℕ}
    (hh₁ : h ≤ 1) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) (d : Fin N) :
    (continuousAwakeCenteredMeasure h hN z).real {(false, d)} =
      ((1 - h) * (z / 24) / (N : ℝ)) /
        (continuousSBMeasure h N).real (sbAwakeEvent N z) := by
  rw [continuousAwakeCenteredMeasure_real_singleton h hN hz₁ false d]
  simp [continuousSBMeasure_real_sbTailsEvent_inter_sbAwake_inter_day hh₁ hz₀ hz₁ d.isLt]

/-- For `h ≤ 1`, `0 < N`, and `0 ≤ z ≤ 24`, `continuousAwakeCenteredMeasure h hN z` satisfies
Elga's Principle of Indifference across all Tails centered worlds conditioned on
`centeredTails N`. -/
theorem continuousAwakeCenteredMeasure_cond_centeredTails_eq {h z : ℝ} {N : ℕ}
    (hh₁ : h ≤ 1) (hN : 0 < N) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 24) (i j : Fin N) :
    ((continuousAwakeCenteredMeasure h hN z)[|centeredTails N]).real {(false, i)} =
      ((continuousAwakeCenteredMeasure h hN z)[|centeredTails N]).real {(false, j)} := by
  rw [cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr rfl),
    cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr rfl),
    continuousAwakeCenteredMeasure_real_tails_day hh₁ hN hz₀ hz₁ i,
    continuousAwakeCenteredMeasure_real_tails_day hh₁ hN hz₀ hz₁ j]

/-- For `h ∈ (0, 1)`, `0 < N`, and `z ∈ (0, 24)`, `continuousAwakeCenteredMeasure h hN z` assigns
conditional probability `h` to Monday-Heads given `centeredMonday N hN`, realizing Elga's Monday
coin-toss condition. -/
theorem continuousAwakeCenteredMeasure_cond_centeredMonday_real_heads {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    ((continuousAwakeCenteredMeasure h hN z)[|centeredMonday N hN]).real {(true, ⟨0, hN⟩)} = h := by
  let P := continuousAwakeCenteredMeasure h hN z
  have hH₀ : P.real {(true, ⟨0, hN⟩)} =
      (h * (z / 24) / (N : ℝ)) / (continuousSBMeasure h N).real (sbAwakeEvent N z) := by
    rw [continuousAwakeCenteredMeasure_real_singleton h hN hz₁.le true ⟨0, hN⟩]
    simp [continuousSBMeasure_real_sbHeadsEvent_inter_sbAwake_inter_day hh₀.le hN hz₀.le hz₁.le]
  have hT₀ : P.real {(false, ⟨0, hN⟩)} =
      ((1 - h) * (z / 24) / (N : ℝ)) / (continuousSBMeasure h N).real (sbAwakeEvent N z) :=
    continuousAwakeCenteredMeasure_real_tails_day hh₁.le hN hz₀.le hz₁.le ⟨0, hN⟩
  have hdisj : Disjoint ({(true, ⟨0, hN⟩)} : Set (Bool × Fin N)) {(false, ⟨0, hN⟩)} := by
    simp
  have hM : P.real (centeredMonday N hN) =
      P.real {(true, ⟨0, hN⟩)} + P.real {(false, ⟨0, hN⟩)} := by
    rw [centeredMonday_eq_union hN, measureReal_union hdisj MeasurableSet.of_discrete]
  rw [cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr rfl),
    hM, hH₀, hT₀]
  have haw_pos : 0 < (continuousSBMeasure h N).real (sbAwakeEvent N z) := by
    rw [continuousSBMeasure_real_sbAwakeEvent hh₀.le hh₁.le hN hz₀.le hz₁.le]
    have h1h : 0 < 1 - h := sub_pos.mpr hh₁
    positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  field_simp [haw_pos.ne', hN_pos.ne', hz₀.ne']
  ring

/-- Instantiating Elga's centered-world theorem directly on `continuousAwakeCenteredMeasure h hN z`
(`0 < h < 1`, `0 < N`, `0 < z < 24`) recovers `1 / (N * ((1 - h) / h) + 1)`. -/
theorem continuousAwakeCenteredMeasure_real_centeredHeads {h z : ℝ} {N : ℕ}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hN : 0 < N) (hz₀ : 0 < z) (hz₁ : z < 24) :
    (continuousAwakeCenteredMeasure h hN z).real (centeredHeads N) =
      1 / ((N : ℝ) * ((1 - h) / h) + 1) := by
  have _ : IsProbabilityMeasure (continuousAwakeCenteredMeasure h hN z) :=
    isProbabilityMeasure_continuousAwakeCenteredMeasure hh₀ hh₁ hN hz₀ hz₁
  exact elga_centeredWorld_real_heads hN (continuousAwakeCenteredMeasure h hN z) hh₀ hh₁
    (fun _ hd ↦ continuousAwakeCenteredMeasure_heads_day_eq_zero hh₀.le hN hz₀.le hz₁.le hd)
    (continuousAwakeCenteredMeasure_cond_centeredTails_eq hh₁.le hN hz₀.le hz₁.le)
    (continuousAwakeCenteredMeasure_cond_centeredMonday_real_heads hh₀ hh₁ hN hz₀ hz₁)

/-! ### Lewis's Halfer consequence and the Dorr--Arntzenius four-event elimination -/

/-- Lewis's Halfer consequence: for any probability measure `P` on `Bool × Fin 2` assigning zero
mass to Heads-Tuesday `{(true, 1)}`, Halfer credence `1 / 2` to `centeredHeads 2`, and equal
conditional probability to Monday-Tails and Tuesday-Tails given `centeredTails 2`, conditioning on
Monday (`centeredMonday 2 Nat.zero_lt_two`) forces credence `2 / 3` in Heads. -/
theorem lewis_halfer_cond_monday_real_heads (P : Measure (Bool × Fin 2))
    [IsProbabilityMeasure P]
    (hAwake : P {(true, 1)} = 0)
    (hHalf : P.real (centeredHeads 2) = 1 / 2)
    (hIndiff : (P[|centeredTails 2]).real {(false, 0)} = (P[|centeredTails 2]).real {(false, 1)}) :
    (P[|centeredMonday 2 Nat.zero_lt_two]).real (centeredHeads 2) = 2 / 3 := by
  have hH₀ : P.real {(true, 0)} = 1 / 2 :=
    (elga_centeredWorld_real_heads_eq_monday Nat.zero_lt_two P
      (finTwo_heads_eq_zero hAwake)).symm.trans hHalf
  have hT_tot : P.real (centeredTails 2) = 1 / 2 := by
    have hc := probReal_compl_eq_one_sub (μ := P) (measurableSet_centeredHeads 2)
    rw [compl_centeredHeads, hHalf] at hc
    norm_num at hc
    exact hc
  have hT_eq : P.real {(false, 0)} = P.real {(false, 1)} :=
    elga_centeredWorld_real_tails_day_eq P (finTwo_cond_tails_eq hIndiff) 0 1
  have hT_union : centeredTails 2 =
      ({(false, 0)} : Set (Bool × Fin 2)) ∪ {(false, 1)} := by
    ext ⟨b, d⟩
    cases b
    · fin_cases d <;> simp
    · simp
  have hT_disj : Disjoint ({(false, 0)} : Set (Bool × Fin 2)) {(false, 1)} := by
    simp
  have hT₀ : P.real {(false, 0)} = 1 / 4 := by
    rw [hT_union, measureReal_union hT_disj MeasurableSet.of_discrete, ← hT_eq] at hT_tot
    linarith
  have hM_disj : Disjoint ({(true, 0)} : Set (Bool × Fin 2)) {(false, 0)} := by
    simp
  have hM_union : centeredMonday 2 Nat.zero_lt_two =
      ({(true, 0)} : Set (Bool × Fin 2)) ∪ {(false, 0)} :=
    centeredMonday_eq_union Nat.zero_lt_two
  have hM_real : P.real (centeredMonday 2 Nat.zero_lt_two) = 3 / 4 := by
    rw [hM_union, measureReal_union hM_disj MeasurableSet.of_discrete]
    linarith
  have hinter : centeredMonday 2 Nat.zero_lt_two ∩ centeredHeads 2 = {(true, 0)} := by
    ext ⟨b, d⟩
    cases b
    · simp
    · fin_cases d <;> simp
  rw [measureReal_def, cond_apply (measurableSet_centeredMonday 2 Nat.zero_lt_two), hinter,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    hM_real, hH₀]
  norm_num

/-- Incompatibility of the Double-Halfer position with Tails indifference under Bayesian
conditioning: any probability measure `P` on `Bool × Fin 2` with `P {(true, 1)} = 0`,
`P.real (centeredHeads 2) = 1 / 2`, and Monday conditional credence
`(P[|centeredMonday 2 Nat.zero_lt_two]).real (centeredHeads 2) = 1 / 2` cannot assign equal
conditional credence to `{(false, 0)}` and `{(false, 1)}` given `centeredTails 2`. -/
theorem double_halfer_ne_cond_centeredTails (P : Measure (Bool × Fin 2))
    [IsProbabilityMeasure P]
    (hAwake : P {(true, 1)} = 0)
    (hHalf : P.real (centeredHeads 2) = 1 / 2)
    (hDoubleHalf : (P[|centeredMonday 2 Nat.zero_lt_two]).real (centeredHeads 2) = 1 / 2) :
    (P[|centeredTails 2]).real {(false, 0)} ≠ (P[|centeredTails 2]).real {(false, 1)} := by
  intro hIndiff
  have h23 := lewis_halfer_cond_monday_real_heads P hAwake hHalf hIndiff
  linarith

/-- Explicit probability measure on `Bool × Fin 2` realizing Lewis's Halfer credences: mass `1 / 2`
at `(true, 0)` (`H₁`), mass `1 / 4` at `(false, 0)` (`T₁`), and mass `1 / 4` at `(false, 1)`
(`T₂`). -/
noncomputable def lewisHalferMeasure : Measure (Bool × Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (true, 0) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (false, 0) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (false, 1)

/-- Unfolding equation for `lewisHalferMeasure`. -/
theorem lewisHalferMeasure_def :
    lewisHalferMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (true, 0) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (false, 0) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (false, 1) := by
  rfl

/-- `lewisHalferMeasure` is a probability measure on `Bool × Fin 2`. -/
instance instIsProbabilityMeasureLewisHalferMeasure :
    IsProbabilityMeasure lewisHalferMeasure := by
  refine ⟨?_⟩
  rw [lewisHalferMeasure_def]
  simp only [add_apply, smul_apply, MeasurableSet.univ, Measure.dirac_apply', Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [add_assoc, ENNReal.div_add_div_same,
    show (1 : ℝ≥0∞) / 2 = 2 / 4 by
      rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num,
    ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- `lewisHalferMeasure` assigns mass `0` to Heads-Tuesday `{(true, 1)}`. -/
theorem lewisHalferMeasure_heads_tuesday : lewisHalferMeasure {(true, 1)} = 0 := by
  simp [lewisHalferMeasure_def]

/-- `lewisHalferMeasure` assigns Halfer credence `1 / 2` to `centeredHeads 2`. -/
theorem lewisHalferMeasure_real_centeredHeads :
    lewisHalferMeasure.real (centeredHeads 2) = 1 / 2 := by
  have heq : centeredHeads 2 = {(true, 0), (true, 1)} := by
    ext ⟨b, d⟩
    cases b
    · simp
    · fin_cases d <;> simp
  rw [measureReal_def, heq, lewisHalferMeasure_def]
  simp only [add_apply, smul_apply, MeasurableSet.of_discrete, Measure.dirac_apply',
    Set.indicator_of_mem (by simp : (true, (0 : Fin 2)) ∈ ({(true, 0), (true, 1)} : Set _)),
    Set.indicator_of_notMem (by simp : (false, (0 : Fin 2)) ∉ ({(true, 0), (true, 1)} : Set _)),
    Set.indicator_of_notMem (by simp : (false, (1 : Fin 2)) ∉ ({(true, 0), (true, 1)} : Set _)),
    Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
  norm_num

/-- `lewisHalferMeasure` assigns equal conditional probability to `{(false, 0)}` and
`{(false, 1)}` given `centeredTails 2`. -/
theorem lewisHalferMeasure_cond_centeredTails_eq :
    (lewisHalferMeasure[|centeredTails 2]).real {(false, 0)} =
      (lewisHalferMeasure[|centeredTails 2]).real {(false, 1)} := by
  rw [cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr rfl),
    cond_real_of_subset MeasurableSet.of_discrete (Set.singleton_subset_iff.mpr rfl)]
  congr 1
  simp [measureReal_def, lewisHalferMeasure_def]

/-- Under `lewisHalferMeasure`, conditioning on Monday (`centeredMonday 2 Nat.zero_lt_two`) yields
credence `2 / 3` in Heads. -/
theorem lewisHalferMeasure_cond_monday_real_heads :
    (lewisHalferMeasure[|centeredMonday 2 Nat.zero_lt_two]).real (centeredHeads 2) = 2 / 3 :=
  lewis_halfer_cond_monday_real_heads lewisHalferMeasure
    lewisHalferMeasure_heads_tuesday
    lewisHalferMeasure_real_centeredHeads
    lewisHalferMeasure_cond_centeredTails_eq

/-- Under the uniform distribution on all four centered worlds `Bool × Fin 2` in the
Dorr--Arntzenius variation prior to learning whether `(true, 1)` occurred, each singleton centered
world has credence `1 / 4`. -/
theorem dorr_arntzenius_prior_real_singleton (ω : Bool × Fin 2) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Bool × Fin 2))).real {ω} = 1 / 4 := by
  rw [measureReal_def, ← Finset.coe_univ, ← Finset.coe_singleton, uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- In the Dorr--Arntzenius variation on `Bool × Fin 2`, eliminating Heads-Tuesday `{(true, 1)}`
from the uniform prior divides credence equally (`1 / 3` each) among the three remaining centered
worlds `H₁, T₁, T₂`. -/
theorem dorr_arntzenius_cond_not_heads_tuesday_real_singleton {ω : Bool × Fin 2}
    (hω : ω ≠ (true, 1)) :
    ((ProbabilityTheory.uniformOn (Set.univ : Set (Bool × Fin 2)))[|{(true, (1 : Fin 2))}ᶜ]).real
      {ω} = 1 / 3 := by
  rw [cond_compl_singleton_real_singleton hω, dorr_arntzenius_prior_real_singleton ω,
    dorr_arntzenius_prior_real_singleton (true, 1)]
  norm_num

/-- Dorr--Arntzenius four-event elimination: conditioning the uniform probability measure on
`Bool × Fin 2` upon the complement `{(true, 1)}ᶜ` of Heads-Tuesday yields posterior credence
`1 / 3` in `centeredHeads 2`. -/
theorem dorr_arntzenius_cond_not_heads_tuesday_real_heads :
    ((ProbabilityTheory.uniformOn (Set.univ : Set (Bool × Fin 2)))[|{(true, (1 : Fin 2))}ᶜ]).real
      (centeredHeads 2) = 1 / 3 := by
  have hsdiff : centeredHeads 2 \ {(true, (1 : Fin 2))} = {(true, 0)} := by
    ext ⟨b, d⟩
    cases b
    · simp
    · fin_cases d <;> simp
  rw [cond_compl_singleton_real, hsdiff, dorr_arntzenius_prior_real_singleton (true, 0),
    dorr_arntzenius_prior_real_singleton (true, 1)]
  norm_num

end Papers.arxiv_2408_06797
end
