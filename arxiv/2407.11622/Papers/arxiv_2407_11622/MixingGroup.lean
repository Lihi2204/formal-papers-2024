module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongni Zhang and Martina Favero, "Sideward contact tracing in an epidemic model with mixing
groups", arXiv:2407.11622 (v1), https://arxiv.org/abs/2407.11622v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.Distributions.SizeBias
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic

import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Mixing-Group Epidemic Model, Size-Biased Event Law, and Basic Reproduction Numbers

This module formalizes the stochastic epidemic model with short-lived mixing groups and its
large-population branching-process approximation (`arXiv:2407.11622v1`):

1. **Finite-population baseline rates**: pairwise individual-to-individual infection rate
   $n\beta \binom{n}{2}^{-1} \pi_2 = \frac{2\beta \pi_2}{n - 1}$ when all gatherings have size
   $2$, and typical-infective mixing-event attendance rate $\sum_{c=2}^\infty n\beta \frac{c}{n}
   \mathbb{P}(C^{(n)} = c) = \beta \mu_C^{(n)}$.
2. **Limiting mixing-group carrier (`Papers.arxiv_2407_11622.MixingGroup`)**: a probability
distribution $C$ on
   $\mathbb{N}$ supported on $\{c \ge 2\}$ with finite mean $\mu_C = \mathbb{E}[C] \ge 2$ and
   size-dependent transmission probabilities $\pi : \mathbb{N} \to [0, 1]$, together with its
   count size-biased event law $\tilde{C}$ (`Papers.arxiv_2407_11622.MixingGroup.sizeBiasedEvent`,
   $p_{\tilde{C}}(c) = c p_C(c) / \mu_C$) and mixed-binomial offspring law
   $\tilde{Z} \sim \mathrm{MixBin}(\tilde{C} - 1, \pi_{\tilde{C}})$
   (`Papers.arxiv_2407_11622.MixingGroup.mixedBinomial`).
3. **Birth-event count and basic reproduction numbers**: geometric birth-event counts
   `Papers.arxiv_2407_11622.birthEventMeasure` ($G$ without diagnosis and $J$ with diagnosis rate
   $\delta$) and
   basic reproduction numbers `Papers.arxiv_2407_11622.basicReprodNumber` ($R_0$) and
   `Papers.arxiv_2407_11622.diagnosisBasicReprodNumber` ($R_0^{(\mathrm{diag})}$).

## Main declarations

- `Papers.arxiv_2407_11622.pairwiseInfectionRate`,
  `Papers.arxiv_2407_11622.pairwiseInfectionRate_eq`,
  `Papers.arxiv_2407_11622.typicalInfectiveEventRate`,
  `Papers.arxiv_2407_11622.typicalInfectiveEventRate_eq`: finite-population
  pairwise reduction and typical-infective event rate.
- `Papers.arxiv_2407_11622.MixingGroup`: canonical limiting mixing-group carrier on `Measure ℕ`
  and
  `ℕ → unitInterval`.
- `Papers.arxiv_2407_11622.MixingGroup.meanSize`,
  `Papers.arxiv_2407_11622.MixingGroup.two_le_meanSize`,
  `Papers.arxiv_2407_11622.MixingGroup.meanSize_pos`: mean event size $\mu_C \ge 2$.
- `Papers.arxiv_2407_11622.MixingGroup.sizeBiasedEvent`,
  `Papers.arxiv_2407_11622.MixingGroup.sizeBiasedEvent_real_singleton`,
  `Papers.arxiv_2407_11622.MixingGroup.integral_sizeBiasedEvent`: count size-biased event size
  $\tilde{C}$.
- `Papers.arxiv_2407_11622.MixingGroup.mixedBinomial`,
  `Papers.arxiv_2407_11622.MixingGroup.mixedBinomial_real_singleton`,
  `Papers.arxiv_2407_11622.MixingGroup.pgf_mixedBinomial`,
  `Papers.arxiv_2407_11622.MixingGroup.meanOffspring`,
  `Papers.arxiv_2407_11622.MixingGroup.meanOffspring_eq_integral`,
  `Papers.arxiv_2407_11622.MixingGroup.meanOffspring_eq_tsum`:
  mixed-binomial offspring law $\tilde{Z}$, PGF, and expectation.
- `Papers.arxiv_2407_11622.birthSuccessProb`, `Papers.arxiv_2407_11622.birthEventMeasure`,
  `Papers.arxiv_2407_11622.birthEventMeasure_real_singleton`,
  `Papers.arxiv_2407_11622.integral_birthEventMeasure`,
  `Papers.arxiv_2407_11622.pgf_birthEventMeasure`: geometric birth-event distribution $G$ (and
  $J$).
- `Papers.arxiv_2407_11622.basicReprodNumber`,
  `Papers.arxiv_2407_11622.basicReprodNumber_eq_tsum`,
  `Papers.arxiv_2407_11622.diagnosisBasicReprodNumber`,
  `Papers.arxiv_2407_11622.diagnosisBasicReprodNumber_eq_tsum`: basic
  reproduction numbers without and with diagnosis rate $\delta$.

## Source correspondence

- `main.tex` (`arXiv:2407.11622v1`):
  - Section `\label{sec:base_model}`: `Papers.arxiv_2407_11622.pairwiseInfectionRate`,
    `Papers.arxiv_2407_11622.pairwiseInfectionRate_eq`.
  - Section `\label{sec:early_epi_approx}`: `Papers.arxiv_2407_11622.typicalInfectiveEventRate`,
    `Papers.arxiv_2407_11622.typicalInfectiveEventRate_eq`,
    `Papers.arxiv_2407_11622.MixingGroup`,
    `Papers.arxiv_2407_11622.MixingGroup.meanSize`,
    `Papers.arxiv_2407_11622.MixingGroup.sizeBiasedEvent`,
    `Papers.arxiv_2407_11622.MixingGroup.sizeBiasedEvent_real_singleton`,
    `Papers.arxiv_2407_11622.MixingGroup.mixedBinomial`,
    `Papers.arxiv_2407_11622.MixingGroup.meanOffspring`,
    `Papers.arxiv_2407_11622.MixingGroup.meanOffspring_eq_integral` (`\eqref{eq:E_Z_tilde}`),
    `Papers.arxiv_2407_11622.birthEventMeasure`,
    `Papers.arxiv_2407_11622.birthEventMeasure_real_singleton` (`\eqref{eq:G_dist}`),
    `Papers.arxiv_2407_11622.integral_birthEventMeasure` (`\eqref{eq:EG}`),
    `Papers.arxiv_2407_11622.basicReprodNumber` (`\eqref{eq:R0_general}`),
    `Papers.arxiv_2407_11622.diagnosisBasicReprodNumber` (`\eqref{eq:R0_diagnosis}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2407_11622

/-! ### 1. Finite-population pairwise rate and typical-infective event rate -/

section FinitePopulationRates

/-- Individual-to-individual infection rate $n\beta \binom{n}{2}^{-1} \pi_2$ when all mixing
events have size $2$ in a population of size $n$. -/
def pairwiseInfectionRate (n : ℕ) (β π₂ : ℝ) : ℝ :=
  (n : ℝ) * β * (1 / (Nat.choose n 2 : ℝ)) * π₂

/-- Definitional unfolding of `Papers.arxiv_2407_11622.pairwiseInfectionRate`. -/
theorem pairwiseInfectionRate_def (n : ℕ) (β π₂ : ℝ) :
    pairwiseInfectionRate n β π₂ = (n : ℝ) * β * (1 / (Nat.choose n 2 : ℝ)) * π₂ := rfl

/-- When $n \ge 2$ and all mixing events have size $2$,
`Papers.arxiv_2407_11622.pairwiseInfectionRate` equals
$\frac{2\beta \pi_2}{n - 1}$. -/
theorem pairwiseInfectionRate_eq {n : ℕ} (hn : 2 ≤ n) (β π₂ : ℝ) :
    pairwiseInfectionRate n β π₂ = 2 * β * π₂ / ((n : ℝ) - 1) := by
  rw [pairwiseInfectionRate_def, Nat.choose_two_right]
  have h1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast h1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub h1]
    norm_num
  rw [hcast]
  field_simp [hn_pos.ne', hn1_pos.ne']

/-- Rate $\sum_{c=2}^\infty n\beta \frac{c}{n} \mathbb{P}(C^{(n)} = c)$ at which a given typical
infective attends mixing events in a population of size $n$ with event-size law $C_n$. -/
def typicalInfectiveEventRate (Cₙ : Measure ℕ) (n : ℕ) (β : ℝ) : ℝ :=
  ∑' c : ℕ, (n : ℝ) * β * ((c : ℝ) / (n : ℝ)) * Cₙ.real {c}

/-- Definitional unfolding of `Papers.arxiv_2407_11622.typicalInfectiveEventRate`. -/
theorem typicalInfectiveEventRate_def (Cₙ : Measure ℕ) (n : ℕ) (β : ℝ) :
    typicalInfectiveEventRate Cₙ n β =
      ∑' c : ℕ, (n : ℝ) * β * ((c : ℝ) / (n : ℝ)) * Cₙ.real {c} := rfl

/-- For any positive population size $n \ge 1$ and integrable event-size law $C_n$,
`Papers.arxiv_2407_11622.typicalInfectiveEventRate` simplifies to $\beta\,\mathbb{E}[C_n]$. -/
theorem typicalInfectiveEventRate_eq {Cₙ : Measure ℕ} {n : ℕ} (hn : 1 ≤ n) (β : ℝ)
    (hC : Integrable (fun c : ℕ ↦ (c : ℝ)) Cₙ) :
    typicalInfectiveEventRate Cₙ n β = β * ∫ c : ℕ, (c : ℝ) ∂Cₙ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : (fun c : ℕ ↦ (n : ℝ) * β * ((c : ℝ) / (n : ℝ)) * Cₙ.real {c}) =
      fun c : ℕ ↦ β * (Cₙ.real {c} * (c : ℝ)) := by
    funext c
    field_simp [hn_ne]
  rw [typicalInfectiveEventRate_def, hterm, tsum_mul_left, integral_countable hC]
  simp [smul_eq_mul]

end FinitePopulationRates

/-! ### 2. Limiting mixing-group carrier, size-biased event size, and mixed-binomial offspring -/

/-- Limiting mixing-group structure $(C, \pi)$ for the large-population epidemic approximation,
consisting of a probability measure $C$ on $\mathbb{N}$ supported on $\{c \ge 2\}$ with finite
first moment $\mu_C = \mathbb{E}[C]$ and event-size-dependent infection probabilities
$\pi_c \in [0, 1]$. -/
@[ext]
structure MixingGroup where
  /-- Asymptotic mixing-event size distribution $C$ on $\mathbb{N}$. -/
  eventSize : Measure ℕ
  /-- Transmission probability $\pi_c \in [0, 1]$ between an infective and a susceptible in an
  event of size $c$. -/
  infectProb : ℕ → unitInterval
  /-- Normalization of the event-size distribution $C$. -/
  isProbabilityMeasure_eventSize : IsProbabilityMeasure eventSize
  /-- Mixing events involve at least two individuals ($\mathbb{P}(C < 2) = 0$). -/
  eventSize_singleton_of_lt_two : ∀ c < 2, eventSize {c} = 0
  /-- Finite first moment $\mathbb{E}[C] < \infty$. -/
  integrable_eventSize : Integrable (fun c : ℕ ↦ (c : ℝ)) eventSize

attribute [instance] MixingGroup.isProbabilityMeasure_eventSize

namespace MixingGroup

/-- Real singleton mass of `M.eventSize` vanishes below $2$. -/
@[simp, grind =]
theorem eventSize_real_singleton_of_lt_two (M : MixingGroup) {c : ℕ} (hc : c < 2) :
    M.eventSize.real {c} = 0 := by
  rw [Measure.real, M.eventSize_singleton_of_lt_two c hc, ENNReal.toReal_zero]

/-- Under `M.eventSize`, almost every event size satisfies $2 \le c$. -/
theorem ae_two_le_eventSize (M : MixingGroup) : ∀ᵐ c : ℕ ∂M.eventSize, 2 ≤ c := by
  rw [ae_iff_of_countable]
  intro c hc
  by_contra hlt
  push Not at hlt
  exact hc (M.eventSize_singleton_of_lt_two c hlt)

/-- Mean mixing-event size $\mu_C = \mathbb{E}[C]$. -/
def meanSize (M : MixingGroup) : ℝ :=
  ∫ c : ℕ, (c : ℝ) ∂M.eventSize

/-- Definitional unfolding of `Papers.arxiv_2407_11622.MixingGroup.meanSize`. -/
theorem meanSize_def (M : MixingGroup) :
    M.meanSize = ∫ c : ℕ, (c : ℝ) ∂M.eventSize := rfl

/-- The mean mixing-event size satisfies $2 \le \mu_C$. -/
theorem two_le_meanSize (M : MixingGroup) : 2 ≤ M.meanSize := by
  have hmono : ∫ _ : ℕ, (2 : ℝ) ∂M.eventSize ≤ ∫ c : ℕ, (c : ℝ) ∂M.eventSize := by
    refine integral_mono_ae (integrable_const (2 : ℝ)) M.integrable_eventSize ?_
    filter_upwards [M.ae_two_le_eventSize] with c hc
    exact_mod_cast hc
  simpa [meanSize_def] using hmono

/-- The mean mixing-event size is strictly positive ($0 < \mu_C$). -/
theorem meanSize_pos (M : MixingGroup) : 0 < M.meanSize := by
  linarith [M.two_le_meanSize]

/-- Series representation $\mu_C = \sum_{c=2}^\infty c\,\mathbb{P}(C = c)$ of the mean
event size. -/
theorem meanSize_eq_tsum (M : MixingGroup) :
    M.meanSize = ∑' c : ℕ, (c : ℝ) * M.eventSize.real {c} := by
  rw [meanSize_def, integral_countable M.integrable_eventSize]
  refine tsum_congr fun c ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma lintegral_eventSize_eq_ofReal (M : MixingGroup) :
    (∫⁻ c : ℕ, (c : ℝ≥0∞) ∂M.eventSize) = ENNReal.ofReal M.meanSize := by
  have hfun : (fun c : ℕ ↦ (c : ℝ≥0∞)) = fun c : ℕ ↦ ENNReal.ofReal (c : ℝ) := by
    funext c; simp
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal M.integrable_eventSize
    (ae_of_all _ fun c ↦ Nat.cast_nonneg c), meanSize_def]

/-- Count size-biased event-size distribution $\tilde{C}$ with
$\mathbb{P}(\tilde{C} = c) = \frac{c\,\mathbb{P}(C = c)}{\mu_C}$. -/
def sizeBiasedEvent (M : MixingGroup) : Measure ℕ :=
  ProbabilityTheory.natSizeBias M.eventSize

/-- Definitional unfolding of `Papers.arxiv_2407_11622.MixingGroup.sizeBiasedEvent`. -/
theorem sizeBiasedEvent_def (M : MixingGroup) :
    M.sizeBiasedEvent = ProbabilityTheory.natSizeBias M.eventSize := rfl

/-- `M.sizeBiasedEvent` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureSizeBiasedEvent (M : MixingGroup) :
    IsProbabilityMeasure M.sizeBiasedEvent := by
  rw [sizeBiasedEvent_def]
  refine isProbabilityMeasure_natSizeBias ?_ ?_
  · rw [M.lintegral_eventSize_eq_ofReal, ENNReal.ofReal_pos]
    exact M.meanSize_pos
  · rw [M.lintegral_eventSize_eq_ofReal]
    exact ENNReal.ofReal_ne_top

/-- Exact probability mass function $p_{\tilde{C}}(c) = \frac{c\,p_C(c)}{\mu_C}$ of the
size-biased event size $\tilde{C}$. -/
@[simp, grind =]
theorem sizeBiasedEvent_real_singleton (M : MixingGroup) (c : ℕ) :
    M.sizeBiasedEvent.real {c} = (c : ℝ) * M.eventSize.real {c} / M.meanSize := by
  have hind : M.sizeBiasedEvent.real {c} =
      ∫ k : ℕ, Set.indicator {c} 1 k ∂M.sizeBiasedEvent :=
    (integral_indicator_one (measurableSet_singleton c)).symm
  rw [hind, sizeBiasedEvent_def, integral_natSizeBias_of_integrable M.integrable_eventSize,
    ← meanSize_def]
  have hfun : (fun k : ℕ ↦ (k : ℝ) * Set.indicator {c} 1 k) =
      Set.indicator {c} (fun _ ↦ (c : ℝ)) := by
    funext k
    by_cases hk : k = c <;> simp [hk]
  rw [hfun, integral_indicator_const _ (measurableSet_singleton c), smul_eq_mul]
  ring

/-- `M.sizeBiasedEvent` assigns zero mass to $c < 2$. -/
@[simp, grind =]
theorem sizeBiasedEvent_singleton_of_lt_two (M : MixingGroup) {c : ℕ} (hc : c < 2) :
    M.sizeBiasedEvent {c} = 0 := by
  rw [← measureReal_eq_zero_iff, sizeBiasedEvent_real_singleton,
    M.eventSize_real_singleton_of_lt_two hc, mul_zero, zero_div]

/-- Real singleton mass of `M.sizeBiasedEvent` vanishes below $2$. -/
@[grind =]
theorem sizeBiasedEvent_real_singleton_of_lt_two (M : MixingGroup) {c : ℕ} (hc : c < 2) :
    M.sizeBiasedEvent.real {c} = 0 := by
  rw [Measure.real, M.sizeBiasedEvent_singleton_of_lt_two hc, ENNReal.toReal_zero]

/-- Under `M.sizeBiasedEvent`, almost every event size satisfies $2 \le c$. -/
theorem ae_two_le_sizeBiasedEvent (M : MixingGroup) :
    ∀ᵐ c : ℕ ∂M.sizeBiasedEvent, 2 ≤ c := by
  rw [ae_iff_of_countable]
  intro c hc
  by_contra hlt
  push Not at hlt
  exact hc (M.sizeBiasedEvent_singleton_of_lt_two hlt)

/-- Expectation identity against `M.sizeBiasedEvent`. -/
theorem integral_sizeBiasedEvent (M : MixingGroup) (g : ℕ → ℝ) :
    ∫ c : ℕ, g c ∂M.sizeBiasedEvent =
      M.meanSize⁻¹ * ∫ c : ℕ, (c : ℝ) * g c ∂M.eventSize := by
  rw [sizeBiasedEvent_def, integral_natSizeBias_of_integrable M.integrable_eventSize,
    ← meanSize_def]

/-- Integrability characterization against `M.sizeBiasedEvent`. -/
theorem integrable_sizeBiasedEvent_iff (M : MixingGroup) {g : ℕ → ℝ} :
    Integrable g M.sizeBiasedEvent ↔ Integrable (fun c : ℕ ↦ (c : ℝ) * g c) M.eventSize := by
  rw [sizeBiasedEvent_def, natSizeBias_def,
    Measure.integrable_weighted_iff Measurable.of_discrete.aemeasurable]
  · simp only [NNReal.smul_def, NNReal.coe_natCast, smul_eq_mul]
  · rw [show (∫⁻ k : ℕ, ((k : ℝ≥0) : ℝ≥0∞) ∂M.eventSize) = ENNReal.ofReal M.meanSize from
      M.lintegral_eventSize_eq_ofReal, ENNReal.ofReal_pos]
    exact M.meanSize_pos
  · rw [show (∫⁻ k : ℕ, ((k : ℝ≥0) : ℝ≥0∞) ∂M.eventSize) = ENNReal.ofReal M.meanSize from
      M.lintegral_eventSize_eq_ofReal]
    exact ENNReal.ofReal_ne_top

/-- Mixed-binomial offspring distribution $\tilde{Z} \sim \mathrm{MixBin}(\tilde{C} - 1,
\pi_{\tilde{C}})$ on $\mathbb{N}$. -/
def mixedBinomial (M : MixingGroup) : Measure ℕ :=
  M.sizeBiasedEvent.bind fun c ↦ ProbabilityTheory.binomial (c - 1) (M.infectProb c)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.MixingGroup.mixedBinomial`. -/
theorem mixedBinomial_def (M : MixingGroup) :
    M.mixedBinomial =
      M.sizeBiasedEvent.bind fun c ↦ ProbabilityTheory.binomial (c - 1) (M.infectProb c) := rfl

/-- `M.mixedBinomial` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureMixedBinomial (M : MixingGroup) :
    IsProbabilityMeasure M.mixedBinomial :=
  isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

/-- Extended singleton mass of `M.mixedBinomial`. -/
theorem mixedBinomial_singleton (M : MixingGroup) (i : ℕ) :
    M.mixedBinomial {i} =
      ∑' c : ℕ, M.sizeBiasedEvent {c} *
        ProbabilityTheory.binomial (c - 1) (M.infectProb c) {i} := by
  rw [mixedBinomial_def,
    Measure.bind_apply (measurableSet_singleton i) Measurable.of_discrete.aemeasurable,
    lintegral_countable']
  exact tsum_congr fun c ↦ mul_comm _ _

/-- Exact real probability mass function of `M.mixedBinomial` expanded in terms of
`M.eventSize`. -/
theorem mixedBinomial_real_singleton (M : MixingGroup) (i : ℕ) :
    M.mixedBinomial.real {i} =
      M.meanSize⁻¹ * ∑' c : ℕ, (c : ℝ) * M.eventSize.real {c} *
        ((c - 1).choose i * (M.infectProb c : ℝ) ^ i *
          (1 - (M.infectProb c : ℝ)) ^ (c - 1 - i)) := by
  have hint :
      Integrable (fun c : ℕ ↦ (ProbabilityTheory.binomial (c - 1) (M.infectProb c)).real {i})
        M.sizeBiasedEvent := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun c ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have heq : M.mixedBinomial.real {i} =
      ∫ c : ℕ, (ProbabilityTheory.binomial (c - 1) (M.infectProb c)).real {i}
        ∂M.sizeBiasedEvent := by
    rw [mixedBinomial_def]
    exact Measure.bind_apply_real Measurable.of_discrete.aemeasurable (measurableSet_singleton i)
      (Eventually.of_forall fun _ ↦ measure_ne_top _ _)
  rw [heq, M.integral_sizeBiasedEvent]
  congr 1
  have hint_c : Integrable (fun c : ℕ ↦ (c : ℝ) *
      (ProbabilityTheory.binomial (c - 1) (M.infectProb c)).real {i}) M.eventSize :=
    (M.integrable_sizeBiasedEvent_iff).mp hint
  rw [integral_countable hint_c]
  refine tsum_congr fun c ↦ ?_
  rw [smul_eq_mul, binomial_real_singleton]
  ring

/-- Probability generating function of `M.mixedBinomial` on $[-1, 1]$ as an integral against
`M.sizeBiasedEvent`. -/
theorem pgf_mixedBinomial (M : MixingGroup) {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id M.mixedBinomial s =
      ∫ c : ℕ, (1 - (M.infectProb c : ℝ) + (M.infectProb c : ℝ) * s) ^ (c - 1)
        ∂M.sizeBiasedEvent := by
  have hint : Integrable (fun k : ℕ ↦ s ^ (id k)) M.mixedBinomial :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hs
  rw [TauCeti.Probability.pgf_def, mixedBinomial_def,
    Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
  simpa only [TauCeti.Probability.pgf_def, id_eq] using
    TauCeti.Probability.pgf_binomial (c - 1) (M.infectProb c) s

/-- Series representation of the probability generating function of `M.mixedBinomial` on
$[-1, 1]$ in terms of `M.eventSize`. -/
theorem pgf_mixedBinomial_eq_tsum (M : MixingGroup) {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id M.mixedBinomial s =
      M.meanSize⁻¹ * ∑' c : ℕ, (c : ℝ) * M.eventSize.real {c} *
        (1 - (M.infectProb c : ℝ) + (M.infectProb c : ℝ) * s) ^ (c - 1) := by
  have hint_sb : Integrable
      (fun c : ℕ ↦ (1 - (M.infectProb c : ℝ) + (M.infectProb c : ℝ) * s) ^ (c - 1))
      M.sizeBiasedEvent := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun c ↦ ?_)
    have hp : (M.infectProb c : ℝ) ∈ Icc (0 : ℝ) 1 := (M.infectProb c).2
    have habs : |1 - (M.infectProb c : ℝ) + (M.infectProb c : ℝ) * s| ≤ 1 := by
      rcases abs_le.mp hs with ⟨hs1, hs2⟩
      rw [abs_le]
      constructor <;> nlinarith [hp.1, hp.2]
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) habs
  have hint_c : Integrable (fun c : ℕ ↦ (c : ℝ) *
      (1 - (M.infectProb c : ℝ) + (M.infectProb c : ℝ) * s) ^ (c - 1)) M.eventSize :=
    (M.integrable_sizeBiasedEvent_iff).mp hint_sb
  rw [M.pgf_mixedBinomial hs, M.integral_sizeBiasedEvent, integral_countable hint_c]
  congr 1
  refine tsum_congr fun c ↦ ?_
  rw [smul_eq_mul]
  ring

/-- Expected number of offspring $\mathbb{E}[\tilde{Z}]$ produced in a typical birth event. -/
def meanOffspring (M : MixingGroup) : ℝ :=
  ProbabilityTheory.offspringMean M.mixedBinomial

/-- Definitional unfolding of `Papers.arxiv_2407_11622.MixingGroup.meanOffspring`. -/
theorem meanOffspring_def (M : MixingGroup) :
    M.meanOffspring = ∫ k : ℕ, (k : ℝ) ∂M.mixedBinomial := rfl

/-- `M.meanOffspring` is nonnegative. -/
theorem meanOffspring_nonneg (M : MixingGroup) : 0 ≤ M.meanOffspring :=
  ProbabilityTheory.offspringMean_nonneg M.mixedBinomial

private lemma integral_natCast_binomial (n : ℕ) (q : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂ProbabilityTheory.binomial n q = (n : ℝ) * (q : ℝ) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((ProbabilityTheory.binomial n q).map (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.binomial n q) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  simpa [mul_comm] using ProbabilityTheory.integral_of_hasLaw_binomial hcast

/-- Characterization of finite mean offspring $\mathbb{E}[\tilde{Z}] < \infty$ in terms of the
summability of $c(c - 1)\pi_c \mathbb{P}(C = c)$. -/
theorem hasFiniteOffspringMean_mixedBinomial_iff (M : MixingGroup) :
    HasFiniteOffspringMean M.mixedBinomial ↔
      Summable (fun c : ℕ ↦
        (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) * M.eventSize.real {c}) := by
  let g : ℕ → ℝ := fun c ↦ (c : ℝ) * (((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ))
  have hg_nn : ∀ c : ℕ, 0 ≤ g c := fun c ↦
    mul_nonneg (Nat.cast_nonneg c) (mul_nonneg (Nat.cast_nonneg (c - 1)) (M.infectProb c).2.1)
  have hnorm :
      (fun c : ℕ ↦ ∫ k : ℕ, ‖(k : ℝ)‖ ∂ProbabilityTheory.binomial (c - 1) (M.infectProb c)) =
      fun c : ℕ ↦ ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) := by
    funext c
    simp_rw [Real.norm_of_nonneg (Nat.cast_nonneg _), integral_natCast_binomial]
  have hint_eq : Integrable (fun k : ℕ ↦ (k : ℝ)) M.mixedBinomial ↔ Integrable g M.eventSize := by
    rw [mixedBinomial_def, Measure.integrable_bind_iff Measurable.of_discrete
      Measurable.of_discrete.aestronglyMeasurable]
    simp_rw [hnorm, and_iff_right (Eventually.of_forall fun _ ↦ integrable_binomial _)]
    exact M.integrable_sizeBiasedEvent_iff
  rw [hasFiniteOffspringMean_iff,
    and_iff_right (inferInstance : IsProbabilityMeasure M.mixedBinomial), hint_eq,
    ← Measure.sum_smul_dirac M.eventSize,
    integrable_sum_dirac_iff (fun c ↦ measure_ne_top M.eventSize {c})]
  refine summable_congr fun c ↦ ?_
  rw [Measure.sum_smul_dirac, measureReal_def, Real.norm_of_nonneg (hg_nn c)]
  ring

/-- Finite second moment $\mathbb{E}[C^2] < \infty$ implies
`HasFiniteOffspringMean M.mixedBinomial`. -/
theorem hasFiniteOffspringMean_mixedBinomial_of_integrable_sq (M : MixingGroup)
    (h2 : Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) M.eventSize) :
    HasFiniteOffspringMean M.mixedBinomial := by
  have hint_sb : Integrable (fun c : ℕ ↦ ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ))
      M.sizeBiasedEvent := by
    have h1 := integrable_natCast_natSizeBias M.meanSize_pos h2
    refine h1.mono' Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun c ↦ ?_)
    have hp : 0 ≤ (M.infectProb c : ℝ) := (M.infectProb c).2.1
    have hp1 : (M.infectProb c : ℝ) ≤ 1 := (M.infectProb c).2.2
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp)]
    calc
      ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) ≤ ((c - 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _)
      _ ≤ (c : ℝ) := by rw [mul_one]; exact_mod_cast Nat.sub_le c 1
  have hint_c : Integrable
      (fun c : ℕ ↦ (c : ℝ) * (((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ))) M.eventSize :=
    (M.integrable_sizeBiasedEvent_iff).mp hint_sb
  rw [M.hasFiniteOffspringMean_mixedBinomial_iff]
  have hsum := summable_measureReal_mul_norm_of_integrable hint_c
  refine hsum.congr fun c ↦ ?_
  have hnn : 0 ≤ (c : ℝ) * (((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg c) (mul_nonneg (Nat.cast_nonneg (c - 1)) (M.infectProb c).2.1)
  rw [Real.norm_of_nonneg hnn]
  ring

/-- If $(c - 1)\pi_c$ is uniformly bounded above, then `HasFiniteOffspringMean M.mixedBinomial`
follows from the first-moment integrability of `M.eventSize`. -/
theorem hasFiniteOffspringMean_mixedBinomial_of_mul_le (M : MixingGroup) {K : ℝ}
    (hbdd : ∀ c : ℕ, 2 ≤ c → ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) ≤ K) :
    HasFiniteOffspringMean M.mixedBinomial := by
  have hint_c : Integrable
      (fun c : ℕ ↦ (c : ℝ) * (((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ))) M.eventSize := by
    refine (M.integrable_eventSize.mul_const K).mono'
      Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards [M.ae_two_le_eventSize] with c hc
    have hnn : 0 ≤ (c : ℝ) * (((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg c) (mul_nonneg (Nat.cast_nonneg (c - 1)) (M.infectProb c).2.1)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hbdd c hc) (Nat.cast_nonneg c)
  rw [M.hasFiniteOffspringMean_mixedBinomial_iff]
  have hsum := summable_measureReal_mul_norm_of_integrable hint_c
  refine hsum.congr fun c ↦ ?_
  have hnn : 0 ≤ (c : ℝ) * (((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg c) (mul_nonneg (Nat.cast_nonneg (c - 1)) (M.infectProb c).2.1)
  rw [Real.norm_of_nonneg hnn]
  ring

/-- Conditional expectation formula
$\mathbb{E}[\tilde{Z}] = \mathbb{E}[(\tilde{C} - 1)\pi_{\tilde{C}}]$ for `M.meanOffspring`. -/
theorem meanOffspring_eq_integral (M : MixingGroup)
    [hM : HasFiniteOffspringMean M.mixedBinomial] :
    M.meanOffspring =
      ∫ c : ℕ, ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) ∂M.sizeBiasedEvent := by
  rw [meanOffspring_def, mixedBinomial_def,
    Measure.integral_bind Measurable.of_discrete.aemeasurable hM.integrable_natCast]
  exact integral_congr_ae
    (Eventually.of_forall fun c ↦ integral_natCast_binomial (c - 1) (M.infectProb c))

/-- Series formula $\mathbb{E}[\tilde{Z}] = \frac{1}{\mu_C} \sum_{c=2}^\infty c(c - 1)\pi_c
\mathbb{P}(C = c)$ for `M.meanOffspring`. -/
theorem meanOffspring_eq_tsum (M : MixingGroup) [hM : HasFiniteOffspringMean M.mixedBinomial] :
    M.meanOffspring =
      M.meanSize⁻¹ * ∑' c : ℕ,
        (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) * M.eventSize.real {c} := by
  have hsum : Summable (fun c : ℕ ↦
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) * M.eventSize.real {c}) :=
    (M.hasFiniteOffspringMean_mixedBinomial_iff).mp hM
  have hint_c : Integrable
      (fun c : ℕ ↦ (c : ℝ) * (((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ))) M.eventSize := by
    rw [← Measure.sum_smul_dirac M.eventSize,
      integrable_sum_dirac_iff (fun c ↦ measure_ne_top M.eventSize {c})]
    refine hsum.congr fun c ↦ ?_
    have hnn : 0 ≤ (c : ℝ) * (((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg c) (mul_nonneg (Nat.cast_nonneg (c - 1)) (M.infectProb c).2.1)
    rw [measureReal_def, Real.norm_of_nonneg hnn]
    ring
  rw [M.meanOffspring_eq_integral, M.integral_sizeBiasedEvent, integral_countable hint_c]
  congr 1
  refine tsum_congr fun c ↦ ?_
  rw [smul_eq_mul]
  ring

end MixingGroup

/-! ### 3. Birth-event distribution and basic reproduction numbers -/

section BasicReproduction

/-- Geometric success probability $\frac{\mathrm{rate}}{\beta \mu_C + \mathrm{rate}} \in [0, 1]$
governing the number of birth events generated by an individual before removal at rate
$\mathrm{rate} > 0$. -/
def birthSuccessProb (M : MixingGroup) (β rate : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (rate / (β * M.meanSize + rate))),
    le_max_left 0 _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional unfolding of `Papers.arxiv_2407_11622.birthSuccessProb`. -/
theorem birthSuccessProb_def (M : MixingGroup) (β rate : ℝ) :
    (birthSuccessProb M β rate : ℝ) = max 0 (min 1 (rate / (β * M.meanSize + rate))) := rfl

/-- Exact real value $\frac{\mathrm{rate}}{\beta \mu_C + \mathrm{rate}}$ of
`Papers.arxiv_2407_11622.birthSuccessProb` when $\beta \ge 0$ and $\mathrm{rate} > 0$. -/
@[simp, grind =]
theorem coe_birthSuccessProb {M : MixingGroup} {β rate : ℝ} (hβ : 0 ≤ β) (hr : 0 < rate) :
    (birthSuccessProb M β rate : ℝ) = rate / (β * M.meanSize + rate) := by
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hden : 0 < β * M.meanSize + rate := by positivity
  have hnonneg : 0 ≤ rate / (β * M.meanSize + rate) := div_nonneg hr.le hden.le
  have hle : rate / (β * M.meanSize + rate) ≤ 1 := by
    rw [div_le_one hden]
    linarith [mul_nonneg hβ hμ.le]
  rw [birthSuccessProb_def, min_eq_right hle, max_eq_right hnonneg]

/-- `Papers.arxiv_2407_11622.birthSuccessProb` is nonzero whenever $\beta \ge 0$ and
$\mathrm{rate} > 0$. -/
theorem birthSuccessProb_ne_zero {M : MixingGroup} {β rate : ℝ} (hβ : 0 ≤ β) (hr : 0 < rate) :
    birthSuccessProb M β rate ≠ 0 := by
  intro h0
  have hcoe : (birthSuccessProb M β rate : ℝ) = 0 := congrArg Subtype.val h0
  rw [coe_birthSuccessProb hβ hr] at hcoe
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hden : 0 < β * M.meanSize + rate := by positivity
  exact hr.ne' ((div_eq_zero_iff.mp hcoe).resolve_right hden.ne')

/-- Geometric distribution `ProbabilityTheory.geometricMeasure (birthSuccessProb M β rate)` of
the number of birth events generated by an individual before removal at rate $\mathrm{rate}$. -/
def birthEventMeasure (M : MixingGroup) (β rate : ℝ) : Measure ℕ :=
  ProbabilityTheory.geometricMeasure (birthSuccessProb M β rate)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.birthEventMeasure`. -/
theorem birthEventMeasure_def (M : MixingGroup) (β rate : ℝ) :
    birthEventMeasure M β rate =
      ProbabilityTheory.geometricMeasure (birthSuccessProb M β rate) := rfl

/-- `Papers.arxiv_2407_11622.birthEventMeasure` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureBirthEventMeasure (M : MixingGroup) (β rate : ℝ) :
    IsProbabilityMeasure (birthEventMeasure M β rate) := by
  rw [birthEventMeasure_def]
  infer_instance

/-- `Papers.arxiv_2407_11622.birthEventMeasure` has finite offspring mean for all parameters. -/
instance instHasFiniteOffspringMeanBirthEventMeasure (M : MixingGroup) (β rate : ℝ) :
    HasFiniteOffspringMean (birthEventMeasure M β rate) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := TauCeti.Probability.integrable_cast_geometricMeasure

/-- Exact geometric probability mass function
$\mathbb{P}(G = k) = \left(\frac{\beta \mu_C}{\beta \mu_C + \mathrm{rate}}\right)^k
\frac{\mathrm{rate}}{\beta \mu_C + \mathrm{rate}}$ of `Papers.arxiv_2407_11622.birthEventMeasure`.
-/
theorem birthEventMeasure_real_singleton {M : MixingGroup} {β rate : ℝ}
    (hβ : 0 ≤ β) (hr : 0 < rate) (k : ℕ) :
    (birthEventMeasure M β rate).real {k} =
      (β * M.meanSize / (β * M.meanSize + rate)) ^ k *
        (rate / (β * M.meanSize + rate)) := by
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hden : β * M.meanSize + rate ≠ 0 := by positivity
  rw [birthEventMeasure_def,
    ProbabilityTheory.geometricMeasure_real_singleton (birthSuccessProb_ne_zero hβ hr) k,
    coe_birthSuccessProb hβ hr]
  have h1sub : 1 - rate / (β * M.meanSize + rate) = β * M.meanSize / (β * M.meanSize + rate) := by
    field_simp [hden]
    ring
  rw [h1sub]

/-- Expected number of birth events $\mathbb{E}[G] = \frac{\beta \mu_C}{\mathrm{rate}}$ under
`Papers.arxiv_2407_11622.birthEventMeasure`. -/
@[simp, grind =]
theorem integral_birthEventMeasure {M : MixingGroup} {β rate : ℝ}
    (hβ : 0 ≤ β) (hr : 0 < rate) :
    ∫ k : ℕ, (k : ℝ) ∂birthEventMeasure M β rate = β * M.meanSize / rate := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((ProbabilityTheory.geometricMeasure (birthSuccessProb M β rate)).map (Nat.cast : ℕ → ℝ))
      (birthEventMeasure M β rate) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hmean := TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure hcast
  rw [hmean, coe_birthSuccessProb hβ hr]
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hden : β * M.meanSize + rate ≠ 0 := by positivity
  field_simp [hden, hr.ne']
  ring

/-- Probability generating function
$\mathbb{E}[s^G] = \frac{\mathrm{rate}}{\mathrm{rate} + \beta \mu_C (1 - s)}$ of
`Papers.arxiv_2407_11622.birthEventMeasure` on $[-1, 1]$. -/
theorem pgf_birthEventMeasure {M : MixingGroup} {β rate : ℝ}
    (hβ : 0 ≤ β) (hr : 0 < rate) {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (birthEventMeasure M β rate) s =
      rate / (rate + β * M.meanSize * (1 - s)) := by
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hden : 0 < β * M.meanSize + rate := by positivity
  have h1sub : (1 : ℝ) - (birthSuccessProb M β rate : ℝ) =
      β * M.meanSize / (β * M.meanSize + rate) := by
    rw [coe_birthSuccessProb hβ hr]
    field_simp [hden.ne']
    ring
  have habs : |(1 - (birthSuccessProb M β rate : ℝ)) * s| < 1 := by
    rw [h1sub, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg hβ hμ.le) hden.le)]
    have hlt1 : β * M.meanSize / (β * M.meanSize + rate) < 1 := by
      rw [div_lt_one hden]
      linarith
    calc
      (β * M.meanSize / (β * M.meanSize + rate)) * |s|
        ≤ (β * M.meanSize / (β * M.meanSize + rate)) * 1 :=
          mul_le_mul_of_nonneg_left hs (div_nonneg (mul_nonneg hβ hμ.le) hden.le)
      _ < 1 := by linarith
  rw [birthEventMeasure_def,
    TauCeti.Probability.pgf_geometricMeasure (birthSuccessProb_ne_zero hβ hr) habs,
    coe_birthSuccessProb hβ hr, div_div]
  congr 1
  field_simp [hden.ne']
  ring

/-- Basic reproduction number $R_0 = \mathbb{E}[G]\mathbb{E}[\tilde{Z}] =
\frac{\beta \mu_C}{\gamma} \mathbb{E}[\tilde{Z}]$ without diagnosis or contact tracing. -/
def basicReprodNumber (M : MixingGroup) (β γ : ℝ) : ℝ :=
  (β * M.meanSize / γ) * M.meanOffspring

/-- Definitional unfolding of `Papers.arxiv_2407_11622.basicReprodNumber`. -/
theorem basicReprodNumber_def (M : MixingGroup) (β γ : ℝ) :
    basicReprodNumber M β γ = (β * M.meanSize / γ) * M.meanOffspring := rfl

/-- Explicit series formula
$R_0 = \frac{\beta}{\gamma} \sum_{c=2}^\infty c(c - 1)\pi_c \mathbb{P}(C = c)$
for `Papers.arxiv_2407_11622.basicReprodNumber`. -/
theorem basicReprodNumber_eq_tsum (M : MixingGroup) [HasFiniteOffspringMean M.mixedBinomial]
    (β γ : ℝ) :
    basicReprodNumber M β γ =
      (β / γ) * ∑' c : ℕ,
        (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) * M.eventSize.real {c} := by
  have hμ : M.meanSize ≠ 0 := M.meanSize_pos.ne'
  rw [basicReprodNumber_def, M.meanOffspring_eq_tsum]
  field_simp [hμ]

/-- Basic reproduction number $R_0^{(\mathrm{diag})} =
\frac{\beta \mu_C}{\gamma + \delta} \mathbb{E}[\tilde{Z}]$ with diagnosis rate $\delta$ and no
sideward contact tracing ($p = 0$). -/
def diagnosisBasicReprodNumber (M : MixingGroup) (β γ δ : ℝ) : ℝ :=
  (β * M.meanSize / (γ + δ)) * M.meanOffspring

/-- Definitional unfolding of `Papers.arxiv_2407_11622.diagnosisBasicReprodNumber`. -/
theorem diagnosisBasicReprodNumber_def (M : MixingGroup) (β γ δ : ℝ) :
    diagnosisBasicReprodNumber M β γ δ =
      (β * M.meanSize / (γ + δ)) * M.meanOffspring := rfl

/-- Explicit series formula
$R_0^{(\mathrm{diag})} = \frac{\beta}{\gamma + \delta} \sum_{c=2}^\infty c(c - 1)\pi_c
\mathbb{P}(C = c)$ for `Papers.arxiv_2407_11622.diagnosisBasicReprodNumber`. -/
theorem diagnosisBasicReprodNumber_eq_tsum (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] (β γ δ : ℝ) :
    diagnosisBasicReprodNumber M β γ δ =
      (β / (γ + δ)) * ∑' c : ℕ,
        (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) * M.eventSize.real {c} := by
  have hμ : M.meanSize ≠ 0 := M.meanSize_pos.ne'
  rw [diagnosisBasicReprodNumber_def, M.meanOffspring_eq_tsum]
  field_simp [hμ]

/-- At $\delta = 0$, `Papers.arxiv_2407_11622.diagnosisBasicReprodNumber` reduces to
`Papers.arxiv_2407_11622.basicReprodNumber`. -/
@[simp, grind =]
theorem diagnosisBasicReprodNumber_zero (M : MixingGroup) (β γ : ℝ) :
    diagnosisBasicReprodNumber M β γ 0 = basicReprodNumber M β γ := by
  simp [diagnosisBasicReprodNumber_def, basicReprodNumber_def]

end BasicReproduction

end Papers.arxiv_2407_11622
