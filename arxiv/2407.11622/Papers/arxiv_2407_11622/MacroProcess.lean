module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongni Zhang and Martina Favero, "Sideward contact tracing in an epidemic model with mixing
groups", arXiv:2407.11622 (v1), https://arxiv.org/abs/2407.11622v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_11622.MacroChain

import Mathlib.MeasureTheory.Group.IntegralConvolution
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Macro Branching Process, Effective Macro and Individual Reproduction Numbers

This module formalizes the macro branching process $\mathcal{M}$, its offspring law $H$, its
effective macro reproduction number $R_e$, and the exact correspondence
$R_e^{(\mathrm{ind})} = R_e$ with the effective individual reproduction number from Sections 3
and 5 of `arXiv:2407.11622v1`:

1. **Macro-individual offspring law $H$ and effective macro reproduction number $R_e$**:
   `Papers.arxiv_2407_11622.macroOffspringLaw` models $H = \sum_{k=1}^N X_k$ as the compound
   random sum of the
   sibling-group absorption jump count $N$ (`Papers.arxiv_2407_11622.absorptionTimeLaw
   M.mixedBinomial γ δ p`)
   and the holding-time birth-event distribution $X$ (`Papers.arxiv_2407_11622.birthEventMeasure M
   β (γ + δ)`),
   with holding-time rate scale invariance `Papers.arxiv_2407_11622.birthEventMeasure_scale`, Wald
   factorization
   $R_e = \frac{\beta \mu_C}{\gamma + \delta} \mathbb{E}[N]$
   (`Papers.arxiv_2407_11622.effectiveReprodNumber_eq_mul_offspringMean`), the double-sum series
   formula
   `Papers.arxiv_2407_11622.effectiveReprodNumber_eq_tsum`, specialization $R_e(p = 0) =
   R_0^{(\mathrm{diag})}$,
   domination $R_e \le R_0^{(\mathrm{diag})}$, and antitonicity in both $p$ and $\delta$.
2. **Tagged sibling-group lifetime births and individual reproduction**:
   `Papers.arxiv_2407_11622.taggedSiblingKernel` tracks the sibling count of a tagged individual
   in a group
   subject to natural recovery $\gamma$, diagnosis $\delta$, and sideward contact tracing $p$;
   `Papers.arxiv_2407_11622.taggedBirthLaw` and
   `Papers.arxiv_2407_11622.typicalIndividualBirthLaw` construct the lifetime
   birth-event law $G_{CT}$ of a typical individual in $\mathcal{B}_{CT}$; and
   `Papers.arxiv_2407_11622.individualReprodNumber_eq_effectiveReprodNumber` establishes
   $R_e^{(\mathrm{ind})} =
   \mathbb{E}[G_{CT}]\mathbb{E}[\tilde{Z}] = R_e$.

## Main declarations

- `Papers.arxiv_2407_11622.birthEventMeasure_scale`,
  `Papers.arxiv_2407_11622.integral_birthEventMeasure_scale`: scale invariance
  of the holding-time birth-event count across active sibling-group sizes $i \ge 1$.
- `Papers.arxiv_2407_11622.macroOffspringLaw`, `Papers.arxiv_2407_11622.effectiveReprodNumber`,
  `Papers.arxiv_2407_11622.effectiveReprodNumber_eq_mul_offspringMean`,
  `Papers.arxiv_2407_11622.effectiveReprodNumber_eq_tsum_absorptionTime`: macro offspring
  distribution $H$, mean
  $R_e = \mathbb{E}[H]$, Wald identity $R_e = \frac{\beta \mu_C}{\gamma + \delta} \mathbb{E}[N]$,
  and absorption-step series.
- `Papers.arxiv_2407_11622.effectiveReprodNumber_eq_tsum`: explicit double-series formula for
  $R_e$ in terms of
  the mixing-event law $C$, transmission probabilities $\pi_c$, and conditional absorption steps
  $m_{i0}$.
- `Papers.arxiv_2407_11622.effectiveReprodNumber_zero_tracing`,
  `Papers.arxiv_2407_11622.effectiveReprodNumber_le_diagnosisBasicReprodNumber`,
  `Papers.arxiv_2407_11622.antitone_effectiveReprodNumber_tracingProb`,
  `Papers.arxiv_2407_11622.antitoneOn_effectiveReprodNumber_diagRate`: reduction to
  $R_0^{(\mathrm{diag})}$ at
  $p = 0$, upper bound $R_e \le R_0^{(\mathrm{diag})}$, and monotonicity in $p$ and $\delta$.
- `Papers.arxiv_2407_11622.taggedSiblingKernel`, `Papers.arxiv_2407_11622.taggedBirthLaw`,
  `Papers.arxiv_2407_11622.typicalIndividualBirthLaw`,
  `Papers.arxiv_2407_11622.individualOffspringLaw`,
  `Papers.arxiv_2407_11622.individualReprodNumber`: tagged-individual sibling jump chain,
  typical-individual
  lifetime birth count $G_{CT}$, and effective individual reproduction number
  $R_e^{(\mathrm{ind})}$.
- `Papers.arxiv_2407_11622.mul_offspringMean_taggedBirthLaw_eq`,
  `Papers.arxiv_2407_11622.offspringMean_typicalIndividualBirthLaw`,
  `Papers.arxiv_2407_11622.individualReprodNumber_eq_mul`,
  `Papers.arxiv_2407_11622.individualReprodNumber_eq_effectiveReprodNumber`: exact sibling-group
  identity
  $i\,\mathbb{E}[G_{CT} \mid \tilde{Y}_0 = i] = \mathbb{E}[H \mid Y_0 = i]$, formula
  $\mathbb{E}[G_{CT}] = R_e / \mathbb{E}[\tilde{Z}]$, and equality $R_e^{(\mathrm{ind})} = R_e$.

## Source correspondence

- `main.tex` (`arXiv:2407.11622v1`):
  - Section `\label{sec:early_epi_approx}`: `Papers.arxiv_2407_11622.individualReprodNumber`,
    `Papers.arxiv_2407_11622.individualReprodNumber_eq_mul` (`\eqref{eq:R_ind_1}`).
  - Section `\label{sec:R_macro}`: `Papers.arxiv_2407_11622.macroOffspringLaw`
    (`\eqref{eq:def_H}`),
    `Papers.arxiv_2407_11622.birthEventMeasure_scale`,
    `Papers.arxiv_2407_11622.integral_birthEventMeasure_scale`
    (`\eqref{eq:EX}`), `Papers.arxiv_2407_11622.effectiveReprodNumber_eq_mul_offspringMean`
    (`\eqref{eq:E_H}`),
    `Papers.arxiv_2407_11622.effectiveReprodNumber_eq_tsum` (`\eqref{eq:R_e_explicit}`).
  - Section `\label{sec:R_ind}`: `Papers.arxiv_2407_11622.taggedSiblingKernel`,
    `Papers.arxiv_2407_11622.taggedBirthLaw`,
    `Papers.arxiv_2407_11622.typicalIndividualBirthLaw`,
    `Papers.arxiv_2407_11622.mul_offspringMean_taggedBirthLaw_eq`,
    `Papers.arxiv_2407_11622.offspringMean_typicalIndividualBirthLaw`,
    `Papers.arxiv_2407_11622.individualReprodNumber_eq_effectiveReprodNumber`
    (`\eqref{eq:correspondence_ind_macro_R}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2407_11622

/-! ### 1. Macro offspring law $H$ and effective macro reproduction number $R_e$ -/

section MacroReproduction

/-- Scale invariance of the holding-time birth-event distribution
`Papers.arxiv_2407_11622.birthEventMeasure`: for
any active sibling-group size $i \ge 1$, the total birth rate $i \beta \mu_C$ and total jump rate
$i(\gamma + \delta)$ yield the same geometric birth-event law as $(\beta, \gamma + \delta)$. -/
theorem birthEventMeasure_scale {M : MixingGroup} {β rate : ℝ} (hβ : 0 ≤ β) (hr : 0 < rate)
    {i : ℕ} (hi : 1 ≤ i) :
    birthEventMeasure M ((i : ℝ) * β) ((i : ℝ) * rate) = birthEventMeasure M β rate := by
  rw [birthEventMeasure_def, birthEventMeasure_def]
  congr 1
  ext
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have hr_pos : 0 < (i : ℝ) * rate := mul_pos hi_pos hr
  have hβ_nn : 0 ≤ (i : ℝ) * β := mul_nonneg hi_pos.le hβ
  rw [coe_birthSuccessProb hβ_nn hr_pos, coe_birthSuccessProb hβ hr]
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hden : β * M.meanSize + rate ≠ 0 := by positivity
  have hden2 : (i : ℝ) * β * M.meanSize + (i : ℝ) * rate ≠ 0 := by positivity
  field_simp [hden, hden2, hi_pos.ne']

/-- Expected number of new sibling groups $\frac{i\beta \mu_C}{i(\gamma + \delta)} =
\frac{\beta \mu_C}{\gamma + \delta}$ generated between consecutive jumps while $i \ge 1$ siblings
remain alive. -/
theorem integral_birthEventMeasure_scale {M : MixingGroup} {β rate : ℝ} (hβ : 0 ≤ β)
    (hr : 0 < rate) {i : ℕ} (hi : 1 ≤ i) :
    ∫ k : ℕ, (k : ℝ) ∂birthEventMeasure M ((i : ℝ) * β) ((i : ℝ) * rate) =
      β * M.meanSize / rate := by
  rw [birthEventMeasure_scale hβ hr hi, integral_birthEventMeasure hβ hr]

/-- Probability distribution on $\mathbb{N}$ of the total number of sibling groups $H = \sum_{k=1}^N
X_k$ generated by a typical macro-individual during its lifetime. -/
def macroOffspringLaw (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : Measure ℕ :=
  ProbabilityTheory.compoundRandomSumMeasure
    (absorptionTimeLaw M.mixedBinomial γ δ p) (birthEventMeasure M β (γ + δ))

/-- Definitional unfolding of `Papers.arxiv_2407_11622.macroOffspringLaw`. -/
theorem macroOffspringLaw_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    macroOffspringLaw M β γ δ p =
      ProbabilityTheory.compoundRandomSumMeasure
        (absorptionTimeLaw M.mixedBinomial γ δ p) (birthEventMeasure M β (γ + δ)) := rfl

/-- `Papers.arxiv_2407_11622.macroOffspringLaw` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureMacroOffspringLaw (M : MixingGroup) (β γ δ : ℝ)
    (p : unitInterval) :
    IsProbabilityMeasure (macroOffspringLaw M β γ δ p) := by
  rw [macroOffspringLaw_def]
  infer_instance

/-- When `M.mixedBinomial` has finite offspring mean, `Papers.arxiv_2407_11622.macroOffspringLaw`
also has finite offspring mean. -/
instance instHasFiniteOffspringMeanMacroOffspringLaw (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] (β γ δ : ℝ) (p : unitInterval) :
    HasFiniteOffspringMean (macroOffspringLaw M β γ δ p) := by
  rw [macroOffspringLaw_def]
  infer_instance

/-- Effective macro reproduction number $R_e = \mathbb{E}[H]$ of the macro branching process
$\mathcal{M}$. -/
def effectiveReprodNumber (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : ℝ :=
  ProbabilityTheory.offspringMean (macroOffspringLaw M β γ δ p)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.effectiveReprodNumber`. -/
theorem effectiveReprodNumber_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    effectiveReprodNumber M β γ δ p =
      ProbabilityTheory.offspringMean (macroOffspringLaw M β γ δ p) := rfl

/-- `Papers.arxiv_2407_11622.effectiveReprodNumber` is nonnegative. -/
theorem effectiveReprodNumber_nonneg (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    0 ≤ effectiveReprodNumber M β γ δ p :=
  ProbabilityTheory.offspringMean_nonneg _

/-- Wald's identity $R_e = \frac{\beta \mu_C}{\gamma + \delta} \mathbb{E}[N]$ expressing the
effective macro reproduction number as the product of the per-jump birth mean and the expected
number of sibling-group jumps to absorption. -/
theorem effectiveReprodNumber_eq_mul_offspringMean (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ)
    (p : unitInterval) :
    effectiveReprodNumber M β γ δ p =
      (β * M.meanSize / (γ + δ)) *
        ProbabilityTheory.offspringMean (absorptionTimeLaw M.mixedBinomial γ δ p) := by
  have hb : ProbabilityTheory.offspringMean (birthEventMeasure M β (γ + δ)) =
      β * M.meanSize / (γ + δ) := by
    rw [offspringMean_def, integral_birthEventMeasure hβ hγδ]
  rw [effectiveReprodNumber_def, macroOffspringLaw_def, offspringMean_compoundRandomSumMeasure,
    hb, mul_comm]

/-- Series expansion $R_e = \frac{\beta \mu_C}{\gamma + \delta} \sum_{i=0}^\infty m_{i0}
\mathbb{P}(Y_0 = i)$ in terms of the mixed-binomial offspring probabilities. -/
theorem effectiveReprodNumber_eq_tsum_absorptionTime (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ)
    (p : unitInterval) :
    effectiveReprodNumber M β γ δ p =
      (β * M.meanSize / (γ + δ)) *
        ∑' i : ℕ, expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i} := by
  rw [effectiveReprodNumber_eq_mul_offspringMean M hβ hγδ p,
    offspringMean_absorptionTimeLaw_eq_tsum]

private lemma summable_expectedAbsorptionSteps_mul_mixedBinomial (M : MixingGroup)
    [hM : HasFiniteOffspringMean M.mixedBinomial] (γ δ : ℝ) (p : unitInterval) :
    Summable (fun i : ℕ ↦ expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i}) := by
  have hsum_k : Summable (fun i : ℕ ↦ M.mixedBinomial.real {i} * ‖(i : ℝ)‖) :=
    summable_measureReal_mul_norm_of_integrable hM.integrable_natCast
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (expectedAbsorptionSteps_nonneg γ δ p i) measureReal_nonneg)
    (fun i ↦ ?_) hsum_k
  rw [Real.norm_of_nonneg (Nat.cast_nonneg i), mul_comm (M.mixedBinomial.real {i})]
  exact mul_le_mul_of_nonneg_right (expectedAbsorptionSteps_le γ δ p i) measureReal_nonneg

private lemma summable_eventSize_mul_binomial_real (M : MixingGroup) (i : ℕ) :
    Summable (fun c : ℕ ↦
      (c : ℝ) * M.eventSize.real {c} *
        (((c - 1).choose i : ℝ) * (M.infectProb c : ℝ) ^ i *
          (1 - (M.infectProb c : ℝ)) ^ (c - 1 - i))) := by
  have hsum_c : Summable (fun c : ℕ ↦ M.eventSize.real {c} * ‖(c : ℝ)‖) :=
    summable_measureReal_mul_norm_of_integrable M.integrable_eventSize
  refine Summable.of_nonneg_of_le (fun c ↦ ?_) (fun c ↦ ?_) hsum_c
  · have hp0 : 0 ≤ (M.infectProb c : ℝ) := (M.infectProb c).2.1
    have hp1 : 0 ≤ 1 - (M.infectProb c : ℝ) := sub_nonneg.mpr (M.infectProb c).2.2
    positivity
  · have hbin : (((c - 1).choose i : ℝ) * (M.infectProb c : ℝ) ^ i *
        (1 - (M.infectProb c : ℝ)) ^ (c - 1 - i)) ≤ 1 := by
      have h1 : (ProbabilityTheory.binomial (c - 1) (M.infectProb c)).real {i} ≤ 1 :=
        measureReal_le_one
      rwa [binomial_real_singleton (n := c - 1) (p := M.infectProb c) (k := i)] at h1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg c), mul_comm (M.eventSize.real {c})]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hbin
      (mul_nonneg (Nat.cast_nonneg c) (measureReal_nonneg (μ := M.eventSize) (s := {c})))

/-- Explicit double-series formula for the effective macro reproduction number:
$R_e = \frac{\beta}{\gamma + \delta} \sum_{c=2}^\infty c\,\mathbb{P}(C = c) \sum_{i=1}^{c-1}
m_{i0} \binom{c - 1}{i} \pi_c^i (1 - \pi_c)^{c - i - 1}$. -/
theorem effectiveReprodNumber_eq_tsum (M : MixingGroup) [HasFiniteOffspringMean M.mixedBinomial]
    {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    effectiveReprodNumber M β γ δ p =
      (β / (γ + δ)) * ∑' c : ℕ, (c : ℝ) * M.eventSize.real {c} *
        ∑ i ∈ Finset.Ico 1 c, expectedAbsorptionSteps γ δ p i *
          ((c - 1).choose i : ℝ) * (M.infectProb c : ℝ) ^ i *
            (1 - (M.infectProb c : ℝ)) ^ (c - i - 1) := by
  let g : ℕ → ℕ → ℝ := fun i c ↦
    expectedAbsorptionSteps γ δ p i * ((c : ℝ) * M.eventSize.real {c} *
      (((c - 1).choose i : ℝ) * (M.infectProb c : ℝ) ^ i *
        (1 - (M.infectProb c : ℝ)) ^ (c - 1 - i)))
  have hg_nn : ∀ i c : ℕ, 0 ≤ g i c := fun i c ↦ by
    have hm : 0 ≤ expectedAbsorptionSteps γ δ p i := expectedAbsorptionSteps_nonneg γ δ p i
    have hp0 : 0 ≤ (M.infectProb c : ℝ) := (M.infectProb c).2.1
    have hp1 : 0 ≤ 1 - (M.infectProb c : ℝ) := sub_nonneg.mpr (M.infectProb c).2.2
    positivity
  let h : ℕ → ℝ := fun c ↦
    (c : ℝ) * M.eventSize.real {c} *
      ∑ i ∈ Finset.Ico 1 c, expectedAbsorptionSteps γ δ p i *
        ((c - 1).choose i : ℝ) * (M.infectProb c : ℝ) ^ i *
          (1 - (M.infectProb c : ℝ)) ^ (c - i - 1)
  have hh_nn : ∀ c : ℕ, 0 ≤ h c := fun c ↦ by
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg c) measureReal_nonneg)
      (Finset.sum_nonneg fun i _ ↦ ?_)
    have hm : 0 ≤ expectedAbsorptionSteps γ δ p i := expectedAbsorptionSteps_nonneg γ δ p i
    have hp0 : 0 ≤ (M.infectProb c : ℝ) := (M.infectProb c).2.1
    have hp1 : 0 ≤ 1 - (M.infectProb c : ℝ) := sub_nonneg.mpr (M.infectProb c).2.2
    positivity
  have hinner_i : ∀ i : ℕ,
      ∑' c : ℕ, ENNReal.ofReal (g i c) =
        ENNReal.ofReal
          (M.meanSize * (expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i})) := by
    intro i
    have hsum_c : Summable (g i) :=
      (summable_eventSize_mul_binomial_real M i).mul_left (expectedAbsorptionSteps γ δ p i)
    rw [← ENNReal.ofReal_tsum_of_nonneg (hg_nn i) hsum_c]
    congr 1
    have hts : ∑' c : ℕ, g i c =
        expectedAbsorptionSteps γ δ p i * ∑' c : ℕ, (c : ℝ) * M.eventSize.real {c} *
          (((c - 1).choose i : ℝ) * (M.infectProb c : ℝ) ^ i *
            (1 - (M.infectProb c : ℝ)) ^ (c - 1 - i)) := by
      dsimp [g]
      exact tsum_mul_left
    have hμ_ne : M.meanSize ≠ 0 := M.meanSize_pos.ne'
    have hmix : ∑' c : ℕ, (c : ℝ) * M.eventSize.real {c} *
        (((c - 1).choose i : ℝ) * (M.infectProb c : ℝ) ^ i *
          (1 - (M.infectProb c : ℝ)) ^ (c - 1 - i)) =
        M.meanSize * M.mixedBinomial.real {i} := by
      rw [M.mixedBinomial_real_singleton i]
      field_simp [hμ_ne]
    rw [hts, hmix]
    ring
  have hinner_c : ∀ c : ℕ, ∑' i : ℕ, ENNReal.ofReal (g i c) = ENNReal.ofReal (h c) := by
    intro c
    have hvanish : ∀ i ∉ Finset.Ico 1 c, ENNReal.ofReal (g i c) = 0 := by
      intro i hi
      rw [Finset.mem_Ico, not_and, not_lt] at hi
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [g]
      · have hci : c ≤ i := hi (Nat.one_le_iff_ne_zero.mpr hi0)
        rcases eq_or_ne c 0 with rfl | hc0
        · simp [g]
        · have hlt : c - 1 < i := by omega
          simp [g, Nat.choose_eq_zero_of_lt hlt]
    rw [tsum_eq_sum hvanish, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hg_nn i c]
    congr 1
    dsimp [g, h]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hic : i < c := (Finset.mem_Ico.mp hi).2
    have hsub : c - 1 - i = c - i - 1 := by omega
    rw [hsub]
    ring
  have hsum_i : Summable (fun i : ℕ ↦
      M.meanSize * (expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i})) :=
    (summable_expectedAbsorptionSteps_mul_mixedBinomial M γ δ p).mul_left M.meanSize
  have hnn_i : ∀ i : ℕ,
      0 ≤ M.meanSize * (expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i}) := fun i ↦
    mul_nonneg M.meanSize_pos.le
      (mul_nonneg (expectedAbsorptionSteps_nonneg γ δ p i) measureReal_nonneg)
  have henn_eq :
      ENNReal.ofReal
          (M.meanSize * ∑' i : ℕ, expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i}) =
        ∑' c : ℕ, ENNReal.ofReal (h c) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hnn_i hsum_i]
    simp_rw [← hinner_i]
    rw [tsum_comm]
    exact tsum_congr hinner_c
  have hsum_h : Summable h := by
    have hne : ∑' c : ℕ, ((h c).toNNReal : ℝ≥0∞) ≠ ∞ := by
      have hcoe : (fun c : ℕ ↦ ((h c).toNNReal : ℝ≥0∞)) = fun c ↦ ENNReal.ofReal (h c) := rfl
      rw [hcoe, ← henn_eq]
      exact ENNReal.ofReal_ne_top
    have hnn_sum : Summable (fun c : ℕ ↦ ((h c).toNNReal : ℝ)) :=
      NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)
    exact hnn_sum.congr fun c ↦ Real.coe_toNNReal (h c) (hh_nn c)
  have hreal_eq :
      M.meanSize * ∑' i : ℕ, expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i} =
        ∑' c : ℕ, h c := by
    rw [← ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg M.meanSize_pos.le (tsum_nonneg fun i ↦
        mul_nonneg (expectedAbsorptionSteps_nonneg γ δ p i) measureReal_nonneg))
      (tsum_nonneg hh_nn), henn_eq, ENNReal.ofReal_tsum_of_nonneg hh_nn hsum_h]
  rw [effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ p]
  calc
    (β * M.meanSize / (γ + δ)) *
        ∑' i : ℕ, expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i}
      = (β / (γ + δ)) *
          (M.meanSize * ∑' i : ℕ, expectedAbsorptionSteps γ δ p i * M.mixedBinomial.real {i}) := by
        ring
    _ = (β / (γ + δ)) * ∑' c : ℕ, h c := by rw [hreal_eq]

/-- When sideward contact tracing is absent ($p = 0$), the effective macro reproduction number
equals the basic reproduction number with diagnosis $R_0^{(\mathrm{diag})}$. -/
@[simp, grind =]
theorem effectiveReprodNumber_zero_tracing (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) :
    effectiveReprodNumber M β γ δ 0 = diagnosisBasicReprodNumber M β γ δ := by
  rw [effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ 0, diagnosisBasicReprodNumber_def,
    M.meanOffspring_def, integral_countable
      (inferInstance : HasFiniteOffspringMean M.mixedBinomial).integrable_natCast]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [expectedAbsorptionSteps_zero_tracing, smul_eq_mul, mul_comm]

/-- Sideward contact tracing never increases the reproduction number: $R_e \le
R_0^{(\mathrm{diag})}$ for all parameters. -/
theorem effectiveReprodNumber_le_diagnosisBasicReprodNumber (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ)
    (p : unitInterval) :
    effectiveReprodNumber M β γ δ p ≤ diagnosisBasicReprodNumber M β γ δ := by
  rw [← effectiveReprodNumber_zero_tracing M hβ hγδ,
    effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ p,
    effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ 0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [M.meanSize_pos])
  refine Summable.tsum_le_tsum (fun i ↦ ?_)
    (summable_expectedAbsorptionSteps_mul_mixedBinomial M γ δ p)
    (summable_expectedAbsorptionSteps_mul_mixedBinomial M γ δ 0)
  rw [expectedAbsorptionSteps_zero_tracing]
  exact mul_le_mul_of_nonneg_right (expectedAbsorptionSteps_le γ δ p i) measureReal_nonneg

/-- Antitonicity of $R_e$ in the contact-tracing probability $p \in [0, 1]$: higher tracing
probability reduces or preserves $R_e$. -/
theorem antitone_effectiveReprodNumber_tracingProb (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) :
    Antitone (fun p : unitInterval ↦ effectiveReprodNumber M β γ δ p) := by
  intro p₁ p₂ hp
  dsimp only
  rw [effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ p₂,
    effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ p₁]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [M.meanSize_pos])
  refine Summable.tsum_le_tsum (fun i ↦ ?_)
    (summable_expectedAbsorptionSteps_mul_mixedBinomial M γ δ p₂)
    (summable_expectedAbsorptionSteps_mul_mixedBinomial M γ δ p₁)
  exact mul_le_mul_of_nonneg_right
    (antitone_expectedAbsorptionSteps_tracingProb γ δ i hp) measureReal_nonneg

/-- Antitonicity of $R_e$ in the diagnosis rate $\delta \ge 0$ when $\gamma > 0$: faster diagnosis
reduces or preserves $R_e$. -/
theorem antitoneOn_effectiveReprodNumber_diagRate (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (p : unitInterval) :
    AntitoneOn (fun δ : ℝ ↦ effectiveReprodNumber M β γ δ p) (Ici 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hδ
  dsimp only
  have hγδ₁ : 0 < γ + δ₁ := by linarith [show (0 : ℝ) ≤ δ₁ from hδ₁]
  have hγδ₂ : 0 < γ + δ₂ := by linarith [show (0 : ℝ) ≤ δ₂ from hδ₂]
  rw [effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ₂ p,
    effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ₁ p]
  have hpre : β * M.meanSize / (γ + δ₂) ≤ β * M.meanSize / (γ + δ₁) :=
    div_le_div_of_nonneg_left (mul_nonneg hβ M.meanSize_pos.le) hγδ₁ (by linarith)
  have hsum_le :
      ∑' i : ℕ, expectedAbsorptionSteps γ δ₂ p i * M.mixedBinomial.real {i} ≤
        ∑' i : ℕ, expectedAbsorptionSteps γ δ₁ p i * M.mixedBinomial.real {i} := by
    refine Summable.tsum_le_tsum (fun i ↦ ?_)
      (summable_expectedAbsorptionSteps_mul_mixedBinomial M γ δ₂ p)
      (summable_expectedAbsorptionSteps_mul_mixedBinomial M γ δ₁ p)
    exact mul_le_mul_of_nonneg_right
      (antitoneOn_expectedAbsorptionSteps_diagRate hγ p i hδ₁ hδ₂ hδ) measureReal_nonneg
  have hsum_nn : 0 ≤ ∑' i : ℕ, expectedAbsorptionSteps γ δ₂ p i * M.mixedBinomial.real {i} :=
    tsum_nonneg fun i ↦ mul_nonneg (expectedAbsorptionSteps_nonneg γ δ₂ p i) measureReal_nonneg
  exact mul_le_mul hpre hsum_le hsum_nn (by positivity [M.meanSize_pos])

end MacroReproduction

/-! ### 2. Tagged sibling-group lifetime births and effective individual reproduction number -/

section IndividualReproduction

/-- Discrete-time jump Markov kernel on $\mathbb{N}$ tracking the active sibling-group size
containing a fixed tagged individual (absorbing at $0$ upon the tagged individual's removal). -/
def taggedSiblingKernel (γ δ : ℝ) (p : unitInterval) : Kernel ℕ ℕ where
  toFun
    | 0 => Measure.dirac 0
    | 1 => Measure.dirac 0
    | m + 2 =>
      let w : ℝ := (recoveryJumpWeight γ δ : ℝ)
      let a₀ : ℝ := 1 / (m + 2 : ℝ) + ((m + 1 : ℝ) / (m + 2 : ℝ)) * (1 - w) * (p : ℝ)
      let arec : ℝ := ((m + 1 : ℝ) / (m + 2 : ℝ)) * w
      let atr : ℝ := ((m + 1 : ℝ) / (m + 2 : ℝ)) * (1 - w) * (1 - (p : ℝ))
      ENNReal.ofReal a₀ • Measure.dirac 0 +
        ENNReal.ofReal arec • Measure.dirac (m + 1) +
        ENNReal.ofReal atr •
          (ProbabilityTheory.binomial m (unitInterval.symm p)).map (· + 1)
  measurable' := measurable_of_countable _

/-- Evaluation of `Papers.arxiv_2407_11622.taggedSiblingKernel` at the absorbing state $0$. -/
@[simp, grind =]
theorem taggedSiblingKernel_zero (γ δ : ℝ) (p : unitInterval) :
    taggedSiblingKernel γ δ p 0 = Measure.dirac 0 := rfl

/-- Evaluation of `Papers.arxiv_2407_11622.taggedSiblingKernel` when the tagged individual has no
remaining
siblings ($i = 1$). -/
@[simp, grind =]
theorem taggedSiblingKernel_one (γ δ : ℝ) (p : unitInterval) :
    taggedSiblingKernel γ δ p 1 = Measure.dirac 0 := rfl

private theorem taggedSiblingKernel_add_two (γ δ : ℝ) (p : unitInterval) (m : ℕ) :
    taggedSiblingKernel γ δ p (m + 2) =
      ENNReal.ofReal
          (1 / (m + 2 : ℝ) +
            ((m + 1 : ℝ) / (m + 2 : ℝ)) * (1 - (recoveryJumpWeight γ δ : ℝ)) * (p : ℝ)) •
          Measure.dirac 0 +
        ENNReal.ofReal (((m + 1 : ℝ) / (m + 2 : ℝ)) * (recoveryJumpWeight γ δ : ℝ)) •
          Measure.dirac (m + 1) +
        ENNReal.ofReal
          (((m + 1 : ℝ) / (m + 2 : ℝ)) *
            (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ))) •
          (ProbabilityTheory.binomial m (unitInterval.symm p)).map (· + 1) := rfl

/-- `Papers.arxiv_2407_11622.taggedSiblingKernel` is a Markov kernel on $\mathbb{N}$. -/
instance instIsMarkovKernelTaggedSiblingKernel (γ δ : ℝ) (p : unitInterval) :
    IsMarkovKernel (taggedSiblingKernel γ δ p) where
  isProbabilityMeasure i := by
    rcases i with _ | _ | m
    · rw [taggedSiblingKernel_zero]; infer_instance
    · rw [taggedSiblingKernel_one]; infer_instance
    · refine ⟨?_⟩
      have : IsProbabilityMeasure
          ((ProbabilityTheory.binomial m (unitInterval.symm p)).map (· + 1)) :=
        (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
      rw [taggedSiblingKernel_add_two]
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      have hw0 : 0 ≤ (recoveryJumpWeight γ δ : ℝ) := (recoveryJumpWeight γ δ).2.1
      have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) :=
        sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      have ha0 : 0 ≤ 1 / (m + 2 : ℝ) +
          ((m + 1 : ℝ) / (m + 2 : ℝ)) * (1 - (recoveryJumpWeight γ δ : ℝ)) * (p : ℝ) := by
        positivity
      have harec : 0 ≤ ((m + 1 : ℝ) / (m + 2 : ℝ)) * (recoveryJumpWeight γ δ : ℝ) := by
        positivity
      have hatr : 0 ≤ ((m + 1 : ℝ) / (m + 2 : ℝ)) *
          (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ)) := by positivity
      rw [← ENNReal.ofReal_add ha0 harec, ← ENNReal.ofReal_add (add_nonneg ha0 harec) hatr]
      have hm_ne : (m + 2 : ℝ) ≠ 0 := by positivity
      have hsum : (1 / (m + 2 : ℝ) +
          ((m + 1 : ℝ) / (m + 2 : ℝ)) * (1 - (recoveryJumpWeight γ δ : ℝ)) * (p : ℝ)) +
          ((m + 1 : ℝ) / (m + 2 : ℝ)) * (recoveryJumpWeight γ δ : ℝ) +
          ((m + 1 : ℝ) / (m + 2 : ℝ)) *
            (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ)) = 1 := by
        field_simp [hm_ne]
        ring
      rw [hsum, ENNReal.ofReal_one]

private lemma taggedSiblingKernel_singleton_of_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (γ δ : ℝ) (p : unitInterval) :
    taggedSiblingKernel γ δ p i {j} = 0 := by
  rcases i with _ | _ | m
  · omega
  · rw [taggedSiblingKernel_one, Measure.dirac_apply' _ (measurableSet_singleton j)]
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  · rw [taggedSiblingKernel_add_two]
    have hj0 : j ≠ 0 := by omega
    have hjm : j ≠ m + 1 := by omega
    have hmap : ((ProbabilityTheory.binomial m (unitInterval.symm p)).map (· + 1)) {j} = 0 := by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton j)]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {r + 1} = {r} := by ext x; simp
      rw [hpre, ← measureReal_eq_zero_iff, binomial_real_singleton,
        Nat.choose_eq_zero_of_lt (by omega : m < r)]
      simp
    simp [hj0, hjm, hmap]

private lemma integrable_taggedSiblingKernel (γ δ : ℝ) (p : unitInterval) (i : ℕ) (f : ℕ → ℝ) :
    Integrable f (taggedSiblingKernel γ δ p i) := by
  rcases i with _ | _ | m
  · rw [taggedSiblingKernel_zero]; exact integrable_dirac (by simp)
  · rw [taggedSiblingKernel_one]; exact integrable_dirac (by simp)
  · have hmap_int : Integrable f
        ((ProbabilityTheory.binomial m (unitInterval.symm p)).map (· + 1)) :=
      (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable).mpr (integrable_binomial _)
    rw [taggedSiblingKernel_add_two]
    exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
      (hmap_int.smul_measure ENNReal.ofReal_ne_top)

private lemma integral_taggedSiblingKernel_add_two (γ δ : ℝ) (p : unitInterval) (m : ℕ)
    (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∫ j : ℕ, f j ∂taggedSiblingKernel γ δ p (m + 2) =
      ((m + 1 : ℝ) / (m + 2 : ℝ)) * (recoveryJumpWeight γ δ : ℝ) * f (m + 1) +
        ((m + 1 : ℝ) / (m + 2 : ℝ)) *
          (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ)) *
          ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℝ) * (1 - (p : ℝ)) ^ r * (p : ℝ) ^ (m - r) * f (r + 1) := by
  have hw0 : 0 ≤ (recoveryJumpWeight γ δ : ℝ) := (recoveryJumpWeight γ δ).2.1
  have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) := sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have ha0 : 0 ≤ 1 / (m + 2 : ℝ) +
      ((m + 1 : ℝ) / (m + 2 : ℝ)) * (1 - (recoveryJumpWeight γ δ : ℝ)) * (p : ℝ) := by
    positivity
  have harec : 0 ≤ ((m + 1 : ℝ) / (m + 2 : ℝ)) * (recoveryJumpWeight γ δ : ℝ) := by positivity
  have hatr : 0 ≤ ((m + 1 : ℝ) / (m + 2 : ℝ)) *
      (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ)) := by positivity
  have hi0 : Integrable f (ENNReal.ofReal
      (1 / (m + 2 : ℝ) +
        ((m + 1 : ℝ) / (m + 2 : ℝ)) * (1 - (recoveryJumpWeight γ δ : ℝ)) * (p : ℝ)) •
      Measure.dirac 0) := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hirec : Integrable f (ENNReal.ofReal
      (((m + 1 : ℝ) / (m + 2 : ℝ)) * (recoveryJumpWeight γ δ : ℝ)) •
      Measure.dirac (m + 1)) := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hmap_int : Integrable f
      ((ProbabilityTheory.binomial m (unitInterval.symm p)).map (· + 1)) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mpr (integrable_binomial _)
  have hitr : Integrable f (ENNReal.ofReal
      (((m + 1 : ℝ) / (m + 2 : ℝ)) *
        (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ))) •
      (ProbabilityTheory.binomial m (unitInterval.symm p)).map (· + 1)) :=
    hmap_int.smul_measure ENNReal.ofReal_ne_top
  rw [taggedSiblingKernel_add_two, integral_add_measure (hi0.add_measure hirec) hitr,
    integral_add_measure hi0 hirec, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, hf0,
    ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal harec, ENNReal.toReal_ofReal hatr,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  have hmap : ∫ j : ℕ, f j ∂(ProbabilityTheory.binomial m (unitInterval.symm p)).map (· + 1) =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ) * (1 - (p : ℝ)) ^ r * (p : ℝ) ^ (m - r) * f (r + 1) := by
    rw [integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      integral_binomial, ← Nat.range_succ_eq_Iic]
    simp only [smul_eq_mul, unitInterval.coe_symm_eq, sub_sub_cancel]
  rw [hmap]

/-- Probability distribution on $\mathbb{N}$ of the lifetime number of birth events generated by a
tagged individual starting in an active sibling group of size $i \in \mathbb{N}$. -/
def taggedBirthLaw (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | k + 1 =>
    birthEventMeasure M β ((k + 1 : ℝ) * (γ + δ)) ∗
      (taggedSiblingKernel γ δ p (k + 1)).bind
        (fun j ↦ if hj : j ≤ k then
          taggedBirthLaw M β γ δ p (Fin.mk j (Nat.lt_succ_of_le hj)).1
        else Measure.dirac 0)
termination_by i => i

/-- Evaluation of `Papers.arxiv_2407_11622.taggedBirthLaw` at the absorbing state $0$. -/
@[simp, grind =]
theorem taggedBirthLaw_zero (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    taggedBirthLaw M β γ δ p 0 = Measure.dirac 0 := by
  rw [taggedBirthLaw]

/-- One-step decomposition of `Papers.arxiv_2407_11622.taggedBirthLaw` at active sibling-group
size $k + 1$. -/
theorem taggedBirthLaw_succ (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) (k : ℕ) :
    taggedBirthLaw M β γ δ p (k + 1) =
      birthEventMeasure M β ((k + 1 : ℝ) * (γ + δ)) ∗
        (taggedSiblingKernel γ δ p (k + 1)).bind (taggedBirthLaw M β γ δ p) := by
  rw [taggedBirthLaw]
  congr 1
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton n) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (measurableSet_singleton n) Measurable.of_discrete.aemeasurable]
  refine lintegral_congr_ae ?_
  change ∀ᵐ j ∂taggedSiblingKernel γ δ p (k + 1),
    (if _ : j ≤ k then taggedBirthLaw M β γ δ p j else Measure.dirac 0) {n} =
      (taggedBirthLaw M β γ δ p j) {n}
  rw [ae_iff_of_countable]
  intro j hj
  by_cases hjk : j ≤ k
  · simp [hjk]
  · exfalso
    exact hj (taggedSiblingKernel_singleton_of_le (by omega) (by omega) γ δ p)

private lemma hasFiniteOffspringMean_conv (μ ν : Measure ℕ)
    [hμ : HasFiniteOffspringMean μ] [hν : HasFiniteOffspringMean ν] :
    HasFiniteOffspringMean (μ ∗ ν) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    rw [integrable_conv_iff Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · have hadd : (fun y : ℕ ↦ ((x + y : ℕ) : ℝ)) = fun y : ℕ ↦ (x : ℝ) + (y : ℝ) := by
        funext y; push_cast; ring
      rw [hadd]
      exact (integrable_const (x : ℝ)).add hν.integrable_natCast
    · have hnorm : (fun x : ℕ ↦ ∫ y : ℕ, ‖((x + y : ℕ) : ℝ)‖ ∂ν) =
          fun x : ℕ ↦ (x : ℝ) + offspringMean ν := by
        funext x
        have hadd : (fun y : ℕ ↦ ‖((x + y : ℕ) : ℝ)‖) = fun y : ℕ ↦ (x : ℝ) + (y : ℝ) := by
          funext y
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          push_cast
          ring
        rw [hadd, integral_add (integrable_const (x : ℝ)) hν.integrable_natCast,
          integral_const, probReal_univ, one_smul, ← offspringMean_def]
      rw [hnorm]
      exact hμ.integrable_natCast.add (integrable_const _)

private lemma offspringMean_conv (μ ν : Measure ℕ)
    [hμ : HasFiniteOffspringMean μ] [hν : HasFiniteOffspringMean ν] :
    ProbabilityTheory.offspringMean (μ ∗ ν) =
      ProbabilityTheory.offspringMean μ + ProbabilityTheory.offspringMean ν := by
  have hint := (hasFiniteOffspringMean_conv μ ν).integrable_natCast
  rw [offspringMean_def, integral_conv hint]
  have hinner : (fun x : ℕ ↦ ∫ y : ℕ, ((x + y : ℕ) : ℝ) ∂ν) =
      fun x : ℕ ↦ (x : ℝ) + offspringMean ν := by
    funext x
    have hadd : (fun y : ℕ ↦ ((x + y : ℕ) : ℝ)) = fun y : ℕ ↦ (x : ℝ) + (y : ℝ) := by
      funext y; push_cast; ring
    rw [hadd, integral_add (integrable_const (x : ℝ)) hν.integrable_natCast,
      integral_const, probReal_univ, one_smul, ← offspringMean_def]
  rw [hinner, integral_add hμ.integrable_natCast (integrable_const _),
    integral_const, probReal_univ, one_smul, ← offspringMean_def]

private lemma hasFiniteOffspringMean_taggedSiblingKernel_bind (γ δ : ℝ) (p : unitInterval) (k : ℕ)
    (G : ℕ → Measure ℕ) (hG : ∀ j ≤ k, HasFiniteOffspringMean (G j)) :
    HasFiniteOffspringMean ((taggedSiblingKernel γ δ p (k + 1)).bind G) := by
  let F : ℕ → Measure ℕ := fun j ↦ if j ≤ k then G j else Measure.dirac 0
  have hF_fin : ∀ j : ℕ, HasFiniteOffspringMean (F j) := fun j ↦ by
    by_cases hjk : j ≤ k
    · simp only [F, hjk, ↓reduceIte]
      exact hG j hjk
    · simp only [F, hjk, ↓reduceIte]
      infer_instance
  have hbind_eq : (taggedSiblingKernel γ δ p (k + 1)).bind G =
      (taggedSiblingKernel γ δ p (k + 1)).bind F := by
    refine Measure.ext_of_singleton fun n ↦ ?_
    rw [Measure.bind_apply (measurableSet_singleton n) Measurable.of_discrete.aemeasurable,
      Measure.bind_apply (measurableSet_singleton n) Measurable.of_discrete.aemeasurable]
    refine lintegral_congr_ae ?_
    change ∀ᵐ j ∂taggedSiblingKernel γ δ p (k + 1), (G j) {n} = (F j) {n}
    rw [ae_iff_of_countable]
    intro j hj
    by_cases hjk : j ≤ k
    · simp [F, hjk]
    · exfalso
      exact hj (taggedSiblingKernel_singleton_of_le (by omega) (by omega) γ δ p)
  rw [hbind_eq]
  refine ⟨isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun j ↦ (hF_fin j).toIsProbabilityMeasure), ?_⟩
  rw [Measure.integrable_bind_iff Measurable.of_discrete
    Measurable.of_discrete.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun j ↦ (hF_fin j).integrable_natCast, ?_⟩
  exact integrable_taggedSiblingKernel γ δ p (k + 1) _

/-- For every active sibling-group size $i \in \mathbb{N}$,
`Papers.arxiv_2407_11622.taggedBirthLaw` is a finite-mean probability distribution on
$\mathbb{N}$. -/
instance instHasFiniteOffspringMeanTaggedBirthLaw (M : MixingGroup) (β γ δ : ℝ)
    (p : unitInterval) (i : ℕ) :
    HasFiniteOffspringMean (taggedBirthLaw M β γ δ p i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | k
    · rw [taggedBirthLaw_zero]; infer_instance
    · rw [taggedBirthLaw_succ]
      have hbind : HasFiniteOffspringMean
          ((taggedSiblingKernel γ δ p (k + 1)).bind (taggedBirthLaw M β γ δ p)) :=
        hasFiniteOffspringMean_taggedSiblingKernel_bind γ δ p k _
          (fun j hjk ↦ ih j (Nat.lt_succ_of_le hjk))
      exact hasFiniteOffspringMean_conv _ _

private lemma offspringMean_taggedBirthLaw_succ (M : MixingGroup) {β γ δ : ℝ} (hβ : 0 ≤ β)
    (hγδ : 0 < γ + δ) (p : unitInterval) (k : ℕ) :
    ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p (k + 1)) =
      β * M.meanSize / ((k + 1 : ℝ) * (γ + δ)) +
        ∫ j : ℕ, ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p j)
          ∂taggedSiblingKernel γ δ p (k + 1) := by
  have hk_pos : 0 < (k + 1 : ℝ) * (γ + δ) := by positivity
  have hbind : HasFiniteOffspringMean
      ((taggedSiblingKernel γ δ p (k + 1)).bind (taggedBirthLaw M β γ δ p)) :=
    hasFiniteOffspringMean_taggedSiblingKernel_bind γ δ p k _ (fun _ _ ↦ inferInstance)
  rw [taggedBirthLaw_succ, offspringMean_conv, offspringMean_def,
    integral_birthEventMeasure hβ hk_pos]
  congr 1
  rw [offspringMean_def, Measure.integral_bind Measurable.of_discrete.aemeasurable
    hbind.integrable_natCast]
  rfl

/-- Exact sibling-group identity $i\,\mathbb{E}[G_{CT} \mid \tilde{Y}_0 = i] =
\frac{\beta \mu_C}{\gamma + \delta} m_{i0} = \mathbb{E}[H \mid Y_0 = i]$ for every initial
sibling-group size $i \in \mathbb{N}$. -/
theorem mul_offspringMean_taggedBirthLaw_eq (M : MixingGroup) {β γ δ : ℝ} (hβ : 0 ≤ β)
    (hγδ : 0 < γ + δ) (p : unitInterval) (i : ℕ) :
    (i : ℝ) * ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p i) =
      (β * M.meanSize / (γ + δ)) * expectedAbsorptionSteps γ δ p i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | m
    · simp
    · rw [Nat.cast_one, one_mul, offspringMean_taggedBirthLaw_succ M hβ hγδ p 0,
        taggedSiblingKernel_one, integral_dirac]
      have h0 : ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p 0) = 0 := by simp
      have hm1 : expectedAbsorptionSteps γ δ p 1 = 1 := by
        rw [expectedAbsorptionSteps_recurrence γ δ p (by omega)]
        simp
      rw [h0, hm1]
      ring
    · have hm2_ne : (m + 2 : ℝ) ≠ 0 := by positivity
      have h0 : ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p 0) = 0 := by simp
      rw [offspringMean_taggedBirthLaw_succ M hβ hγδ p (m + 1),
        integral_taggedSiblingKernel_add_two γ δ p m _ h0]
      have hbin_sum :
          (m + 2 : ℝ) * (((m + 1 : ℝ) / (m + 2 : ℝ)) *
            (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ)) *
            ∑ r ∈ Finset.range (m + 1),
              (m.choose r : ℝ) * (1 - (p : ℝ)) ^ r * (p : ℝ) ^ (m - r) *
                ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p (r + 1))) =
            (1 - (recoveryJumpWeight γ δ : ℝ)) *
              ∑ r ∈ Finset.range (m + 1),
                ((m + 1).choose (r + 1) : ℝ) * (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - r) *
                  ((β * M.meanSize / (γ + δ)) * expectedAbsorptionSteps γ δ p (r + 1)) := by
        have hdiv : (m + 2 : ℝ) * ((m + 1 : ℝ) / (m + 2 : ℝ)) = (m + 1 : ℝ) := by
          field_simp [hm2_ne]
        have hfac : (m + 2 : ℝ) * (((m + 1 : ℝ) / (m + 2 : ℝ)) *
            (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ)) *
            ∑ r ∈ Finset.range (m + 1),
              (m.choose r : ℝ) * (1 - (p : ℝ)) ^ r * (p : ℝ) ^ (m - r) *
                ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p (r + 1))) =
            (1 - (recoveryJumpWeight γ δ : ℝ)) *
              ∑ r ∈ Finset.range (m + 1),
                (((m + 1) * m.choose r : ℕ) : ℝ) * (1 - (p : ℝ)) ^ (r + 1) *
                  (p : ℝ) ^ (m - r) *
                  ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p (r + 1)) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hdiv, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          push_cast
          ring
        rw [hfac]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrm : r < m + 1 := Finset.mem_range.mp hr
        have hih := ih (r + 1) (by omega)
        have hch : (m + 1) * m.choose r = (m + 1).choose (r + 1) * (r + 1) :=
          Nat.add_one_mul_choose_eq m r
        rw [hch]
        push_cast
        have hmul_eq :
            ((m + 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1) * (1 - (p : ℝ)) ^ (r + 1) *
              (p : ℝ) ^ (m - r) *
              ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p (r + 1)) =
            ((m + 1).choose (r + 1) : ℝ) * (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - r) *
              (((r + 1 : ℕ) : ℝ) *
                ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p (r + 1))) := by
          push_cast
          ring
        rw [hmul_eq, hih]
      have hsplit :
          (∑ r ∈ Finset.range (m + 1),
            ((m + 1).choose (r + 1) : ℝ) * (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - r) *
              ((β * M.meanSize / (γ + δ)) * expectedAbsorptionSteps γ δ p (r + 1))) =
            (∑ r ∈ Finset.range m,
              ((m + 1).choose (r + 1) : ℝ) * (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - r) *
                ((β * M.meanSize / (γ + δ)) * expectedAbsorptionSteps γ δ p (r + 1))) +
              (1 - (p : ℝ)) ^ (m + 1) *
                ((β * M.meanSize / (γ + δ)) * expectedAbsorptionSteps γ δ p (m + 1)) := by
        rw [Finset.sum_range_succ]
        simp
      have hkernel_top :
          (siblingKernel γ δ p (m + 2)).real {m + 1} =
            (recoveryJumpWeight γ δ : ℝ) +
              (1 - (recoveryJumpWeight γ δ : ℝ)) * (1 - (p : ℝ)) ^ (m + 1) := by
        have hind : (siblingKernel γ δ p (m + 2)).real {m + 1} =
            ∫ j : ℕ, Set.indicator {m + 1} 1 j ∂siblingKernel γ δ p (m + 2) :=
          (integral_indicator_one (measurableSet_singleton (m + 1))).symm
        rw [hind, integral_siblingKernel_succ]
        have hbin :
            ∫ j : ℕ, Set.indicator {m + 1} 1 j
                ∂ProbabilityTheory.binomial (m + 1) (unitInterval.symm p) =
              (ProbabilityTheory.binomial (m + 1) (unitInterval.symm p)).real {m + 1} :=
          integral_indicator_one (measurableSet_singleton (m + 1))
        rw [hbin, binomial_real_self]
        simp
      have hkernel_lt : ∀ r ∈ Finset.range m,
          (siblingKernel γ δ p (m + 2)).real {r + 1} =
            (1 - (recoveryJumpWeight γ δ : ℝ)) * ((m + 1).choose (r + 1) : ℝ) *
              (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - r) := by
        intro r hr
        have hrm : r < m := Finset.mem_range.mp hr
        have hind : (siblingKernel γ δ p (m + 2)).real {r + 1} =
            ∫ j : ℕ, Set.indicator {r + 1} 1 j ∂siblingKernel γ δ p (m + 2) :=
          (integral_indicator_one (measurableSet_singleton (r + 1))).symm
        rw [hind, integral_siblingKernel_succ]
        have hbin :
            ∫ j : ℕ, Set.indicator {r + 1} 1 j
                ∂ProbabilityTheory.binomial (m + 1) (unitInterval.symm p) =
              (ProbabilityTheory.binomial (m + 1) (unitInterval.symm p)).real {r + 1} :=
          integral_indicator_one (measurableSet_singleton (r + 1))
        have hne : m + 1 ≠ r + 1 := by omega
        have hsub : m + 1 - (r + 1) = m - r := by omega
        rw [hbin, binomial_real_singleton, hsub]
        simp only [indicator_singleton, Pi.single_apply, hne, ↓reduceIte, mul_zero, zero_add,
          unitInterval.coe_symm_eq, sub_sub_cancel]
        ring
      have hrec : expectedAbsorptionSteps γ δ p (m + 2) =
          1 + ((siblingKernel γ δ p (m + 2)).real {m + 1} * expectedAbsorptionSteps γ δ p (m + 1) +
            ∑ r ∈ Finset.range m,
              (siblingKernel γ δ p (m + 2)).real {r + 1} *
                expectedAbsorptionSteps γ δ p (r + 1)) := by
        rw [expectedAbsorptionSteps_recurrence γ δ p (by omega : 1 ≤ m + 2)]
        congr 1
        have hico : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
          ext j
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hico, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun r hr ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_Ico] at hj
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_Ico] at hj₁ hj₂
          omega
        · rw [Finset.mem_range] at hr
          exact ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
        · rw [Finset.mem_Ico] at hj
          have hj1 : j - 1 + 1 = j := by omega
          rw [hj1]
      have hih_top := ih (m + 1) (by omega)
      have hdiv : (m + 2 : ℝ) * ((m + 1 : ℝ) / (m + 2 : ℝ)) = (m + 1 : ℝ) := by
        field_simp [hm2_ne]
      have hcast_m2 : ((m + 1 + 1 : ℕ) : ℝ) = (m + 2 : ℝ) := by push_cast; ring
      have hcast_m1 : ((m + 1 : ℕ) : ℝ) + 1 = (m + 2 : ℝ) := by push_cast; ring
      rw [mul_add, hcast_m2, hcast_m1]
      rw [show (m + 2 : ℝ) * (β * M.meanSize / ((m + 2 : ℝ) * (γ + δ))) =
          β * M.meanSize / (γ + δ) by field_simp [hm2_ne]]
      rw [mul_add, ← mul_assoc ((m + 2 : ℝ)), ← mul_assoc ((m + 2 : ℝ)), hdiv,
        mul_assoc (m + 1 : ℝ), mul_left_comm (m + 1 : ℝ) (recoveryJumpWeight γ δ : ℝ),
        ← Nat.cast_succ m, hih_top, Nat.cast_succ m, hbin_sum, hsplit, hrec]
      simp_rw [hkernel_top]
      have hsum_congr :
          ∑ r ∈ Finset.range m,
            (siblingKernel γ δ p (m + 2)).real {r + 1} *
              expectedAbsorptionSteps γ δ p (r + 1) =
          ∑ r ∈ Finset.range m,
            (1 - (recoveryJumpWeight γ δ : ℝ)) * ((m + 1).choose (r + 1) : ℝ) *
              (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - r) *
              expectedAbsorptionSteps γ δ p (r + 1) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hkernel_lt r hr]
      rw [hsum_congr]
      have hfactor :
          (1 - (recoveryJumpWeight γ δ : ℝ)) *
            ∑ r ∈ Finset.range m,
              ((m + 1).choose (r + 1) : ℝ) * (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - r) *
                ((β * M.meanSize / (γ + δ)) * expectedAbsorptionSteps γ δ p (r + 1)) =
            (β * M.meanSize / (γ + δ)) *
              ∑ r ∈ Finset.range m,
                (1 - (recoveryJumpWeight γ δ : ℝ)) * ((m + 1).choose (r + 1) : ℝ) *
                  (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - r) *
                  expectedAbsorptionSteps γ δ p (r + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [mul_add (1 - (recoveryJumpWeight γ δ : ℝ)), hfactor]
      ring

/-- Upper bound $\mathbb{E}[G_{CT} \mid \tilde{Y}_0 = i] \le \frac{\beta \mu_C}{\gamma + \delta}$ on
the conditional expected lifetime birth events of a tagged individual. -/
theorem offspringMean_taggedBirthLaw_le (M : MixingGroup) {β γ δ : ℝ} (hβ : 0 ≤ β)
    (hγδ : 0 < γ + δ) (p : unitInterval) (i : ℕ) :
    ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p i) ≤
      β * M.meanSize / (γ + δ) := by
  rcases i with _ | k
  · simp only [taggedBirthLaw_zero, offspringMean_dirac, CharP.cast_eq_zero]
    exact div_nonneg (mul_nonneg hβ M.meanSize_pos.le) hγδ.le
  · have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hmul := mul_offspringMean_taggedBirthLaw_eq M hβ hγδ p (k + 1)
    have hle : (β * M.meanSize / (γ + δ)) * expectedAbsorptionSteps γ δ p (k + 1) ≤
        (β * M.meanSize / (γ + δ)) * ((k + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (expectedAbsorptionSteps_le γ δ p (k + 1))
        (div_nonneg (mul_nonneg hβ M.meanSize_pos.le) hγδ.le)
    nlinarith

/-- Probability distribution on $\mathbb{N}$ of the lifetime number of birth events $G_{CT}$
generated by a typical individual in the sibling-dependent process $\mathcal{B}_{CT}$, obtained
by mixing `Papers.arxiv_2407_11622.taggedBirthLaw` over the count size-biased initial
sibling-group size
$\tilde{Y}_0$. -/
def typicalIndividualBirthLaw (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : Measure ℕ :=
  (ProbabilityTheory.natSizeBias M.mixedBinomial).bind (taggedBirthLaw M β γ δ p)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.typicalIndividualBirthLaw`. -/
theorem typicalIndividualBirthLaw_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    typicalIndividualBirthLaw M β γ δ p =
      (ProbabilityTheory.natSizeBias M.mixedBinomial).bind (taggedBirthLaw M β γ δ p) := rfl

private lemma lintegral_mixedBinomial_eq_ofReal (M : MixingGroup)
    [hM : HasFiniteOffspringMean M.mixedBinomial] :
    (∫⁻ i : ℕ, (i : ℝ≥0∞) ∂M.mixedBinomial) = ENNReal.ofReal M.meanOffspring := by
  have hfun : (fun i : ℕ ↦ (i : ℝ≥0∞)) = fun i : ℕ ↦ ENNReal.ofReal (i : ℝ) := by
    funext i; simp
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hM.integrable_natCast
    (ae_of_all _ fun i ↦ Nat.cast_nonneg i), M.meanOffspring_def]

/-- When `0 < M.meanOffspring`, `Papers.arxiv_2407_11622.typicalIndividualBirthLaw` is a
finite-mean probability measure on $\mathbb{N}$. -/
theorem hasFiniteOffspringMean_typicalIndividualBirthLaw (M : MixingGroup)
    [hM : HasFiniteOffspringMean M.mixedBinomial] (hmean : 0 < M.meanOffspring)
    {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    HasFiniteOffspringMean (typicalIndividualBirthLaw M β γ δ p) := by
  have hprob_sb : IsProbabilityMeasure (ProbabilityTheory.natSizeBias M.mixedBinomial) := by
    refine isProbabilityMeasure_natSizeBias ?_ ?_
    · rw [lintegral_mixedBinomial_eq_ofReal M, ENNReal.ofReal_pos]
      exact hmean
    · rw [lintegral_mixedBinomial_eq_ofReal M]
      exact ENNReal.ofReal_ne_top
  refine ⟨isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance), ?_⟩
  rw [typicalIndividualBirthLaw_def, Measure.integrable_bind_iff Measurable.of_discrete
    Measurable.of_discrete.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun i ↦
    (instHasFiniteOffspringMeanTaggedBirthLaw M β γ δ p i).integrable_natCast, ?_⟩
  refine (integrable_const (β * M.meanSize / (γ + δ))).mono'
    Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun i ↦ ?_)
  have hcongr : (fun k : ℕ ↦ ‖(k : ℝ)‖) = fun k : ℕ ↦ (k : ℝ) := by
    funext k
    exact Real.norm_of_nonneg (Nat.cast_nonneg k)
  rw [hcongr, ← offspringMean_def, Real.norm_of_nonneg (offspringMean_nonneg _)]
  exact offspringMean_taggedBirthLaw_le M hβ hγδ p i

/-- Expected number of lifetime birth events
$\mathbb{E}[G_{CT}] = \frac{R_e}{\mathbb{E}[\tilde{Z}]}$ of a typical individual in
$\mathcal{B}_{CT}$ when $\mathbb{E}[\tilde{Z}] > 0$. -/
theorem offspringMean_typicalIndividualBirthLaw (M : MixingGroup)
    [hM : HasFiniteOffspringMean M.mixedBinomial] (hmean : 0 < M.meanOffspring)
    {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    ProbabilityTheory.offspringMean (typicalIndividualBirthLaw M β γ δ p) =
      effectiveReprodNumber M β γ δ p / M.meanOffspring := by
  have hfin := hasFiniteOffspringMean_typicalIndividualBirthLaw M hmean hβ hγδ p
  rw [offspringMean_def, typicalIndividualBirthLaw_def,
    Measure.integral_bind Measurable.of_discrete.aemeasurable hfin.integrable_natCast]
  simp_rw [← offspringMean_def]
  rw [integral_natSizeBias_of_integrable hM.integrable_natCast, ← M.meanOffspring_def]
  have hcongr : (fun i : ℕ ↦
      (i : ℝ) * ProbabilityTheory.offspringMean (taggedBirthLaw M β γ δ p i)) =
      fun i : ℕ ↦ (β * M.meanSize / (γ + δ)) * expectedAbsorptionSteps γ δ p i :=
    funext fun i ↦ mul_offspringMean_taggedBirthLaw_eq M hβ hγδ p i
  rw [hcongr, integral_const_mul, ← offspringMean_absorptionTimeLaw_eq_integral,
    ← effectiveReprodNumber_eq_mul_offspringMean M hβ hγδ p]
  ring

/-- Offspring distribution $\sum_{j=1}^{G_{CT}} \tilde{Z}_j$ of a typical individual in the
sibling-dependent process $\mathcal{B}_{CT}$. -/
def individualOffspringLaw (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : Measure ℕ :=
  ProbabilityTheory.compoundRandomSumMeasure
    (typicalIndividualBirthLaw M β γ δ p) M.mixedBinomial

/-- Definitional unfolding of `Papers.arxiv_2407_11622.individualOffspringLaw`. -/
theorem individualOffspringLaw_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    individualOffspringLaw M β γ δ p =
      ProbabilityTheory.compoundRandomSumMeasure
        (typicalIndividualBirthLaw M β γ δ p) M.mixedBinomial := rfl

/-- Effective individual reproduction number $R_e^{(\mathrm{ind})} =
\mathbb{E}\left[\sum_{j=1}^{G_{CT}} \tilde{Z}_j\right]$ of the sibling-dependent process
$\mathcal{B}_{CT}$. -/
def individualReprodNumber (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : ℝ :=
  ProbabilityTheory.offspringMean (individualOffspringLaw M β γ δ p)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.individualReprodNumber`. -/
theorem individualReprodNumber_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    individualReprodNumber M β γ δ p =
      ProbabilityTheory.offspringMean (individualOffspringLaw M β γ δ p) := rfl

/-- Wald factorization $R_e^{(\mathrm{ind})} = \mathbb{E}[G_{CT}]\,\mathbb{E}[\tilde{Z}]$. -/
theorem individualReprodNumber_eq_mul (M : MixingGroup)
    [hM : HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β)
    (hγδ : 0 < γ + δ) (p : unitInterval) :
    individualReprodNumber M β γ δ p =
      ProbabilityTheory.offspringMean (typicalIndividualBirthLaw M β γ δ p) * M.meanOffspring := by
  rcases eq_or_lt_of_le M.meanOffspring_nonneg with hzero | hpos
  · have hsb0 : ProbabilityTheory.natSizeBias M.mixedBinomial = 0 := by
      refine Measure.weighted_eq_zero_of_lintegral_eq_zero ?_
      have hlint : (∫⁻ i : ℕ, (i : ℝ≥0∞) ∂M.mixedBinomial) = 0 := by
        rw [lintegral_mixedBinomial_eq_ofReal M, ← hzero, ENNReal.ofReal_zero]
      exact hlint
    rw [individualReprodNumber_def, individualOffspringLaw_def, typicalIndividualBirthLaw_def,
      hsb0]
    simp [← hzero]
  · have : HasFiniteOffspringMean (typicalIndividualBirthLaw M β γ δ p) :=
      hasFiniteOffspringMean_typicalIndividualBirthLaw M hpos hβ hγδ p
    rw [individualReprodNumber_def, individualOffspringLaw_def,
      offspringMean_compoundRandomSumMeasure, offspringMean_def M.mixedBinomial,
      ← M.meanOffspring_def]

/-- Exact equality $R_e^{(\mathrm{ind})} = R_e$ between the effective individual reproduction
number of $\mathcal{B}_{CT}$ and the effective macro reproduction number of $\mathcal{M}$. -/
theorem individualReprodNumber_eq_effectiveReprodNumber (M : MixingGroup)
    [hM : HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β)
    (hγδ : 0 < γ + δ) (p : unitInterval) :
    individualReprodNumber M β γ δ p = effectiveReprodNumber M β γ δ p := by
  rcases eq_or_lt_of_le M.meanOffspring_nonneg with hzero | hpos
  · have hsb0 : ProbabilityTheory.natSizeBias M.mixedBinomial = 0 := by
      refine Measure.weighted_eq_zero_of_lintegral_eq_zero ?_
      have hlint : (∫⁻ i : ℕ, (i : ℝ≥0∞) ∂M.mixedBinomial) = 0 := by
        rw [lintegral_mixedBinomial_eq_ofReal M, ← hzero, ENNReal.ofReal_zero]
      exact hlint
    have hind0 : individualReprodNumber M β γ δ p = 0 := by
      rw [individualReprodNumber_def, individualOffspringLaw_def, typicalIndividualBirthLaw_def,
        hsb0]
      simp
    have hae : ∀ᵐ i : ℕ ∂M.mixedBinomial, (i : ℝ) = 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun i ↦ Nat.cast_nonneg i)
        hM.integrable_natCast).mp ?_
      rw [← M.meanOffspring_def, ← hzero]
    have hre0 : effectiveReprodNumber M β γ δ p = 0 := by
      rw [effectiveReprodNumber_eq_mul_offspringMean M hβ hγδ p,
        offspringMean_absorptionTimeLaw_eq_integral]
      have hint_eq : ∫ i : ℕ, expectedAbsorptionSteps γ δ p i ∂M.mixedBinomial =
          ∫ _ : ℕ, (0 : ℝ) ∂M.mixedBinomial := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with i hi
        have hi0 : i = 0 := Nat.cast_eq_zero.mp hi
        subst hi0
        simp
      rw [hint_eq, integral_zero, mul_zero]
    rw [hind0, hre0]
  · rw [individualReprodNumber_eq_mul M hβ hγδ p,
      offspringMean_typicalIndividualBirthLaw M hpos hβ hγδ p,
      div_mul_cancel₀ _ hpos.ne']

end IndividualReproduction

end Papers.arxiv_2407_11622
