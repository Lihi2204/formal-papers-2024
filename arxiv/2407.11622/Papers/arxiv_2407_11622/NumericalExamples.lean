module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongni Zhang and Martina Favero, "Sideward contact tracing in an epidemic model with mixing
groups", arXiv:2407.11622 (v1), https://arxiv.org/abs/2407.11622v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_11622.Extinction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Parametric Mixing-Group Families, Fair-Comparison Rules, and Reproduction Reduction

This module formalizes the parametric analyses and remarks from Sections 2.2 and 6 of
`arXiv:2407.11622v1`:

1. **Pairwise-event invariance ($C \equiv 2$)**: when all mixing events have size $2$, sideward
   contact tracing has no effect ($R_e = R_0^{(\mathrm{diag})}$ for every $p \in [0, 1]$).
2. **Inverse-size infection probability $\pi_c = 2/c$**: exact simplification
   $R_0^{(\mathrm{diag})} = \frac{2\beta(\mu_C - 1)}{\gamma + \delta}$ and
   $R_0 = \frac{2\beta(\mu_C - 1)}{\gamma}$.
3. **Three parametric mixing-group distributions**: fixed event size $C \equiv c_0$ ($c_0 \ge 2$),
   shifted geometric $C \sim \mathrm{Geo}(\alpha)$ on $\{c \ge 2\}$ with mean $1 + \alpha^{-1}$,
   and shifted logarithmic $C \sim \mathrm{Log}(\alpha)$ on $\{c \ge 2\}$ with mean
   $\frac{(1 - \alpha)^2}{(-\log\alpha - (1 - \alpha))\alpha}$, together with finite second
   moments, `HasFiniteOffspringMean` instances, and concrete baseline checks.
4. **Fair-comparison probability (Remark 6.1) and fixed-size invariance (Remark 6.2)**:
   $\pi = \frac{2(\mu_C - 1)}{\mathbb{E}[C(C - 1)]}$ equates $\mathbb{E}[\tilde{Z}]$ between
   constant $\pi_c \equiv \pi$ and $\pi_c = 2/c$, evaluating to $\frac{1}{\mu_C - 1}$,
   $\frac{2(\mu_C - 1)\alpha}{\mu_C}$, and $\frac{2}{\mu_C}$ in the geometric, logarithmic, and
   fixed-size families; for fixed size $C \equiv c_0$, $R_e$ coincides under $\pi_c = 2/c$ and
   $\pi_c \equiv 2/c_0$.
5. **Relative reproduction reduction $r = (R_0^{(\mathrm{diag})} - R_e) / R_0^{(\mathrm{diag})}$**:
   independence of $\beta > 0$, bounds $r \in [0, 1]$, vanishing at $p = 0$, and monotonicity in
   $p$.

## Main declarations

- `Papers.arxiv_2407_11622.expectedAbsorptionSteps_one`,
  `Papers.arxiv_2407_11622.effectiveReprodNumber_of_eventSize_dirac_two`: $C \equiv 2$ invariance.
- `Papers.arxiv_2407_11622.inverseSizeInfectProb`,
  `Papers.arxiv_2407_11622.meanOffspring_inverseSize`,
  `Papers.arxiv_2407_11622.diagnosisBasicReprodNumber_inverseSize`,
  `Papers.arxiv_2407_11622.basicReprodNumber_inverseSize`: $\pi_c = 2/c$ formulas.
- `Papers.arxiv_2407_11622.fixedMixingGroup`,
  `Papers.arxiv_2407_11622.geometricMixingGroup`,
  `Papers.arxiv_2407_11622.logarithmicProb`,
  `Papers.arxiv_2407_11622.logarithmicMixingGroup`: concrete `MixingGroup` instances.
- `Papers.arxiv_2407_11622.fairComparisonProb`,
  `Papers.arxiv_2407_11622.fairComparisonProb_mem_Icc`,
  `Papers.arxiv_2407_11622.meanOffspring_const_fairComparisonProb`,
  `Papers.arxiv_2407_11622.fairComparisonProb_geometricMixingGroup`,
  `Papers.arxiv_2407_11622.fairComparisonProb_logarithmicMixingGroup`,
  `Papers.arxiv_2407_11622.fairComparisonProb_fixedMixingGroup`: Remark 6.1.
- `Papers.arxiv_2407_11622.effectiveReprodNumber_fixedMixingGroup_inverseSize`:
  Remark 6.2.
- `Papers.arxiv_2407_11622.relativeReduction`,
  `Papers.arxiv_2407_11622.relativeReduction_eq_one_sub_div`,
  `Papers.arxiv_2407_11622.relativeReduction_mem_Icc`,
  `Papers.arxiv_2407_11622.relativeReduction_zero_tracing`,
  `Papers.arxiv_2407_11622.monotone_relativeReduction_tracingProb`,
  `Papers.arxiv_2407_11622.antitoneOn_effectiveReprodNumber_diagFraction`,
  `Papers.arxiv_2407_11622.sectionSix_geometric_baseline_R0`,
  `Papers.arxiv_2407_11622.sectionSix_diagnosis_baseline_R0`: relative reduction $r$,
  diagnosis-fraction antitonicity, and Section 6 baseline checks.

## Source correspondence

- `main.tex` (`arXiv:2407.11622v1`):
  - Section `\label{sec:model_ct}`: `effectiveReprodNumber_of_eventSize_dirac_two` ($C \equiv 2$).
  - Section `\label{sec:numerical}`:
    - `diagnosisBasicReprodNumber_inverseSize`: $R_0 = \frac{2\beta(\mu_C - 1)}{\gamma + \delta}$.
    - `logarithmicMixingGroup`, `geometricMixingGroup`, `fixedMixingGroup`: items (i)–(iii).
    - `fairComparisonProb`, `meanOffspring_const_fairComparisonProb`,
      `fairComparisonProb_geometricMixingGroup`, `fairComparisonProb_logarithmicMixingGroup`,
      `fairComparisonProb_fixedMixingGroup`: Remark `\label{rem:choice_pi}`.
    - `effectiveReprodNumber_fixedMixingGroup_inverseSize`: Remark `\label{rem:R_fix_size}`.
    - `relativeReduction`, `relativeReduction_eq_one_sub_div`: relative reduction $r$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2407_11622

/-! ### 1. Pairwise-event invariance and inverse-size infection probability -/

section PairwiseAndInverseSize

/-- Exact conditional expected absorption steps $m_{10} = 1$ from a singleton sibling group. -/
@[simp, grind =]
theorem expectedAbsorptionSteps_one (γ δ : ℝ) (p : unitInterval) :
    expectedAbsorptionSteps γ δ p 1 = 1 := by
  rw [expectedAbsorptionSteps_recurrence γ δ p le_rfl]
  simp

/-- When all mixing events involve exactly two individuals ($C \equiv 2$), initial sibling
groups have size at most $1$ ($m_{00} = 0$, $m_{10} = 1$), so sideward contact tracing has no
effect: $R_e = R_0^{(\mathrm{diag})}$ for every tracing probability $p \in [0, 1]$. -/
theorem effectiveReprodNumber_of_eventSize_dirac_two (M : MixingGroup)
    (hC : M.eventSize = Measure.dirac 2) {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ)
    (p : unitInterval) :
    effectiveReprodNumber M β γ δ p = diagnosisBasicReprodNumber M β γ δ := by
  have h2 : Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) M.eventSize := by
    rw [hC]
    exact integrable_dirac (by simp)
  have hfin : HasFiniteOffspringMean M.mixedBinomial :=
    M.hasFiniteOffspringMean_mixedBinomial_of_integrable_sq h2
  have hzero_of_two_le : ∀ i : ℕ, 2 ≤ i → M.mixedBinomial.real {i} = 0 := by
    intro i hi
    rw [M.mixedBinomial_real_singleton i]
    have hterm : ∀ c : ℕ, (c : ℝ) * M.eventSize.real {c} *
        (((c - 1).choose i : ℝ) * (M.infectProb c : ℝ) ^ i *
          (1 - (M.infectProb c : ℝ)) ^ (c - 1 - i)) = 0 := by
      intro c
      by_cases hc2 : c = 2
      · subst hc2
        have hch : (2 - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
      · have hreal : M.eventSize.real {c} = 0 := by
          rw [hC, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton c)]
          simp [hc2]
        simp [hreal]
    simp_rw [hterm]
    rw [tsum_zero, mul_zero]
  rw [effectiveReprodNumber_eq_tsum_absorptionTime M hβ hγδ p,
    diagnosisBasicReprodNumber_def, M.meanOffspring_def,
    integral_countable hfin.integrable_natCast]
  congr 1
  rw [tsum_eq_single 1, tsum_eq_single 1]
  · simp
  · intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · simp [hzero_of_two_le i (by omega)]
  · intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · simp [hzero_of_two_le i (by omega)]

/-- Inverse-size transmission probability $\pi_c = 2 / c$ for $c \ge 2$ (and $0$ for $c < 2$). -/
def inverseSizeInfectProb (c : ℕ) : unitInterval :=
  if hc : 2 ≤ c then
    ⟨2 / (c : ℝ), by positivity, by
      have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      exact (div_le_one (by positivity)).mpr hc2⟩
  else 0

/-- Definitional unfolding of `Papers.arxiv_2407_11622.inverseSizeInfectProb`. -/
theorem inverseSizeInfectProb_def (c : ℕ) :
    inverseSizeInfectProb c =
      if hc : 2 ≤ c then
        ⟨2 / (c : ℝ), by positivity, by
          have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
          exact (div_le_one (by positivity)).mpr hc2⟩
      else 0 := rfl

/-- Real value $\pi_c = 2 / c$ of `Papers.arxiv_2407_11622.inverseSizeInfectProb` for
$c \ge 2$. -/
@[simp, grind =]
theorem coe_inverseSizeInfectProb {c : ℕ} (hc : 2 ≤ c) :
    (inverseSizeInfectProb c : ℝ) = 2 / (c : ℝ) := by
  simp [inverseSizeInfectProb_def, hc]

/-- Under the inverse-size transmission law $\pi_c = 2 / c$, `M.mixedBinomial` always has finite
offspring mean. -/
theorem hasFiniteOffspringMean_of_inverseSize (M : MixingGroup)
    (hπ : M.infectProb = inverseSizeInfectProb) :
    HasFiniteOffspringMean M.mixedBinomial := by
  refine M.hasFiniteOffspringMean_mixedBinomial_of_mul_le (K := 2) fun c hc ↦ ?_
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  rw [hπ, coe_inverseSizeInfectProb hc, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
  calc
    ((c : ℝ) - 1) * (2 / (c : ℝ)) ≤ (c : ℝ) * (2 / (c : ℝ)) := by
      gcongr; linarith
    _ = 2 := by field_simp [hc_pos.ne']

/-- Expected number of offspring $\mathbb{E}[\tilde{Z}] = \frac{2(\mu_C - 1)}{\mu_C}$ under the
inverse-size transmission law $\pi_c = 2 / c$. -/
theorem meanOffspring_inverseSize (M : MixingGroup) (hπ : M.infectProb = inverseSizeInfectProb) :
    M.meanOffspring = 2 * (M.meanSize - 1) / M.meanSize := by
  have : HasFiniteOffspringMean M.mixedBinomial := hasFiniteOffspringMean_of_inverseSize M hπ
  have hsum_c : (∑' c : ℕ, (c : ℝ) * M.eventSize.real {c}) = M.meanSize :=
    M.meanSize_eq_tsum.symm
  have hsum_1 : (∑' c : ℕ, M.eventSize.real {c}) = 1 := by
    have h1 := integral_countable (integrable_const (1 : ℝ) :
      Integrable (fun _ : ℕ ↦ (1 : ℝ)) M.eventSize)
    simpa [smul_eq_mul] using h1.symm
  have hs_c : Summable (fun c : ℕ ↦ (c : ℝ) * M.eventSize.real {c}) := by
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm] using
      summable_measureReal_mul_norm_of_integrable M.integrable_eventSize
  have hs_1 : Summable (fun c : ℕ ↦ M.eventSize.real {c}) := by
    simpa using summable_measureReal_mul_norm_of_integrable
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℕ ↦ (1 : ℝ)) M.eventSize)
  have hcongr : (fun c : ℕ ↦
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (M.infectProb c : ℝ) * M.eventSize.real {c}) =
      fun c : ℕ ↦ 2 * ((c : ℝ) * M.eventSize.real {c} - M.eventSize.real {c}) := by
    funext c
    by_cases hc : 2 ≤ c
    · have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hπ, coe_inverseSizeInfectProb hc, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
      field_simp [hc_ne]
    · have hreal : M.eventSize.real {c} = 0 := M.eventSize_real_singleton_of_lt_two (by omega)
      simp [hreal]
  rw [M.meanOffspring_eq_tsum, hcongr, tsum_mul_left, hs_c.tsum_sub hs_1, hsum_c, hsum_1]
  ring

/-- Basic reproduction number with diagnosis $R_0^{(\mathrm{diag})} =
\frac{2\beta(\mu_C - 1)}{\gamma + \delta}$ under the inverse-size transmission law
$\pi_c = 2 / c$. -/
theorem diagnosisBasicReprodNumber_inverseSize (M : MixingGroup)
    (hπ : M.infectProb = inverseSizeInfectProb) (β γ δ : ℝ) :
    diagnosisBasicReprodNumber M β γ δ = 2 * β * (M.meanSize - 1) / (γ + δ) := by
  have hμ : M.meanSize ≠ 0 := M.meanSize_pos.ne'
  rw [diagnosisBasicReprodNumber_def, meanOffspring_inverseSize M hπ]
  field_simp [hμ]

/-- Basic reproduction number $R_0 = \frac{2\beta(\mu_C - 1)}{\gamma}$ without diagnosis under the
inverse-size transmission law $\pi_c = 2 / c$. -/
theorem basicReprodNumber_inverseSize (M : MixingGroup)
    (hπ : M.infectProb = inverseSizeInfectProb) (β γ : ℝ) :
    basicReprodNumber M β γ = 2 * β * (M.meanSize - 1) / γ := by
  have h0 := diagnosisBasicReprodNumber_inverseSize M hπ β γ 0
  simpa using h0

end PairwiseAndInverseSize

/-! ### 2. Three parametric mixing-group event-size distributions -/

section ParametricFamilies

/-- Deterministic fixed-size mixing group $C \equiv c_0$ for any $c_0 \ge 2$. -/
def fixedMixingGroup (c₀ : ℕ) (hc₀ : 2 ≤ c₀) (π : ℕ → unitInterval) : MixingGroup where
  eventSize := Measure.dirac c₀
  infectProb := π
  isProbabilityMeasure_eventSize := inferInstance
  eventSize_singleton_of_lt_two c hc := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton c)]
    have hne : c ≠ c₀ := by omega
    simp [hne]
  integrable_eventSize := integrable_dirac (by simp)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.fixedMixingGroup`. -/
theorem fixedMixingGroup_def (c₀ : ℕ) (hc₀ : 2 ≤ c₀) (π : ℕ → unitInterval) :
    (fixedMixingGroup c₀ hc₀ π).eventSize = Measure.dirac c₀ := rfl

/-- Mean event size $\mu_C = c_0$ of `Papers.arxiv_2407_11622.fixedMixingGroup`. -/
@[simp, grind =]
theorem meanSize_fixedMixingGroup (c₀ : ℕ) (hc₀ : 2 ≤ c₀) (π : ℕ → unitInterval) :
    (fixedMixingGroup c₀ hc₀ π).meanSize = (c₀ : ℝ) := by
  rw [MixingGroup.meanSize_def, fixedMixingGroup_def, integral_dirac]

/-- Finite second moment $\mathbb{E}[C^2] < \infty$ for `fixedMixingGroup`. -/
theorem integrable_sq_fixedMixingGroup (c₀ : ℕ) (hc₀ : 2 ≤ c₀) (π : ℕ → unitInterval) :
    Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) (fixedMixingGroup c₀ hc₀ π).eventSize := by
  rw [fixedMixingGroup_def]
  exact integrable_dirac (by simp)

private lemma summable_natCast_sq_mul_geometric {α : unitInterval} (hα : α ≠ 0) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 2 * ((1 - (α : ℝ)) ^ k * (α : ℝ))) := by
  have hα_pos : 0 < (α : ℝ) := lt_of_le_of_ne α.2.1 (Subtype.coe_ne_coe.mpr hα).symm
  have hr_nn : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr α.2.2
  have hr_lt : 1 - (α : ℝ) < 1 := by linarith
  have hnorm : ‖1 - (α : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg hr_nn]
    exact hr_lt
  have hs0 : Summable (fun k : ℕ ↦ (1 - (α : ℝ)) ^ k) :=
    summable_geometric_of_lt_one hr_nn hr_lt
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * (1 - (α : ℝ)) ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (1 - (α : ℝ)) ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hcomb : Summable (fun k : ℕ ↦
      ((k : ℝ) ^ 2 * (1 - (α : ℝ)) ^ k + 4 * ((k : ℝ) * (1 - (α : ℝ)) ^ k) +
        4 * (1 - (α : ℝ)) ^ k) * (α : ℝ)) :=
    ((hs2.add (hs1.mul_left 4)).add (hs0.mul_left 4)).mul_right (α : ℝ)
  refine hcomb.congr fun k ↦ ?_
  push_cast
  ring

/-- Shifted geometric mixing group $C \sim \mathrm{Geo}(\alpha)$ supported on $\{c \ge 2\}$ with
probability mass function $\mathbb{P}(C = c) = (1 - \alpha)^{c - 2} \alpha$ for $c \ge 2$. -/
def geometricMixingGroup {α : unitInterval} (_hα : α ≠ 0) (π : ℕ → unitInterval) : MixingGroup where
  eventSize := (ProbabilityTheory.geometricMeasure α).map (· + 2)
  infectProb := π
  isProbabilityMeasure_eventSize :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  eventSize_singleton_of_lt_two c hc := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton c)]
    have hpre : (· + 2 : ℕ → ℕ) ⁻¹' {c} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hpre, measure_empty]
  integrable_eventSize := by
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
    change Integrable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) (ProbabilityTheory.geometricMeasure α)
    have hadd : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + 2 := by
      funext k; push_cast; ring
    rw [hadd]
    exact TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const (2 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2407_11622.geometricMixingGroup`. -/
theorem geometricMixingGroup_def {α : unitInterval} (hα : α ≠ 0) (π : ℕ → unitInterval) :
    (geometricMixingGroup hα π).eventSize =
      (ProbabilityTheory.geometricMeasure α).map (· + 2) := rfl

/-- Exact probability mass function $\mathbb{P}(C = c) = (1 - \alpha)^{c - 2} \alpha$ ($c \ge 2$) of
`Papers.arxiv_2407_11622.geometricMixingGroup`. -/
theorem geometricMixingGroup_real_singleton {α : unitInterval} (hα : α ≠ 0)
    (π : ℕ → unitInterval) {c : ℕ} (hc : 2 ≤ c) :
    (geometricMixingGroup hα π).eventSize.real {c} = (1 - (α : ℝ)) ^ (c - 2) * (α : ℝ) := by
  rw [geometricMixingGroup_def, Measure.real,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton c)]
  have hpre : (· + 2 : ℕ → ℕ) ⁻¹' {c} = {c - 2} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hpre, ← Measure.real, ProbabilityTheory.geometricMeasure_real_singleton hα (c - 2)]

/-- Mean event size $\mu_C = 1 + \alpha^{-1}$ of
`Papers.arxiv_2407_11622.geometricMixingGroup`. -/
@[simp, grind =]
theorem meanSize_geometricMixingGroup {α : unitInterval} (hα : α ≠ 0) (π : ℕ → unitInterval) :
    (geometricMixingGroup hα π).meanSize = 1 + (α : ℝ)⁻¹ := by
  have hα_pos : 0 < (α : ℝ) := lt_of_le_of_ne α.2.1 (Subtype.coe_ne_coe.mpr hα).symm
  rw [MixingGroup.meanSize_def, geometricMixingGroup_def,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  change ∫ k : ℕ, ((k + 2 : ℕ) : ℝ) ∂ProbabilityTheory.geometricMeasure α = 1 + (α : ℝ)⁻¹
  have hadd : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + 2 := by
    funext k; push_cast; ring
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((ProbabilityTheory.geometricMeasure α).map (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.geometricMeasure α) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [hadd, integral_add TauCeti.Probability.integrable_cast_geometricMeasure
    (integrable_const (2 : ℝ)),
    TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure hcast,
    integral_const, probReal_univ, one_smul]
  field_simp [hα_pos.ne']
  ring

/-- Finite second moment $\mathbb{E}[C^2] < \infty$ for `geometricMixingGroup`. -/
theorem integrable_sq_geometricMixingGroup {α : unitInterval} (hα : α ≠ 0)
    (π : ℕ → unitInterval) :
    Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) (geometricMixingGroup hα π).eventSize := by
  rw [geometricMixingGroup_def,
    integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
  change Integrable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ 2) (ProbabilityTheory.geometricMeasure α)
  rw [← Measure.sum_smul_dirac (ProbabilityTheory.geometricMeasure α),
    integrable_sum_dirac_iff (fun k ↦ measure_ne_top _ {k})]
  refine (summable_natCast_sq_mul_geometric hα).congr fun k ↦ ?_
  rw [← measureReal_def, ProbabilityTheory.geometricMeasure_real_singleton hα k,
    Real.norm_of_nonneg (sq_nonneg _)]
  ring

/-- Shifted logarithmic probability mass function
$p_C(c) = \frac{(1 - \alpha)^c}{(-\log\alpha - (1 - \alpha)) c}$ for $c \ge 2$ (and $0$ for
$c < 2$). -/
def logarithmicProb (α : ℝ) (c : ℕ) : ℝ :=
  if 2 ≤ c then (1 - α) ^ c / ((-Real.log α - (1 - α)) * (c : ℝ)) else 0

/-- Definitional unfolding of `Papers.arxiv_2407_11622.logarithmicProb`. -/
theorem logarithmicProb_def (α : ℝ) (c : ℕ) :
    logarithmicProb α c =
      if 2 ≤ c then (1 - α) ^ c / ((-Real.log α - (1 - α)) * (c : ℝ)) else 0 := rfl

private lemma log_norm_const_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < -Real.log α - (1 - α) := by
  have hlog : Real.log α < α - 1 := Real.log_lt_sub_one_of_pos hα0 hα1.ne
  linarith

private lemma logarithmicProb_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c : ℕ) :
    0 ≤ logarithmicProb α c := by
  rw [logarithmicProb_def]
  split_ifs with hc
  · have hnorm : 0 < -Real.log α - (1 - α) := log_norm_const_pos hα0 hα1
    have hr : 0 ≤ 1 - α := by linarith
    positivity
  · exact le_rfl

private lemma hasSum_shift {f : ℕ → ℝ} {a : ℝ} (k : ℕ) :
    HasSum (fun n : ℕ ↦ f (n + k)) (a - ∑ i ∈ Finset.range k, f i) ↔ HasSum f a := by
  rw [hasSum_nat_add_iff' k]

private lemma hasSum_logarithmicProb {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasSum (logarithmicProb α) 1 := by
  have hnorm : 0 < -Real.log α - (1 - α) := log_norm_const_pos hα0 hα1
  have habs : |1 - α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsub1 : 1 - (1 - α) = α := by ring
  rw [hsub1] at hlog
  have hshift1 : HasSum (fun n : ℕ ↦ (1 - α) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1))
      (-Real.log α - (1 - α)) := by
    have h' := (hasSum_shift (f := fun n : ℕ ↦ (1 - α) ^ (n + 1) / ((n : ℝ) + 1)) 1).mpr hlog
    simpa [Finset.sum_range_one] using h'
  have hdiv := hshift1.div_const (-Real.log α - (1 - α))
  rw [div_self hnorm.ne'] at hdiv
  refine (hasSum_shift (f := logarithmicProb α) 2).mp ?_
  have hsum2 : (∑ i ∈ Finset.range 2, logarithmicProb α i) = 0 := by
    simp [Finset.sum_range_succ, logarithmicProb_def]
  rw [hsum2, sub_zero]
  refine hdiv.congr_fun fun n ↦ ?_
  simp only [logarithmicProb_def, show 2 ≤ n + 2 by omega, ↓reduceIte]
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn2, hnorm.ne']
  ring

private lemma integrable_pow_logarithmicMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    Integrable (fun c : ℕ ↦ (c : ℝ) ^ m)
      (Measure.sum fun c : ℕ ↦ ENNReal.ofReal (logarithmicProb α c) • Measure.dirac c) := by
  have hnorm : 0 < -Real.log α - (1 - α) := log_norm_const_pos hα0 hα1
  have hr_nn : 0 ≤ 1 - α := by linarith
  have hr_lt : 1 - α < 1 := by linarith
  have hnorm_r : ‖1 - α‖ < 1 := by
    rw [Real.norm_of_nonneg hr_nn]
    exact hr_lt
  let μ : Measure ℕ :=
    Measure.sum fun c : ℕ ↦ ENNReal.ofReal (logarithmicProb α c) • Measure.dirac c
  have hμ_sing : ∀ c : ℕ, μ {c} = ENNReal.ofReal (logarithmicProb α c) := fun c ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton c), tsum_eq_single c]
    · simp
    · intro k hk
      simp [hk]
  have hfin : ∀ c : ℕ, μ {c} ≠ ∞ := fun c ↦ by
    rw [hμ_sing c]
    exact ENNReal.ofReal_ne_top
  change Integrable (fun c : ℕ ↦ (c : ℝ) ^ m) μ
  rw [← Measure.sum_smul_dirac μ, integrable_sum_dirac_iff hfin]
  have hpow : Summable (fun c : ℕ ↦ (c : ℝ) ^ m * (1 - α) ^ c / (-Real.log α - (1 - α))) :=
    (summable_pow_mul_geometric_of_norm_lt_one m hnorm_r).div_const _
  refine hpow.of_nonneg_of_le (fun _ ↦ by positivity) fun c ↦ ?_
  rw [hμ_sing c, ENNReal.toReal_ofReal (logarithmicProb_nonneg hα0 hα1 c),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg c) m), logarithmicProb_def]
  split_ifs with hc
  · have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    cases m with
    | zero =>
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
      simp only [pow_zero, mul_one, one_mul]
      exact div_le_div_of_nonneg_left (pow_nonneg hr_nn c) hnorm
        (le_mul_of_one_le_right hnorm.le hc1)
    | succ k =>
      have hmul : (1 - α) ^ c / ((-Real.log α - (1 - α)) * (c : ℝ)) * (c : ℝ) ^ (k + 1) =
          (c : ℝ) ^ k * (1 - α) ^ c / (-Real.log α - (1 - α)) := by
        rw [pow_succ]
        field_simp [hc_ne, hnorm.ne']
      rw [hmul]
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
      refine div_le_div_of_nonneg_right ?_ hnorm.le
      rw [pow_succ]
      calc
        (c : ℝ) ^ k * (1 - α) ^ c ≤ (c : ℝ) ^ k * (c : ℝ) * (1 - α) ^ c := by
          have h1 : (c : ℝ) ^ k ≤ (c : ℝ) ^ k * (c : ℝ) :=
            le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg c) k) hc1
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_nn c)
        _ = (c : ℝ) ^ k * (c : ℝ) * (1 - α) ^ c := rfl
  · simp only [zero_mul]
    positivity

/-- Shifted logarithmic mixing group $C \sim \mathrm{Log}(\alpha)$ supported on $\{c \ge 2\}$ for
$\alpha \in (0, 1)$, with probability mass function
$\mathbb{P}(C = c) = \frac{(1 - \alpha)^c}{(-\log\alpha - (1 - \alpha)) c}$ ($c \ge 2$). -/
def logarithmicMixingGroup {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (π : ℕ → unitInterval) : MixingGroup where
  eventSize := Measure.sum fun c : ℕ ↦ ENNReal.ofReal (logarithmicProb α c) • Measure.dirac c
  infectProb := π
  isProbabilityMeasure_eventSize := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hs := hasSum_logarithmicProb hα0 hα1
    rw [← ENNReal.ofReal_tsum_of_nonneg (logarithmicProb_nonneg hα0 hα1) hs.summable,
      hs.tsum_eq, ENNReal.ofReal_one]
  eventSize_singleton_of_lt_two c hc := by
    rw [Measure.sum_apply _ (measurableSet_singleton c), tsum_eq_single c]
    · simp [logarithmicProb_def, show ¬ (2 ≤ c) by omega]
    · intro k hk
      simp [hk]
  integrable_eventSize := by
    simpa using integrable_pow_logarithmicMeasure hα0 hα1 1

/-- Definitional unfolding of `Papers.arxiv_2407_11622.logarithmicMixingGroup`. -/
theorem logarithmicMixingGroup_def {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (π : ℕ → unitInterval) :
    (logarithmicMixingGroup hα0 hα1 π).eventSize =
      Measure.sum fun c : ℕ ↦ ENNReal.ofReal (logarithmicProb α c) • Measure.dirac c := rfl

/-- Exact probability mass function
$\mathbb{P}(C = c) = \frac{(1 - \alpha)^c}{(-\log\alpha - (1 - \alpha)) c}$ ($c \ge 2$) of
`Papers.arxiv_2407_11622.logarithmicMixingGroup`. -/
theorem logarithmicMixingGroup_real_singleton {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (π : ℕ → unitInterval) {c : ℕ} (hc : 2 ≤ c) :
    (logarithmicMixingGroup hα0 hα1 π).eventSize.real {c} =
      (1 - α) ^ c / ((-Real.log α - (1 - α)) * (c : ℝ)) := by
  rw [logarithmicMixingGroup_def, Measure.real,
    Measure.sum_apply _ (measurableSet_singleton c), tsum_eq_single c]
  · simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton c),
      Set.indicator_singleton, Pi.single_apply, Pi.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (logarithmicProb_nonneg hα0 hα1 c)]
    simp only [logarithmicProb_def, hc, ↓reduceIte]
  · intro k hk
    simp [hk]

/-- Mean event size $\mu_C = \frac{(1 - \alpha)^2}{(-\log\alpha - (1 - \alpha)) \alpha}$ of
`Papers.arxiv_2407_11622.logarithmicMixingGroup`. -/
@[simp, grind =]
theorem meanSize_logarithmicMixingGroup {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (π : ℕ → unitInterval) :
    (logarithmicMixingGroup hα0 hα1 π).meanSize =
      (1 - α) ^ 2 / ((-Real.log α - (1 - α)) * α) := by
  have hnorm : 0 < -Real.log α - (1 - α) := log_norm_const_pos hα0 hα1
  have hr_nn : 0 ≤ 1 - α := by linarith
  have hr_lt : 1 - α < 1 := by linarith
  have hgeom : HasSum (fun n : ℕ ↦ (1 - α) ^ n) α⁻¹ := by
    have hs := hasSum_geometric_of_lt_one hr_nn hr_lt
    have hsub1 : 1 - (1 - α) = α := by ring
    rwa [hsub1] at hs
  rw [(logarithmicMixingGroup hα0 hα1 π).meanSize_eq_tsum]
  have hts : HasSum
      (fun c : ℕ ↦ (c : ℝ) * (logarithmicMixingGroup hα0 hα1 π).eventSize.real {c})
      ((1 - α) ^ 2 / ((-Real.log α - (1 - α)) * α)) := by
    refine (hasSum_shift
      (f := fun c : ℕ ↦ (c : ℝ) * (logarithmicMixingGroup hα0 hα1 π).eventSize.real {c}) 2).mp ?_
    have hsum2 : (∑ i ∈ Finset.range 2,
        (i : ℝ) * (logarithmicMixingGroup hα0 hα1 π).eventSize.real {i}) = 0 := by
      simp [Finset.sum_range_succ,
        (logarithmicMixingGroup hα0 hα1 π).eventSize_real_singleton_of_lt_two (by omega : 1 < 2)]
    rw [hsum2, sub_zero]
    have hmul : HasSum (fun n : ℕ ↦ (1 - α) ^ (n + 2) / (-Real.log α - (1 - α)))
        ((1 - α) ^ 2 / ((-Real.log α - (1 - α)) * α)) := by
      have h1 := (hgeom.mul_left ((1 - α) ^ 2)).div_const (-Real.log α - (1 - α))
      have heq : (1 - α) ^ 2 * α⁻¹ / (-Real.log α - (1 - α)) =
          (1 - α) ^ 2 / ((-Real.log α - (1 - α)) * α) := by
        field_simp [hα0.ne', hnorm.ne']
      rw [heq] at h1
      refine h1.congr_fun fun n ↦ ?_
      rw [pow_add, mul_comm ((1 - α) ^ n)]
    refine hmul.congr_fun fun n ↦ ?_
    rw [logarithmicMixingGroup_real_singleton hα0 hα1 π (by omega : 2 ≤ n + 2)]
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn2, hnorm.ne']
  exact hts.tsum_eq

/-- Finite second moment $\mathbb{E}[C^2] < \infty$ for `logarithmicMixingGroup`. -/
theorem integrable_sq_logarithmicMixingGroup {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (π : ℕ → unitInterval) :
    Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) (logarithmicMixingGroup hα0 hα1 π).eventSize := by
  rw [logarithmicMixingGroup_def]
  exact integrable_pow_logarithmicMeasure hα0 hα1 2

end ParametricFamilies

/-! ### 3. Fair-comparison probability (Remark 6.1) and fixed-size invariance (Remark 6.2) -/

section RemarksAndReduction

/-- Fair-comparison constant infection probability
$\pi = \frac{2(\mu_C - 1)}{\mathbb{E}[C(C - 1)]}$, chosen so that constant $\pi_c \equiv \pi$
yields the same mean offspring $\mathbb{E}[\tilde{Z}]$ per event as $\pi_c = 2 / c$. -/
def fairComparisonProb (M : MixingGroup) : ℝ :=
  2 * (M.meanSize - 1) / ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize

/-- Definitional unfolding of `Papers.arxiv_2407_11622.fairComparisonProb`. -/
theorem fairComparisonProb_def (M : MixingGroup) :
    fairComparisonProb M =
      2 * (M.meanSize - 1) / ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize := rfl

private lemma integrable_factorial_second_moment (M : MixingGroup)
    (h2 : Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) M.eventSize) :
    Integrable (fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ)) M.eventSize := by
  refine h2.mono' Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun c ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg (c - 1)))]
  have hle : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.sub_le c 1
  nlinarith [Nat.cast_nonneg (α := ℝ) c]

/-- Whenever $\mathbb{E}[C^2] < \infty$, the factorial second moment $\mathbb{E}[C(C - 1)]$ is
at least $2 > 0$. -/
theorem two_le_integral_factorial_second_moment (M : MixingGroup)
    (h2 : Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) M.eventSize) :
    2 ≤ ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize := by
  have hint_fac : Integrable (fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ)) M.eventSize :=
    integrable_factorial_second_moment M h2
  have hmono : ∫ _ : ℕ, (2 : ℝ) ∂M.eventSize ≤
      ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize := by
    refine integral_mono_ae (integrable_const (2 : ℝ)) hint_fac ?_
    filter_upwards [M.ae_two_le_eventSize] with c hc
    have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
    nlinarith
  simpa using hmono

/-- Whenever $\mathbb{E}[C^2] < \infty$, the fair-comparison probability
`Papers.arxiv_2407_11622.fairComparisonProb` automatically lies in $[0, 1]$, since
$2(c - 1) \le c(c - 1)$ for all $c \ge 2$. -/
theorem fairComparisonProb_mem_Icc (M : MixingGroup)
    (h2 : Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) M.eventSize) :
    fairComparisonProb M ∈ Icc (0 : ℝ) 1 := by
  have hint_fac : Integrable (fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ)) M.eventSize :=
    integrable_factorial_second_moment M h2
  have hfac_pos : 0 < ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize :=
    lt_of_lt_of_le (by norm_num) (two_le_integral_factorial_second_moment M h2)
  have hnum_nn : 0 ≤ 2 * (M.meanSize - 1) := by linarith [M.two_le_meanSize]
  have hint_sub : Integrable (fun c : ℕ ↦ 2 * ((c : ℝ) - 1)) M.eventSize :=
    (M.integrable_eventSize.sub (integrable_const (1 : ℝ))).const_mul 2
  have hle_int : ∫ c : ℕ, 2 * ((c : ℝ) - 1) ∂M.eventSize ≤
      ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize := by
    refine integral_mono_ae hint_sub hint_fac ?_
    filter_upwards [M.ae_two_le_eventSize] with c hc
    have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
    nlinarith
  have hnum_eq : ∫ c : ℕ, 2 * ((c : ℝ) - 1) ∂M.eventSize = 2 * (M.meanSize - 1) := by
    rw [integral_const_mul, integral_sub M.integrable_eventSize (integrable_const (1 : ℝ)),
      ← M.meanSize_def, integral_const, probReal_univ, one_smul]
  rw [fairComparisonProb_def]
  exact ⟨div_nonneg hnum_nn hfac_pos.le, (div_le_one hfac_pos).mpr (hnum_eq ▸ hle_int)⟩

/-- Replacing `M.infectProb` by the constant fair-comparison probability
$\pi = \mathrm{fairComparisonProb}(M) \in [0, 1]$ gives the exact same mean offspring
$\mathbb{E}[\tilde{Z}] = \frac{2(\mu_C - 1)}{\mu_C}$ as the inverse-size law $\pi_c = 2 / c$. -/
theorem meanOffspring_const_fairComparisonProb (M : MixingGroup)
    (h2 : Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) M.eventSize) :
    let hIcc := fairComparisonProb_mem_Icc M h2
    let π : unitInterval := ⟨fairComparisonProb M, hIcc.1, hIcc.2⟩
    let M_const : MixingGroup := { M with infectProb := fun _ ↦ π }
    M_const.meanOffspring = 2 * (M.meanSize - 1) / M.meanSize := by
  intro hIcc π M_const
  have hfac_pos : 0 < ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize :=
    lt_of_lt_of_le (by norm_num) (two_le_integral_factorial_second_moment M h2)
  have hint_fac : Integrable (fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ)) M.eventSize :=
    integrable_factorial_second_moment M h2
  have : HasFiniteOffspringMean M_const.mixedBinomial :=
    M_const.hasFiniteOffspringMean_mixedBinomial_of_integrable_sq h2
  have hsum_fac :
      (∑' c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) * M.eventSize.real {c}) =
        ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize := by
    rw [integral_countable hint_fac]
    refine tsum_congr fun c ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hcongr : (fun c : ℕ ↦
      (c : ℝ) * ((c - 1 : ℕ) : ℝ) * (M_const.infectProb c : ℝ) * M.eventSize.real {c}) =
      fun c : ℕ ↦ fairComparisonProb M * ((c : ℝ) * ((c - 1 : ℕ) : ℝ) * M.eventSize.real {c}) := by
    funext c
    change (c : ℝ) * ((c - 1 : ℕ) : ℝ) * fairComparisonProb M * M.eventSize.real {c} = _
    ring
  have hμ : M.meanSize ≠ 0 := M.meanSize_pos.ne'
  rw [M_const.meanOffspring_eq_tsum, hcongr, tsum_mul_left, hsum_fac]
  change M.meanSize⁻¹ * (fairComparisonProb M *
    ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂M.eventSize) = 2 * (M.meanSize - 1) / M.meanSize
  rw [fairComparisonProb_def]
  field_simp [hμ, hfac_pos.ne']

/-- Fair-comparison constant infection probability for `fixedMixingGroup`:
$\pi = \frac{2(\mu_C - 1)}{\mu_C(\mu_C - 1)} = \frac{2}{\mu_C}$. -/
theorem fairComparisonProb_fixedMixingGroup (c₀ : ℕ) (hc₀ : 2 ≤ c₀) (π : ℕ → unitInterval) :
    fairComparisonProb (fixedMixingGroup c₀ hc₀ π) =
      2 / (fixedMixingGroup c₀ hc₀ π).meanSize := by
  have hc0_pos : (0 : ℝ) < (c₀ : ℝ) := by positivity
  have hc1_pos : (0 : ℝ) < (c₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
    linarith
  rw [fairComparisonProb_def, meanSize_fixedMixingGroup, fixedMixingGroup_def, integral_dirac,
    Nat.cast_sub (by omega : 1 ≤ c₀), Nat.cast_one]
  field_simp [hc0_pos.ne', hc1_pos.ne']

private lemma hasSum_succ_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k) ((1 - r) ^ 2)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact hr1
  have hgeom : HasSum (fun k : ℕ ↦ r ^ k) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hs : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k) := by
    have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have hs0 : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
    refine (hs1.add hs0).congr fun k ↦ ?_
    push_cast
    ring
  have hshift : HasSum (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) * r ^ (n + 1))
      ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) - 1) := by
    have h' := (hasSum_shift (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k) 1).mpr hs.hasSum
    simpa [Finset.sum_range_one] using h'
  have hmul : HasSum
      (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) * r ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * r ^ (n + 1))
      ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) - 1 -
        r * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) := by
    have h2 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1))
        (r * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) := by
      have h' := hs.hasSum.mul_left r
      refine h'.congr_fun fun n ↦ ?_
      rw [pow_succ']
      ring
    exact hshift.sub h2
  have hgeom_shift : HasSum (fun n : ℕ ↦ r ^ (n + 1)) ((1 - r)⁻¹ - 1) := by
    have h' := (hasSum_shift (f := fun k : ℕ ↦ r ^ k) 1).mpr hgeom
    simpa [Finset.sum_range_one] using h'
  have heq_fun :
      (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) * r ^ (n + 1) - ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) =
      fun n : ℕ ↦ r ^ (n + 1) := by
    funext n
    push_cast
    ring
  rw [heq_fun] at hmul
  have hval := hmul.unique hgeom_shift
  have hsolve : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) = ((1 - r) ^ 2)⁻¹ := by
    have h1 : (1 - r) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) = (1 - r)⁻¹ := by linarith
    calc
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) =
          (1 - r)⁻¹ * ((1 - r) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ k) := by
        field_simp [h1r.ne']
      _ = (1 - r)⁻¹ * (1 - r)⁻¹ := by rw [h1]
      _ = ((1 - r) ^ 2)⁻¹ := by field_simp [h1r.ne']
  rw [← hsolve]
  exact hs.hasSum

/-- Fair-comparison constant infection probability for `geometricMixingGroup`:
$\pi = \frac{2(\mu_C - 1)}{\mathbb{E}[C(C - 1)]} = \frac{1}{\mu_C - 1} = \alpha$. -/
theorem fairComparisonProb_geometricMixingGroup {α : unitInterval} (hα : α ≠ 0)
    (π : ℕ → unitInterval) :
    fairComparisonProb (geometricMixingGroup hα π) = (α : ℝ) := by
  have hα_pos : 0 < (α : ℝ) := lt_of_le_of_ne α.2.1 (Subtype.coe_ne_coe.mpr hα).symm
  have hr0 : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr α.2.2
  have hr1 : 1 - (α : ℝ) < 1 := by linarith
  have hint_fac : Integrable (fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ))
      (geometricMixingGroup hα π).eventSize :=
    integrable_factorial_second_moment _ (integrable_sq_geometricMixingGroup hα π)
  have hs1 := hasSum_succ_mul_geometric hr0 hr1
  have hs2 : HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
      ((1 - (α : ℝ)) ^ k * (α : ℝ))) (2 / (α : ℝ) ^ 2) := by
    have hs_sq : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        ((1 - (α : ℝ)) ^ k * (α : ℝ))) := by
      refine (summable_natCast_sq_mul_geometric hα).of_nonneg_of_le (fun _ ↦ by positivity)
        fun k ↦ ?_
      have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
      have hpow : 0 ≤ (1 - (α : ℝ)) ^ k * (α : ℝ) := by positivity
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (k + 2))) hpow
    have hshift : HasSum (fun n : ℕ ↦ ((n + 1 + 2 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) *
        ((1 - (α : ℝ)) ^ (n + 1) * (α : ℝ)))
        ((∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          ((1 - (α : ℝ)) ^ k * (α : ℝ))) - 2 * (α : ℝ)) := by
      have h' := (hasSum_shift (f := fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        ((1 - (α : ℝ)) ^ k * (α : ℝ))) 1).mpr hs_sq.hasSum
      simpa [Finset.sum_range_one] using h'
    have hmul : HasSum
        (fun n : ℕ ↦
          ((n + 1 + 2 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) *
              ((1 - (α : ℝ)) ^ (n + 1) * (α : ℝ)) -
            ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((1 - (α : ℝ)) ^ (n + 1) * (α : ℝ)))
        ((∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((1 - (α : ℝ)) ^ k * (α : ℝ))) -
          2 * (α : ℝ) -
          (1 - (α : ℝ)) * ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            ((1 - (α : ℝ)) ^ k * (α : ℝ))) := by
      have h2' : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
          ((1 - (α : ℝ)) ^ (n + 1) * (α : ℝ)))
          ((1 - (α : ℝ)) * ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            ((1 - (α : ℝ)) ^ k * (α : ℝ))) := by
        have h' := hs_sq.hasSum.mul_left (1 - (α : ℝ))
        refine h'.congr_fun fun n ↦ ?_
        rw [pow_succ']
        ring
      exact hshift.sub h2'
    have hdiff : HasSum
        (fun n : ℕ ↦ 2 * (α : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) * (1 - (α : ℝ)) ^ (n + 1)))
        (2 * (α : ℝ) * (((1 - (1 - (α : ℝ))) ^ 2)⁻¹ - 1)) := by
      have h1' : HasSum (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) * (1 - (α : ℝ)) ^ (n + 1))
          (((1 - (1 - (α : ℝ))) ^ 2)⁻¹ - 1) := by
        have h' := (hasSum_shift (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 - (α : ℝ)) ^ k) 1).mpr
          hs1
        simpa [Finset.sum_range_one] using h'
      exact h1'.mul_left (2 * (α : ℝ))
    have heq_fun :
        (fun n : ℕ ↦
          ((n + 1 + 2 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) *
              ((1 - (α : ℝ)) ^ (n + 1) * (α : ℝ)) -
            ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((1 - (α : ℝ)) ^ (n + 1) * (α : ℝ))) =
        fun n : ℕ ↦ 2 * (α : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) * (1 - (α : ℝ)) ^ (n + 1)) := by
      funext n
      push_cast
      ring
    rw [heq_fun] at hmul
    have hval := hmul.unique hdiff
    have hsub1 : 1 - (1 - (α : ℝ)) = (α : ℝ) := by ring
    rw [hsub1] at hval
    have hsolve :
        (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((1 - (α : ℝ)) ^ k * (α : ℝ))) =
          2 / (α : ℝ) ^ 2 := by
      have hlin : (α : ℝ) * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          ((1 - (α : ℝ)) ^ k * (α : ℝ))) = 2 / (α : ℝ) := by
        have hident : 2 * (α : ℝ) * (((α : ℝ) ^ 2)⁻¹ - 1) + 2 * (α : ℝ) = 2 / (α : ℝ) := by
          field_simp [hα_pos.ne']
          ring
        have hmul_alg : (1 - (1 - (α : ℝ))) * ∑' k : ℕ,
            ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((1 - (α : ℝ)) ^ k * (α : ℝ)) =
            (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((1 - (α : ℝ)) ^ k * (α : ℝ))) -
              (1 - (α : ℝ)) * ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
                ((1 - (α : ℝ)) ^ k * (α : ℝ)) := by ring
        rw [hsub1] at hmul_alg
        linarith
      calc
        (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((1 - (α : ℝ)) ^ k * (α : ℝ))) =
            (α : ℝ)⁻¹ * ((α : ℝ) * ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
              ((1 - (α : ℝ)) ^ k * (α : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
        _ = (α : ℝ)⁻¹ * (2 / (α : ℝ)) := by rw [hlin]
        _ = 2 / (α : ℝ) ^ 2 := by field_simp [hα_pos.ne']
    rw [← hsolve]
    exact hs_sq.hasSum
  have hfac_eq :
      ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂(geometricMixingGroup hα π).eventSize =
        2 / (α : ℝ) ^ 2 := by
    rw [integral_countable hint_fac]
    have hts : HasSum
        (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (((k + 2) - 1 : ℕ) : ℝ) *
          (geometricMixingGroup hα π).eventSize.real {k + 2})
        (2 / (α : ℝ) ^ 2) := by
      refine hs2.congr_fun fun k ↦ ?_
      rw [geometricMixingGroup_real_singleton hα π (by omega : 2 ≤ k + 2)]
      have hsub1 : k + 2 - 1 = k + 1 := by omega
      have hsub2 : k + 2 - 2 = k := by omega
      rw [hsub1, hsub2]
    have hts' : HasSum
        (fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ) *
          (geometricMixingGroup hα π).eventSize.real {c})
        (2 / (α : ℝ) ^ 2) := by
      refine (hasSum_shift
        (f := fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ) *
          (geometricMixingGroup hα π).eventSize.real {c}) 2).mp ?_
      have hsum2 : (∑ i ∈ Finset.range 2,
          (i : ℝ) * ((i - 1 : ℕ) : ℝ) * (geometricMixingGroup hα π).eventSize.real {i}) = 0 := by
        simp [Finset.sum_range_succ]
      rw [hsum2, sub_zero]
      exact hts
    refine (hts'.congr_fun fun c ↦ ?_).tsum_eq
    rw [smul_eq_mul, mul_comm]
  rw [fairComparisonProb_def, meanSize_geometricMixingGroup hα π, hfac_eq]
  field_simp [hα_pos.ne']
  ring

/-- Fair-comparison constant infection probability for `logarithmicMixingGroup`:
$\pi = \frac{2(\mu_C - 1)}{\mathbb{E}[C(C - 1)]} = \frac{2(\mu_C - 1)\alpha}{\mu_C}$. -/
theorem fairComparisonProb_logarithmicMixingGroup {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (π : ℕ → unitInterval) :
    fairComparisonProb (logarithmicMixingGroup hα0 hα1 π) =
      2 * ((logarithmicMixingGroup hα0 hα1 π).meanSize - 1) * α /
        (logarithmicMixingGroup hα0 hα1 π).meanSize := by
  have hnorm : 0 < -Real.log α - (1 - α) := log_norm_const_pos hα0 hα1
  have hr0 : 0 ≤ 1 - α := by linarith
  have hr1 : 1 - α < 1 := by linarith
  have hint_fac : Integrable (fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ))
      (logarithmicMixingGroup hα0 hα1 π).eventSize :=
    integrable_factorial_second_moment _ (integrable_sq_logarithmicMixingGroup hα0 hα1 π)
  have hs1 := hasSum_succ_mul_geometric hr0 hr1
  have hsub1 : 1 - (1 - α) = α := by ring
  rw [hsub1] at hs1
  have hfac_eq :
      ∫ c : ℕ, (c : ℝ) * ((c - 1 : ℕ) : ℝ) ∂(logarithmicMixingGroup hα0 hα1 π).eventSize =
        (logarithmicMixingGroup hα0 hα1 π).meanSize / α := by
    rw [integral_countable hint_fac, meanSize_logarithmicMixingGroup hα0 hα1 π]
    have hts : HasSum
        (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (((k + 2) - 1 : ℕ) : ℝ) *
          (logarithmicMixingGroup hα0 hα1 π).eventSize.real {k + 2})
        ((1 - α) ^ 2 / ((-Real.log α - (1 - α)) * α) / α) := by
      have hmul := (hs1.mul_left ((1 - α) ^ 2)).div_const (-Real.log α - (1 - α))
      have heq : (1 - α) ^ 2 * (α ^ 2)⁻¹ / (-Real.log α - (1 - α)) =
          (1 - α) ^ 2 / ((-Real.log α - (1 - α)) * α) / α := by
        field_simp [hα0.ne', hnorm.ne']
      rw [heq] at hmul
      refine hmul.congr_fun fun k ↦ ?_
      rw [logarithmicMixingGroup_real_singleton hα0 hα1 π (by omega : 2 ≤ k + 2)]
      have hsub : k + 2 - 1 = k + 1 := by omega
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hsub, pow_add]
      field_simp [hk2, hnorm.ne']
    have hts' : HasSum
        (fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ) *
          (logarithmicMixingGroup hα0 hα1 π).eventSize.real {c})
        ((1 - α) ^ 2 / ((-Real.log α - (1 - α)) * α) / α) := by
      refine (hasSum_shift
        (f := fun c : ℕ ↦ (c : ℝ) * ((c - 1 : ℕ) : ℝ) *
          (logarithmicMixingGroup hα0 hα1 π).eventSize.real {c}) 2).mp ?_
      have hsum2 : (∑ i ∈ Finset.range 2,
          (i : ℝ) * ((i - 1 : ℕ) : ℝ) *
            (logarithmicMixingGroup hα0 hα1 π).eventSize.real {i}) = 0 := by
        simp [Finset.sum_range_succ]
      rw [hsum2, sub_zero]
      exact hts
    refine (hts'.congr_fun fun c ↦ ?_).tsum_eq
    rw [smul_eq_mul, mul_comm]
  have hμ : (logarithmicMixingGroup hα0 hα1 π).meanSize ≠ 0 :=
    (logarithmicMixingGroup hα0 hα1 π).meanSize_pos.ne'
  rw [fairComparisonProb_def, hfac_eq]
  field_simp [hμ, hα0.ne']

/-- For a fixed event size $C \equiv c_0$ ($c_0 \ge 2$), the effective macro reproduction number
$R_e$ under the inverse-size infection probability $\pi_c = 2/c$ is identical to $R_e$ under the
constant infection probability $\pi_c \equiv 2/c_0$. -/
theorem effectiveReprodNumber_fixedMixingGroup_inverseSize (c₀ : ℕ) (hc₀ : 2 ≤ c₀)
    {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    effectiveReprodNumber (fixedMixingGroup c₀ hc₀ inverseSizeInfectProb) β γ δ p =
      effectiveReprodNumber
        (fixedMixingGroup c₀ hc₀ (fun _ ↦ inverseSizeInfectProb c₀)) β γ δ p := by
  let M₁ := fixedMixingGroup c₀ hc₀ inverseSizeInfectProb
  let M₂ := fixedMixingGroup c₀ hc₀ (fun _ ↦ inverseSizeInfectProb c₀)
  have hmix : M₁.mixedBinomial = M₂.mixedBinomial := by
    refine Measure.ext_of_measureReal_singleton fun i ↦ ?_
    rw [M₁.mixedBinomial_real_singleton i, M₂.mixedBinomial_real_singleton i]
    have hμ : M₁.meanSize = M₂.meanSize := by
      simp [M₁, M₂]
    rw [hμ]
    congr 1
    refine tsum_congr fun c ↦ ?_
    by_cases hc : c = c₀
    · subst hc
      rfl
    · have hreal : M₁.eventSize.real {c} = 0 := by
        simp [M₁, fixedMixingGroup_def, Measure.real,
          Measure.dirac_apply' _ (measurableSet_singleton c), hc]
      have hreal2 : M₂.eventSize.real {c} = 0 := by
        simp [M₂, fixedMixingGroup_def, Measure.real,
          Measure.dirac_apply' _ (measurableSet_singleton c), hc]
      simp [hreal, hreal2]
  have : HasFiniteOffspringMean M₁.mixedBinomial :=
    M₁.hasFiniteOffspringMean_mixedBinomial_of_integrable_sq
      (integrable_sq_fixedMixingGroup c₀ hc₀ _)
  have : HasFiniteOffspringMean M₂.mixedBinomial :=
    M₂.hasFiniteOffspringMean_mixedBinomial_of_integrable_sq
      (integrable_sq_fixedMixingGroup c₀ hc₀ _)
  rw [effectiveReprodNumber_eq_tsum_absorptionTime M₁ hβ hγδ p,
    effectiveReprodNumber_eq_tsum_absorptionTime M₂ hβ hγδ p]
  have hμ : M₁.meanSize = M₂.meanSize := by simp [M₁, M₂]
  rw [hμ, hmix]

/-- Relative reduction $r = \frac{R_0^{(\mathrm{diag})} - R_e}{R_0^{(\mathrm{diag})}}$ in the
reproduction number due to sideward contact tracing. -/
def relativeReduction (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : ℝ :=
  (diagnosisBasicReprodNumber M β γ δ - effectiveReprodNumber M β γ δ p) /
    diagnosisBasicReprodNumber M β γ δ

/-- Definitional unfolding of `Papers.arxiv_2407_11622.relativeReduction`. -/
theorem relativeReduction_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    relativeReduction M β γ δ p =
      (diagnosisBasicReprodNumber M β γ δ - effectiveReprodNumber M β γ δ p) /
        diagnosisBasicReprodNumber M β γ δ := rfl

/-- Scale invariance with respect to $\beta > 0$: for $\beta > 0$, $\gamma + \delta > 0$, and
$\mathbb{E}[\tilde{Z}] > 0$,
$r = 1 - \frac{\mathbb{E}[N]}{\mathbb{E}[\tilde{Z}]}$ is independent of $\beta$. -/
theorem relativeReduction_eq_one_sub_div (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] (hmean : 0 < M.meanOffspring)
    {β γ δ : ℝ} (hβ : 0 < β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    relativeReduction M β γ δ p =
      1 - ProbabilityTheory.offspringMean (absorptionTimeLaw M.mixedBinomial γ δ p) /
        M.meanOffspring := by
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hR0 : 0 < diagnosisBasicReprodNumber M β γ δ := by
    rw [diagnosisBasicReprodNumber_def]
    positivity
  rw [relativeReduction_def, effectiveReprodNumber_eq_mul_offspringMean M hβ.le hγδ p,
    diagnosisBasicReprodNumber_def]
  field_simp [hR0.ne', hμ.ne', hmean.ne', hβ.ne', hγδ.ne']

/-- The relative reduction $r$ lies in $[0, 1]$ whenever $R_0^{(\mathrm{diag})} > 0$. -/
theorem relativeReduction_mem_Icc (M : MixingGroup) [HasFiniteOffspringMean M.mixedBinomial]
    {β γ δ : ℝ} (hβ : 0 < β) (hγδ : 0 < γ + δ) (hmean : 0 < M.meanOffspring)
    (p : unitInterval) :
    relativeReduction M β γ δ p ∈ Icc (0 : ℝ) 1 := by
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hR0 : 0 < diagnosisBasicReprodNumber M β γ δ := by
    rw [diagnosisBasicReprodNumber_def]
    positivity
  have hRe_nn : 0 ≤ effectiveReprodNumber M β γ δ p := effectiveReprodNumber_nonneg M β γ δ p
  have hRe_le : effectiveReprodNumber M β γ δ p ≤ diagnosisBasicReprodNumber M β γ δ :=
    effectiveReprodNumber_le_diagnosisBasicReprodNumber M hβ.le hγδ p
  rw [relativeReduction_def]
  refine ⟨div_nonneg (sub_nonneg.mpr hRe_le) hR0.le, (div_le_one hR0).mpr ?_⟩
  linarith

/-- At $p = 0$ (no sideward contact tracing), the relative reduction vanishes ($r = 0$). -/
@[simp, grind =]
theorem relativeReduction_zero_tracing (M : MixingGroup) [HasFiniteOffspringMean M.mixedBinomial]
    {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) :
    relativeReduction M β γ δ 0 = 0 := by
  rw [relativeReduction_def, effectiveReprodNumber_zero_tracing M hβ hγδ, sub_self, zero_div]

/-- Monotonicity of the relative reduction $r$ in the contact-tracing probability $p \in [0, 1]$:
higher tracing probability yields a larger relative reduction in $R_e$. -/
theorem monotone_relativeReduction_tracingProb (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 < β) (hγδ : 0 < γ + δ)
    (hmean : 0 < M.meanOffspring) :
    Monotone (fun p : unitInterval ↦ relativeReduction M β γ δ p) := by
  intro p₁ p₂ hp
  dsimp only
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have hR0 : 0 < diagnosisBasicReprodNumber M β γ δ := by
    rw [diagnosisBasicReprodNumber_def]
    positivity
  have hant := antitone_effectiveReprodNumber_tracingProb M hβ.le hγδ hp
  rw [relativeReduction_def, relativeReduction_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hant _) hR0.le

/-- Antitonicity of $R_e$ as a function of the diagnosis fraction $q = \delta / (\gamma + \delta)
\in [0, 1)$ (so $\delta = \gamma q / (1 - q)$) when $\gamma > 0$. -/
theorem antitoneOn_effectiveReprodNumber_diagFraction (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (p : unitInterval) :
    AntitoneOn (fun q : ℝ ↦ effectiveReprodNumber M β γ (γ * q / (1 - q)) p) (Ico 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hq
  dsimp only
  have h1q₁ : 0 < 1 - q₁ := sub_pos.mpr hq₁.2
  have h1q₂ : 0 < 1 - q₂ := sub_pos.mpr hq₂.2
  have hδ₁ : 0 ≤ γ * q₁ / (1 - q₁) := div_nonneg (mul_nonneg hγ.le hq₁.1) h1q₁.le
  have hδ₂ : 0 ≤ γ * q₂ / (1 - q₂) := div_nonneg (mul_nonneg hγ.le hq₂.1) h1q₂.le
  have hδ_le : γ * q₁ / (1 - q₁) ≤ γ * q₂ / (1 - q₂) := by
    rw [div_le_div_iff₀ h1q₁ h1q₂]
    nlinarith [hγ.le]
  exact antitoneOn_effectiveReprodNumber_diagRate M hβ hγ p hδ₁ hδ₂ hδ_le

/-- Concrete baseline verification for geometric mixing events with mean $\mu_C = 20$
($\alpha = 1/19$), $\gamma = 1/7$, $\beta = 3/266$, and $\pi_c = 2/c$: $R_0 = 3$. -/
theorem sectionSix_geometric_baseline_R0 :
    let α : unitInterval := ⟨1 / 19, by norm_num, by norm_num⟩
    have hα : α ≠ 0 := by
      intro h
      have := congrArg Subtype.val h
      norm_num [α] at this
    let M := geometricMixingGroup hα inverseSizeInfectProb
    M.meanSize = 20 ∧ basicReprodNumber M (3 / 266) (1 / 7) = 3 := by
  intro α hα M
  have hμ : M.meanSize = 20 := by
    rw [meanSize_geometricMixingGroup]
    norm_num [α]
  refine ⟨hμ, ?_⟩
  rw [basicReprodNumber_inverseSize M rfl, hμ]
  norm_num

/-- Concrete baseline verification for geometric mixing events with mean $\mu_C = 5$
($\alpha = 1/4$), $\delta = \gamma = 1/7$, $\beta = 3/28$, and $\pi_c = 2/c$:
$R_0^{(\mathrm{diag})} = 3$. -/
theorem sectionSix_diagnosis_baseline_R0 :
    let α : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    have hα : α ≠ 0 := by
      intro h
      have := congrArg Subtype.val h
      norm_num [α] at this
    let M := geometricMixingGroup hα inverseSizeInfectProb
    M.meanSize = 5 ∧ diagnosisBasicReprodNumber M (3 / 28) (1 / 7) (1 / 7) = 3 := by
  intro α hα M
  have hμ : M.meanSize = 5 := by
    rw [meanSize_geometricMixingGroup]
    norm_num [α]
  refine ⟨hμ, ?_⟩
  rw [diagnosisBasicReprodNumber_inverseSize M rfl, hμ]
  norm_num

end RemarksAndReduction

end Papers.arxiv_2407_11622
