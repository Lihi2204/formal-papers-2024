module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Can a rudderless
   species survive?", arXiv:2403.13874, https://arxiv.org/abs/2403.13874. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13874.MeanOffspring
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import Mathlib.Analysis.Analytic.Binomial

/-!
# Main Survival Phase Transition Theorem and Random-Walk Applications

This module formalizes the main theorem and applications of Rinaldo B. Schinazi, *Can a rudderless
species survive?* (`arXiv:2403.13874v1`):

1. **Theorem 1 (`theorem_one_subcritical_or_critical`, `theorem_one_supercritical`,
   `theorem_one`)**:
   - If the return probability $\beta = \mathrm{returnProb}\,\kappa\,O \le 1/2$, then the branching
     Markov chain $\mathbf{Y}$ dies out almost surely for every $\alpha \in (0, 1)$.
   - If $\beta > 1/2$, there exists a critical survival parameter $\alpha_c \in (0, 1)$ such that
     $\mathbf{Y}$ has strictly positive survival probability for every $\alpha \in (\alpha_c, 1]$,
     and dies out almost surely for every $\alpha \in (0, \alpha_c]$.
2. **Recurrent-chain corollary (`recurrent_survives`, `recurrent_survives_of_isIrreducible`)**:
   - If the underlying Markov chain $\mathbf{X}$ is recurrent ($\beta = 1$), survival is always
     possible above a critical threshold $\alpha_c \in (0, 1)$.
3. **Biased nearest-neighbor walk on $\mathbb{Z}$ (Lebensztayn & Pereira 2023; Grimmett &
   Stirzaker 2001)**:
   - `returnProb_integerWalk`: for the nearest-neighbor random walk on $\mathbb{Z}$ with step-right
     probability $p \in [0, 1]$, $\beta = 1 - |1 - 2p|$.
   - `half_lt_returnProb_integerWalk_iff` and `theorem_one_integerWalk`: $\beta > 1/2$ if and
     only if $1/4 < p < 3/4$, recovering the Lebensztayn–Pereira survival window.

## Main declarations

- `Papers.«arxiv-2403.13874».theorem_one_subcritical_or_critical`,
  `Papers.«arxiv-2403.13874».theorem_one_supercritical`,
  `Papers.«arxiv-2403.13874».theorem_one`: Theorem 1 of the paper.
- `Papers.«arxiv-2403.13874».recurrent_survives`,
  `Papers.«arxiv-2403.13874».recurrent_survives_of_isIrreducible`: recurrent Markov chain
  corollary from Section 1.
- `Papers.«arxiv-2403.13874».returnProb_integerWalk`,
  `Papers.«arxiv-2403.13874».half_lt_returnProb_integerWalk_iff`,
  `Papers.«arxiv-2403.13874».theorem_one_integerWalk`: exact return probability
  $\beta = 1 - |1 - 2p|$ and survival phase transition on $\mathbb{Z}$.

## Source correspondence

- `main.tex` (`arXiv:2403.13874v1`), Section 1 (`The model`,
  lines 56–64) and Section 2 (`Proof of Theorem 1`, lines 89–105).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2403_13874

section TheoremOne

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

local instance instMeasurableSingletonClassOptionMT :
    MeasurableSingletonClass (Option S) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => by
      have h := Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
      simpa using h

private lemma killedKernel_one_step_none_null (κ : Kernel S S) [IsMarkovKernel κ]
    (O : S) (α : ℝ) (k : ℕ) :
    markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)
      {path : ℕ → Option S | path (k + 1) = none ∧ path (k + 2) ≠ none} = 0 := by
  have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
    (Measure.dirac (some O)) (killedKernel κ O α) (k + 1)
  have hmeas_s : MeasurableSet (({none} : Set (Option S)) ×ˢ ({none} : Set (Option S))ᶜ) :=
    Option.measurableSet_none.prod Option.measurableSet_none.compl
  have hpre : (fun path : ℕ → Option S => (path (k + 1), path (k + 2))) ⁻¹'
      (({none} : Set (Option S)) ×ˢ ({none} : Set (Option S))ᶜ) =
      {path : ℕ → Option S | path (k + 1) = none ∧ path (k + 2) ≠ none} := by
    ext path
    simp
  rw [← hpre, ← Measure.map_apply
    ((measurable_pi_apply (k + 1)).prodMk (measurable_pi_apply (k + 2))) hmeas_s,
    hpair, Measure.compProd_apply hmeas_s]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards with x
  by_cases hx : x = none
  · subst hx
    simp [killedKernel_none]
  · have hpre_empty :
        Prod.mk x ⁻¹' (({none} : Set (Option S)) ×ˢ ({none} : Set (Option S))ᶜ) = ∅ := by
      ext y
      simp [hx]
    rw [hpre_empty]
    simp

private lemma ae_cemetery_after_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (α : ℝ) :
    ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α),
      ∀ n : ℕ, path 1 = none → path (n + 1) = none := by
  have hstep : ∀ k : ℕ,
      ∀ᵐ path ∂markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α),
        path (k + 1) = none → path (k + 2) = none := fun k => by
    rw [ae_iff]
    have heq : {path : ℕ → Option S | ¬ (path (k + 1) = none → path (k + 2) = none)} =
        {path : ℕ → Option S | path (k + 1) = none ∧ path (k + 2) ≠ none} := by
      ext path
      simp [not_imp]
    rw [heq]
    exact killedKernel_one_step_none_null κ O α k
  filter_upwards [ae_all_iff.mpr hstep] with path hall n h1
  induction n with
  | zero => exact h1
  | succ m ih => exact hall m ih

/-- For `α ∈ [0, 1)`, the probability of producing zero offspring is at least `1 - α > 0`,
so the probability of producing a single child is strictly less than `1`. -/
private lemma offspringMeasure_real_singleton_one_lt_one (κ : Kernel S S) [IsMarkovKernel κ]
    (O : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (offspringMeasure κ O α).real {1} < 1 := by
  have hzero_ge : ENNReal.ofReal (1 - α) ≤ offspringMeasure κ O α {0} := by
    have h1_prob : markovChainLaw (Measure.dirac (some O)) (killedKernel κ O α)
        {path : ℕ → Option S | path 1 = none} = ENNReal.ofReal (1 - α) := by
      rw [Measure.markovChainLaw_setOf_apply_eq_comp,
        Measure.dirac_bind ((killedKernel κ O α ^ 1).measurable), pow_one,
        killedKernel_some κ O hα0 hα1.le O]
      have hsome_none : (some : S → Option S) ⁻¹' ({none} : Set (Option S)) = ∅ := by
        ext s
        simp
      simp [Measure.map_apply Option.measurable_some Option.measurableSet_none, hsome_none]
    rw [← h1_prob, offspringMeasure_def,
      Measure.map_apply (measurable_pathReturnCount O) (measurableSet_singleton 0)]
    refine measure_mono_ae ?_
    filter_upwards [ae_cemetery_after_one κ O α] with path habs h1
    simp only [Set.mem_preimage, Set.mem_singleton_iff, pathReturnCount_def]
    have hemp : {n : ℕ | path (n + 1) = some O} = ∅ := by
      ext n
      simp [habs n h1]
    simp [hemp]
  have hsum_le : offspringMeasure κ O α {0} + offspringMeasure κ O α {1} ≤ 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton 1)]
    simpa using prob_le_one (μ := offspringMeasure κ O α) (s := {0} ∪ {1})
  have hreal_sum :
      (offspringMeasure κ O α).real {0} + (offspringMeasure κ O α).real {1} ≤ 1 := by
    rw [Measure.real, Measure.real,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hsum_le)
  have hreal_zero : 1 - α ≤ (offspringMeasure κ O α).real {0} := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (sub_nonneg.mpr hα1.le)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hzero_ge
  linarith

/-- **Theorem 1, part (i)** (`arXiv:2403.13874v1`, Section 1): if the return probability
$\beta = \mathrm{returnProb}\,\kappa\,O \le 1/2$, then the branching Markov chain $\mathbf{Y}$
dies out almost surely (`bmcExtinctionProb κ O α = 1` and `bmcSurvivalProb κ O α = 0`) for every
$\alpha \in (0, 1)$. -/
theorem theorem_one_subcritical_or_critical (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (hβ : returnProb κ O ≤ 1 / 2) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    bmcExtinctionProb κ O α = 1 ∧ bmcSurvivalProb κ O α = 0 := by
  have hsub := isSubcriticalOffspring_of_returnProb_le_half κ O hβ hα.1 hα.2
  rw [bmcExtinctionProb_eq_gwExtinctionProb κ O hα.1.le hα.2,
    bmcSurvivalProb_eq_gwSurvivalProb κ O hα.1.le hα.2]
  exact ⟨ProbabilityTheory.gwExtinctionProb_eq_one_of_isSubcriticalOffspring _,
    ProbabilityTheory.gwSurvivalProb_eq_zero_of_isSubcriticalOffspring _⟩

/-- **Theorem 1, part (ii)** (`arXiv:2403.13874v1`, Section 1): if the return probability
$\beta = \mathrm{returnProb}\,\kappa\,O > 1/2$, there exists $\alpha_c \in (0, 1)$ such that
$\mathbf{Y}$ has strictly positive survival probability (`0 < bmcSurvivalProb κ O α`) for all
$\alpha \in (\alpha_c, 1]$, and dies out almost surely (`bmcExtinctionProb κ O α = 1` and
`bmcSurvivalProb κ O α = 0`) for all $\alpha \in (0, \alpha_c]$. -/
theorem theorem_one_supercritical (κ : Kernel S S) [IsMarkovKernel κ] (O : S)
    (hβ : 1 / 2 < returnProb κ O) :
    ∃ α_c ∈ Set.Ioo (0 : ℝ) 1,
      (∀ α ∈ Set.Ioc α_c 1, 0 < bmcSurvivalProb κ O α) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α_c,
        bmcExtinctionProb κ O α = 1 ∧ bmcSurvivalProb κ O α = 0) := by
  obtain ⟨α_c, hα_c, hμ_eq, hsup, hsub⟩ :=
    exists_critical_alpha_of_half_lt_returnProb κ O hβ
  refine ⟨α_c, hα_c, ?_, ?_⟩
  · intro α hα
    rcases eq_or_lt_of_le hα.2 with rfl | hlt1
    · rw [bmcSurvivalProb_one]
      exact zero_lt_one
    · have hα0 : 0 ≤ α := (lt_trans hα_c.1 hα.1).le
      have hsuper := hsup α ⟨hα.1, hlt1⟩
      rw [bmcSurvivalProb_eq_gwSurvivalProb κ O hα0 hlt1]
      exact ProbabilityTheory.gwSurvivalProb_pos_of_isSupercriticalOffspring _
  · intro α hα
    rcases eq_or_lt_of_le hα.2 with h_eq | hlt_c
    · rw [h_eq]
      have hfin := hasFiniteOffspringMean_offspringMeasure_of_lt_one κ O hα_c.1.le hα_c.2
      have hcrit : ProbabilityTheory.IsCriticalOffspring (offspringMeasure κ O α_c) :=
        ⟨hfin, hμ_eq⟩
      have h1_lt := offspringMeasure_real_singleton_one_lt_one κ O hα_c.1.le hα_c.2
      rw [bmcExtinctionProb_eq_gwExtinctionProb κ O hα_c.1.le hα_c.2,
        bmcSurvivalProb_eq_gwSurvivalProb κ O hα_c.1.le hα_c.2]
      exact ⟨ProbabilityTheory.gwExtinctionProb_eq_one_of_isCriticalOffspring _ h1_lt,
        ProbabilityTheory.gwSurvivalProb_eq_zero_of_isCriticalOffspring _ h1_lt⟩
    · have hsub_α := hsub α ⟨hα.1, hlt_c⟩
      have hlt1 : α < 1 := lt_trans hlt_c hα_c.2
      rw [bmcExtinctionProb_eq_gwExtinctionProb κ O hα.1.le hlt1,
        bmcSurvivalProb_eq_gwSurvivalProb κ O hα.1.le hlt1]
      exact ⟨ProbabilityTheory.gwExtinctionProb_eq_one_of_isSubcriticalOffspring _,
        ProbabilityTheory.gwSurvivalProb_eq_zero_of_isSubcriticalOffspring _⟩

/-- **Theorem 1** (`arXiv:2403.13874v1`, Section 1): complete phase transition for survival of
the branching Markov chain $\mathbf{Y}$ governed by the return probability
$\beta = \mathrm{returnProb}\,\kappa\,O$. -/
theorem theorem_one (κ : Kernel S S) [IsMarkovKernel κ] (O : S) :
    (returnProb κ O ≤ 1 / 2 →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        bmcExtinctionProb κ O α = 1 ∧ bmcSurvivalProb κ O α = 0) ∧
    (1 / 2 < returnProb κ O →
      ∃ α_c ∈ Set.Ioo (0 : ℝ) 1,
        (∀ α ∈ Set.Ioc α_c 1, 0 < bmcSurvivalProb κ O α) ∧
        (∀ α ∈ Set.Ioc (0 : ℝ) α_c,
          bmcExtinctionProb κ O α = 1 ∧ bmcSurvivalProb κ O α = 0)) :=
  ⟨fun hβ _ hα => theorem_one_subcritical_or_critical κ O hβ hα,
   fun hβ => theorem_one_supercritical κ O hβ⟩

/-- **Recurrent-chain corollary** (`arXiv:2403.13874v1`, Section 1, line 63): if state `O` is
recurrent for `κ` ($\beta = 1$), there exists $\alpha_c \in (0, 1)$ above which $\mathbf{Y}$
survives with positive probability and at or below which $\mathbf{Y}$ dies out almost surely. -/
theorem recurrent_survives (κ : Kernel S S) [IsMarkovKernel κ] (O : S) (hrec : κ.IsRecurrent O) :
    ∃ α_c ∈ Set.Ioo (0 : ℝ) 1,
      (∀ α ∈ Set.Ioc α_c 1, 0 < bmcSurvivalProb κ O α) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α_c,
        bmcExtinctionProb κ O α = 1 ∧ bmcSurvivalProb κ O α = 0) := by
  have hβ : returnProb κ O = 1 := (returnProb_eq_one_iff κ O).mpr hrec
  exact theorem_one_supercritical κ O (by linarith)

/-- **Irreducible recurrent-chain corollary** (`arXiv:2403.13874v1`, Section 1, line 63): if `κ`
is an irreducible Markov kernel and some state `x` is recurrent, then from any starting birth site
`O` survival is possible above a critical $\alpha_c \in (0, 1)$. -/
theorem recurrent_survives_of_isIrreducible
    (κ : Kernel S S) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    {x : S} (hx : κ.IsRecurrent x) (O : S) :
    ∃ α_c ∈ Set.Ioo (0 : ℝ) 1,
      (∀ α ∈ Set.Ioc α_c 1, 0 < bmcSurvivalProb κ O α) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α_c,
        bmcExtinctionProb κ O α = 1 ∧ bmcSurvivalProb κ O α = 0) :=
  recurrent_survives κ O ((Kernel.isRecurrent_iff_isRecurrent x O).mp hx)

end TheoremOne

section IntegerWalkApplication

private lemma ring_choose_half_add_sub_one (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n = (n.centralBinom : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Ring.choose_eq_prod_fin_div_factorial]
    have hprod : (∏ i : Fin (k + 1), ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 - (i : ℝ))) =
        ((2 * (k : ℝ) + 1) / 2) *
          ∏ j : Fin k, ((1 / 2 : ℝ) + (k : ℝ) - 1 - (j : ℝ)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · push_cast
        simp
        ring
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
    rw [hprod, Nat.factorial_succ, Nat.cast_mul]
    have hsplit :
        (((2 * (k : ℝ) + 1) / 2) * ∏ j : Fin k, ((1 / 2 : ℝ) + (k : ℝ) - 1 - (j : ℝ))) /
          ((k + 1 : ℝ) * (k.factorial : ℝ)) =
        ((2 * (k : ℝ) + 1) / (2 * (k + 1 : ℝ))) *
          ((∏ j : Fin k, ((1 / 2 : ℝ) + (k : ℝ) - 1 - (j : ℝ))) / (k.factorial : ℝ)) := by
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    push_cast
    rw [hsplit, ← Ring.choose_eq_prod_fin_div_factorial, ih]
    have hcb : ((k + 1).centralBinom : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) / (k + 1 : ℝ) := by
      have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.succ_mul_centralBinom_succ k)
      push_cast at h
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    rw [hcb, pow_succ]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private lemma tsum_centralBinom_mul_pow_eq_inv_abs {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_ne : p ≠ 1 / 2) :
    (∑' n : ℕ, (n.centralBinom : ℝ) * (p * (1 - p)) ^ n) = 1 / |1 - 2 * p| := by
  set x : ℝ := 4 * p * (1 - p)
  have hx_eq : 1 - x = (1 - 2 * p) ^ 2 := by
    dsimp [x]
    ring
  have hx0 : 0 ≤ x := by
    dsimp [x]
    nlinarith
  have h12_ne : 1 - 2 * p ≠ 0 := by
    intro h
    apply hp_ne
    linarith
  have hx1 : x < 1 := by
    have hsq : 0 < (1 - 2 * p) ^ 2 := sq_pos_of_ne_zero h12_ne
    linarith
  have hx_ball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_of_nonneg hx0]
    exact ENNReal.ofReal_lt_one.mpr hx1
  have hfps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hx_ball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ring_choose_half_add_sub_one, zero_add] at hfps
  have hterm : (fun n : ℕ => ((n.centralBinom : ℝ) / 4 ^ n) * x ^ n) =
      fun n : ℕ => (n.centralBinom : ℝ) * (p * (1 - p)) ^ n := by
    ext n
    dsimp [x]
    rw [mul_assoc, mul_pow]
    field_simp
  rw [hterm] at hfps
  have hrpow : (1 - x) ^ (1 / 2 : ℝ) = |1 - 2 * p| := by
    rw [hx_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  rw [hrpow] at hfps
  exact hfps.tsum_eq

/-- **Return probability of the biased nearest-neighbor walk on $\mathbb{Z}$** (Grimmett &
Stirzaker 2001; Lebensztayn & Pereira 2023; `arXiv:2403.13874v1`, Section 1, line 61): for
`integerWalk p` on $\mathbb{Z}$ with step-right probability $p \in [0, 1]$ and any starting
site $O \in \mathbb{Z}$, $\beta = 1 - |1 - 2p|$. -/
theorem returnProb_integerWalk (p : unitInterval) (O : ℤ) :
    returnProb (integerWalk p) O = 1 - |1 - 2 * (p : ℝ)| := by
  by_cases hp_half : (p : ℝ) = 1 / 2
  · have hrec : (integerWalk p).IsRecurrent O := (integerWalk_isRecurrent_iff p O).mpr hp_half
    have hβ : returnProb (integerWalk p) O = 1 := (returnProb_eq_one_iff (integerWalk p) O).mpr hrec
    rw [hβ, hp_half]
    norm_num
  · have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have hβ0 : 0 ≤ returnProb (integerWalk p) O := (returnProb_mem_Icc (integerWalk p) O).1
    have hβ1 : returnProb (integerWalk p) O ≤ 1 := (returnProb_mem_Icc (integerWalk p) O).2
    have h12_ne : 1 - 2 * (p : ℝ) ≠ 0 := by
      intro h
      apply hp_half
      linarith
    have habs_pos : 0 < |1 - 2 * (p : ℝ)| := abs_pos.mpr h12_ne
    have hgreen := Kernel.tsum_pow_apply_singleton_self (integerWalk p) O
    rw [integerWalk_tsum_pow_apply_self p O, ← ofReal_returnProb] at hgreen
    have hsumm : Summable fun n : ℕ =>
        (n.centralBinom : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ n :=
      TauCeti.summable_centralBinom_mul_pow_iff.mpr
        (by rw [abs_of_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1))]
            have hsq : 0 < (1 - 2 * (p : ℝ)) ^ 2 := sq_pos_of_ne_zero h12_ne
            nlinarith)
    have htsum_enn :
        (∑' n : ℕ, (n.centralBinom : ℝ≥0∞) *
          ((unitInterval.toNNReal p * (1 - unitInterval.toNNReal p) : NNReal) : ℝ≥0∞) ^ n) =
        ENNReal.ofReal (1 / |1 - 2 * (p : ℝ)|) := by
      rw [← tsum_centralBinom_mul_pow_eq_inv_abs hp0 hp1 hp_half,
        ENNReal.ofReal_tsum_of_nonneg
          (fun n => mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) _)) hsumm]
      refine tsum_congr fun n => ?_
      have hp_nn : unitInterval.toNNReal p ≤ 1 := by exact_mod_cast hp1
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (mul_nonneg hp0 (sub_nonneg.mpr hp1)),
        ← ENNReal.ofReal_coe_nnreal]
      simp [NNReal.coe_sub hp_nn]
    rw [htsum_enn, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hβ0] at hgreen
    have hlt1 : returnProb (integerWalk p) O < 1 :=
      (returnProb_lt_one_iff (integerWalk p) O).mpr
        ((integerWalk_isTransient_iff p O).mpr hp_half)
    rw [← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hlt1)] at hgreen
    have heq_real := (ENNReal.ofReal_eq_ofReal_iff
      (inv_nonneg.mpr (sub_nonneg.mpr hβ1)) (div_nonneg zero_le_one habs_pos.le)).1 hgreen.symm
    have hinv_eq : 1 - returnProb (integerWalk p) O = |1 - 2 * (p : ℝ)| := by
      rw [one_div] at heq_real
      exact inv_inj.mp heq_real
    linarith

/-- **Lebensztayn–Pereira (2023) threshold condition** (`arXiv:2403.13874v1`, Section 1, line 61):
for the nearest-neighbor random walk on $\mathbb{Z}$ with right-jump probability $p \in [0, 1]$,
$\beta = 1 - |1 - 2p| > 1/2$ if and only if $1/4 < p < 3/4$. -/
theorem half_lt_returnProb_integerWalk_iff (p : unitInterval) (O : ℤ) :
    1 / 2 < returnProb (integerWalk p) O ↔ 1 / 4 < (p : ℝ) ∧ (p : ℝ) < 3 / 4 := by
  rw [returnProb_integerWalk p O]
  constructor
  · intro h
    have habs : |1 - 2 * (p : ℝ)| < 1 / 2 := by linarith
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have habs : |1 - 2 * (p : ℝ)| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

/-- **Lebensztayn–Pereira (2023) survival characterization on $\mathbb{Z}$**
(`arXiv:2403.13874v1`, Section 1, lines 61–62): for the branching nearest-neighbor walk on
$\mathbb{Z}$ with step-right probability $p \in [0, 1]$, survival is possible for some
$\alpha \in (0, 1)$ if and only if $1/4 < p < 3/4$. -/
theorem theorem_one_integerWalk (p : unitInterval) (O : ℤ) :
    (∃ α ∈ Set.Ioo (0 : ℝ) 1, 0 < bmcSurvivalProb (integerWalk p) O α) ↔
      1 / 4 < (p : ℝ) ∧ (p : ℝ) < 3 / 4 := by
  rw [← half_lt_returnProb_integerWalk_iff p O]
  constructor
  · rintro ⟨α, hα, hsurv⟩
    by_contra hle
    have h0 := (theorem_one_subcritical_or_critical (integerWalk p) O (not_lt.mp hle) hα).2
    linarith
  · intro hβ
    obtain ⟨α_c, hα_c, hsup, _⟩ := theorem_one_supercritical (integerWalk p) O hβ
    obtain ⟨α, hα_gt, hα_lt⟩ := exists_between hα_c.2
    exact ⟨α, ⟨lt_trans hα_c.1 hα_gt, hα_lt⟩, hsup α ⟨hα_gt, hα_lt.le⟩⟩

end IntegerWalkApplication

end Papers.arxiv_2403_13874
