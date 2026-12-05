module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cholaquidis, Emilien Joly,
   Leonardo Moreno, "GROS: A General Robust Aggregation Strategy", arXiv:2402.15442,
   https://arxiv.org/abs/2402.15442. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15442.Misspecification

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# General Robust Aggregation Strategy (GROS): Heavy-Tailed Multi-Armed Bandits (Section 4.2)

This module formalizes the estimator and concentration foundations of Section 4.2 (*Bandits*) of
*GROS: A General Robust Aggregation Strategy* in Lean with standard axioms (logarithmic regret
theorems and Robust UCB policy bounds build on this module in
`Papers/arxiv_2402_15442/BanditRegret.lean`):

- **Stochastic multi-armed bandit primitives**: arm pull counts `armPullCount` ($N_{t,j}$),
  suboptimality gaps `armGap` ($\Delta_i$), pseudo-regret `banditPseudoRegret` ($R_T$), and
  the exact pull-count regret decomposition identity $R_T = \sum_i \Delta_i \mathbb{E}[N_{T,i}]$.
- **UCB and Robust UCB indices**: the classical UCB index (`\eqref{UCB0}`), Bubeck--Cesa-Bianchi--
  Lugosi Assumption 1 (`FulfillsRobustMeanAssumption`, `\eqref{cond1}` and `\eqref{cond3}`), and
  the Robust UCB index (`rucbIndex`).
- **Repaired Remark `\label{bandits}` and exact counterexample to `c = 16`**:
  - Under i.i.d. arm observations with mean $\mu$ and variance at most $v$, GROS with
    $K = \lceil 8 \log(\delta^{-1}) \rceil$ groups of size $\ell = n / K$ satisfies Assumption 1
    at $\epsilon = 1$ with exact radius $4 \sqrt{K v / n}$ when $n = K \ell$ (`c = 256` for all
    $\delta \in (0, 1)$, `gros_fulfillsRobustMean_repaired`), and for all arbitrary sample sizes
    $n \ge \lceil 8 \log(\delta^{-1}) \rceil$ via uniform truncated blocks `unbalancedBlock`
    (`c = 512` for all $\delta \in (0, 1)$, `gros_fulfillsRobustMeanAssumption`).
  - Conversely, the paper's claimed constant $c = 16$ in Remark `\label{bandits}` is false:
    for $K = 61$, $\ell = 1$, $n = 61$, $\delta = \exp(-61/8) \in (0, 1)$, and the two-point i.i.d.
    distribution $\frac{9}{13}\delta_{-2/3} + \frac{4}{13}\delta_{3/2}$ of mean $0$ and variance
    $1$, `grosEstimator` exceeds $\sqrt{16 \log(\delta^{-1}) / n} = \sqrt{2}$ with probability
    strictly greater than $\delta$ (`not_gros_fulfillsRobustMean_c16`).

## Main declarations

- `Papers.arxiv_2402_15442.armPullCount`,
  `Papers.arxiv_2402_15442.armGap`,
  `Papers.arxiv_2402_15442.banditPseudoRegret`,
  `Papers.arxiv_2402_15442.banditPseudoRegret_eq_sum_gap_mul_expected_pullCount`: pull counts,
  suboptimality gaps, pseudo-regret, and exact regret decomposition.
- `Papers.arxiv_2402_15442.ucbIndex`,
  `Papers.arxiv_2402_15442.FulfillsRobustMeanAssumption`,
  `Papers.arxiv_2402_15442.rucbIndex`: classical UCB index, Assumption 1, and Robust UCB index.
- `Papers.arxiv_2402_15442.unbalancedBlock`,
  `Papers.arxiv_2402_15442.grosBanditMeanEstimator`,
  `Papers.arxiv_2402_15442.gros_fulfillsRobustMean_exact_group`,
  `Papers.arxiv_2402_15442.gros_fulfillsRobustMean_repaired`,
  `Papers.arxiv_2402_15442.gros_fulfillsRobustMean_unbalanced_bound`,
  `Papers.arxiv_2402_15442.gros_fulfillsRobustMean_unbalanced`,
  `Papers.arxiv_2402_15442.gros_fulfillsRobustMeanAssumption`: exact GROS confidence bounds,
  repaired Remark `\label{bandits}` constants $c = 256$ (exact multiples) and $c = 512$ (arbitrary
  $n \ge \lceil 8 \log(\delta^{-1}) \rceil$) across all $\delta \in (0, 1)$.
- `Papers.arxiv_2402_15442.not_gros_fulfillsRobustMean_c16`: two-point variance-$1$
  counterexample refuting $c = 16$.

## Source correspondence

From `manuscript.tex` (Section 4.2, lines 328–385):

- Multi-armed bandit regret and UCB (`\eqref{UCB0}`, lines 331–342): `armPullCount`, `armGap`,
  `banditPseudoRegret`, `banditPseudoRegret_eq_sum_gap_mul_expected_pullCount`, `ucbIndex`.
- Assumption 1 (`\eqref{cond1}`, `\eqref{cond3}`, lines 346–354): `FulfillsRobustMeanAssumption`.
- Remark `\label{bandits}` (line 356): `unbalancedBlock`, `grosBanditMeanEstimator`,
  `gros_fulfillsRobustMean_exact_group`, `gros_fulfillsRobustMean_repaired`,
  `gros_fulfillsRobustMean_unbalanced_bound`, `gros_fulfillsRobustMean_unbalanced`,
  `gros_fulfillsRobustMeanAssumption`, `not_gros_fulfillsRobustMean_c16`.
- Robust UCB index (lines 359–365): `rucbIndex` (regret bounds in
  `Papers/arxiv_2402_15442/BanditRegret.lean`).

## Formalization Notes

5. **Constant `c = 16` in Remark `\label{bandits}` (Section 4.2, Remark `\label{bandits}`,
   line 356)**:
   - Remark `\label{bandits}` states that GROS with $K = \lceil 8 \log(\delta^{-1})\rceil$
     groups fulfills Assumption 1 with $\epsilon = 1$, $v = \mathbb{V}(P_i)$, and $c = 16$.
     When $n = K \ell$ observations are split into $K$ groups of size $\ell = n/K$, each group
     mean has $\mathbb{E}[(\mu_1 - \mu)^2] = \mathbb{V}(P_i)/\ell = K \mathbb{V}(P_i)/n$, so
     Theorem 1 (together with Cantelli's inequality for the single-group regime $K = 1$,
     $\delta > e^{-1/8}$) shows Assumption 1 holds for all $\delta \in (0, 1)$ at $\epsilon = 1$
     with $c = 256$ on exact multiples (`gros_fulfillsRobustMean_repaired`) and $c = 512$ for all
     arbitrary sample sizes $n \ge \lceil 8 \log(\delta^{-1})\rceil$ via uniform truncated blocks
     (`gros_fulfillsRobustMeanAssumption`). Moreover, $c = 16$ is false as stated:
     `not_gros_fulfillsRobustMean_c16` constructs an explicit i.i.d. distribution of mean $0$ and
     variance $1$ supported on $\{-2/3, 3/2\}$ with $K = 61$, $\ell = 1$, $n = 61$, and
     $\delta = \exp(-61/8) \in (0, 1)$ where $\mathbb{P}(\mu^* > \sqrt{16 \log(\delta^{-1})/n}) >
     \delta$.
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_15442

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_fun P t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h_eq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section BanditPrimitives

variable {L : ℕ} {Ω : Type*}

/-- Cumulative pull count $N_{t,j}(\omega) = \sum_{s < t} \mathbf{1}_{\{A_s(\omega) = j\}}$
over rounds `s ∈ Finset.range t`. -/
def armPullCount (A : ℕ → Ω → Fin L) (t : ℕ) (j : Fin L) (ω : Ω) : ℕ :=
  ∑ s ∈ Finset.range t, if A s ω = j then 1 else 0

lemma armPullCount_def (A : ℕ → Ω → Fin L) (t : ℕ) (j : Fin L) :
    armPullCount A t j = fun ω ↦ ∑ s ∈ Finset.range t, if A s ω = j then 1 else 0 := rfl

@[simp, grind =]
lemma armPullCount_apply (A : ℕ → Ω → Fin L) (t : ℕ) (j : Fin L) (ω : Ω) :
    armPullCount A t j ω = ∑ s ∈ Finset.range t, if A s ω = j then 1 else 0 := rfl

lemma armPullCount_zero (A : ℕ → Ω → Fin L) (j : Fin L) (ω : Ω) :
    armPullCount A 0 j ω = 0 := by simp

lemma armPullCount_succ (A : ℕ → Ω → Fin L) (t : ℕ) (j : Fin L) (ω : Ω) :
    armPullCount A (t + 1) j ω = armPullCount A t j ω + if A t ω = j then 1 else 0 := by
  simp only [armPullCount_apply, Finset.sum_range_succ]

lemma sum_armPullCount (A : ℕ → Ω → Fin L) (t : ℕ) (ω : Ω) :
    ∑ j : Fin L, armPullCount A t j ω = t := by
  simp only [armPullCount_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ s ∈ Finset.range t, (∑ j : Fin L, if A s ω = j then 1 else 0) = 1 := fun s _ ↦ by
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

lemma armPullCount_le (A : ℕ → Ω → Fin L) (t : ℕ) (j : Fin L) (ω : Ω) :
    armPullCount A t j ω ≤ t := by
  have hle : armPullCount A t j ω ≤ ∑ i : Fin L, armPullCount A t i ω :=
    Finset.single_le_sum (f := fun i ↦ armPullCount A t i ω) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  exact hle.trans_eq (sum_armPullCount A t ω)

lemma measurable_armPullCount {mΩ : MeasurableSpace Ω} (A : ℕ → Ω → Fin L)
    (hA : ∀ s, Measurable (A s)) (t : ℕ) (j : Fin L) :
    Measurable (armPullCount A t j) := by
  refine Finset.measurable_sum _ fun s _ ↦ ?_
  exact Measurable.ite (measurableSet_eq_fun (hA s) measurable_const) measurable_const
    measurable_const

/-- Suboptimality gap $\Delta_i = \mu^* - \mu_i$ relative to an optimal arm mean $\mu^*$. -/
def armGap (μStar : ℝ) (μ : Fin L → ℝ) (i : Fin L) : ℝ := μStar - μ i

@[simp, grind =]
lemma armGap_apply (μStar : ℝ) (μ : Fin L → ℝ) (i : Fin L) : armGap μStar μ i = μStar - μ i := rfl

lemma armGap_nonneg {μStar : ℝ} {μ : Fin L → ℝ} (hopt : ∀ i, μ i ≤ μStar) (i : Fin L) :
    0 ≤ armGap μStar μ i := sub_nonneg.mpr (hopt i)

/-- Expected pseudo-regret $R_T = T \mu^* - \sum_{t=0}^{T-1} \mathbb{E}[\mu_{A_t}]$ after `T`
rounds. -/
noncomputable def banditPseudoRegret {mΩ : MeasurableSpace Ω} (μStar : ℝ) (μ : Fin L → ℝ)
    (A : ℕ → Ω → Fin L) (T : ℕ) (P : Measure Ω) : ℝ :=
  (T : ℝ) * μStar - ∑ t ∈ Finset.range T, ∫ ω, μ (A t ω) ∂P

lemma banditPseudoRegret_def {mΩ : MeasurableSpace Ω} (μStar : ℝ) (μ : Fin L → ℝ)
    (A : ℕ → Ω → Fin L) (T : ℕ) (P : Measure Ω) :
    banditPseudoRegret μStar μ A T P =
      (T : ℝ) * μStar - ∑ t ∈ Finset.range T, ∫ ω, μ (A t ω) ∂P := rfl

/-- **Exact regret decomposition**: for any probability measure `P` and measurable arm-selection
process `A`,
`banditPseudoRegret μStar μ A T P =`
`  ∑ i : Fin L, armGap μStar μ i * ∫ ω, (armPullCount A T i ω : ℝ) ∂P`.
-/
theorem banditPseudoRegret_eq_sum_gap_mul_expected_pullCount {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (μStar : ℝ) (μ : Fin L → ℝ)
    (A : ℕ → Ω → Fin L) (hA : ∀ t, Measurable (A t)) (T : ℕ) :
    banditPseudoRegret μStar μ A T P =
      ∑ i : Fin L, armGap μStar μ i * ∫ ω, (armPullCount A T i ω : ℝ) ∂P := by
  rcases isEmpty_or_nonempty (Fin L) with hL | hL
  · have hΩ_empty : IsEmpty Ω := ⟨fun ω ↦ hL.elim (A 0 ω)⟩
    have hP0 : P = 0 := Measure.eq_zero_of_isEmpty P
    exact absurd (IsProbabilityMeasure.measure_univ (μ := P)) (by simp [hP0])
  · have hmeas_ind : ∀ t (i : Fin L), Measurable (fun ω : Ω ↦ if A t ω = i then (1 : ℝ) else 0) :=
      fun t i ↦ Measurable.ite (measurableSet_eq_fun (hA t) measurable_const) measurable_const
        measurable_const
    have hint_ind : ∀ t (i : Fin L), Integrable (fun ω : Ω ↦ if A t ω = i then (1 : ℝ) else 0) P :=
      fun t i ↦ Integrable.of_bound (hmeas_ind t i).aestronglyMeasurable 1
        (ae_of_all P fun ω ↦ by split_ifs <;> norm_num)
    have hpull_eq : ∀ i : Fin L,
        (fun ω ↦ (armPullCount A T i ω : ℝ)) =
          fun ω ↦ ∑ t ∈ Finset.range T, if A t ω = i then (1 : ℝ) else 0 := fun i ↦ by
      ext ω; simp only [armPullCount_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hsum_int : ∀ i : Fin L,
        ∫ ω, (armPullCount A T i ω : ℝ) ∂P =
          ∑ t ∈ Finset.range T, ∫ ω, (if A t ω = i then (1 : ℝ) else 0) ∂P := fun i ↦ by
      rw [hpull_eq i, integral_finset_sum_fun P _ fun t _ ↦ hint_ind t i]
    have hterm : ∀ t : ℕ,
        ∫ ω, μ (A t ω) ∂P = ∑ i : Fin L, μ i * ∫ ω, (if A t ω = i then (1 : ℝ) else 0) ∂P :=
      fun t ↦ by
      have hdecomp : (fun ω ↦ μ (A t ω)) =
          fun ω ↦ ∑ i : Fin L, μ i * (if A t ω = i then (1 : ℝ) else 0) := by
        ext ω; simp
      rw [hdecomp, integral_finset_sum_fun P _ fun i _ ↦ (hint_ind t i).const_mul (μ i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
    have hT_eq : (T : ℝ) = ∑ i : Fin L, ∫ ω, (armPullCount A T i ω : ℝ) ∂P := by
      calc
        (T : ℝ) = ∫ _ : Ω, (T : ℝ) ∂P := by simp
        _ = ∫ ω, ∑ i : Fin L, (armPullCount A T i ω : ℝ) ∂P := by
          refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
          dsimp only
          rw [← Nat.cast_sum]
          exact congrArg Nat.cast (sum_armPullCount A T ω).symm
        _ = ∑ i : Fin L, ∫ ω, (armPullCount A T i ω : ℝ) ∂P := by
          refine integral_finset_sum_fun P _ fun i _ ↦ ?_
          exact Integrable.of_bound
            ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
              (measurable_armPullCount A hA T i)).aestronglyMeasurable (T : ℝ)
            (ae_of_all P fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast armPullCount_le A T i ω)
    rw [banditPseudoRegret_def]
    calc
      (T : ℝ) * μStar - ∑ t ∈ Finset.range T, ∫ ω, μ (A t ω) ∂P
          = (∑ i : Fin L, ∫ ω, (armPullCount A T i ω : ℝ) ∂P) * μStar -
              ∑ t ∈ Finset.range T, ∑ i : Fin L,
                μ i * ∫ ω, (if A t ω = i then (1 : ℝ) else 0) ∂P := by
            rw [← hT_eq]
            congr 1
            exact Finset.sum_congr rfl fun t _ ↦ hterm t
      _ = ∑ i : Fin L, μStar * ∫ ω, (armPullCount A T i ω : ℝ) ∂P -
            ∑ i : Fin L, μ i * ∫ ω, (armPullCount A T i ω : ℝ) ∂P := by
            rw [Finset.sum_mul, Finset.sum_comm]
            congr 1
            · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.mul_sum, ← hsum_int i]
      _ = ∑ i : Fin L, (μStar - μ i) * ∫ ω, (armPullCount A T i ω : ℝ) ∂P := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring

end BanditPrimitives

/-! ### 2. Classical UCB, Robust Mean Assumption 1, and Repaired Remark `\label{bandits}` -/

section RobustMeanAssumption

/-- Classical UCB index (`\eqref{UCB0}`): `mean_hat + √(log t / N)`, guarded to `0` when
`N = 0` or `t = 0`. -/
noncomputable def ucbIndex (meanHat : ℝ) (t N : ℕ) : ℝ :=
  if N = 0 ∨ t = 0 then 0 else meanHat + Real.sqrt (Real.log (t : ℝ) / (N : ℝ))

@[simp, grind =]
lemma ucbIndex_apply (meanHat : ℝ) (t N : ℕ) :
    ucbIndex meanHat t N =
      if N = 0 ∨ t = 0 then 0 else meanHat + Real.sqrt (Real.log (t : ℝ) / (N : ℝ)) := rfl

/-- Robust UCB index (`\eqref{eq:rucb_index}`):
`mean_hat + v^{1/(1+ε)} (c * log(δ⁻¹) / s)^{ε/(1+ε)}`, guarded cleanly for `s = 0`. -/
noncomputable def rucbIndex (meanHat v c ε δ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0
  else meanHat + v ^ (1 / (1 + ε)) * (c * Real.log (δ⁻¹) / (s : ℝ)) ^ (ε / (1 + ε))

@[simp, grind =]
lemma rucbIndex_apply (meanHat v c ε δ : ℝ) (s : ℕ) :
    rucbIndex meanHat v c ε δ s =
      if s = 0 then 0
      else meanHat + v ^ (1 / (1 + ε)) * (c * Real.log (δ⁻¹) / (s : ℝ)) ^ (ε / (1 + ε)) := rfl

/-- Confidence radius in Bubeck--Cesa-Bianchi--Lugosi Assumption 1:
`r(n, δ) = v^{1/(1+ε)} (c * log(δ⁻¹) / n)^{ε/(1+ε)}`. -/
noncomputable def rucbRadius (v c ε δ : ℝ) (n : ℕ) : ℝ :=
  v ^ (1 / (1 + ε)) * (c * Real.log (δ⁻¹) / (n : ℝ)) ^ (ε / (1 + ε))

@[simp, grind =]
lemma rucbRadius_apply (v c ε δ : ℝ) (n : ℕ) :
    rucbRadius v c ε δ n =
      v ^ (1 / (1 + ε)) * (c * Real.log (δ⁻¹) / (n : ℝ)) ^ (ε / (1 + ε)) := rfl

lemma rucbRadius_one (v c δ : ℝ) {n : ℕ} (hv : 0 ≤ v) (hc : 0 ≤ c) (hδ : δ ∈ Set.Ioo 0 1) :
    rucbRadius v c 1 δ n = Real.sqrt (v * (c * Real.log (δ⁻¹) / (n : ℝ))) := by
  rw [rucbRadius_apply]
  have h1 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  have hlog : 0 ≤ c * Real.log (δ⁻¹) / (n : ℝ) :=
    div_nonneg (mul_nonneg hc (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)).le) (Nat.cast_nonneg n)
  rw [h1, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hv]

/-- **Bubeck--Cesa-Bianchi--Lugosi Assumption 1 (`\eqref{cond1}`, `\eqref{cond3}`)**: for an
estimator family `μ_hat : ℕ → ℝ → (Fin n → ℝ) → ℝ` parametrized by sample size `n`, confidence
level `δ ∈ (0, 1)`, and minimum sample-size threshold `n₀ : ℝ → ℕ`, whenever `X₁, ..., Xₙ` are
i.i.d. with mean `μ` and `(1 + ε)`-central moment at most `v` and `n ≥ n₀ δ`, both upper and
lower deviation probabilities exceed `rucbRadius v c ε δ n` with probability at most `δ`. -/
def FulfillsRobustMeanAssumption.{u} (ε c : ℝ) (n₀ : ℝ → ℕ)
    (μ_hat : ∀ (n : ℕ), ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (δ : ℝ) (_hδ : δ ∈ Set.Ioo 0 1)
      (_hn_pos : 0 < n) (_hn : n₀ δ ≤ n)
      (X : Fin n → Ω → ℝ) (μ v : ℝ),
      0 ≤ v →
      iIndepFun X P →
      (∀ i i', IdentDistrib (X i) (X i') P P) →
      (∀ i, AEMeasurable (X i) P) →
      (∀ i, Integrable (fun ω ↦ |X i ω - μ| ^ (1 + ε)) P) →
      (∀ i, ∫ ω, X i ω ∂P = μ) →
      (∀ i, ∫ ω, |X i ω - μ| ^ (1 + ε) ∂P ≤ v) →
      P.real {ω | μ + rucbRadius v c ε δ n < μ_hat n δ (fun i ↦ X i ω)} ≤ δ ∧
        P.real {ω | μ_hat n δ (fun i ↦ X i ω) + rucbRadius v c ε δ n < μ} ≤ δ

lemma FulfillsRobustMeanAssumption.eps_pos {ε c : ℝ} {n₀ : ℝ → ℕ}
    {μ_hat : ∀ (n : ℕ), ℝ → (Fin n → ℝ) → ℝ}
    (h : FulfillsRobustMeanAssumption ε c n₀ μ_hat) : 0 < ε := h.1

lemma FulfillsRobustMeanAssumption.eps_le_one {ε c : ℝ} {n₀ : ℝ → ℕ}
    {μ_hat : ∀ (n : ℕ), ℝ → (Fin n → ℝ) → ℝ}
    (h : FulfillsRobustMeanAssumption ε c n₀ μ_hat) : ε ≤ 1 := h.2.1

lemma FulfillsRobustMeanAssumption.c_pos {ε c : ℝ} {n₀ : ℝ → ℕ}
    {μ_hat : ∀ (n : ℕ), ℝ → (Fin n → ℝ) → ℝ}
    (h : FulfillsRobustMeanAssumption ε c n₀ μ_hat) : 0 < c := h.2.2.1

lemma FulfillsRobustMeanAssumption.tail_le.{u} {ε c : ℝ} {n₀ : ℝ → ℕ}
    {μ_hat : ∀ (n : ℕ), ℝ → (Fin n → ℝ) → ℝ}
    (h : FulfillsRobustMeanAssumption.{u} ε c n₀ μ_hat)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hn_pos : 0 < n) (hn : n₀ δ ≤ n)
    (X : Fin n → Ω → ℝ) {μ v : ℝ} (hv : 0 ≤ v)
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ |X i ω - μ| ^ (1 + ε)) P)
    (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hVar : ∀ i, ∫ ω, |X i ω - μ| ^ (1 + ε) ∂P ≤ v) :
    P.real {ω | μ + rucbRadius v c ε δ n < μ_hat n δ (fun i ↦ X i ω)} ≤ δ ∧
      P.real {ω | μ_hat n δ (fun i ↦ X i ω) + rucbRadius v c ε δ n < μ} ≤ δ :=
  h.2.2.2 P n δ hδ hn_pos hn X μ v hv hIndep hIdent hMeas hInt hMean hVar

/-- Sample-mean `L²` risk identity for `ℓ` i.i.d. real random variables with mean `μ` and
variance at most `v`: `𝔼[(sampleMean X - μ)²] ≤ v / ℓ`. -/
lemma integral_sampleMean_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ℓ : ℕ} (hℓ : 0 < ℓ) (X : Fin ℓ → Ω → ℝ) {μ v : ℝ}
    (hIndep : iIndepFun X P) (hMeas : ∀ r, AEMeasurable (X r) P)
    (hInt : ∀ r, MemLp (X r) 2 P)
    (hMean : ∀ r, ∫ ω, X r ω ∂P = μ)
    (hVar : ∀ r, ∫ ω, (X r ω - μ) ^ 2 ∂P ≤ v) :
    ∫ ω, (ProbabilityTheory.sampleMean (fun r ↦ X r ω) - μ) ^ 2 ∂P ≤ v / (ℓ : ℝ) := by
  let Y : Fin ℓ → Ω → ℝ := fun r ω ↦ X r ω - μ
  have hY_meas : ∀ r, AEMeasurable (Y r) P := fun r ↦ (hMeas r).sub aemeasurable_const
  have hY_lp : ∀ r, MemLp (Y r) 2 P := fun r ↦ (hInt r).sub (memLp_const μ)
  have hY_mean : ∀ r, ∫ ω, Y r ω ∂P = 0 := fun r ↦ by
    have hintX := (hInt r).integrable one_le_two
    rw [show (fun ω ↦ Y r ω) = fun ω ↦ X r ω - μ from rfl, integral_sub hintX (integrable_const μ),
      hMean r, integral_const, probReal_univ, one_smul, sub_self]
  have hY_indep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j := fun i j hij ↦
    (hIndep.indepFun hij).comp (measurable_id.sub measurable_const)
      (measurable_id.sub measurable_const)
  have hsq_eq : (fun ω ↦ (ProbabilityTheory.sampleMean (fun r ↦ X r ω) - μ) ^ 2) =
      fun ω ↦ (∑ r : Fin ℓ, Y r ω) ^ 2 / (ℓ : ℝ) ^ 2 := by
    ext ω
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    have hsum : (∑ r : Fin ℓ, X r ω) / (ℓ : ℝ) - μ = (∑ r : Fin ℓ, Y r ω) / (ℓ : ℝ) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hℓ_ne]
    rw [hsum, div_pow]
  have hsum_sq : (fun ω ↦ (∑ r : Fin ℓ, Y r ω) ^ 2) =
      fun ω ↦ (∑ r : Fin ℓ, Y r ω ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p ↦ p.1 ≠ p.2),
          Y p.1 ω * Y p.2 ω := by
    ext ω
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product',
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
        (fun p : Fin ℓ × Fin ℓ ↦ p.1 = p.2)]
    have huniv_prod : (Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin ℓ)) =
        (Finset.univ : Finset (Fin ℓ × Fin ℓ)) := Finset.univ_product_univ
    rw [huniv_prod]
    congr 1
    refine Finset.sum_bij (fun (p : Fin ℓ × Fin ℓ) _ ↦ p.1)
      (fun p _ ↦ Finset.mem_univ p.1)
      (fun p₁ hp₁ p₂ hp₂ h ↦
        Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans (h ▸ (Finset.mem_filter.mp hp₂).2)))
      (fun r _ ↦ ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2, sq])
  have hint_sq : ∀ r, Integrable (fun ω ↦ Y r ω ^ 2) P := fun r ↦ by
    convert (hY_lp r).integrable_mul (hY_lp r) using 1
    ext ω; rw [Pi.mul_apply, ← sq]
  have hint_cross : ∀ p : Fin ℓ × Fin ℓ, p.1 ≠ p.2 →
      Integrable (fun ω ↦ Y p.1 ω * Y p.2 ω) P := fun p _ ↦ (hY_lp p.1).integrable_mul (hY_lp p.2)
  have hcross_zero : ∀ p : Fin ℓ × Fin ℓ, p.1 ≠ p.2 →
      ∫ ω, Y p.1 ω * Y p.2 ω ∂P = 0 := fun p hp ↦ by
    change ∫ ω, (Y p.1 * Y p.2) ω ∂P = 0
    rw [(hY_indep hp).integral_mul_eq_mul_integral (hY_meas p.1).aestronglyMeasurable
      (hY_meas p.2).aestronglyMeasurable, hY_mean p.1, zero_mul]
  rw [hsq_eq, integral_div]
  have hint_full : ∫ ω, (∑ r : Fin ℓ, Y r ω) ^ 2 ∂P = ∑ r : Fin ℓ, ∫ ω, Y r ω ^ 2 ∂P := by
    rw [show (fun ω ↦ (∑ r : Fin ℓ, Y r ω) ^ 2) = fun ω ↦ (∑ r : Fin ℓ, Y r ω ^ 2) +
      ∑ p ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p ↦ p.1 ≠ p.2),
        Y p.1 ω * Y p.2 ω from hsum_sq]
    rw [integral_add (integrable_finset_sum_fun P _ fun r _ ↦ hint_sq r)
      (integrable_finset_sum_fun P _ fun p hp ↦
        hint_cross p (Finset.mem_filter.mp hp).2)]
    rw [integral_finset_sum_fun P _ fun r _ ↦ hint_sq r,
      integral_finset_sum_fun P _ fun p hp ↦ hint_cross p (Finset.mem_filter.mp hp).2]
    have hzero_sum :
        (∑ p ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p ↦ p.1 ≠ p.2),
          ∫ ω, Y p.1 ω * Y p.2 ω ∂P) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ hcross_zero p (Finset.mem_filter.mp hp).2
    rw [hzero_sum, add_zero]
  rw [hint_full]
  have hsum_le : ∑ r : Fin ℓ, ∫ ω, Y r ω ^ 2 ∂P ≤ (ℓ : ℝ) * v := by
    calc
      ∑ r : Fin ℓ, ∫ ω, Y r ω ^ 2 ∂P ≤ ∑ _r : Fin ℓ, v :=
        Finset.sum_le_sum fun r _ ↦ hVar r
      _ = (ℓ : ℝ) * v := by simp [nsmul_eq_mul]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  calc
    (∑ r : Fin ℓ, ∫ ω, Y r ω ^ 2 ∂P) / (ℓ : ℝ) ^ 2 ≤ ((ℓ : ℝ) * v) / (ℓ : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    _ = v / (ℓ : ℝ) := by field_simp [hℓ_pos.ne']

/-- **Exact GROS confidence bound for sample means (exact form of Remark `\label{bandits}`)**:
with `K = ⌈8 log(δ⁻¹)⌉` groups of size `ℓ`, `n = K * ℓ`, and group means having `L²` risk `≤ v / ℓ`,
the GROS estimator `μ*` satisfies `P(|μ* - μ| > 4 √(K v / n)) ≤ δ`
(hence both one-sided Assumption 1 tails with radius `4 √(K v / n)`).
-/
theorem gros_fulfillsRobustMean_exact_group {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (X : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → ℝ) {μ v : ℝ}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt : ∀ i, MemLp (X i) 2 P)
    (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hVar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ v)
    {μ_star : Ω → ℝ}
    (hmin : ∀ ω,
      let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) :=
        ⟨(Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))).ne'⟩
      IsGrosMinimizer (fun j ↦ ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) j))
        (μ_star ω)) :
    let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    let r : ℝ := 4 * Real.sqrt ((K : ℝ) * v / ((K * ℓ : ℕ) : ℝ))
    P.real {ω | μ + r < μ_star ω} ≤ δ ∧ P.real {ω | μ_star ω + r < μ} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
  let _ : NeZero K := ⟨hK_pos.ne'⟩
  let j₀ : Fin K := ⟨0, hK_pos⟩
  have hest : Measurable (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ) := by
    have hrepr : (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ) =
        fun z ↦ (∑ r : Fin ℓ, z r) / (ℓ : ℝ) := by
      ext z; simp [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    rw [hrepr]
    exact (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r).div_const (ℓ : ℝ)
  let X₀ : Fin ℓ → Ω → ℝ := fun r ω ↦ sampleBlock (fun i ↦ X i ω) j₀ r
  have hX₀_indep : iIndepFun X₀ P :=
    hIndep.precomp (fun r₁ r₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2)
  have hX₀_meas : ∀ r, AEMeasurable (X₀ r) P := fun r ↦ hMeas (finProdFinEquiv (j₀, r))
  have hX₀_lp : ∀ r, MemLp (X₀ r) 2 P := fun r ↦ hInt (finProdFinEquiv (j₀, r))
  have hX₀_mean : ∀ r, ∫ ω, X₀ r ω ∂P = μ := fun r ↦ hMean (finProdFinEquiv (j₀, r))
  have hX₀_var : ∀ r, ∫ ω, (X₀ r ω - μ) ^ 2 ∂P ≤ v := fun r ↦ hVar (finProdFinEquiv (j₀, r))
  have hL2 : ∫ ω, dist (ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) j₀)) μ ^ 2 ∂P ≤
      v / (ℓ : ℝ) := by
    have heq :
        (fun ω ↦ dist (ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) j₀)) μ ^ 2) =
          fun ω ↦ (ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω) - μ) ^ 2 := by
      ext ω; rw [Real.dist_eq, sq_abs]
    rw [heq]
    exact integral_sampleMean_sub_sq_le P hℓ X₀ hX₀_indep hX₀_meas hX₀_lp hX₀_mean hX₀_var
  have hInt₀ : Integrable (fun ω ↦
      dist (ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) j₀)) μ ^ 2) P := by
    have heq :
        (fun ω ↦ dist (ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) j₀)) μ ^ 2) =
          fun ω ↦ (ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω) - μ) ^ 2 := by
      ext ω; rw [Real.dist_eq, sq_abs]
    rw [heq]
    let sm : Ω → ℝ := fun ω ↦ ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω) - μ
    have hsm_lp : MemLp sm 2 P := by
      have hrepr : sm = fun ω ↦ (ℓ : ℝ)⁻¹ * (∑ r : Fin ℓ, (X₀ r ω - μ)) := by
        ext ω; simp only [sm, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
        field_simp [hℓ_ne]
      rw [hrepr]
      have hsum_lp := memLp_finset_sum_fun P Finset.univ fun r _ ↦ (hX₀_lp r).sub (memLp_const μ)
      exact hsum_lp.const_mul (ℓ : ℝ)⁻¹
    convert hsm_lp.integrable_mul hsm_lp using 1
    ext ω; rw [Pi.mul_apply, ← sq]
  have hconc := gros_concentration_theoretical hδ hIndep hIdent hMeas hest hInt₀ hmin
  have hrad_le : 4 * Real.sqrt (∫ ω',
      dist (ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω') j₀)) μ ^ 2 ∂P) ≤
      4 * Real.sqrt ((K : ℝ) * v / ((K * ℓ : ℕ) : ℝ)) := by
    have heq_div : (K : ℝ) * v / ((K * ℓ : ℕ) : ℝ) = v / (ℓ : ℝ) := by
      rw [Nat.cast_mul]
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      field_simp [hK_ne]
    rw [heq_div]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2) (by norm_num)
  have hmain : P.real {ω | 4 * Real.sqrt ((K : ℝ) * v / ((K * ℓ : ℕ) : ℝ)) < dist (μ_star ω) μ} ≤
      δ := by
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans hconc
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  refine ⟨(measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hmain,
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hmain⟩
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

private lemma cantelli_one_sided {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_lp : MemLp Y 2 P)
    (hY_mean : ∫ ω, Y ω ∂P = 0) {σSq r : ℝ} (hσ : 0 ≤ σSq) (hr : 0 < r)
    (hY_var : ∫ ω, Y ω ^ 2 ∂P ≤ σSq) :
    P.real {ω | r < Y ω} ≤ σSq / (σSq + r ^ 2) := by
  let lam : ℝ := σSq / r
  have hlam : 0 ≤ lam := div_nonneg hσ hr.le
  have hrlam_pos : 0 < r + lam := add_pos_of_pos_of_nonneg hr hlam
  let Z : Ω → ℝ := fun ω ↦ (Y ω + lam) ^ 2
  have hY_int : Integrable Y P := hY_lp.integrable one_le_two
  have hY_sq_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    convert hY_lp.integrable_mul hY_lp using 1
    ext ω; rw [Pi.mul_apply, ← sq]
  have hZ_eq : Z = fun ω ↦ (Y ω ^ 2 + (2 * lam) * Y ω) + lam ^ 2 := by
    ext ω; dsimp only [Z]; ring
  have hZ_int : Integrable Z P := by
    rw [hZ_eq]
    exact (hY_sq_int.add (hY_int.const_mul (2 * lam))).add (integrable_const (lam ^ 2))
  have hZ_int_le : ∫ ω, Z ω ∂P ≤ σSq + lam ^ 2 := by
    calc
      ∫ ω, Z ω ∂P = ∫ ω, (Y ω ^ 2 + 2 * lam * Y ω) + lam ^ 2 ∂P := by
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
        dsimp only [Z]; ring
      _ = (∫ ω, Y ω ^ 2 + 2 * lam * Y ω ∂P) + ∫ _ : Ω, lam ^ 2 ∂P :=
        integral_add (hY_sq_int.add (hY_int.const_mul (2 * lam))) (integrable_const (lam ^ 2))
      _ = ((∫ ω, Y ω ^ 2 ∂P) + ∫ ω, 2 * lam * Y ω ∂P) + lam ^ 2 := by
        rw [integral_add hY_sq_int (hY_int.const_mul (2 * lam)), integral_const,
          probReal_univ, one_smul]
      _ ≤ σSq + lam ^ 2 := by
        rw [integral_const_mul, hY_mean, mul_zero, add_zero]
        linarith
  have hsub : {ω | r < Y ω} ⊆ {ω | (r + lam) ^ 2 ≤ Z ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Z] at hω ⊢
    exact pow_le_pow_left₀ hrlam_pos.le (by linarith) 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun _ ↦ sq_nonneg _) hZ_int ((r + lam) ^ 2)
  have hmul : (r + lam) ^ 2 * P.real {ω | r < Y ω} ≤ σSq + lam ^ 2 := by
    calc
      (r + lam) ^ 2 * P.real {ω | r < Y ω} ≤ (r + lam) ^ 2 * P.real {ω | (r + lam) ^ 2 ≤ Z ω} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (sq_nonneg _)
      _ ≤ ∫ ω, Z ω ∂P := hmarkov
      _ ≤ σSq + lam ^ 2 := hZ_int_le
  have hdiv : P.real {ω | r < Y ω} ≤ (σSq + lam ^ 2) / (r + lam) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hrlam_pos)).mpr (by linarith)
  refine hdiv.trans_eq ?_
  have hden_ne : σSq + r ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hσ (sq_pos_of_pos hr)).ne'
  dsimp only [lam]
  field_simp [hr.ne', hrlam_pos.ne', hden_ne]
  ring

private lemma cantelli_tail_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS_lp : MemLp S 2 P)
    {μ : ℝ} (hS_mean : ∫ ω, S ω ∂P = μ) {σSq r : ℝ} (hσ : 0 ≤ σSq) (hr : 0 < r)
    (hS_var : ∫ ω, (S ω - μ) ^ 2 ∂P ≤ σSq) :
    P.real {ω | μ + r < S ω} ≤ σSq / (σSq + r ^ 2) ∧
      P.real {ω | S ω + r < μ} ≤ σSq / (σSq + r ^ 2) := by
  let Y : Ω → ℝ := fun ω ↦ S ω - μ
  have hY_lp : MemLp Y 2 P := hS_lp.sub (memLp_const μ)
  have hS_int : Integrable S P := hS_lp.integrable one_le_two
  have hY_mean : ∫ ω, Y ω ∂P = 0 := by
    rw [show Y = fun ω ↦ S ω - μ from rfl, integral_sub hS_int (integrable_const μ),
      hS_mean, integral_const, probReal_univ, one_smul, sub_self]
  have hneg_lp : MemLp (fun ω ↦ -Y ω) 2 P := hY_lp.neg
  have hneg_mean : ∫ ω, -Y ω ∂P = 0 := by rw [integral_neg, hY_mean, neg_zero]
  have hneg_var : ∫ ω, (-Y ω) ^ 2 ∂P ≤ σSq := by
    simpa only [neg_sq] using hS_var
  have h1 : P.real {ω | μ + r < S ω} ≤ σSq / (σSq + r ^ 2) := by
    have heq : {ω | μ + r < S ω} = {ω | r < Y ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Y]; constructor <;> intro h <;> linarith
    rw [heq]
    exact cantelli_one_sided P hY_lp hY_mean hσ hr hS_var
  have h2 : P.real {ω | S ω + r < μ} ≤ σSq / (σSq + r ^ 2) := by
    have heq : {ω | S ω + r < μ} = {ω | r < -Y ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Y]; constructor <;> intro h <;> linarith
    rw [heq]
    exact cantelli_one_sided P hneg_lp hneg_mean hσ hr hneg_var
  exact ⟨h1, h2⟩

private lemma inv_one_add_mul_le_of_gt_exp_neg_eighth {c δ : ℝ} (hc : 16 ≤ c)
    (hδ : δ ∈ Set.Ioo 0 1) (hδ_gt : Real.exp (-1 / 8) < δ) :
    1 / (1 + c * Real.log (δ⁻¹)) ≤ δ := by
  let u : ℝ := Real.log (δ⁻¹)
  have hu_pos : 0 < u := Real.log_pos ((one_lt_inv₀ hδ.1).mpr hδ.2)
  have hlog_gt : -1 / 8 < Real.log δ := by
    rw [← Real.log_exp (-1 / 8)]
    exact Real.log_lt_log (Real.exp_pos _) hδ_gt
  have hu_lt : u < 1 / 8 := by
    have hinv : Real.log (δ⁻¹) = -Real.log δ := Real.log_inv δ
    dsimp only [u]; linarith
  have hc_sub : 1 ≤ c * (1 - u) := by nlinarith
  have hmul : 1 ≤ (1 - u) * (1 + c * u) := by
    calc
      1 ≤ 1 + u * (c * (1 - u) - 1) :=
        le_add_of_nonneg_right (mul_nonneg hu_pos.le (sub_nonneg.mpr hc_sub))
      _ = (1 - u) * (1 + c * u) := by ring
  have h1 : 1 / (1 + c * u) ≤ 1 - u :=
    (div_le_iff₀ (by positivity : 0 < 1 + c * u)).mpr hmul
  have hexp_u : Real.exp (-u) = δ := by
    dsimp only [u]
    rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hδ.1), inv_inv]
  have h2 : 1 - u ≤ δ := by
    have hle := Real.add_one_le_exp (-u)
    linarith
  exact h1.trans h2

private lemma tail_le_of_sampleMean_le_exp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {δ c : ℝ} (hc : 16 ≤ c) (hδ : δ ∈ Set.Ioo 0 1)
    (hδ_gt : Real.exp (-1 / 8) < δ) {m : ℕ} (hm : 0 < m)
    {X₀ : Fin m → Ω → ℝ} {μ v : ℝ} (hv : 0 ≤ v)
    (hIndep : iIndepFun X₀ P) (hMeas : ∀ r, AEMeasurable (X₀ r) P)
    (hInt : ∀ r, MemLp (X₀ r) 2 P) (hMean : ∀ r, ∫ ω, X₀ r ω ∂P = μ)
    (hVar : ∀ r, ∫ ω, (X₀ r ω - μ) ^ 2 ∂P ≤ v)
    {S : Ω → ℝ} (hS : ∀ ω, S ω = ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω))
    {n : ℕ} (hn_eq : (n : ℝ) = (m : ℝ)) :
    P.real {ω | μ + rucbRadius v c 1 δ n < S ω} ≤ δ ∧
      P.real {ω | S ω + rucbRadius v c 1 δ n < μ} ≤ δ := by
  let S' : Ω → ℝ := fun ω ↦ ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω)
  have hS_eq : S = S' := funext hS
  rw [hS_eq]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hS_repr : S' = fun ω ↦ (m : ℝ)⁻¹ * ∑ r : Fin m, X₀ r ω := by
    ext ω
    simp only [S', ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    ring
  have hS_lp : MemLp S' 2 P := by
    rw [hS_repr]
    exact (memLp_finset_sum_fun P Finset.univ fun r _ ↦ hInt r).const_mul (m : ℝ)⁻¹
  have hS_mean : ∫ ω, S' ω ∂P = μ := by
    rw [hS_repr, integral_const_mul,
      integral_finset_sum_fun P Finset.univ fun r _ ↦ (hInt r).integrable one_le_two]
    simp_rw [hMean]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hS_var : ∫ ω, (S' ω - μ) ^ 2 ∂P ≤ v / (m : ℝ) :=
    integral_sampleMean_sub_sq_le P hm X₀ hIndep hMeas hInt hMean hVar
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hS_sq_lp : MemLp (fun ω ↦ S' ω - μ) 2 P := hS_lp.sub (memLp_const μ)
    have hS_sq_int : Integrable (fun ω ↦ (S' ω - μ) ^ 2) P := by
      convert hS_sq_lp.integrable_mul hS_sq_lp using 1
      ext ω; rw [Pi.mul_apply, ← sq]
    have hint0 : ∫ ω, (S' ω - μ) ^ 2 ∂P = 0 :=
      le_antisymm (hS_var.trans_eq (zero_div _)) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae0 : (fun ω ↦ (S' ω - μ) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) hS_sq_int).mp hint0
    have hnull_up : P {ω | μ + rucbRadius 0 c 1 δ n < S' ω} = 0 := by
      refine measure_mono_null_ae ?_ (ae_iff.mp hae0)
      filter_upwards [hae0] with ω hω hlt
      simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hω
      have hrad : rucbRadius 0 c 1 δ n = 0 := by
        rw [rucbRadius_one 0 c δ le_rfl (by linarith) hδ, zero_mul, Real.sqrt_zero]
      rw [hω, hrad, add_zero] at hlt
      exact False.elim (lt_irrefl _ hlt)
    have hnull_dn : P {ω | S' ω + rucbRadius 0 c 1 δ n < μ} = 0 := by
      refine measure_mono_null_ae ?_ (ae_iff.mp hae0)
      filter_upwards [hae0] with ω hω hlt
      simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hω
      have hrad : rucbRadius 0 c 1 δ n = 0 := by
        rw [rucbRadius_one 0 c δ le_rfl (by linarith) hδ, zero_mul, Real.sqrt_zero]
      rw [hω, hrad, add_zero] at hlt
      exact False.elim (lt_irrefl _ hlt)
    exact ⟨by rw [measureReal_def, hnull_up, ENNReal.toReal_zero]; exact hδ.1.le,
      by rw [measureReal_def, hnull_dn, ENNReal.toReal_zero]; exact hδ.1.le⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlog_pos : 0 < Real.log (δ⁻¹) := Real.log_pos ((one_lt_inv₀ hδ.1).mpr hδ.2)
    have hrad_eq : rucbRadius v c 1 δ n = Real.sqrt (v * (c * Real.log (δ⁻¹) / (m : ℝ))) := by
      rw [rucbRadius_one v c δ hv_pos.le (by linarith) hδ, hn_eq]
    have hrad_pos : 0 < rucbRadius v c 1 δ n := by
      rw [hrad_eq]
      exact Real.sqrt_pos.mpr (mul_pos hv_pos (div_pos (mul_pos (by linarith) hlog_pos) hm_pos))
    have hσ_pos : 0 < v / (m : ℝ) := div_pos hv_pos hm_pos
    have hcant := cantelli_tail_bounds P hS_lp hS_mean hσ_pos.le hrad_pos hS_var
    have hrad_sq : rucbRadius v c 1 δ n ^ 2 = c * Real.log (δ⁻¹) * (v / (m : ℝ)) := by
      rw [hrad_eq, Real.sq_sqrt (by positivity)]
      ring
    have hfrac : (v / (m : ℝ)) / (v / (m : ℝ) + rucbRadius v c 1 δ n ^ 2) =
        1 / (1 + c * Real.log (δ⁻¹)) := by
      rw [hrad_sq]
      have hden_ne : 1 + c * Real.log (δ⁻¹) ≠ 0 := by positivity
      field_simp [hσ_pos.ne', hden_ne]
    have hle_δ : (v / (m : ℝ)) / (v / (m : ℝ) + rucbRadius v c 1 δ n ^ 2) ≤ δ := by
      rw [hfrac]
      exact inv_one_add_mul_le_of_gt_exp_neg_eighth hc hδ hδ_gt
    exact ⟨hcant.1.trans hle_δ, hcant.2.trans hle_δ⟩

/-- **Repaired Remark `\label{bandits}` (`c = 256` for all `δ ∈ (0, 1)`)**:
for every `δ ∈ (0, 1)`, GROS with `K = ⌈8 log(δ⁻¹)⌉` groups of size `ℓ` (`n = K * ℓ`) satisfies
Assumption 1 at `ε = 1` with constant `c = 256` (using `K ≤ 16 log(δ⁻¹)` when
`δ ≤ exp (-1 / 8)`, and Cantelli's inequality on the single block when `δ > exp (-1 / 8)`). -/
theorem gros_fulfillsRobustMean_repaired {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    {ℓ : ℕ} (hℓ : 0 < ℓ)
    (X : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → ℝ) {μ v : ℝ}
    (hv : 0 ≤ v)
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt : ∀ i, MemLp (X i) 2 P)
    (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hVar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ v)
    {μ_star : Ω → ℝ}
    (hmin : ∀ ω,
      let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) :=
        ⟨(Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))).ne'⟩
      IsGrosMinimizer (fun j ↦ ProbabilityTheory.sampleMean (sampleBlock (fun i ↦ X i ω) j))
        (μ_star ω)) :
    let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    P.real {ω | μ + rucbRadius v 256 1 δ (K * ℓ) < μ_star ω} ≤ δ ∧
      P.real {ω | μ_star ω + rucbRadius v 256 1 δ (K * ℓ) < μ} ≤ δ := by
  by_cases hδ_le : δ ≤ Real.exp (-1 / 8)
  · have h8log : 1 ≤ 8 * Real.log (δ⁻¹) := by
      rw [Real.log_inv]
      have hlog : Real.log δ ≤ -1 / 8 := (Real.log_le_iff_le_exp hδ.1).mpr hδ_le
      linarith
    have hK_le : (Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) ≤ 16 * Real.log (δ⁻¹) := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * Real.log (δ⁻¹))
      linarith
    have hex :=
      gros_fulfillsRobustMean_exact_group P hδ hℓ X hIndep hIdent hMeas hInt hMean hVar hmin
    have hrad_le : 4 * Real.sqrt ((Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) * v /
        ((Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ : ℕ) : ℝ)) ≤
        rucbRadius v 256 1 δ (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) := by
      rw [rucbRadius_one v 256 δ hv (by norm_num) hδ]
      have h4 : 4 * Real.sqrt ((Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) * v /
          ((Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ : ℕ) : ℝ)) =
          Real.sqrt (16 * ((Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) * v /
            ((Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ : ℕ) : ℝ))) := by
        have hsq16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), hsq16]
      rw [h4]
      refine Real.sqrt_le_sqrt ?_
      have hden_pos : (0 : ℝ) < ((Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ : ℕ) : ℝ) := by positivity
      calc
        16 * ((Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) * v /
            ((Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ : ℕ) : ℝ))
            ≤ 16 * ((16 * Real.log (δ⁻¹)) * v /
                ((Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ : ℕ) : ℝ)) := by
              gcongr
        _ = v * (256 * Real.log (δ⁻¹) / ((Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ : ℕ) : ℝ)) := by ring
    refine ⟨(measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hex.1,
      (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hex.2⟩
    · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  · have hδ_gt : Real.exp (-1 / 8) < δ := lt_of_not_ge hδ_le
    let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    have hK_pos : 0 < K :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos ((one_lt_inv₀ hδ.1).mpr hδ.2)))
    have hlog_gt : -1 / 8 < Real.log δ := by
      rw [← Real.log_exp (-1 / 8)]
      exact Real.log_lt_log (Real.exp_pos _) hδ_gt
    have h8u_lt1 : 8 * Real.log (δ⁻¹) < 1 := by
      rw [Real.log_inv]; linarith
    have hK_eq1 : K = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by simpa using h8u_lt1.le)) hK_pos
    let _ : NeZero K := ⟨hK_pos.ne'⟩
    let j₀ : Fin K := ⟨0, hK_pos⟩
    let X₀ : Fin ℓ → Ω → ℝ := fun r ω ↦ sampleBlock (fun i ↦ X i ω) j₀ r
    have hX₀_indep : iIndepFun X₀ P :=
      hIndep.precomp (fun r₁ r₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2)
    have hX₀_meas : ∀ r, AEMeasurable (X₀ r) P := fun r ↦ hMeas (finProdFinEquiv (j₀, r))
    have hX₀_lp : ∀ r, MemLp (X₀ r) 2 P := fun r ↦ hInt (finProdFinEquiv (j₀, r))
    have hX₀_mean : ∀ r, ∫ ω, X₀ r ω ∂P = μ := fun r ↦ hMean (finProdFinEquiv (j₀, r))
    have hX₀_var : ∀ r, ∫ ω, (X₀ r ω - μ) ^ 2 ∂P ≤ v := fun r ↦ hVar (finProdFinEquiv (j₀, r))
    have hμ_eq : ∀ ω, μ_star ω = ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω) := fun ω ↦ by
      have hdist0 : dist (μ_star ω) (ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω)) ≤ 2 * 0 := by
        refine dist_le_two_mul_of_isGrosMinimizer (hmin ω) (I := Finset.univ) ?_ fun j _ ↦ ?_
        · rw [Finset.card_univ, Fintype.card_fin]; omega
        · have hj : j = j₀ := Fin.ext (by omega)
          subst hj
          exact (dist_self _).le
      rw [mul_zero] at hdist0
      exact dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)
    have hn_eq : ((K * ℓ : ℕ) : ℝ) = (ℓ : ℝ) := by rw [hK_eq1, one_mul]
    exact tail_le_of_sampleMean_le_exp P (by norm_num) hδ hδ_gt hℓ hv hX₀_indep hX₀_meas hX₀_lp
      hX₀_mean hX₀_var hμ_eq hn_eq

/-- Canonical injection of `Fin (K * (n / K))` into `Fin n` mapping `(j, r)` under
`finProdFinEquiv` to the `r`-th element of the `j`-th contiguous block of length `n / K`. -/
def unbalancedBlockIdx (n K : ℕ) (idx : Fin (K * (n / K))) : Fin n :=
  let p := finProdFinEquiv.symm idx
  ⟨p.1.1 * (n / K) + p.2.1, by
    have hmul : K * (n / K) ≤ n := Nat.mul_div_le n K
    have hj : p.1.1 + 1 ≤ K := p.1.2
    have h1 : (p.1.1 + 1) * (n / K) ≤ K * (n / K) := Nat.mul_le_mul_right (n / K) hj
    rw [Nat.add_mul, one_mul] at h1
    omega⟩

lemma unbalancedBlockIdx_def (n K : ℕ) (idx : Fin (K * (n / K))) :
    unbalancedBlockIdx n K idx =
      let p := finProdFinEquiv.symm idx
      ⟨p.1.1 * (n / K) + p.2.1, by
        have hmul : K * (n / K) ≤ n := Nat.mul_div_le n K
        have hj : p.1.1 + 1 ≤ K := p.1.2
        have h1 : (p.1.1 + 1) * (n / K) ≤ K * (n / K) := Nat.mul_le_mul_right (n / K) hj
        rw [Nat.add_mul, one_mul] at h1
        omega⟩ := rfl

lemma unbalancedBlockIdx_injective (n K : ℕ) : Function.Injective (unbalancedBlockIdx n K) := by
  intro idx₁ idx₂ h
  have hval : (finProdFinEquiv.symm idx₁).1.1 * (n / K) + (finProdFinEquiv.symm idx₁).2.1 =
      (finProdFinEquiv.symm idx₂).1.1 * (n / K) + (finProdFinEquiv.symm idx₂).2.1 :=
    congrArg Fin.val h
  have hr₁ : (finProdFinEquiv.symm idx₁).2.1 < n / K := (finProdFinEquiv.symm idx₁).2.2
  have hr₂ : (finProdFinEquiv.symm idx₂).2.1 < n / K := (finProdFinEquiv.symm idx₂).2.2
  have hp1 : (finProdFinEquiv.symm idx₁).1 = (finProdFinEquiv.symm idx₂).1 := by
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((finProdFinEquiv.symm idx₁).1.1 + 1) * (n / K) ≤
          (finProdFinEquiv.symm idx₂).1.1 * (n / K) :=
        Nat.mul_le_mul_right (n / K) (by omega)
      rw [Nat.add_mul, one_mul] at hle
      omega
    · have hle : ((finProdFinEquiv.symm idx₂).1.1 + 1) * (n / K) ≤
          (finProdFinEquiv.symm idx₁).1.1 * (n / K) :=
        Nat.mul_le_mul_right (n / K) (by omega)
      rw [Nat.add_mul, one_mul] at hle
      omega
  have hp2 : (finProdFinEquiv.symm idx₁).2 = (finProdFinEquiv.symm idx₂).2 := by
    have hfst : (finProdFinEquiv.symm idx₁).1.1 = (finProdFinEquiv.symm idx₂).1.1 :=
      congrArg Fin.val hp1
    rw [hfst] at hval
    ext; omega
  exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)

/-- Partition the first `K * (n / K)` coordinates of `x : Fin n → α` into `K` contiguous blocks of
uniform length `n / K`. -/
def unbalancedBlock {α : Type*} (n K : ℕ) (x : Fin n → α) (j : Fin K) (r : Fin (n / K)) : α :=
  x (unbalancedBlockIdx n K (finProdFinEquiv (j, r)))

@[simp, grind =]
lemma unbalancedBlock_apply {α : Type*} (n K : ℕ) (x : Fin n → α) (j : Fin K)
    (r : Fin (n / K)) :
    unbalancedBlock n K x j r = x (unbalancedBlockIdx n K (finProdFinEquiv (j, r))) := rfl

/-- Canonical GROS mean estimator on `n` observations at confidence level `δ`, partitioning the
first `K * (n / K)` observations into `K = max 1 ⌈8 log(δ⁻¹)⌉` uniform blocks of length `n / K`
and applying `grosEstimator` to the `K` block sample means. -/
noncomputable def grosBanditMeanEstimator (n : ℕ) (δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  let K : ℕ := max 1 (Nat.ceil (8 * Real.log (δ⁻¹)))
  let _ : NeZero K := ⟨by omega⟩
  grosEstimator fun j : Fin K ↦ ProbabilityTheory.sampleMean (unbalancedBlock n K x j)

lemma grosBanditMeanEstimator_def (n : ℕ) (δ : ℝ) (x : Fin n → ℝ) :
    grosBanditMeanEstimator n δ x =
      let K : ℕ := max 1 (Nat.ceil (8 * Real.log (δ⁻¹)))
      let _ : NeZero K := ⟨by omega⟩
      grosEstimator fun j : Fin K ↦ ProbabilityTheory.sampleMean (unbalancedBlock n K x j) := rfl

/-- **GROS concentration bound on arbitrary sample sizes `n ≥ ⌈8 log(δ⁻¹)⌉`**:
discarding the remainder `n mod K` yields `K` disjoint blocks of uniform length `ℓ = n / K ≥ 1`
with `n ≤ 2 * K * ℓ`, so `grosBanditMeanEstimator n δ` concentrates around `μ` within radius
`4 √(2 K v / n)` with probability at least `1 - 2 δ` (each tail at most `δ`). -/
theorem gros_fulfillsRobustMean_unbalanced_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {n : ℕ}
    (hn : Nat.ceil (8 * Real.log (δ⁻¹)) ≤ n)
    (X : Fin n → Ω → ℝ) {μ v : ℝ} (hv : 0 ≤ v)
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt : ∀ i, MemLp (X i) 2 P)
    (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hVar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ v) :
    let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    let r : ℝ := 4 * Real.sqrt (2 * (K : ℝ) * v / (n : ℝ))
    P.real {ω | μ + r < grosBanditMeanEstimator n δ (fun i ↦ X i ω)} ≤ δ ∧
      P.real {ω | grosBanditMeanEstimator n δ (fun i ↦ X i ω) + r < μ} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
  let _ : NeZero K := ⟨hK_pos.ne'⟩
  have hK_max : max 1 K = K := Nat.max_eq_right hK_pos
  have hℓ_pos : 0 < n / K := Nat.div_pos hn hK_pos
  let X_sub : Fin (K * (n / K)) → Ω → ℝ := fun idx ω ↦ X (unbalancedBlockIdx n K idx) ω
  have hX_sub_indep : iIndepFun X_sub P := hIndep.precomp (unbalancedBlockIdx_injective n K)
  have hX_sub_ident : ∀ i i', IdentDistrib (X_sub i) (X_sub i') P P :=
    fun i i' ↦ hIdent (unbalancedBlockIdx n K i) (unbalancedBlockIdx n K i')
  have hX_sub_meas : ∀ i, AEMeasurable (X_sub i) P := fun i ↦ hMeas (unbalancedBlockIdx n K i)
  have hX_sub_lp : ∀ i, MemLp (X_sub i) 2 P := fun i ↦ hInt (unbalancedBlockIdx n K i)
  have hX_sub_mean : ∀ i, ∫ ω, X_sub i ω ∂P = μ := fun i ↦ hMean (unbalancedBlockIdx n K i)
  have hX_sub_var : ∀ i, ∫ ω, (X_sub i ω - μ) ^ 2 ∂P ≤ v :=
    fun i ↦ hVar (unbalancedBlockIdx n K i)
  have hest_congr : ∀ {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] (hK : K₁ = K₂)
      (f₁ : Fin K₁ → ℝ) (f₂ : Fin K₂ → ℝ),
      (∀ j : Fin K₁, f₁ j = f₂ (Fin.cast hK j)) →
      grosEstimator f₁ = grosEstimator f₂ := by
    intro K₁ K₂ _ _ hK f₁ f₂ hf
    subst hK
    have hf_eq : f₁ = f₂ := funext fun j ↦ hf j
    subst hf_eq
    rfl
  have hsm_cast : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → ℝ) (v : Fin b → ℝ),
      (∀ r : Fin a, u r = v (Fin.cast hab r)) →
      ProbabilityTheory.sampleMean u = ProbabilityTheory.sampleMean v := by
    intro a b hab u v huv
    subst hab
    congr 1
    exact funext huv
  have hest_eq : ∀ ω : Ω,
      grosBanditMeanEstimator n δ (fun i ↦ X i ω) =
        grosEstimator (fun j : Fin K ↦
          ProbabilityTheory.sampleMean (sampleBlock (fun idx ↦ X_sub idx ω) j)) := by
    intro ω
    rw [grosBanditMeanEstimator_def]
    have hK_max' : max 1 (Nat.ceil (8 * Real.log (δ⁻¹))) = K := hK_max
    let _ : NeZero (max 1 (Nat.ceil (8 * Real.log (δ⁻¹)))) := ⟨by omega⟩
    have hdiv : n / max 1 (Nat.ceil (8 * Real.log (δ⁻¹))) = n / K := by rw [hK_max']
    let _ : NeZero (n / max 1 (Nat.ceil (8 * Real.log (δ⁻¹)))) := ⟨by omega⟩
    refine hest_congr hK_max' _ _ fun j ↦ hsm_cast hdiv _ _ fun r ↦ ?_
    dsimp only [unbalancedBlock_apply, sampleBlock_apply, unbalancedBlockIdx, X_sub]
    congr 1
    ext
    dsimp only [Fin.val_cast]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact congrArg (fun m ↦ j.1 * m + r.1) hdiv
  have hmin : ∀ ω,
      let _ : NeZero K := ⟨hK_pos.ne'⟩
      IsGrosMinimizer
        (fun j ↦ ProbabilityTheory.sampleMean (sampleBlock (fun idx ↦ X_sub idx ω) j))
        (grosBanditMeanEstimator n δ (fun i ↦ X i ω)) := fun ω ↦ by
    rw [hest_eq ω]
    exact isGrosMinimizer_grosEstimator _
  have hex := gros_fulfillsRobustMean_exact_group P hδ hℓ_pos X_sub hX_sub_indep hX_sub_ident
    hX_sub_meas hX_sub_lp hX_sub_mean hX_sub_var hmin
  have hn_le_two : (n : ℝ) ≤ 2 * ((K * (n / K) : ℕ) : ℝ) := by
    have hdiv_mod : n = K * (n / K) + n % K := (Nat.div_add_mod n K).symm
    have hmod_lt : n % K < K := Nat.mod_lt n hK_pos
    have h1 : K ≤ K * (n / K) := Nat.le_mul_of_pos_right K hℓ_pos
    have hnat : n ≤ 2 * (K * (n / K)) := by omega
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hK_pos hn)
  have hkl_pos : (0 : ℝ) < ((K * (n / K) : ℕ) : ℝ) := by positivity
  have hrad_le : 4 * Real.sqrt ((K : ℝ) * v / ((K * (n / K) : ℕ) : ℝ)) ≤
      4 * Real.sqrt (2 * (K : ℝ) * v / (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    rw [div_le_div_iff₀ hkl_pos hn_pos]
    have hKv_nn : 0 ≤ (K : ℝ) * v := by positivity
    nlinarith
  refine ⟨(measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hex.1,
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hex.2⟩
  · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith

/-- **Repaired Remark `\label{bandits}` on arbitrary sample sizes (`c = 512`, all `δ ∈ (0, 1)`)**:
for every `δ ∈ (0, 1)` and `n ≥ ⌈8 log(δ⁻¹)⌉`, `grosBanditMeanEstimator n δ` satisfies
Assumption 1 at `ε = 1` with constant `c = 512`. -/
theorem gros_fulfillsRobustMean_unbalanced {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : Nat.ceil (8 * Real.log (δ⁻¹)) ≤ n)
    (X : Fin n → Ω → ℝ) {μ v : ℝ} (hv : 0 ≤ v)
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hInt : ∀ i, MemLp (X i) 2 P)
    (hMean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hVar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ v) :
    P.real {ω | μ + rucbRadius v 512 1 δ n <
        grosBanditMeanEstimator n δ (fun i ↦ X i ω)} ≤ δ ∧
      P.real {ω | grosBanditMeanEstimator n δ (fun i ↦ X i ω) +
        rucbRadius v 512 1 δ n < μ} ≤ δ := by
  by_cases hδ_le : δ ≤ Real.exp (-1 / 8)
  · have h8log : 1 ≤ 8 * Real.log (δ⁻¹) := by
      rw [Real.log_inv]
      have hlog : Real.log δ ≤ -1 / 8 := (Real.log_le_iff_le_exp hδ.1).mpr hδ_le
      linarith
    have hK_le : (Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) ≤ 16 * Real.log (δ⁻¹) := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * Real.log (δ⁻¹))
      linarith
    have hub :=
      gros_fulfillsRobustMean_unbalanced_bound P hδ hn X hv hIndep hIdent hMeas hInt hMean hVar
    have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hK_pos hn)
    have hrad_le : 4 * Real.sqrt (2 * (Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) * v / (n : ℝ)) ≤
        rucbRadius v 512 1 δ n := by
      rw [rucbRadius_one v 512 δ hv (by norm_num) hδ]
      have h4 : 4 * Real.sqrt (2 * (Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) * v / (n : ℝ)) =
          Real.sqrt (16 * (2 * (Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) * v / (n : ℝ))) := by
        have hsq16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), hsq16]
      rw [h4]
      refine Real.sqrt_le_sqrt ?_
      calc
        16 * (2 * (Nat.ceil (8 * Real.log (δ⁻¹)) : ℝ) * v / (n : ℝ))
            ≤ 16 * (2 * (16 * Real.log (δ⁻¹)) * v / (n : ℝ)) := by gcongr
        _ = v * (512 * Real.log (δ⁻¹) / (n : ℝ)) := by ring
    refine ⟨(measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hub.1,
      (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hub.2⟩
    · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  · have hδ_gt : Real.exp (-1 / 8) < δ := lt_of_not_ge hδ_le
    let K : ℕ := Nat.ceil (8 * Real.log (δ⁻¹))
    have hK_pos : 0 < K :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos ((one_lt_inv₀ hδ.1).mpr hδ.2)))
    have hlog_gt : -1 / 8 < Real.log δ := by
      rw [← Real.log_exp (-1 / 8)]
      exact Real.log_lt_log (Real.exp_pos _) hδ_gt
    have h8u_lt1 : 8 * Real.log (δ⁻¹) < 1 := by rw [Real.log_inv]; linarith
    have hK_eq1 : K = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by simpa using h8u_lt1.le)) hK_pos
    let K' : ℕ := max 1 (Nat.ceil (8 * Real.log (δ⁻¹)))
    have hKmax1 : K' = 1 := by
      change max 1 K = 1
      rw [hK_eq1]
      decide
    have hm_pos : 0 < n / K' := by
      rw [hKmax1, Nat.div_one]
      exact lt_of_lt_of_le hK_pos hn
    let _ : NeZero K' := ⟨by omega⟩
    let j₀ : Fin K' := ⟨0, by omega⟩
    let idxFun : Fin (n / K') → Fin n :=
      fun r ↦ unbalancedBlockIdx n K' (finProdFinEquiv (j₀, r))
    have hidx_inj : Function.Injective idxFun := fun r₁ r₂ h ↦
      (Prod.mk.inj (finProdFinEquiv.injective (unbalancedBlockIdx_injective n K' h))).2
    let X₀ : Fin (n / K') → Ω → ℝ := fun r ω ↦ X (idxFun r) ω
    have hX₀_indep : iIndepFun X₀ P := hIndep.precomp hidx_inj
    have hX₀_meas : ∀ r, AEMeasurable (X₀ r) P := fun r ↦ hMeas (idxFun r)
    have hX₀_lp : ∀ r, MemLp (X₀ r) 2 P := fun r ↦ hInt (idxFun r)
    have hX₀_mean : ∀ r, ∫ ω, X₀ r ω ∂P = μ := fun r ↦ hMean (idxFun r)
    have hX₀_var : ∀ r, ∫ ω, (X₀ r ω - μ) ^ 2 ∂P ≤ v := fun r ↦ hVar (idxFun r)
    have hS_eq : ∀ ω, grosBanditMeanEstimator n δ (fun i ↦ X i ω) =
        ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω) := fun ω ↦ by
      rw [grosBanditMeanEstimator_def]
      change grosEstimator
          (fun j : Fin K' ↦
            ProbabilityTheory.sampleMean (unbalancedBlock n K' (fun i ↦ X i ω) j)) =
        ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω)
      have hmin : IsGrosMinimizer
          (fun j : Fin K' ↦
            ProbabilityTheory.sampleMean (unbalancedBlock n K' (fun i ↦ X i ω) j))
          (grosEstimator fun j : Fin K' ↦
            ProbabilityTheory.sampleMean (unbalancedBlock n K' (fun i ↦ X i ω) j)) :=
        isGrosMinimizer_grosEstimator _
      have hdist0 : dist
          (grosEstimator fun j : Fin K' ↦
            ProbabilityTheory.sampleMean (unbalancedBlock n K' (fun i ↦ X i ω) j))
          (ProbabilityTheory.sampleMean (fun r ↦ X₀ r ω)) ≤ 2 * 0 := by
        refine dist_le_two_mul_of_isGrosMinimizer hmin (I := Finset.univ) ?_ fun j _ ↦ ?_
        · rw [Finset.card_univ, Fintype.card_fin]; omega
        · have hj : j = j₀ := Fin.ext (by change j.1 = 0; omega)
          subst hj
          have hfun : unbalancedBlock n K' (fun i ↦ X i ω) j₀ = fun r ↦ X₀ r ω := rfl
          rw [hfun]
          exact (dist_self _).le
      rw [mul_zero] at hdist0
      exact dist_eq_zero.mp (le_antisymm hdist0 dist_nonneg)
    have hn_eq : (n : ℝ) = ((n / K' : ℕ) : ℝ) := by
      have : n / K' = n := by rw [hKmax1, Nat.div_one]
      rw [this]
    exact tail_le_of_sampleMean_le_exp P (by norm_num) hδ hδ_gt hm_pos hv hX₀_indep hX₀_meas
      hX₀_lp hX₀_mean hX₀_var hS_eq hn_eq

/-- **Witnessing Assumption 1 for GROS**: `grosBanditMeanEstimator` satisfies
`FulfillsRobustMeanAssumption` with `ε = 1`, `c = 512`, and minimum sample-size threshold
`n₀ δ = ⌈8 log(δ⁻¹)⌉` for all `δ ∈ (0, 1)`. -/
theorem gros_fulfillsRobustMeanAssumption :
    FulfillsRobustMeanAssumption 1 512 (fun δ ↦ Nat.ceil (8 * Real.log (δ⁻¹)))
      grosBanditMeanEstimator := by
  refine ⟨by norm_num, le_rfl, by norm_num, ?_⟩
  intro Ω _ P _ n δ hδ _ hn X μ v hv hIndep hIdent hMeas hInt1p1 hMean hMoment
  have hsq_eq : ∀ i : Fin n, (fun ω ↦ |X i ω - μ| ^ ((1 : ℝ) + 1)) = fun ω ↦ (X i ω - μ) ^ 2 := by
    intro i; ext ω
    have h2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast, sq_abs]
  have hInt2 : ∀ i : Fin n, MemLp (X i) 2 P := fun i ↦ by
    have hsq_int : Integrable (fun ω ↦ (X i ω - μ) ^ 2) P := by
      rw [← hsq_eq i]; exact hInt1p1 i
    have hsub_lp : MemLp (fun ω ↦ X i ω - μ) 2 P :=
      (memLp_two_iff_integrable_sq ((hMeas i).sub aemeasurable_const).aestronglyMeasurable).mpr
        hsq_int
    have heq : X i = fun ω ↦ (X i ω - μ) + μ := by ext ω; ring
    rw [heq]
    exact hsub_lp.add (memLp_const μ)
  have hVar : ∀ i : Fin n, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ v := fun i ↦ by
    rw [← hsq_eq i]; exact hMoment i
  exact gros_fulfillsRobustMean_unbalanced P hδ hn X hv hIndep hIdent hMeas hInt2 hMean hVar

end RobustMeanAssumption

/-! ### 3. Counterexample to `c = 16` in Remark `\label{bandits}` -/

section BanditsCounterexample

private lemma exp_pos_gt_of_sum_taylor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

/-- **Counterexample refuting `c = 16` in Remark `\label{bandits}`**:
with `K = 61`, `ℓ = 1`, `n = 61`, `δ = exp (-61 / 8) ∈ (0, 1)`, and `P_pi` the `61`-fold product
of the two-point mean-`0`, variance-`1` distribution `(9 / 13) * δ_{-2/3} + (4 / 13) * δ_{3/2}`,
we have `K = ⌈8 log(δ⁻¹)⌉`, i.i.d. coordinates `X i` with `𝔼[X i] = 0` and `𝔼[X i ^ 2] = 1`,
and `P_pi.real {ω | 0 + rucbRadius 1 16 1 δ 61 < grosEstimator (fun j ↦ X j ω)} > δ`. -/
theorem not_gros_fulfillsRobustMean_c16 :
    let δ : ℝ := Real.exp (-61 / 8)
    let K : ℕ := 61
    let p : unitInterval := ⟨4 / 13, by norm_num, by norm_num⟩
    let P : Measure (Fin K → ℕ) := Measure.pi fun _ : Fin K ↦ Ber((1 : ℕ), 0, p)
    let f : ℕ → ℝ := fun b ↦ if b = 1 then (3 / 2 : ℝ) else (-2 / 3 : ℝ)
    let X : Fin K → (Fin K → ℕ) → ℝ := fun j ω ↦ f (ω j)
    let μ_star : (Fin K → ℕ) → ℝ :=
      fun ω ↦ grosEstimator (fun j ↦ ProbabilityTheory.sampleMean (fun _ : Fin 1 ↦ X j ω))
    δ ∈ Set.Ioo 0 1 ∧
      Nat.ceil (8 * Real.log (δ⁻¹)) = K ∧
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i i', IdentDistrib (X i) (X i') P P) ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i, ∫ ω, (X i ω - 0) ^ 2 ∂P = 1) ∧
      δ < P.real {ω | 0 + rucbRadius 1 16 1 δ K < μ_star ω} := by
  let δ : ℝ := Real.exp (-61 / 8)
  let K : ℕ := 61
  let p : unitInterval := ⟨4 / 13, by norm_num, by norm_num⟩
  let P : Measure (Fin K → ℕ) := Measure.pi fun _ : Fin K ↦ Ber((1 : ℕ), 0, p)
  let f : ℕ → ℝ := fun b ↦ if b = 1 then (3 / 2 : ℝ) else (-2 / 3 : ℝ)
  let X : Fin K → (Fin K → ℕ) → ℝ := fun j ω ↦ f (ω j)
  let μ_star : (Fin K → ℕ) → ℝ :=
    fun ω ↦ grosEstimator (fun j ↦ ProbabilityTheory.sampleMean (fun _ : Fin 1 ↦ X j ω))
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hceil : Nat.ceil (8 * Real.log (δ⁻¹)) = K := by
    have hlog : 8 * Real.log (δ⁻¹) = (61 : ℝ) := by
      dsimp only [δ]
      rw [← Real.exp_neg, Real.log_exp]; norm_num
    rw [hlog]; norm_num
  have hP : IsProbabilityMeasure P := inferInstance
  have hindep_nat : iIndepFun (fun (j : Fin K) (ω : Fin K → ℕ) ↦ ω j) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hindep : iIndepFun X P :=
    hindep_nat.comp (fun _ ↦ f) (fun _ ↦ Measurable.of_discrete)
  have hlaw_nat : ∀ j : Fin K, HasLaw (fun ω : Fin K → ℕ ↦ ω j) Ber((1 : ℕ), 0, p) P :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin K ↦ Ber((1 : ℕ), 0, p)) j).hasLaw
  have hident : ∀ i i' : Fin K, IdentDistrib (X i) (X i') P P := fun i i' ↦
    ((hlaw_nat i).identDistrib (hlaw_nat i')).comp (Measurable.of_discrete : Measurable f)
  have hP_eq_1 : ∀ j : Fin K, P.real {ω | ω j = 1} = 4 / 13 := fun j ↦ by
    rw [show ({ω : Fin K → ℕ | ω j = 1} : Set (Fin K → ℕ)) = (fun ω ↦ ω j) ⁻¹' {1} from rfl,
      ← map_measureReal_apply (measurable_pi_apply j) MeasurableSet.of_discrete,
      (hlaw_nat j).map_eq]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p MeasurableSet.of_discrete
      (by simp) (by simp)]
  have hP_eq_0 : ∀ j : Fin K, P.real {ω | ω j = 0} = 9 / 13 := fun j ↦ by
    rw [show ({ω : Fin K → ℕ | ω j = 0} : Set (Fin K → ℕ)) = (fun ω ↦ ω j) ⁻¹' {0} from rfl,
      ← map_measureReal_apply (measurable_pi_apply j) MeasurableSet.of_discrete,
      (hlaw_nat j).map_eq]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p MeasurableSet.of_discrete
      (by simp) (by simp)]
    norm_num
  have hint_g : ∀ (g : ℕ → ℝ) (j : Fin K),
      ∫ ω, g (ω j) ∂P = (4 / 13 : ℝ) * g 1 + (9 / 13 : ℝ) * g 0 := fun g j ↦ by
    have hlaw_int : ∫ ω, g (ω j) ∂P = ∫ b, g b ∂Ber((1 : ℕ), 0, p) := by
      rw [← integral_map (measurable_pi_apply j).aemeasurable
        (Measurable.of_discrete : Measurable g).aestronglyMeasurable, (hlaw_nat j).map_eq]
    rw [hlaw_int, integral_bernoulliMeasure]
    simp only [smul_eq_mul]; ring
  have hmean : ∀ j : Fin K, ∫ ω, X j ω ∂P = 0 := fun j ↦ by
    change ∫ ω, f (ω j) ∂P = 0
    rw [hint_g f j]
    simp [f]; norm_num
  have hvar : ∀ j : Fin K, ∫ ω, (X j ω - 0) ^ 2 ∂P = 1 := fun j ↦ by
    change ∫ ω, (f (ω j) - 0) ^ 2 ∂P = 1
    rw [hint_g (fun b ↦ (f b - 0) ^ 2) j]
    simp [f]; norm_num
  have hrad_val : rucbRadius 1 16 1 δ K = Real.sqrt 2 := by
    rw [rucbRadius_one 1 16 δ (by norm_num) (by norm_num) hδ]
    have hlog : Real.log (δ⁻¹) = 61 / 8 := by
      dsimp only [δ]; rw [← Real.exp_neg, Real.log_exp]; norm_num
    rw [hlog]
    congr 1; norm_num [K]
  have hsub_event :
      {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧
          (∑ j : Fin K, if ω j = 1 then (1 : ℕ) else 0) = 31} ⊆
        {ω : Fin K → ℕ | 0 + rucbRadius 1 16 1 δ K < μ_star ω} := by
    intro ω ⟨_, hcnt⟩
    simp only [Set.mem_ofPred_eq]
    have hμ_val : μ_star ω = 3 / 2 := by
      let μ_grp : Fin K → ℝ := fun j ↦ ProbabilityTheory.sampleMean (fun _ : Fin 1 ↦ X j ω)
      have hμ_grp_eq : ∀ j, μ_grp j = f (ω j) := fun j ↦ by
        simp [μ_grp, ProbabilityTheory.sampleMean_apply, X]
      let S₁ : Finset (Fin K) := Finset.univ.filter fun j ↦ ω j = 1
      have hS₁_card : S₁.card = 31 := by
        dsimp only [S₁]; rw [Finset.card_filter]; exact hcnt
      have hdepth_32 : grosDepth μ_grp (3 / 2 : ℝ) = 0 := by
        refine le_antisymm ?_ (grosDepth_nonneg _ _)
        rw [grosDepth_le_iff]
        refine ⟨S₁, by rw [hS₁_card]; decide, fun j hj ↦ ?_⟩
        rw [hμ_grp_eq j, (Finset.mem_filter.mp hj).2]
        simp [f]
      have huniq_min : ∀ ν : ℝ, IsGrosMinimizer μ_grp ν → ν = 3 / 2 := fun ν hν ↦ by
        have hdepth_nu : grosDepth μ_grp ν = 0 :=
          le_antisymm (((isGrosMinimizer_iff μ_grp ν).mp hν (3 / 2 : ℝ)).trans_eq hdepth_32)
            (grosDepth_nonneg _ _)
        obtain ⟨I₀, hI₀, hle₀⟩ := (grosDepth_le_iff μ_grp ν 0).mp hdepth_nu.le
        have hinter_nonempty : (S₁ ∩ I₀).Nonempty := by
          have hunion : (S₁ ∪ I₀).card ≤ 61 := by
            simpa [Fintype.card_fin, K] using Finset.card_le_univ (S₁ ∪ I₀)
          have hcard := Finset.card_union_add_card_inter S₁ I₀
          have hI₀' : 30 < I₀.card := by simpa [K] using hI₀
          exact Finset.card_pos.mp (by omega)
        obtain ⟨j₀, hj₀⟩ := hinter_nonempty
        rcases Finset.mem_inter.mp hj₀ with ⟨hj₀S, hj₀I⟩
        have hdist0 : dist (μ_grp j₀) ν = 0 :=
          le_antisymm (hle₀ j₀ hj₀I) dist_nonneg
        have hν_eq : ν = μ_grp j₀ := (dist_eq_zero.mp hdist0).symm
        rw [hν_eq, hμ_grp_eq j₀, (Finset.mem_filter.mp hj₀S).2]
        simp [f]
      have hex_min : ∃ ν : ℝ, IsGrosMinimizer μ_grp ν := ⟨(3 / 2 : ℝ),
        (isGrosMinimizer_iff μ_grp (3 / 2 : ℝ)).mpr fun ν ↦ by
          rw [hdepth_32]; exact grosDepth_nonneg _ _⟩
      exact huniq_min (μ_star ω) (isGrosMinimizer_grosEstimator_of_exists hex_min)
    rw [hμ_val, hrad_val, zero_add]
    have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hS_meas : ∀ s : Finset (Fin K),
      MeasurableSet {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧
        (∀ j, (j ∈ s ↔ ω j = 1))} := fun s ↦ by
    have heq : {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧ (∀ j, (j ∈ s ↔ ω j = 1))} =
        ⋂ j : Fin K, (Function.eval j) ⁻¹' {if j ∈ s then 1 else 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Function.eval]
      constructor
      · rintro ⟨h01, hs⟩ j
        by_cases hj : j ∈ s
        · simp [hj, (hs j).mp hj]
        · have hne1 : ω j ≠ 1 := fun h1 ↦ hj ((hs j).mpr h1)
          rcases h01 j with h0 | h1
          · simp [hj, h0]
          · exact (hne1 h1).elim
      · intro h
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hj := h j; split_ifs at hj <;> simp [hj]
        · have hj := h j; by_cases hjs : j ∈ s <;> simp [hjs] at hj <;> simp [hjs, hj]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) MeasurableSet.of_discrete
  have hprob_slice : ∀ s : Finset (Fin K),
      P.real {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧ (∀ j, (j ∈ s ↔ ω j = 1))} =
        (4 / 13 : ℝ) ^ s.card * (9 / 13 : ℝ) ^ (K - s.card) := fun s ↦ by
    let E : Fin K → Set (Fin K → ℕ) := fun j ↦ (Function.eval j) ⁻¹' {if j ∈ s then 1 else 0}
    have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
      (measurable_pi_apply j) MeasurableSet.of_discrete
    have hE_indep : iIndepSet E P :=
      (iIndepSet_iff_meas_biInter hE_meas).mpr fun t ↦
        (iIndepFun_pi (μ := fun _ : Fin K ↦ Ber((1 : ℕ), 0, p))
          (fun _ ↦ aemeasurable_id)).meas_biInter (S := t)
          fun j _ ↦ ⟨{if j ∈ s then 1 else 0}, MeasurableSet.of_discrete, rfl⟩
    have hinter_eq :
        {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧ (∀ j, (j ∈ s ↔ ω j = 1))} =
          ⋂ j ∈ (Finset.univ : Finset (Fin K)), E j := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left, E,
        Set.mem_preimage, Set.mem_singleton_iff, Function.eval]
      constructor
      · rintro ⟨h01, hs⟩ j
        by_cases hj : j ∈ s
        · simp [hj, (hs j).mp hj]
        · have hne1 : ω j ≠ 1 := fun h1 ↦ hj ((hs j).mpr h1)
          rcases h01 j with h0 | h1
          · simp [hj, h0]
          · exact (hne1 h1).elim
      · intro h
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have hj := h j; split_ifs at hj <;> simp [hj]
        · have hj := h j; by_cases hjs : j ∈ s <;> simp [hjs] at hj <;> simp [hjs, hj]
    have hmeas_inter : P (⋂ j ∈ (Finset.univ : Finset (Fin K)), E j) = ∏ j : Fin K, P (E j) :=
      hE_indep.meas_biInter Finset.univ
    rw [hinter_eq, measureReal_def, hmeas_inter, ENNReal.toReal_prod]
    have hterm : ∀ j : Fin K,
        (P (E j)).toReal = if j ∈ s then (4 / 13 : ℝ) else (9 / 13 : ℝ) := fun j ↦ by
      rw [← measureReal_def]
      by_cases hj : j ∈ s
      · simp only [hj, ite_true, E, Set.preimage, Set.mem_singleton_iff, Function.eval]
        exact hP_eq_1 j
      · simp only [hj, ite_false, E, Set.preimage, Set.mem_singleton_iff, Function.eval]
        exact hP_eq_0 j
    simp_rw [hterm]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const]
    have hcard_univ : (Finset.univ.filter (fun j : Fin K ↦ j ∈ s)).card = s.card := by
      congr 1; ext j; simp
    have hcard_compl : (Finset.univ.filter (fun j : Fin K ↦ j ∉ s)).card = K - s.card := by
      have h1 : (Finset.univ.filter (fun j : Fin K ↦ j ∈ s)).card +
          (Finset.univ.filter (fun j : Fin K ↦ j ∉ s)).card = K := by
        simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin K))) (p := fun j ↦ j ∈ s)
      omega
    rw [hcard_univ, hcard_compl]
  obtain ⟨S₃₁, hS₃₁_def⟩ : ∃ S₃₁ : Finset (Finset (Fin K)),
      S₃₁ = Finset.univ.powersetCard 31 := ⟨_, rfl⟩
  have hS₃₁_sub : (⋃ s ∈ S₃₁,
      {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧ (∀ j, (j ∈ s ↔ ω j = 1))}) ⊆
      {ω : Fin K → ℕ | 0 + rucbRadius 1 16 1 δ K < μ_star ω} := by
    intro ω hω
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at hω
    obtain ⟨s, hs, h01, hiff⟩ := hω
    refine hsub_event ⟨h01, ?_⟩
    rw [hS₃₁_def] at hs
    have hcard : s.card = 31 := (Finset.mem_powersetCard.mp hs).2
    have hfilt : (Finset.univ.filter fun j : Fin K ↦ ω j = 1) = s := by
      ext j; simp [hiff j]
    rw [← Finset.card_filter, hfilt, hcard]
  have hdisj : Set.PairwiseDisjoint (S₃₁ : Set (Finset (Fin K))) fun s ↦
      {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧ (∀ j, (j ∈ s ↔ ω j = 1))} := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    apply hne
    ext j; exact (h1 j).trans (h2 j).symm
  have hunion_prob :
      P.real (⋃ s ∈ S₃₁,
        {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧ (∀ j, (j ∈ s ↔ ω j = 1))}) =
        (Nat.choose 61 31 : ℝ) * ((4 / 13 : ℝ) ^ 31 * (9 / 13 : ℝ) ^ 30) := by
    rw [measureReal_biUnion_finset hdisj (fun s _ ↦ hS_meas s)]
    have hsum_term : ∀ s ∈ S₃₁,
        P.real {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧ (∀ j, (j ∈ s ↔ ω j = 1))} =
          (4 / 13 : ℝ) ^ 31 * (9 / 13 : ℝ) ^ 30 := fun s hs ↦ by
      rw [hS₃₁_def] at hs
      rw [hprob_slice s, (Finset.mem_powersetCard.mp hs).2]
      norm_num [K]
    rw [Finset.sum_congr rfl hsum_term, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard31 : S₃₁.card = Nat.choose 61 31 := by
      rw [hS₃₁_def]; exact Finset.card_powersetCard 31 Finset.univ
    exact_mod_cast hcard31
  have hterm_gt : δ < (Nat.choose 61 31 : ℝ) * ((4 / 13 : ℝ) ^ 31 * (9 / 13 : ℝ) ^ 30) := by
    have hexp_ge : (145 / 128 : ℝ) ≤ Real.exp (1 / 8) := by
      have hsum := exp_pos_gt_of_sum_taylor (by norm_num : (0 : ℝ) ≤ 1 / 8) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      linarith [show (1 / 8 : ℝ) ^ 0 / ↑(Nat.factorial 0) + (1 / 8 : ℝ) ^ 1 / ↑(Nat.factorial 1) +
        (1 / 8 : ℝ) ^ 2 / ↑(Nat.factorial 2) = 145 / 128 by norm_num]
    have hpow : (145 / 128 : ℝ) ^ 61 ≤ Real.exp (61 / 8) := by
      have h1 : (Real.exp (1 / 8)) ^ 61 = Real.exp (61 / 8) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [← h1]
      exact pow_le_pow_left₀ (by norm_num) hexp_ge 61
    have hδ_le : δ ≤ (128 / 145 : ℝ) ^ 61 := by
      have hpos : (0 : ℝ) < (145 / 128 : ℝ) ^ 61 := by positivity
      dsimp only [δ]
      rw [show (-61 / 8 : ℝ) = -(61 / 8) by ring, Real.exp_neg,
        show (128 / 145 : ℝ) ^ 61 = ((145 / 128 : ℝ) ^ 61)⁻¹ by norm_num]
      exact inv_anti₀ hpos hpow
    have hchoose : Nat.choose 61 31 = 232714176627630544 := by decide
    have hrat : ((128 / 145 : ℝ) ^ 61) <
        (Nat.choose 61 31 : ℝ) * ((4 / 13 : ℝ) ^ 31 * (9 / 13 : ℝ) ^ 30) := by
      rw [hchoose]; norm_num
    exact hδ_le.trans_lt hrat
  have hfinal : δ < P.real {ω | 0 + rucbRadius 1 16 1 δ K < μ_star ω} :=
    hterm_gt.trans_le (hunion_prob ▸ measureReal_mono hS₃₁_sub (measure_ne_top P _))
  exact ⟨hδ, hceil, hP, hindep, hident, hmean, hvar, hfinal⟩

end BanditsCounterexample

end Papers.arxiv_2402_15442
