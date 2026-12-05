module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Khojaste, Geoffrey Pritchard, and
   Golbon Zakeri, "Quantile Fourier regressions for decision making under uncertainty",
   arXiv:2409.10455 (v1), https://arxiv.org/abs/2409.10455. Original paper copyright (c) 2024
   Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs formalized in Lean 4 (Apache-2.0); no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2409_10455.Applications
public import Papers.arxiv_2409_10455.QuantileFourier

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Periodic Markov Serial-Dependence Models, Maximum Likelihood Convexity, and MDP Pipelines

This module formalizes Section 3 ("A Markov model of serial dependence",
lines 208–388, `\eqref{eq:periodic_pij}` and `\eqref{eq:example_ineq_constraints}`–
`\eqref{eq:example_col_constraints}`) of Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri,
*"Quantile Fourier regressions for decision making under uncertainty"*, `arXiv:2409.10455v1`,
together with end-to-end pipeline theorems connecting Sections 2, 3, 4, 5, and 6 under standard
Lean axioms:

1. **Quantile-partition finite-state discretization $Z_t$ and marginal law $\pi_i = p_i - p_{i-1}$
   (lines 215–228, 236–240)**:
   quantile state intervals `quantileStateInterval`, measurable threshold-counting classifier
   `discretizeByQuantiles` with pairwise disjointness and $\mathbb{R}$-covering under `Monotone q`,
   the discrete-state process `quantileStateProcess` preserving `IsCyclostationary` under periodic
   (and Fourier-expanded) quantile curves, and exact marginal probability formulas
   $\mathbb{P}(Z_t = i) = p_i - p_{i-1}$.
2. **Empirical transition matrices, uniform quantiles, doubly stochastic characterization, and
   homogeneous geometric sojourn laws (lines 230–246, 265–266)**:
   row-normalized empirical count matrix `empiricalTransitionMatrix`, equally spaced quantiles
   `equallySpacedQuantile` with uniform differences $1 / (m + 1)$, equivalence between uniform
   stationarity and `doublyStochastic` membership, and exact geometric run-length probabilities
   $(1 - p) p^n$ for homogeneous Markov chains.
3. **Periodic basis transition models `\eqref{eq:periodic_pij}` and two-state sinusoidal example
   (lines 247–326)**:
   `periodicTransitionProb` and `fourierTransitionProb`, the two-state sinusoidal transition matrix
   `twoStateSinusoidalP` ($\omega = \pi / 6$ at $T = 12$), exact characterizations of probability
   bounds `\eqref{eq:example_ineq_constraints}`, row sums `\eqref{eq:example_row_constraints}`,
   column sums `\eqref{eq:example_col_constraints}`, and `doublyStochastic` membership, linear
   dependence of the 12 row/column equality functionals
   (`not_linearIndependent_twoStateRowColConstraintLM`),
   and a concrete non-constant doubly stochastic sinusoidal witness `twoStateWitnessGamma`.
4. **Maximum likelihood estimation, convexity, Fourier constraint reduction, and 30-step example
   (lines 329–387)**:
   `ObservedTransition`, `transitionLikelihood`, `negLogLikelihood`, `PosLikelihoodDomain`,
   log-likelihood maximization-to-minimization equivalence, convexity of `PeriodicMarkovFeasible`
   and `ConvexOn` of `negLogLikelihood`, exact reduction of $m$-state Fourier row-sum and
   stationarity constraints via `fourierExpansion_eq_iff`, and joint inhabitation on the paper's
   explicit 31-state / 30-transition example sequence.
5. **End-to-end cyclostationary Markov and MDP pipelines (Sections 2 -> 3 -> 4 -> 5 & 6)**:
   discrete-time Ionescu–Tulcea realization `fourierMarkovKernel` proving `IsCyclostationary` with
   constant marginal $\pi$, and end-to-end optimal cyclostationary policy theorems for the Waitaki
   reservoir MDP ($T = 52$) and offshore wind 14-CCGT backup MDP ($T = 8760$).

## Main declarations

- `quantileStateInterval`, `discretizeByQuantiles`, `quantileStateProcess`,
  `isCyclostationary_quantileStateProcess`, `measureReal_quantileStateProcess_eq_sub`,
  `measureReal_quantileStateProcess_eq_sub_of_le`.
- `empiricalTransitionMatrix`, `equallySpacedQuantile`,
  `uniform_stationary_iff_mem_doublyStochastic`, `homogeneous_sojourn_prob_eq`.
- `periodicTransitionProb`, `fourierTransitionProb`, `twoStateSinusoidalP`,
  `twoStateSinusoidalP_mem_Icc_iff`, `twoStateSinusoidalP_row_sum_eq_one_iff`,
  `twoStateSinusoidalP_col_sum_eq_one_iff`, `twoStateSinusoidalP_mem_doublyStochastic_iff`,
  `not_linearIndependent_twoStateRowColConstraintLM`, `twoStateWitnessGamma`.
- `ObservedTransition`, `transitionLikelihood`, `negLogLikelihood`, `PosLikelihoodDomain`,
  `PeriodicMarkovFeasible`, `convexOn_negLogLikelihood`,
  `fourierTransitionProb_row_sum_eq_one_iff`, `fourierTransitionProb_stationary_eq_iff`,
  `exampleObservedStates`, `exampleObservedTransitions`.
- `fourierMarkovKernel`, `isCyclostationary_fourierMarkovChain`,
  `exists_waitaki_optimal_of_fourierMarkovFeasible`,
  `exists_ccgt_optimal_of_fourierMarkovFeasible`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10455v1`):
- Section 3, lines 215–228 & 236–246: `quantileStateInterval`, `discretizeByQuantiles`,
  `quantileStateProcess`, `isCyclostationary_quantileStateProcess`,
  `measureReal_quantileStateProcess_eq_sub`, `empiricalTransitionMatrix`, `equallySpacedQuantile`,
  `uniform_stationary_iff_mem_doublyStochastic`.
- Section 3, lines 247–326 (`\eqref{eq:periodic_pij}`, `\eqref{eq:example_ineq_constraints}`–
  `\eqref{eq:example_col_constraints}`): `homogeneous_sojourn_prob_eq`, `periodicTransitionProb`,
  `fourierTransitionProb`, `twoStateSinusoidalP`, `twoStateSinusoidalP_mem_Icc_iff`,
  `twoStateSinusoidalP_row_sum_eq_one_iff`, `twoStateSinusoidalP_col_sum_eq_one_iff`,
  `twoStateSinusoidalP_mem_doublyStochastic_iff`, `twoStateRowColConstraintLM`,
  `not_linearIndependent_twoStateRowColConstraintLM`, `twoStateWitnessGamma`.
- Section 3, lines 329–387: `ObservedTransition`, `transitionLikelihood`, `negLogLikelihood`,
  `PosLikelihoodDomain`, `isMaxOn_transitionLikelihood_iff_isMinOn_negLogLikelihood`,
  `PeriodicMarkovFeasible`, `convex_periodicMarkovFeasible`, `convexOn_negLogLikelihood`,
  `fourierTransitionProb_row_sum_eq_one_iff`, `fourierTransitionProb_stationary_eq_iff`,
  `exampleObservedStates`, `exampleObservedTransitions`, `twoStateWitnessGamma_mem_exampleDomain`.
- Sections 2–6 end-to-end pipelines: `fourierMarkovKernel`, `sampledFourierTransition`,
  `isCyclostationary_fourierMarkovChain`, `exists_waitaki_optimal_of_fourierMarkovFeasible`,
  `exists_ccgt_optimal_of_fourierMarkovFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory Statistics
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2409_10455

open scoped Papers.arxiv_2409_10455

/-! ### 1. Quantile-Partition Discretization $Z_t$ and Marginal Law $\pi_i = p_i - p_{i-1}$ -/

section QuantileDiscretization

/-- Quantile-partition interval $I_i \subseteq \mathbb{R}$ for state `i : Fin (m + 1)` determined by
`m` threshold values `q : Fin m → ℝ` (Section 3, lines 217–224): `Set.univ` when `m = 0`, and for
`1 ≤ m`, $(-\infty, q_0)$ at `i = 0`, $[q_{i-1}, q_i)$ for `0 < i < m`, and $[q_{m-1}, \infty)$ at
`i = m`. -/
def quantileStateInterval {m : ℕ} (q : Fin m → ℝ) (i : Fin (m + 1)) : Set ℝ :=
  if hm : m = 0 then Set.univ
  else if i.1 = 0 then Set.Iio (q ⟨0, Nat.pos_of_ne_zero hm⟩)
  else if him : i.1 < m then Set.Ico (q ⟨i.1 - 1, by omega⟩) (q ⟨i.1, him⟩)
  else Set.Ici (q ⟨m - 1, by omega⟩)

/-- Definitional unfolding of `quantileStateInterval`. -/
theorem quantileStateInterval_def {m : ℕ} (q : Fin m → ℝ) (i : Fin (m + 1)) :
    quantileStateInterval q i =
      if hm : m = 0 then Set.univ
      else if i.1 = 0 then Set.Iio (q ⟨0, Nat.pos_of_ne_zero hm⟩)
      else if him : i.1 < m then Set.Ico (q ⟨i.1 - 1, by omega⟩) (q ⟨i.1, him⟩)
      else Set.Ici (q ⟨m - 1, by omega⟩) := rfl

/-- Every `quantileStateInterval q i` is a Borel measurable set in `ℝ`. -/
theorem measurableSet_quantileStateInterval {m : ℕ} (q : Fin m → ℝ) (i : Fin (m + 1)) :
    MeasurableSet (quantileStateInterval q i) := by
  rw [quantileStateInterval_def]
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_Iio
  · exact measurableSet_Ico
  · exact measurableSet_Ici

/-- Measurable finite-state classifier assigning `x : ℝ` to the count of thresholds `q j ≤ x` in
`Fin (m + 1)` (Section 3, lines 218–224). -/
noncomputable def discretizeByQuantiles {m : ℕ} (q : Fin m → ℝ) (x : ℝ) : Fin (m + 1) :=
  ⟨min m (∑ j : Fin m, (Set.Ici (q j)).indicator (1 : ℝ → ℕ) x),
    Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Definitional unfolding of `discretizeByQuantiles`. -/
theorem discretizeByQuantiles_def {m : ℕ} (q : Fin m → ℝ) (x : ℝ) :
    discretizeByQuantiles q x =
      ⟨min m (∑ j : Fin m, (Set.Ici (q j)).indicator (1 : ℝ → ℕ) x),
        Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := rfl

/-- `discretizeByQuantiles q` is Borel measurable for every threshold vector `q : Fin m → ℝ`. -/
theorem measurable_discretizeByQuantiles {m : ℕ} (q : Fin m → ℝ) :
    Measurable (discretizeByQuantiles q) := by
  let cnt : ℝ → ℕ := fun x ↦ ∑ j : Fin m, (Set.Ici (q j)).indicator (1 : ℝ → ℕ) x
  have hcnt : Measurable cnt :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator measurableSet_Ici
  let toFin : ℕ → Fin (m + 1) := fun n ↦ ⟨min m n, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  exact Measurable.of_discrete (f := toFin).comp hcnt

private theorem sum_indicator_Ici_le {m : ℕ} (q : Fin m → ℝ) (x : ℝ) :
    (∑ j : Fin m, (Set.Ici (q j)).indicator (1 : ℝ → ℕ) x) ≤ m := by
  calc ∑ j : Fin m, (Set.Ici (q j)).indicator (1 : ℝ → ℕ) x
      ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ ↦ by
        by_cases h : q j ≤ x <;> simp [Set.indicator, h]
    _ = m := by simp

/-- The intervals `quantileStateInterval q i` cover `ℝ` for every threshold vector `q`. -/
theorem iUnion_quantileStateInterval {m : ℕ} (q : Fin m → ℝ) :
    (⋃ i : Fin (m + 1), quantileStateInterval q i) = Set.univ := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by simp [quantileStateInterval_def]⟩
  · by_cases h0 : x < q ⟨0, hm⟩
    · exact ⟨0, by simp [quantileStateInterval_def, hm.ne', h0]⟩
    · by_cases hall : ∀ j : Fin m, q j ≤ x
      · refine ⟨Fin.last m, ?_⟩
        simp [quantileStateInterval_def, hm.ne', Fin.val_last, hall ⟨m - 1, by omega⟩]
      · push Not at hall
        have hex : ∃ r, ∃ (hr : r < m), x < q ⟨r, hr⟩ := by
          rcases hall with ⟨j, hj⟩; exact ⟨j.1, j.2, hj⟩
        let r := Nat.find hex
        rcases Nat.find_spec hex with ⟨hr_lt, hr_gt⟩
        have hr_pos : 0 < r := by
          by_contra hr0
          have h0' : r = 0 := by omega
          have hfeq : (⟨r, hr_lt⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext h0'
          exact h0 (hfeq ▸ hr_gt)
        have hprev : q ⟨r - 1, by omega⟩ ≤ x := by
          by_contra hlt
          exact Nat.find_min hex (show r - 1 < r by omega) ⟨by omega, lt_of_not_ge hlt⟩
        refine ⟨⟨r, Nat.lt_succ_of_lt hr_lt⟩, ?_⟩
        rw [quantileStateInterval_def]
        split_ifs with h1 h2
        · exact (hm.ne' h1).elim
        · exact (hr_pos.ne' h2).elim
        · exact ⟨hprev, hr_gt⟩

private theorem discretizeByQuantiles_eq_of_mem {m : ℕ} {q : Fin m → ℝ} (hq : Monotone q)
    {x : ℝ} {i : Fin (m + 1)} (hx : x ∈ quantileStateInterval q i) :
    discretizeByQuantiles q x = i := by
  ext
  change min m (∑ j : Fin m, (Set.Ici (q j)).indicator (1 : ℝ → ℕ) x) = i.1
  rw [Nat.min_eq_right (sum_indicator_Ici_le q x)]
  rw [quantileStateInterval_def] at hx
  split_ifs at hx with hm hi0 him
  · subst hm; simp [Fin.eq_zero i]
  · rw [Set.mem_Iio] at hx
    rw [hi0]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : x < q j :=
      hx.trans_le (hq (show ⟨0, Nat.pos_of_ne_zero hm⟩ ≤ j from Nat.zero_le j.1))
    simp [Set.indicator_of_notMem (Set.notMem_Ici.mpr hj)]
  · rw [Set.mem_Ico] at hx
    have hsplit : ∀ j : Fin m,
        (Set.Ici (q j)).indicator (1 : ℝ → ℕ) x = if j.1 < i.1 then 1 else 0 := fun j ↦ by
      by_cases hji : j.1 < i.1
      · have hjle : q j ≤ x :=
          (hq (show j ≤ ⟨i.1 - 1, by omega⟩ from Nat.le_sub_one_of_lt hji)).trans hx.1
        simp [hji, Set.indicator_of_mem (Set.mem_Ici.mpr hjle)]
      · have hjgt : x < q j :=
          hx.2.trans_le (hq (show ⟨i.1, him⟩ ≤ j by change i.1 ≤ j.1; omega))
        simp [hji, Set.indicator_of_notMem (Set.notMem_Ici.mpr hjgt)]
    simp_rw [hsplit]
    have hcard : (∑ j : Fin m, if j.1 < i.1 then (1 : ℕ) else 0) =
        (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1).card := by simp [Finset.sum_boole]
    rw [hcard]
    refine (Finset.card_bij (fun k (_ : k ∈ Finset.univ) ↦ (⟨k.1, k.2.trans him⟩ : Fin m))
      (fun k _ ↦ by simp [k.2]) (fun k₁ _ k₂ _ h ↦ Fin.ext (by injection h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
        by ext; rfl⟩)).symm.trans (Fintype.card_fin i.1)
  · rw [Set.mem_Ici] at hx
    have hi_eq : i.1 = m := by omega
    have hall : ∀ j : Fin m, (Set.Ici (q j)).indicator (1 : ℝ → ℕ) x = 1 := fun j ↦ by
      have hjle : q j ≤ x :=
        (hq (show j ≤ ⟨m - 1, by omega⟩ by change j.1 ≤ m - 1; omega)).trans hx
      simp [Set.indicator_of_mem (Set.mem_Ici.mpr hjle)]
    simp [hall, hi_eq]

/-- Under `Monotone q`, `discretizeByQuantiles q x = i` holds if and only if `x` belongs to the
state interval `quantileStateInterval q i` (Section 3, line 219). -/
theorem discretizeByQuantiles_eq_iff {m : ℕ} {q : Fin m → ℝ} (hq : Monotone q)
    (x : ℝ) (i : Fin (m + 1)) :
    discretizeByQuantiles q x = i ↔ x ∈ quantileStateInterval q i := by
  refine ⟨fun h ↦ ?_, discretizeByQuantiles_eq_of_mem hq⟩
  have hcov : x ∈ ⋃ j : Fin (m + 1), quantileStateInterval q j := by
    rw [iUnion_quantileStateInterval]; trivial
  rcases Set.mem_iUnion.mp hcov with ⟨j, hj⟩
  have hij : j = i := (discretizeByQuantiles_eq_of_mem hq hj).symm.trans h
  rwa [← hij]

/-- Under `Monotone q`, the state intervals `quantileStateInterval q` are pairwise disjoint. -/
theorem pairwise_disjoint_quantileStateInterval {m : ℕ} {q : Fin m → ℝ} (hq : Monotone q) :
    Pairwise (Disjoint on quantileStateInterval q) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  exact hij ((discretizeByQuantiles_eq_of_mem hq hxi).symm.trans
    (discretizeByQuantiles_eq_of_mem hq hxj))

/-- Finite-state discretized process $Z_t(\omega) \in \mathrm{Fin}\,(m + 1)$ obtained by applying
`discretizeByQuantiles (q t)` to `X t ω` (Section 3, lines 216–224). -/
noncomputable def quantileStateProcess {Ω : Type*} {m : ℕ} (q : ℕ → Fin m → ℝ)
    (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Fin (m + 1) :=
  discretizeByQuantiles (q t) (X t ω)

/-- Definitional unfolding of `quantileStateProcess`. -/
theorem quantileStateProcess_def {Ω : Type*} {m : ℕ} (q : ℕ → Fin m → ℝ)
    (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    quantileStateProcess q X t ω = discretizeByQuantiles (q t) (X t ω) := rfl

/-- If `X` is strictly `T`-cyclostationary and the threshold curves `q` are `T`-periodic, then the
discretized finite-state process `quantileStateProcess q X` is strictly `T`-cyclostationary. -/
theorem isCyclostationary_quantileStateProcess {Ω : Type*} [MeasurableSpace Ω] {m T : ℕ}
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {q : ℕ → Fin m → ℝ}
    (hX : IsCyclostationary X P T) (hq : ∀ t, q (t + T) = q t) :
    IsCyclostationary (quantileStateProcess q X) P T :=
  hX.comp_periodic (fun t ↦ measurable_discretizeByQuantiles (q t))
    (fun t x ↦ by simp [hq t])

/-- Specialization of `isCyclostationary_quantileStateProcess` to Fourier quantile curves
`q t k = fourierExpansion (T : ℝ) r (β k) (t : ℝ)` when `0 < T`. -/
theorem isCyclostationary_quantileStateProcess_fourier {Ω : Type*} [MeasurableSpace Ω]
    {m T r : ℕ} {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsCyclostationary X P T) (hT : 0 < T)
    (β : Fin m → Fin (2 * r + 1) → ℝ) :
    IsCyclostationary
      (quantileStateProcess (fun t k ↦ fourierExpansion (T : ℝ) r (β k) (t : ℝ)) X) P T := by
  refine isCyclostationary_quantileStateProcess hX fun t ↦ funext fun k ↦ ?_
  rw [Nat.cast_add]
  exact periodic_fourierExpansion (Nat.cast_pos.mpr hT) r (β k) (t : ℝ)

/-- Exact marginal probability formula $\pi_i = p_i - p_{i-1}$ (Section 3, lines 238–240): if
`q t` is monotone and $\mathbb{P}(X_t < q_{p_k}(t)) = p_k$ for $k = 1, \dots, m$ with $p_0 = 0$
and $p_{m+1} = 1$, then $\mathbb{P}(Z_t = i) = p_{i+1} - p_i$ for every state `i : Fin (m + 1)`. -/
theorem measureReal_quantileStateProcess_eq_sub {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {q : ℕ → Fin m → ℝ}
    {p : Fin (m + 2) → ℝ} {t : ℕ}
    (hX : AEMeasurable (X t) P) (hq : Monotone (q t))
    (hp0 : p 0 = 0) (hplast : p (Fin.last (m + 1)) = 1)
    (hquant : ∀ k : Fin m, P.real {ω | X t ω < q t k} = p k.succ.castSucc)
    (i : Fin (m + 1)) :
    P.real {ω | quantileStateProcess q X t ω = i} = p i.succ - p i.castSucc := by
  have hev : {ω | quantileStateProcess q X t ω = i} = X t ⁻¹' quantileStateInterval (q t) i := by
    ext ω; exact discretizeByQuantiles_eq_iff hq (X t ω) i
  rw [hev, quantileStateInterval_def]
  split_ifs with hm hi0 him
  · subst hm
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    change P.real Set.univ = p (Fin.last 1) - p 0
    rw [probReal_univ, hplast, hp0, sub_zero]
  · have hi_zero : i = 0 := Fin.ext hi0
    subst hi_zero
    have h0 := hquant ⟨0, Nat.pos_of_ne_zero hm⟩
    have hsucc : (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m).succ.castSucc =
        (0 : Fin (m + 1)).succ := rfl
    have hcast : (0 : Fin (m + 1)).castSucc = 0 := rfl
    rw [hsucc] at h0
    change P.real {ω | X t ω < q t ⟨0, Nat.pos_of_ne_zero hm⟩} = _
    rw [h0, hcast, hp0, sub_zero]
  · let kLow : Fin m := ⟨i.1 - 1, by omega⟩
    let kHigh : Fin m := ⟨i.1, him⟩
    have hle : q t kLow ≤ q t kHigh := hq (show kLow ≤ kHigh by change i.1 - 1 ≤ i.1; omega)
    have hunion : X t ⁻¹' Set.Iio (q t kHigh) =
        (X t ⁻¹' Set.Iio (q t kLow)) ∪ (X t ⁻¹' Set.Ico (q t kLow) (q t kHigh)) := by
      rw [← Set.preimage_union, Set.Iio_union_Ico_eq_Iio hle]
    have hdisj : Disjoint (X t ⁻¹' Set.Iio (q t kLow))
        (X t ⁻¹' Set.Ico (q t kLow) (q t kHigh)) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦
        not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ico.mp h2).1
    have hnull : NullMeasurableSet (X t ⁻¹' Set.Ico (q t kLow) (q t kHigh)) P :=
      hX.nullMeasurableSet_preimage measurableSet_Ico
    have hu : P.real (X t ⁻¹' Set.Iio (q t kHigh)) =
        P.real (X t ⁻¹' Set.Iio (q t kLow)) +
          P.real (X t ⁻¹' Set.Ico (q t kLow) (q t kHigh)) := by
      rw [hunion, Measure.real, measure_union₀ hnull hdisj.aedisjoint,
        ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ← Measure.real,
        ← Measure.real]
    have hkH : P.real (X t ⁻¹' Set.Iio (q t kHigh)) = p i.succ := by
      have heq : kHigh.succ.castSucc = i.succ := Fin.ext rfl
      rw [← heq]; exact hquant kHigh
    have hkL : P.real (X t ⁻¹' Set.Iio (q t kLow)) = p i.castSucc := by
      have heq : kLow.succ.castSucc = i.castSucc := Fin.ext (by dsimp [kLow]; omega)
      rw [← heq]; exact hquant kLow
    linarith
  · let kLast : Fin m := ⟨m - 1, by omega⟩
    have hi_last : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
    subst hi_last
    have hunion : (Set.univ : Set Ω) =
        (X t ⁻¹' Set.Iio (q t kLast)) ∪ (X t ⁻¹' Set.Ici (q t kLast)) := by
      rw [← Set.preimage_union, Set.Iio_union_Ici, Set.preimage_univ]
    have hdisj : Disjoint (X t ⁻¹' Set.Iio (q t kLast)) (X t ⁻¹' Set.Ici (q t kLast)) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦
        not_le_of_gt (Set.mem_Iio.mp h1) (Set.mem_Ici.mp h2)
    have hnull : NullMeasurableSet (X t ⁻¹' Set.Ici (q t kLast)) P :=
      hX.nullMeasurableSet_preimage measurableSet_Ici
    have hu : P.real Set.univ =
        P.real (X t ⁻¹' Set.Iio (q t kLast)) + P.real (X t ⁻¹' Set.Ici (q t kLast)) := by
      nth_rw 1 [hunion]
      rw [Measure.real, measure_union₀ hnull hdisj.aedisjoint,
        ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ← Measure.real,
        ← Measure.real]
    have hkL : P.real (X t ⁻¹' Set.Iio (q t kLast)) = p (Fin.last m).castSucc := by
      have heq : kLast.succ.castSucc = (Fin.last m).castSucc :=
        Fin.ext (by dsimp [kLast, Fin.last]; omega)
      rw [← heq]; exact hquant kLast
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    rw [probReal_univ] at hu
    rw [hsucc, hplast]
    linarith

/-- Bridge from `\eqref{eq:QR}` ($\mathbb{P}(X_t \le q_{p_k}(t)) = p_k$) under atomless thresholds
$\mathbb{P}(X_t = q_{p_k}(t)) = 0$ to $\mathbb{P}(Z_t = i) = p_{i+1} - p_i$. -/
theorem measureReal_quantileStateProcess_eq_sub_of_le {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {q : ℕ → Fin m → ℝ}
    {p : Fin (m + 2) → ℝ} {t : ℕ}
    (hX : AEMeasurable (X t) P) (hq : Monotone (q t))
    (hp0 : p 0 = 0) (hplast : p (Fin.last (m + 1)) = 1)
    (hquant_le : ∀ k : Fin m, P.real {ω | X t ω ≤ q t k} = p k.succ.castSucc)
    (hatom : ∀ k : Fin m, P {ω | X t ω = q t k} = 0)
    (i : Fin (m + 1)) :
    P.real {ω | quantileStateProcess q X t ω = i} = p i.succ - p i.castSucc := by
  refine measureReal_quantileStateProcess_eq_sub hX hq hp0 hplast (fun k ↦ ?_) i
  have hunion : {ω | X t ω ≤ q t k} = {ω | X t ω < q t k} ∪ {ω | X t ω = q t k} := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; exact le_iff_lt_or_eq
  have hmeas : P {ω | X t ω ≤ q t k} = P {ω | X t ω < q t k} := by
    refine le_antisymm ?_ (measure_mono fun ω (h : X t ω < q t k) ↦ h.le)
    rw [hunion]
    exact (measure_union_le _ _).trans (by simp [hatom k])
  rw [Measure.real, ← hmeas, ← Measure.real, hquant_le k]

end QuantileDiscretization

/-! ### 2. Empirical Transition Matrix, Doubly Stochasticity, and Geometric Sojourn Laws -/

section HomogeneousBaseline

/-- Empirical row-normalized Markov transition estimator $p_{ij} = n_{ij} / \sum_k n_{ik}$
(Section 3, lines 233–235). -/
noncomputable def empiricalTransitionMatrix {S : Type*} [Fintype S] (n : S → S → ℝ) :
    Matrix S S ℝ :=
  fun i j ↦ n i j / ∑ k : S, n i k

/-- Definitional unfolding of `empiricalTransitionMatrix`. -/
theorem empiricalTransitionMatrix_def {S : Type*} [Fintype S] (n : S → S → ℝ) (i j : S) :
    empiricalTransitionMatrix n i j = n i j / ∑ k : S, n i k := rfl

/-- Nonnegativity and unit row sums of `empiricalTransitionMatrix` when counts are nonnegative with
positive row totals. -/
theorem empiricalTransitionMatrix_stochastic {S : Type*} [Fintype S] {n : S → S → ℝ}
    (hn_nn : ∀ i j, 0 ≤ n i j) (hn_pos : ∀ i, 0 < ∑ k : S, n i k) :
    (∀ i j, 0 ≤ empiricalTransitionMatrix n i j) ∧
      ∀ i, ∑ j : S, empiricalTransitionMatrix n i j = 1 :=
  ⟨fun i j ↦ div_nonneg (hn_nn i j) (hn_pos i).le,
    fun i ↦ by simp only [empiricalTransitionMatrix_def, ← Finset.sum_div, div_self (hn_pos i).ne']⟩

/-- Equally spaced quantile levels $p_i = i / (m + 1)$ partitioning $[0, 1]$ into $m + 1$ equal-mass
states (Section 3, lines 240–241). -/
noncomputable def equallySpacedQuantile (m : ℕ) (i : Fin (m + 2)) : ℝ :=
  (i.1 : ℝ) / ((m + 1 : ℕ) : ℝ)

@[simp, grind =]
theorem equallySpacedQuantile_zero (m : ℕ) : equallySpacedQuantile m 0 = 0 := by
  simp [equallySpacedQuantile]

@[simp, grind =]
theorem equallySpacedQuantile_last (m : ℕ) :
    equallySpacedQuantile m (Fin.last (m + 1)) = 1 := by
  rw [equallySpacedQuantile, Fin.val_last,
    div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

/-- Consecutive differences of `equallySpacedQuantile m` equal the uniform weight $1 / (m + 1)$
(Section 3, lines 240–241). -/
theorem equallySpacedQuantile_succ_sub_castSucc (m : ℕ) (i : Fin (m + 1)) :
    equallySpacedQuantile m i.succ - equallySpacedQuantile m i.castSucc =
      1 / ((m + 1 : ℕ) : ℝ) := by
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [equallySpacedQuantile, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hne]
  ring

/-- Doubly stochastic characterization of uniform stationarity (Section 3, lines 240–242): on a
nonempty finite state space `S`, a row-stochastic matrix `M` has the uniform distribution
$\pi_i = 1 / |S|$ as a stationary distribution if and only if `M ∈ doublyStochastic ℝ S`. -/
theorem uniform_stationary_iff_mem_doublyStochastic {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {M : Matrix S S ℝ}
    (hM_nn : ∀ i j, 0 ≤ M i j) (hM_row : ∀ i, ∑ j : S, M i j = 1) :
    (∀ j : S, ∑ i : S, (1 / (Fintype.card S : ℝ)) * M i j = 1 / (Fintype.card S : ℝ)) ↔
      M ∈ doublyStochastic ℝ S := by
  have hcard : (1 : ℝ) / (Fintype.card S : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun hstat ↦ ⟨hM_nn, hM_row, fun j ↦ ?_⟩, fun hds j ↦ ?_⟩
  · have hj := hstat j
    rw [← Finset.mul_sum] at hj
    exact mul_left_cancel₀ hcard (hj.trans (mul_one _).symm)
  · rw [← Finset.mul_sum, hds.2.2 j, mul_one]

/-- Geometric sojourn-length distribution for a time-homogeneous Markov kernel (Section 3,
lines 265–266): started at state `s`, the probability under `inhomogMarkovLaw (Measure.dirac s)
(fun _ ↦ κ)` of remaining in `s` through time `n` and exiting at time `n + 1` equals
`(1 - p) * p ^ n` where `p = (κ s).real {s}`. -/
theorem homogeneous_sojourn_prob_eq {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (s : S) (n : ℕ) :
    (inhomogMarkovLaw (Measure.dirac s) (fun _ ↦ κ)).real
        {ω | (∀ k ≤ n, ω k = s) ∧ ω (n + 1) ≠ s} =
      (1 - (κ s).real {s}) * ((κ s).real {s}) ^ n := by
  let Q := inhomogMarkovLaw (Measure.dirac s) (fun _ ↦ κ)
  let stay : ℕ → Set (ℕ → S) := fun m ↦ {ω | ∀ k ≤ m, ω k = s}
  have hstay_meas : ∀ m, MeasurableSet (stay m) := fun m ↦ by
    have heq : stay m = ⋂ i : Fin (m + 1), (fun ω : ℕ → S ↦ ω i.1) ⁻¹' {s} := by
      ext ω; simp only [stay, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2),
        fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton s).preimage (measurable_pi_apply _)
  have hstay_prob : ∀ m : ℕ, Q (stay m) = (κ s {s}) ^ m := fun m ↦ by
    induction m with
    | zero =>
      have h0 : stay 0 = (fun ω : ℕ → S ↦ ω 0) ⁻¹' {s} := by ext ω; simp [stay]
      rw [h0, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s)]
      simp [Q]
    | succ m ih =>
      let Am : Set (Fin (m + 1) → S) := Set.pi Set.univ fun _ ↦ {s}
      have hAm : MeasurableSet Am := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton s
      have hpreA : (fun (ω : ℕ → S) (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' Am = stay m := by
        ext ω; simp only [Am, stay, Set.mem_preimage, Set.mem_univ_pi, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        exact ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩,
          fun h i ↦ h i.1 (Nat.lt_succ_iff.mp i.2)⟩
      have hprePair : stay (m + 1) =
          (fun ω : ℕ → S ↦ ((fun i : Fin (m + 1) ↦ ω i.1), ω (m + 1))) ⁻¹' (Am ×ˢ {s}) := by
        ext ω
        simp only [stay, Set.mem_preimage, Set.mem_prod, Am, Set.mem_univ_pi,
          Set.mem_singleton_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨fun i ↦ h i.1 (by omega), h (m + 1) le_rfl⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact h2
        · exact h1 ⟨k, hlt⟩
      have hmeasPair : Measurable
          fun ω : ℕ → S ↦ ((fun i : Fin (m + 1) ↦ ω i.1), ω (m + 1)) := by fun_prop
      rw [hprePair, ← Measure.map_apply hmeasPair (hAm.prod (measurableSet_singleton s)),
        map_prefix_succ_inhomogMarkovLaw,
        Measure.compProd_apply_prod hAm (measurableSet_singleton s)]
      have hconst : ∀ w ∈ Am,
          (κ.comap (fun v : Fin (m + 1) → S ↦ v (Fin.last m)) (measurable_pi_apply _)) w {s} =
            κ s {s} := fun w hw ↦ by
        have hws : w (Fin.last m) = s := hw (Fin.last m) (Set.mem_univ _)
        simp [Kernel.comap_apply, hws]
      rw [setLIntegral_congr_fun hAm hconst, setLIntegral_const,
        Measure.map_apply (by fun_prop) hAm, hpreA, ih, pow_succ', mul_comm]
  let soj : Set (ℕ → S) := {ω | (∀ k ≤ n, ω k = s) ∧ ω (n + 1) ≠ s}
  have hsoj_meas : MeasurableSet soj :=
    (hstay_meas n).inter ((measurableSet_singleton s).compl.preimage (measurable_pi_apply (n + 1)))
  have hunion : stay n = stay (n + 1) ∪ soj := by
    ext ω; simp only [stay, soj, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
    · by_cases hnext : ω (n + 1) = s
      · refine Or.inl fun k hk ↦ ?_
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact hnext
        · exact h k (Nat.le_of_lt_succ hlt)
      · exact Or.inr ⟨h, hnext⟩
    · rcases h with h1 | h2
      · exact h1 k (Nat.le_succ_of_le hk)
      · exact h2.1 k hk
  have hdisj : Disjoint (stay (n + 1)) soj :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.2 (h1 (n + 1) le_rfl)
  have hreal_u : Q.real (stay n) = Q.real (stay (n + 1)) + Q.real soj := by
    rw [hunion, Measure.real, measure_union hdisj hsoj_meas,
      ENNReal.toReal_add (measure_ne_top Q _) (measure_ne_top Q _), ← Measure.real,
      ← Measure.real]
  have hpow : ∀ m, Q.real (stay m) = ((κ s).real {s}) ^ m := fun m ↦ by
    rw [Measure.real, hstay_prob m, ENNReal.toReal_pow, ← Measure.real]
  rw [hpow n, hpow (n + 1)] at hreal_u
  change Q.real soj = _
  rw [pow_succ] at hreal_u
  linarith

end HomogeneousBaseline

/-! ### 3. Periodic Transitions `\eqref{eq:periodic_pij}` and Two-State Sinusoidal Example -/

section PeriodicTransitionsAndTwoStateExample

/-- Time-inhomogeneous transition probability expansion
$p_{ij}(t) = \sum_{\ell \in \iota} \gamma_{ij\ell} b_\ell(t)$ (`\eqref{eq:periodic_pij}`,
Section 3, lines 253–256). -/
def periodicTransitionProb {S ι : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (γ : S → S → ι → ℝ)
    (i j : S) (t : ℝ) : ℝ :=
  Statistics.basisLinearComb b (γ i j) t

/-- Definitional unfolding of `periodicTransitionProb`. -/
theorem periodicTransitionProb_def {S ι : Type*} [Fintype ι] (b : ι → ℝ → ℝ)
    (γ : S → S → ι → ℝ) (i j : S) (t : ℝ) :
    periodicTransitionProb b γ i j t = ∑ ℓ : ι, γ i j ℓ * b ℓ t :=
  Statistics.basisLinearComb_def b (γ i j) t

/-- Fourier-basis periodic transition probability expansion `fourierExpansion T r (γ i j) t`
(Section 3, lines 269–271). -/
noncomputable def fourierTransitionProb {S : Type*} (T : ℝ) (r : ℕ)
    (γ : S → S → Fin (2 * r + 1) → ℝ) (i j : S) (t : ℝ) : ℝ :=
  fourierExpansion T r (γ i j) t

/-- Definitional unfolding of `fourierTransitionProb`. -/
theorem fourierTransitionProb_def {S : Type*} (T : ℝ) (r : ℕ)
    (γ : S → S → Fin (2 * r + 1) → ℝ) (i j : S) (t : ℝ) :
    fourierTransitionProb T r γ i j t = fourierExpansion T r (γ i j) t := rfl

/-- `fourierTransitionProb` coincides with `periodicTransitionProb (fourierBasis T r)`. -/
theorem fourierTransitionProb_eq_periodicTransitionProb {S : Type*} (T : ℝ) (r : ℕ)
    (γ : S → S → Fin (2 * r + 1) → ℝ) (i j : S) (t : ℝ) :
    fourierTransitionProb T r γ i j t = periodicTransitionProb (fourierBasis T r) γ i j t :=
  fourierExpansion_apply T r (γ i j) t

/-- Every entry `fourierTransitionProb T r γ i j` is `T`-periodic when `0 < T`. -/
theorem periodic_fourierTransitionProb {S : Type*} {T : ℝ} (hT : 0 < T) (r : ℕ)
    (γ : S → S → Fin (2 * r + 1) → ℝ) (i j : S) :
    Function.Periodic (fourierTransitionProb T r γ i j) T :=
  periodic_fourierExpansion hT r (γ i j)

/-- Two-state first-order sinusoidal transition matrix
$P(t)_{ij} = \gamma_{ij0} + \gamma_{ij1} \cos(\omega t) + \gamma_{ij2} \sin(\omega t)$
(Section 3 Example, lines 275–289). -/
noncomputable def twoStateSinusoidalP (ω : ℝ) (γ : Fin 2 → Fin 2 → Fin 3 → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ γ i j 0 + γ i j 1 * Real.cos (ω * t) + γ i j 2 * Real.sin (ω * t)

/-- Definitional unfolding of `twoStateSinusoidalP`. -/
theorem twoStateSinusoidalP_def (ω : ℝ) (γ : Fin 2 → Fin 2 → Fin 3 → ℝ) (t : ℝ)
    (i j : Fin 2) :
    twoStateSinusoidalP ω γ t i j =
      γ i j 0 + γ i j 1 * Real.cos (ω * t) + γ i j 2 * Real.sin (ω * t) := rfl

/-- At annual monthly period $T = 12$, `fourierOmega 12 = π / 6` (Section 3, line 289), and
`twoStateSinusoidalP (π / 6)` coincides with `fourierTransitionProb 12 1`. -/
theorem twoStateSinusoidalP_pi_div_six_eq (γ : Fin 2 → Fin 2 → Fin 3 → ℝ) (t : ℝ)
    (i j : Fin 2) :
    fourierOmega 12 = Real.pi / 6 ∧
      twoStateSinusoidalP (Real.pi / 6) γ t i j = fourierTransitionProb 12 1 γ i j t := by
  have hω : fourierOmega 12 = Real.pi / 6 := by rw [fourierOmega_def]; ring
  refine ⟨hω, ?_⟩
  rw [← hω, fourierTransitionProb_def, fourierExpansion_apply, Fin.sum_univ_three,
    fourierBasis_zero]
  have h1 : fourierBasis 12 1 1 t = Real.cos (fourierOmega 12 * t) := by
    change fourierBasis 12 1 ⟨2 * 0 + 1, by omega⟩ t = Real.cos (fourierOmega 12 * t)
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
      fourierBasis_odd 12 (r := 1) (k := 0) (by omega) t
  have h2 : fourierBasis 12 1 2 t = Real.sin (fourierOmega 12 * t) := by
    change fourierBasis 12 1 ⟨2 * (0 + 1), by omega⟩ t = Real.sin (fourierOmega 12 * t)
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
      fourierBasis_even_succ 12 (r := 1) (k := 0) (by omega) t
  rw [h1, h2, twoStateSinusoidalP_def]
  ring

private theorem sinusoid_eq_const_iff {ω : ℝ} (hω : ω ≠ 0) (c₀ c₁ c₂ d : ℝ) :
    (∀ t : ℝ, c₀ + c₁ * Real.cos (ω * t) + c₂ * Real.sin (ω * t) = d) ↔
      c₀ = d ∧ c₁ = 0 ∧ c₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hc1, hc2⟩ _ ↦ by simp [hd, hc1, hc2]⟩
  have h0 := h 0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at h0
  have hpi := h (Real.pi / ω)
  rw [mul_div_cancel₀ Real.pi hω, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, add_zero] at hpi
  have hpi2 := h ((Real.pi / 2) / ω)
  rw [mul_div_cancel₀ (Real.pi / 2) hω, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero,
    mul_one, add_zero] at hpi2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Inequality constraint characterization `\eqref{eq:example_ineq_constraints}` (Section 3,
lines 290–300): for `ω ≠ 0`, every entry of `twoStateSinusoidalP ω γ t` lies in `[0, 1]` for all
`t : ℝ` if and only if $\sqrt{\gamma_{ij1}^2 + \gamma_{ij2}^2} \le \min(\gamma_{ij0},
1 - \gamma_{ij0})$ for all `i, j : Fin 2`. -/
theorem twoStateSinusoidalP_mem_Icc_iff {ω : ℝ} (hω : ω ≠ 0) (γ : Fin 2 → Fin 2 → Fin 3 → ℝ) :
    (∀ (i j : Fin 2) (t : ℝ), twoStateSinusoidalP ω γ t i j ∈ Set.Icc (0 : ℝ) 1) ↔
      ∀ i j : Fin 2, Real.sqrt (γ i j 1 ^ 2 + γ i j 2 ^ 2) ≤ min (γ i j 0) (1 - γ i j 0) :=
  forall₂_congr fun i j ↦ sinusoid_mem_Icc_zero_one_iff hω (γ i j 0) (γ i j 1) (γ i j 2)

/-- Row-sum constraint characterization `\eqref{eq:example_row_constraints}` (Section 3,
lines 301–310): for `ω ≠ 0`, rows of `twoStateSinusoidalP ω γ t` sum to `1` for all `t : ℝ` iff
$\gamma_{i00} + \gamma_{i10} = 1$, $\gamma_{i01} + \gamma_{i11} = 0$, and
$\gamma_{i02} + \gamma_{i12} = 0$ for each `i : Fin 2`. -/
theorem twoStateSinusoidalP_row_sum_eq_one_iff {ω : ℝ} (hω : ω ≠ 0)
    (γ : Fin 2 → Fin 2 → Fin 3 → ℝ) :
    (∀ (i : Fin 2) (t : ℝ), ∑ j : Fin 2, twoStateSinusoidalP ω γ t i j = 1) ↔
      ∀ i : Fin 2,
        γ i 0 0 + γ i 1 0 = 1 ∧ γ i 0 1 + γ i 1 1 = 0 ∧ γ i 0 2 + γ i 1 2 = 0 := by
  refine forall_congr' fun i ↦ ?_
  have hlin : ∀ t : ℝ, ∑ j : Fin 2, twoStateSinusoidalP ω γ t i j =
      (γ i 0 0 + γ i 1 0) + (γ i 0 1 + γ i 1 1) * Real.cos (ω * t) +
        (γ i 0 2 + γ i 1 2) * Real.sin (ω * t) := fun t ↦ by
    rw [Fin.sum_univ_two, twoStateSinusoidalP_def, twoStateSinusoidalP_def]; ring
  simp_rw [hlin]
  exact sinusoid_eq_const_iff hω _ _ _ 1

/-- Column-sum constraint characterization `\eqref{eq:example_col_constraints}` (Section 3,
lines 311–322): for `ω ≠ 0`, columns of `twoStateSinusoidalP ω γ t` sum to `1` for all `t : ℝ` iff
$\gamma_{0j0} + \gamma_{1j0} = 1$, $\gamma_{0j1} + \gamma_{1j1} = 0$, and
$\gamma_{0j2} + \gamma_{1j2} = 0$ for each `j : Fin 2`. -/
theorem twoStateSinusoidalP_col_sum_eq_one_iff {ω : ℝ} (hω : ω ≠ 0)
    (γ : Fin 2 → Fin 2 → Fin 3 → ℝ) :
    (∀ (j : Fin 2) (t : ℝ), ∑ i : Fin 2, twoStateSinusoidalP ω γ t i j = 1) ↔
      ∀ j : Fin 2,
        γ 0 j 0 + γ 1 j 0 = 1 ∧ γ 0 j 1 + γ 1 j 1 = 0 ∧ γ 0 j 2 + γ 1 j 2 = 0 := by
  refine forall_congr' fun j ↦ ?_
  have hlin : ∀ t : ℝ, ∑ i : Fin 2, twoStateSinusoidalP ω γ t i j =
      (γ 0 j 0 + γ 1 j 0) + (γ 0 j 1 + γ 1 j 1) * Real.cos (ω * t) +
        (γ 0 j 2 + γ 1 j 2) * Real.sin (ω * t) := fun t ↦ by
    rw [Fin.sum_univ_two, twoStateSinusoidalP_def, twoStateSinusoidalP_def]; ring
  simp_rw [hlin]
  exact sinusoid_eq_const_iff hω _ _ _ 1

/-- Full doubly stochastic characterization for the two-state sinusoidal family (`ω ≠ 0`,
Section 3, lines 290–322). -/
theorem twoStateSinusoidalP_mem_doublyStochastic_iff {ω : ℝ} (hω : ω ≠ 0)
    (γ : Fin 2 → Fin 2 → Fin 3 → ℝ) :
    (∀ t : ℝ, twoStateSinusoidalP ω γ t ∈ doublyStochastic ℝ (Fin 2)) ↔
      (∀ i j : Fin 2, Real.sqrt (γ i j 1 ^ 2 + γ i j 2 ^ 2) ≤ min (γ i j 0) (1 - γ i j 0)) ∧
        (∀ i : Fin 2,
          γ i 0 0 + γ i 1 0 = 1 ∧ γ i 0 1 + γ i 1 1 = 0 ∧ γ i 0 2 + γ i 1 2 = 0) ∧
        ∀ j : Fin 2,
          γ 0 j 0 + γ 1 j 0 = 1 ∧ γ 0 j 1 + γ 1 j 1 = 0 ∧ γ 0 j 2 + γ 1 j 2 = 0 := by
  rw [← twoStateSinusoidalP_mem_Icc_iff hω, ← twoStateSinusoidalP_row_sum_eq_one_iff hω,
    ← twoStateSinusoidalP_col_sum_eq_one_iff hω]
  simp_rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun h ↦ ⟨fun i j t ↦ ⟨(h t).1 i j, ?_⟩, fun i t ↦ (h t).2.1 i,
      fun j t ↦ (h t).2.2 j⟩,
    fun ⟨h1, h2, h3⟩ t ↦ ⟨fun i j ↦ (h1 i j t).1, fun i ↦ h2 i t, fun j ↦ h3 j t⟩⟩
  have hrow := (h t).2.1 i
  rw [Fin.sum_univ_two] at hrow
  have h00 := (h t).1 i 0
  have h01 := (h t).1 i 1
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- The `12` linear functionals of `\eqref{eq:example_row_constraints}`–
`\eqref{eq:example_col_constraints}`: `6` row-sum functionals `(Sum.inl i, ℓ)` and `6` column-sum
functionals `(Sum.inr j, ℓ)`. -/
def twoStateRowColConstraintLM :
    (Fin 2 ⊕ Fin 2) × Fin 3 → ((Fin 2 → Fin 2 → Fin 3 → ℝ) →ₗ[ℝ] ℝ)
  | (Sum.inl i, ℓ) =>
    { toFun := fun γ ↦ γ i 0 ℓ + γ i 1 ℓ
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | (Sum.inr j, ℓ) =>
    { toFun := fun γ ↦ γ 0 j ℓ + γ 1 j ℓ
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- Linear dependence of the `12` row/column equality constraints
(`\eqref{eq:example_row_constraints}`–`\eqref{eq:example_col_constraints}`, Section 3,
lines 323–325). -/
theorem not_linearIndependent_twoStateRowColConstraintLM :
    ¬ LinearIndependent ℝ twoStateRowColConstraintLM := by
  rw [Fintype.linearIndependent_iff]
  push Not
  let c : (Fin 2 ⊕ Fin 2) × Fin 3 → ℝ := fun
    | (Sum.inl _, 0) => 1
    | (Sum.inr _, 0) => -1
    | (_, _) => 0
  refine ⟨c, ?_, (Sum.inl 0, 0), by simp [c]⟩
  refine LinearMap.ext fun γ ↦ ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    twoStateRowColConstraintLM, LinearMap.coe_mk, AddHom.coe_mk, c]
  ring

/-- Concrete non-constant sinusoidal doubly stochastic parameter array on `Fin 2 × Fin 2 × Fin 3`
with amplitude `1 / 4` around `1 / 2`. -/
noncomputable def twoStateWitnessGamma : Fin 2 → Fin 2 → Fin 3 → ℝ
  | 0, 0 => ![1 / 2, 1 / 4, 0]
  | 0, 1 => ![1 / 2, -(1 / 4), 0]
  | 1, 0 => ![1 / 2, -(1 / 4), 0]
  | 1, 1 => ![1 / 2, 1 / 4, 0]

/-- `twoStateWitnessGamma` produces a genuinely time-varying doubly stochastic matrix at every
`t : ℝ` with all entries bounded below by `1 / 4 > 0`. -/
theorem twoStateWitnessGamma_doublyStochastic_and_pos (ω : ℝ) :
    (∀ t : ℝ, twoStateSinusoidalP ω twoStateWitnessGamma t ∈ doublyStochastic ℝ (Fin 2)) ∧
      (∀ (i j : Fin 2) (t : ℝ), 1 / 4 ≤ twoStateSinusoidalP ω twoStateWitnessGamma t i j) ∧
      twoStateSinusoidalP (Real.pi / 6) twoStateWitnessGamma 0 0 0 ≠
        twoStateSinusoidalP (Real.pi / 6) twoStateWitnessGamma 6 0 0 := by
  have hge : ∀ (i j : Fin 2) (t : ℝ),
      1 / 4 ≤ twoStateSinusoidalP ω twoStateWitnessGamma t i j := fun i j t ↦ by
    have hcos := Real.neg_one_le_cos (ω * t)
    have hcos' := Real.cos_le_one (ω * t)
    fin_cases i <;> fin_cases j <;>
      simp only [twoStateSinusoidalP_def, twoStateWitnessGamma, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        add_zero] <;> linarith
  refine ⟨fun t ↦ ?_, hge, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by linarith [hge i j t], fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        (rw [Fin.sum_univ_two]; simp [twoStateSinusoidalP_def, twoStateWitnessGamma]; ring)
    · fin_cases j <;>
        (rw [Fin.sum_univ_two]; simp [twoStateSinusoidalP_def, twoStateWitnessGamma]; ring)
  · simp only [twoStateSinusoidalP_def, twoStateWitnessGamma, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
      zero_mul, add_zero, Real.cos_zero, show Real.pi / 6 * 6 = Real.pi by ring, Real.cos_pi]
    norm_num

end PeriodicTransitionsAndTwoStateExample

/-! ### 4. Maximum Likelihood Estimation, Convexity, and General Fourier Reduction -/

section MaximumLikelihoodAndFourierReduction

/-- Single observed Markov state transition $(t_k, i_k, j_k)$ from state `src` to `dst` at time
`time` (Section 3, lines 332–337). -/
@[ext]
structure ObservedTransition (S : Type*) where
  /-- Observation timestamp $t_k$. -/
  time : ℝ
  /-- Origin state $i_k$. -/
  src : S
  /-- Destination state $j_k$. -/
  dst : S

/-- Sample transition likelihood $L(\gamma) = \prod_{k \in \kappa} p_{i_k j_k}(t_k)$
(Section 3, line 337). -/
def transitionLikelihood {S ι κ : Type*} [Fintype ι] [Fintype κ] (b : ι → ℝ → ℝ)
    (obs : κ → ObservedTransition S) (γ : S → S → ι → ℝ) : ℝ :=
  ∏ k : κ, periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time

/-- Definitional unfolding of `transitionLikelihood`. -/
theorem transitionLikelihood_def {S ι κ : Type*} [Fintype ι] [Fintype κ] (b : ι → ℝ → ℝ)
    (obs : κ → ObservedTransition S) (γ : S → S → ι → ℝ) :
    transitionLikelihood b obs γ =
      ∏ k : κ, periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time := rfl

/-- Negative log-likelihood objective $-\log L = -\sum_{k \in \kappa} \log p_{i_k j_k}(t_k)$
(Section 3, line 340). -/
noncomputable def negLogLikelihood {S ι κ : Type*} [Fintype ι] [Fintype κ] (b : ι → ℝ → ℝ)
    (obs : κ → ObservedTransition S) (γ : S → S → ι → ℝ) : ℝ :=
  - ∑ k : κ, Real.log (periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time)

/-- Definitional unfolding of `negLogLikelihood`. -/
theorem negLogLikelihood_def {S ι κ : Type*} [Fintype ι] [Fintype κ] (b : ι → ℝ → ℝ)
    (obs : κ → ObservedTransition S) (γ : S → S → ι → ℝ) :
    negLogLikelihood b obs γ =
      - ∑ k : κ, Real.log (periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time) := rfl

/-- Domain of parameter arrays assigning strictly positive transition probability to every observed
transition $(t_k, i_k, j_k)$. -/
def PosLikelihoodDomain {S ι κ : Type*} [Fintype ι] (b : ι → ℝ → ℝ)
    (obs : κ → ObservedTransition S) : Set (S → S → ι → ℝ) :=
  {γ | ∀ k : κ, 0 < periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time}

/-- On `PosLikelihoodDomain b obs`, `-Real.log (transitionLikelihood b obs γ)` equals
`negLogLikelihood b obs γ`. -/
theorem neg_log_transitionLikelihood_eq {S ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → ℝ → ℝ) (obs : κ → ObservedTransition S) {γ : S → S → ι → ℝ}
    (hγ : γ ∈ PosLikelihoodDomain b obs) :
    -Real.log (transitionLikelihood b obs γ) = negLogLikelihood b obs γ := by
  rw [transitionLikelihood_def, negLogLikelihood_def,
    Real.log_prod fun k _ ↦ (hγ k).ne']

/-- On any subset `F ⊆ PosLikelihoodDomain b obs`, maximizing `transitionLikelihood` over `F` is
equivalent to minimizing `negLogLikelihood` over `F` (Section 3, lines 338–341). -/
theorem isMaxOn_transitionLikelihood_iff_isMinOn_negLogLikelihood
    {S ι κ : Type*} [Fintype ι] [Fintype κ] (b : ι → ℝ → ℝ) (obs : κ → ObservedTransition S)
    {F : Set (S → S → ι → ℝ)} (hF : F ⊆ PosLikelihoodDomain b obs) {γ : S → S → ι → ℝ}
    (hγ : γ ∈ F) :
    IsMaxOn (transitionLikelihood b obs) F γ ↔ IsMinOn (negLogLikelihood b obs) F γ := by
  have hpos : ∀ γ' ∈ F, 0 < transitionLikelihood b obs γ' := fun γ' hγ' ↦
    Finset.prod_pos fun k _ ↦ hF hγ' k
  rw [isMaxOn_iff, isMinOn_iff]
  refine ⟨fun hmax γ' hγ' ↦ ?_, fun hmin γ' hγ' ↦ ?_⟩
  · rw [← neg_log_transitionLikelihood_eq b obs (hF hγ),
      ← neg_log_transitionLikelihood_eq b obs (hF hγ'), neg_le_neg_iff,
      Real.log_le_log_iff (hpos γ' hγ') (hpos γ hγ)]
    exact hmax γ' hγ'
  · have hle := hmin γ' hγ'
    rwa [← neg_log_transitionLikelihood_eq b obs (hF hγ),
      ← neg_log_transitionLikelihood_eq b obs (hF hγ'), neg_le_neg_iff,
      Real.log_le_log_iff (hpos γ' hγ') (hpos γ hγ)] at hle

/-- Full functional feasible set of periodic Markov transition expansions constrained to have
known stationary distribution `π` at all times `t : ℝ` (Section 3, lines 343–348). -/
def PeriodicMarkovFeasible {S ι : Type*} [Fintype S] [Fintype ι] (b : ι → ℝ → ℝ)
    (π : S → ℝ) : Set (S → S → ι → ℝ) :=
  {γ | (∀ i j t, periodicTransitionProb b γ i j t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i t, ∑ j : S, periodicTransitionProb b γ i j t = 1) ∧
    ∀ j t, ∑ i : S, π i * periodicTransitionProb b γ i j t = π j}

private def evalPeriodicTransitionLM {S ι : Type*} [Fintype ι] (b : ι → ℝ → ℝ) (i j : S)
    (t : ℝ) : (S → S → ι → ℝ) →ₗ[ℝ] ℝ where
  toFun γ := periodicTransitionProb b γ i j t
  map_add' γ₁ γ₂ := Statistics.basisLinearComb_add b (γ₁ i j) (γ₂ i j) t
  map_smul' c γ := by
    change Statistics.basisLinearComb b (c • (γ i j)) t = c * Statistics.basisLinearComb b (γ i j) t
    exact Statistics.basisLinearComb_smul b c (γ i j) t

/-- Convexity of `PeriodicMarkovFeasible b π` (Section 3, lines 343–350). -/
theorem convex_periodicMarkovFeasible {S ι : Type*} [Fintype S] [Fintype ι] (b : ι → ℝ → ℝ)
    (π : S → ℝ) : Convex ℝ (PeriodicMarkovFeasible b π) := by
  intro γ₁ h₁ γ₂ h₂ a c ha hc hac
  have hlin : ∀ i j t,
      periodicTransitionProb b (a • γ₁ + c • γ₂) i j t =
        a * periodicTransitionProb b γ₁ i j t + c * periodicTransitionProb b γ₂ i j t :=
    fun i j t ↦ by
      change evalPeriodicTransitionLM b i j t (a • γ₁ + c • γ₂) = _
      rw [map_add, map_smul, map_smul]; rfl
  refine ⟨fun i j t ↦ ?_, fun i t ↦ ?_, fun j t ↦ ?_⟩
  · rw [hlin]
    exact (convex_Icc (0 : ℝ) 1) (h₁.1 i j t) (h₂.1 i j t) ha hc hac
  · simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, h₁.2.1 i t, h₂.2.1 i t]
    linarith
  · have hterm : ∀ i : S, π i * periodicTransitionProb b (a • γ₁ + c • γ₂) i j t =
        a * (π i * periodicTransitionProb b γ₁ i j t) +
          c * (π i * periodicTransitionProb b γ₂ i j t) := fun i ↦ by rw [hlin]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, h₁.2.2 j t, h₂.2.2 j t]
    calc a * π j + c * π j = (a + c) * π j := by ring
      _ = π j := by rw [hac, one_mul]

/-- Convexity of `PosLikelihoodDomain b obs`. -/
theorem convex_posLikelihoodDomain {S ι κ : Type*} [Fintype ι] (b : ι → ℝ → ℝ)
    (obs : κ → ObservedTransition S) : Convex ℝ (PosLikelihoodDomain b obs) := by
  intro γ₁ h₁ γ₂ h₂ a c ha hc hac k
  change 0 < evalPeriodicTransitionLM b (obs k).src (obs k).dst (obs k).time (a • γ₁ + c • γ₂)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hc1 : c = 1 := by linarith
    subst hc1
    simp only [zero_mul, one_mul, zero_add]
    exact h₂ k
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (h₁ k)) (mul_nonneg hc (h₂ k).le)

/-- Convexity of the negative log-likelihood objective `negLogLikelihood b obs` on the constrained
positive-likelihood feasible domain `PeriodicMarkovFeasible b π ∩ PosLikelihoodDomain b obs`
(Section 3, line 349: *"This is a nonlinear convex optimization problem"*). -/
theorem convexOn_negLogLikelihood {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ]
    (b : ι → ℝ → ℝ) (π : S → ℝ) (obs : κ → ObservedTransition S) :
    ConvexOn ℝ (PeriodicMarkovFeasible b π ∩ PosLikelihoodDomain b obs)
      (negLogLikelihood b obs) := by
  classical
  have hdom : Convex ℝ (PeriodicMarkovFeasible b π ∩ PosLikelihoodDomain b obs) :=
    (convex_periodicMarkovFeasible b π).inter (convex_posLikelihoodDomain b obs)
  have hneg_log : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.log x) :=
    strictConcaveOn_log_Ioi.concaveOn.neg
  have hterm : ∀ k : κ, ConvexOn ℝ (PeriodicMarkovFeasible b π ∩ PosLikelihoodDomain b obs)
      (fun γ ↦ -Real.log (periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time)) :=
    fun k ↦ (hneg_log.comp_linearMap
      (evalPeriodicTransitionLM b (obs k).src (obs k).dst (obs k).time)).subset
      (fun γ hγ ↦ hγ.2 k) hdom
  have hsum : ∀ s : Finset κ, ConvexOn ℝ (PeriodicMarkovFeasible b π ∩ PosLikelihoodDomain b obs)
      (fun γ ↦ ∑ k ∈ s,
        -Real.log (periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using convexOn_const 0 hdom
    | insert a s ha ih =>
      have heq : (fun γ ↦ ∑ k ∈ insert a s,
          -Real.log (periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time)) =
          (fun γ ↦ -Real.log (periodicTransitionProb b γ (obs a).src (obs a).dst (obs a).time)) +
            fun γ ↦ ∑ k ∈ s,
              -Real.log (periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time) := by
        ext γ; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hterm a).add ih
  have hfn : negLogLikelihood b obs =
      fun γ ↦ ∑ k ∈ (Finset.univ : Finset κ),
        -Real.log (periodicTransitionProb b γ (obs k).src (obs k).dst (obs k).time) := by
    ext γ; simp [negLogLikelihood_def, Finset.sum_neg_distrib]
  rw [hfn]
  exact hsum Finset.univ

/-- Exact Fourier coefficient reduction of the row-sum constraint (Section 3, lines 353–357): for
`0 < T`, $\sum_{j \in S} p_{ij}(t) = 1$ holds for all $t \in \mathbb{R}$ if and only if
$\sum_{j \in S} \gamma_{ij0} = 1$ and $\sum_{j \in S} \gamma_{ij\ell} = 0$ for all $\ell \ne 0$. -/
theorem fourierTransitionProb_row_sum_eq_one_iff {S : Type*} [Fintype S] {T : ℝ} (hT : 0 < T)
    (r : ℕ) (γ : S → S → Fin (2 * r + 1) → ℝ) :
    (∀ (i : S) (t : ℝ), ∑ j : S, fourierTransitionProb T r γ i j t = 1) ↔
      (∀ i : S, ∑ j : S, γ i j 0 = 1) ∧
        ∀ (i : S) (ℓ : Fin (2 * r + 1)), ℓ ≠ 0 → ∑ j : S, γ i j ℓ = 0 := by
  classical
  have h1_exp : ∀ t : ℝ,
      fourierExpansion T r (fun ℓ : Fin (2 * r + 1) ↦ if ℓ = 0 then (1 : ℝ) else 0) t = 1 :=
    fun t ↦ by simp [fourierExpansion_apply]
  have hsum_exp : ∀ (i : S) (t : ℝ),
      ∑ j : S, fourierTransitionProb T r γ i j t =
        fourierExpansion T r (fun ℓ ↦ ∑ j : S, γ i j ℓ) t := fun i t ↦ by
    simp only [fourierTransitionProb_def, fourierExpansion_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hper_i : ∀ i : S,
      (∀ t : ℝ, ∑ j : S, fourierTransitionProb T r γ i j t = 1) ↔
        (∑ j : S, γ i j 0 = 1) ∧ ∀ ℓ : Fin (2 * r + 1), ℓ ≠ 0 → ∑ j : S, γ i j ℓ = 0 := fun i ↦ by
    simp_rw [hsum_exp i]
    conv_lhs => intro t; rhs; rw [← h1_exp t]
    rw [← funext_iff, fourierExpansion_eq_iff hT, funext_iff]
    refine ⟨fun h ↦ ⟨by simpa using h 0, fun ℓ hℓ ↦ by simpa [hℓ] using h ℓ⟩,
      fun ⟨h0, hrest⟩ ℓ ↦ by
        by_cases hℓ : ℓ = 0 <;> [simpa [hℓ] using h0; simpa [hℓ] using hrest ℓ hℓ]⟩
  simp_rw [hper_i]
  exact forall_and

/-- Exact Fourier coefficient reduction of the stationary-distribution constraint (Section 3,
lines 358–360): for `0 < T`, $\sum_{i \in S} \pi_i p_{ij}(t) = \pi_j$ holds for all
$t \in \mathbb{R}$ if and only if $\sum_{i \in S} \pi_i \gamma_{ij0} = \pi_j$ and
$\sum_{i \in S} \pi_i \gamma_{ij\ell} = 0$ for all $\ell \ne 0$. -/
theorem fourierTransitionProb_stationary_eq_iff {S : Type*} [Fintype S] {T : ℝ} (hT : 0 < T)
    (r : ℕ) (π : S → ℝ) (γ : S → S → Fin (2 * r + 1) → ℝ) :
    (∀ (j : S) (t : ℝ), ∑ i : S, π i * fourierTransitionProb T r γ i j t = π j) ↔
      (∀ j : S, ∑ i : S, π i * γ i j 0 = π j) ∧
        ∀ (j : S) (ℓ : Fin (2 * r + 1)), ℓ ≠ 0 → ∑ i : S, π i * γ i j ℓ = 0 := by
  classical
  have hc_exp : ∀ (c t : ℝ),
      fourierExpansion T r (fun ℓ : Fin (2 * r + 1) ↦ if ℓ = 0 then c else 0) t = c :=
    fun c t ↦ by simp [fourierExpansion_apply]
  have hsum_exp : ∀ (j : S) (t : ℝ),
      ∑ i : S, π i * fourierTransitionProb T r γ i j t =
        fourierExpansion T r (fun ℓ ↦ ∑ i : S, π i * γ i j ℓ) t := fun j t ↦ by
    simp only [fourierTransitionProb_def, fourierExpansion_apply, Finset.mul_sum, Finset.sum_mul,
      ← mul_assoc]
    exact Finset.sum_comm
  have hper_j : ∀ j : S,
      (∀ t : ℝ, ∑ i : S, π i * fourierTransitionProb T r γ i j t = π j) ↔
        (∑ i : S, π i * γ i j 0 = π j) ∧
          ∀ ℓ : Fin (2 * r + 1), ℓ ≠ 0 → ∑ i : S, π i * γ i j ℓ = 0 := fun j ↦ by
    simp_rw [hsum_exp j]
    conv_lhs => intro t; rhs; rw [← hc_exp (π j) t]
    rw [← funext_iff, fourierExpansion_eq_iff hT, funext_iff]
    refine ⟨fun h ↦ ⟨by simpa using h 0, fun ℓ hℓ ↦ by simpa [hℓ] using h ℓ⟩,
      fun ⟨h0, hrest⟩ ℓ ↦ by
        by_cases hℓ : ℓ = 0 <;> [simpa [hℓ] using h0; simpa [hℓ] using hrest ℓ hℓ]⟩
  simp_rw [hper_j]
  exact forall_and

/-- The 31-element observed two-state sequence (`0` representing state `1`, `1` representing state
`2`): `1 2 2 2 2 2 2 1 2 1 2 1 2 2 2 2 2 2 1 2 1 2 1 2 2 1 1 1 1 1 1` (Section 3, line 366). -/
def exampleObservedStates : Fin 31 → Fin 2 :=
  ![0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0]

/-- The 30 consecutive transitions $(t_k = k + 1, i_k, j_k)$ extracted from `exampleObservedStates`
(Section 3, lines 368–379). -/
def exampleObservedTransitions (k : Fin 30) : ObservedTransition (Fin 2) where
  time := (k.1 + 1 : ℝ)
  src := exampleObservedStates k.castSucc
  dst := exampleObservedStates k.succ

/-- Boundary verification of the first ($t_1 = 1$, $1 \to 2$), second ($t_2 = 2$, $2 \to 2$), and
thirtieth ($t_{30} = 30$, $1 \to 1$) transitions (Section 3, lines 368–378), together with joint
nonemptiness and strict positivity of `twoStateWitnessGamma` on the constrained convex MLE domain
for $T = 12, r = 1$. -/
theorem twoStateWitnessGamma_mem_exampleDomain :
    exampleObservedTransitions 0 = ⟨1, 0, 1⟩ ∧
      exampleObservedTransitions 1 = ⟨2, 1, 1⟩ ∧
      exampleObservedTransitions ⟨29, by omega⟩ = ⟨30, 0, 0⟩ ∧
      twoStateWitnessGamma ∈ PeriodicMarkovFeasible (fourierBasis 12 1) (fun _ : Fin 2 ↦ 1 / 2) ∩
        PosLikelihoodDomain (fourierBasis 12 1) exampleObservedTransitions := by
  have hb0 : exampleObservedTransitions 0 = ⟨1, 0, 1⟩ :=
    ObservedTransition.ext (by norm_num [exampleObservedTransitions]) (by decide) (by decide)
  have hb1 : exampleObservedTransitions 1 = ⟨2, 1, 1⟩ :=
    ObservedTransition.ext (by norm_num [exampleObservedTransitions]) (by decide) (by decide)
  have hb29 : exampleObservedTransitions ⟨29, by omega⟩ = ⟨30, 0, 0⟩ :=
    ObservedTransition.ext (by norm_num [exampleObservedTransitions]) (by decide) (by decide)
  refine ⟨hb0, hb1, hb29, ⟨?_, fun k ↦ ?_⟩⟩
  · have hds := (twoStateWitnessGamma_doublyStochastic_and_pos (Real.pi / 6)).1
    have heq : ∀ i j t, periodicTransitionProb (fourierBasis 12 1) twoStateWitnessGamma i j t =
        twoStateSinusoidalP (Real.pi / 6) twoStateWitnessGamma t i j := fun i j t ↦ by
      rw [← fourierTransitionProb_eq_periodicTransitionProb,
        ← (twoStateSinusoidalP_pi_div_six_eq twoStateWitnessGamma t i j).2]
    rw [PeriodicMarkovFeasible, Set.mem_ofPred_eq]
    simp_rw [heq]
    refine ⟨fun i j t ↦ ⟨nonneg_of_mem_doublyStochastic (hds t),
        le_one_of_mem_doublyStochastic (hds t)⟩,
      fun i t ↦ sum_row_of_mem_doublyStochastic (hds t) i, fun j t ↦ ?_⟩
    rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic (hds t) j, mul_one]
  · have hk : 0 < periodicTransitionProb (fourierBasis 12 1) twoStateWitnessGamma
        (exampleObservedTransitions k).src (exampleObservedTransitions k).dst
        (exampleObservedTransitions k).time := by
      rw [← fourierTransitionProb_eq_periodicTransitionProb,
        ← (twoStateSinusoidalP_pi_div_six_eq twoStateWitnessGamma _ _ _).2]
      linarith [(twoStateWitnessGamma_doublyStochastic_and_pos (Real.pi / 6)).2.1
        (exampleObservedTransitions k).src (exampleObservedTransitions k).dst
        (exampleObservedTransitions k).time]
    exact hk

end MaximumLikelihoodAndFourierReduction

/-! ### 5. End-to-End Cyclostationary Markov and MDP Pipelines (Sections 2 -> 3 -> 4 -> 5 & 6) -/

section EndToEndPipelines

private theorem finset_sum_dirac_eval {α : Type*} [MeasurableSpace α]
    (s : Finset α) (w : α → ℝ) (A : Set α) (hA : MeasurableSet A) :
    (∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q) A =
      ∑ q ∈ s, ENNReal.ofReal (w q) * A.indicator 1 q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, smul_apply, Measure.dirac_apply' a hA,
      smul_eq_mul, ih, Finset.sum_insert ha]

private theorem lintegral_finset_sum_dirac_eval {α : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (s : Finset α) (w : α → ℝ) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ q ∈ s, ENNReal.ofReal (w q) • Measure.dirac q) =
      ∑ q ∈ s, ENNReal.ofReal (w q) * f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' a Measurable.of_discrete, smul_eq_mul, ih, Finset.sum_insert ha]

/-- Discrete measure on `S` induced by a state probability vector `π : S → ℝ`. -/
noncomputable def stationaryStateMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    (π : S → ℝ) : Measure S :=
  ∑ i : S, ENNReal.ofReal (π i) • Measure.dirac i

/-- Discrete-time inhomogeneous Markov kernel sequence sampled at integer times `n : ℕ` from a
Fourier transition model `fourierTransitionProb (T : ℝ) r γ`. -/
noncomputable def fourierMarkovKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (T r : ℕ) (γ : S → S → Fin (2 * r + 1) → ℝ) (n : ℕ) :
    Kernel S S where
  toFun i := ∑ j : S,
    ENNReal.ofReal (fourierTransitionProb (T : ℝ) r γ i j (n : ℝ)) • Measure.dirac j
  measurable' := Measurable.of_discrete

@[simp, grind =]
theorem fourierMarkovKernel_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (T r : ℕ) (γ : S → S → Fin (2 * r + 1) → ℝ) (n : ℕ) (i : S) :
    fourierMarkovKernel T r γ n i =
      ∑ j : S, ENNReal.ofReal (fourierTransitionProb (T : ℝ) r γ i j (n : ℝ)) • Measure.dirac j :=
  rfl

/-- `fourierMarkovKernel T r γ` is `T`-periodic when `[NeZero T]`. -/
theorem fourierMarkovKernel_add_period {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (T r : ℕ) [NeZero T] (γ : S → S → Fin (2 * r + 1) → ℝ) (n : ℕ) :
    fourierMarkovKernel T r γ (n + T) = fourierMarkovKernel T r γ n := by
  ext i : 1
  have hper := periodic_fourierTransitionProb (Nat.cast_pos.mpr (NeZero.pos T)) r γ i
  simp only [fourierMarkovKernel_apply, Nat.cast_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hper j (n : ℝ)]

/-- End-to-end Section 3 -> Section 2 realization theorem: any parameter array
`γ ∈ PeriodicMarkovFeasible (fourierBasis (T : ℝ) r) π` (`[NeZero T]`) with probability vector `π`
generates a `T`-periodic Markov kernel sequence whose Ionescu–Tulcea trajectory measure from
`stationaryStateMeasure π` is a probability measure under which the coordinate process is strictly
`T`-cyclostationary with constant marginal `π` at every discrete time `n : ℕ`. -/
theorem isCyclostationary_fourierMarkovChain {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {T r : ℕ} [NeZero T] {π : S → ℝ}
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : S, π i = 1)
    {γ : S → S → Fin (2 * r + 1) → ℝ}
    (hγ : γ ∈ PeriodicMarkovFeasible (fourierBasis (T : ℝ) r) π) :
    ∃ hM : ∀ n, IsMarkovKernel (fourierMarkovKernel T r γ n),
      let Q := @inhomogMarkovLaw S _ (stationaryStateMeasure π) (fourierMarkovKernel T r γ) hM
      IsProbabilityMeasure Q ∧
        IsCyclostationary (fun t (ω : ℕ → S) ↦ ω t) Q T ∧
        ∀ (n : ℕ) (j : S), Q.real {ω | ω n = j} = π j := by
  have hp_eq : ∀ i j t, fourierTransitionProb (T : ℝ) r γ i j t =
      periodicTransitionProb (fourierBasis (T : ℝ) r) γ i j t :=
    fourierTransitionProb_eq_periodicTransitionProb (T : ℝ) r γ
  have hM : ∀ n, IsMarkovKernel (fourierMarkovKernel T r γ n) := fun n ↦ ⟨fun i ↦ ⟨by
    rw [fourierMarkovKernel_apply, finset_sum_dirac_eval Finset.univ _ Set.univ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, hp_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hγ.1 i j (n : ℝ)).1, hγ.2.1 i (n : ℝ),
      ENNReal.ofReal_one]⟩⟩
  have hμ0 : IsProbabilityMeasure (stationaryStateMeasure π) := ⟨by
    rw [stationaryStateMeasure, finset_sum_dirac_eval Finset.univ _ Set.univ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hπ_nn i, hπ_sum, ENNReal.ofReal_one]⟩
  have hmarg : ∀ n : ℕ,
      inhomogMarginal (stationaryStateMeasure π) (fourierMarkovKernel T r γ) n =
        stationaryStateMeasure π := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [inhomogMarginal_succ, ih]
      ext A hA
      rw [Measure.bind_apply hA (Kernel.aemeasurable _), stationaryStateMeasure,
        lintegral_finset_sum_dirac_eval Finset.univ,
        finset_sum_dirac_eval Finset.univ π A hA]
      have hkerA : ∀ i : S, fourierMarkovKernel T r γ n i A =
          ∑ j : S, ENNReal.ofReal (fourierTransitionProb (T : ℝ) r γ i j (n : ℝ)) *
            A.indicator 1 j := fun i ↦ finset_sum_dirac_eval Finset.univ _ A hA
      simp_rw [hkerA, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      simp_rw [hp_eq]
      have hmul : ∀ i : S,
          ENNReal.ofReal (π i) *
            ENNReal.ofReal (periodicTransitionProb (fourierBasis (T : ℝ) r) γ i j (n : ℝ)) =
          ENNReal.ofReal (π i * periodicTransitionProb (fourierBasis (T : ℝ) r) γ i j (n : ℝ)) :=
        fun i ↦ (ENNReal.ofReal_mul (hπ_nn i)).symm
      simp_rw [hmul]
      rw [← ENNReal.ofReal_sum_of_nonneg
          (fun i _ ↦ mul_nonneg (hπ_nn i) (hγ.1 i j (n : ℝ)).1),
        hγ.2.2 j (n : ℝ)]
  refine ⟨hM, inferInstance, ?_, fun n j ↦ ?_⟩
  · exact isCyclostationary_inhomogMarkovLaw (fourierMarkovKernel_add_period T r γ) (hmarg T)
  · classical
    let Q := @inhomogMarkovLaw S _ (stationaryStateMeasure π) (fourierMarkovKernel T r γ) hM
    have hpre : {ω : ℕ → S | ω n = j} = (fun ω : ℕ → S ↦ ω n) ⁻¹' {j} := rfl
    rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete,
      map_eval_inhomogMarkovLaw, hmarg n, stationaryStateMeasure,
      finset_sum_dirac_eval Finset.univ π {j} MeasurableSet.of_discrete]
    have hsum : (∑ i : S, ENNReal.ofReal (π i) * ({j} : Set S).indicator 1 i) =
        ENNReal.ofReal (π j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hij), mul_zero]
      · simp
    rw [hsum, ENNReal.toReal_ofReal (hπ_nn j)]

/-- `ZMod T`-indexed discrete transition matrix sampled from `fourierTransitionProb (T : ℝ) r γ`
at `t.val : ℝ`. -/
noncomputable def sampledFourierTransition {S : Type*} (T r : ℕ)
    (γ : S → S → Fin (2 * r + 1) → ℝ) (i j : S) (t : ZMod T) : ℝ :=
  fourierTransitionProb (T : ℝ) r γ i j (t.val : ℝ)

/-- End-to-end Waitaki River pipeline (Sections 2 + 3 + 4 + 5): any `4`-state Fourier transition
model `γ ∈ PeriodicMarkovFeasible (fourierBasis 52 r) π` (`52`-week annual cycle, e.g. `r = 1` as
in Section 5, line 537) and conditional block-inflow distribution `inflowDist` induce an optimal
`52`-periodic cyclostationary Waitaki reservoir MDP policy. -/
theorem exists_waitaki_optimal_of_fourierMarkovFeasible {r Wmax : ℕ} {π : Fin 4 → ℝ}
    {γ : Fin 4 → Fin 4 → Fin (2 * r + 1) → ℝ}
    (hγ : γ ∈ PeriodicMarkovFeasible (fourierBasis 52 r) π)
    {inflowDist : Fin 4 → ZMod 52 → Fin (Wmax + 1) → ℝ}
    (hW_nn : ∀ q t w, 0 ≤ inflowDist q t w)
    (hW_sum : ∀ q t, ∑ w : Fin (Wmax + 1), inflowDist q t w = 1)
    (cThermal cVOLL : ℝ) :
    ∃ (y : WaitakiState → WaitakiAction → ZMod 52 → ℝ)
      (hP : IsPeriodicMDPTransition 52
        (reservoirTransition (Kmax := 8) 50 waitakiDemandBlocks waitakiHydroCapBlocks
          (sampledFourierTransition 52 r γ) inflowDist))
      (hy : IsMDPLPFeasible
        (reservoirTransition (Kmax := 8) 50 waitakiDemandBlocks waitakiHydroCapBlocks
          (sampledFourierTransition 52 r γ) inflowDist) y),
      IsMDPLPOptimal
        (reservoirTransition (Kmax := 8) 50 waitakiDemandBlocks waitakiHydroCapBlocks
          (sampledFourierTransition 52 r γ) inflowDist)
        (reservoirCost 50 waitakiDemandBlocks waitakiHydroCapBlocks cThermal cVOLL inflowDist) y ∧
      IsCyclostationary
        (fun t (ω : ℕ → WaitakiState × WaitakiAction) ↦ ω t)
        (mdpTrajectoryLaw (0 : WaitakiAction)
          (reservoirTransition (Kmax := 8) 50 waitakiDemandBlocks waitakiHydroCapBlocks
            (sampledFourierTransition 52 r γ) inflowDist)
          y hP hy) 52 := by
  refine exists_waitaki_optimal_cyclostationary_policy
    (fun q q' t ↦ ?_) (fun q t ↦ ?_) hW_nn hW_sum cThermal cVOLL
  · simpa only [sampledFourierTransition, Nat.cast_ofNat,
      fourierTransitionProb_eq_periodicTransitionProb] using (hγ.1 q q' (t.val : ℝ)).1
  · simpa only [sampledFourierTransition, Nat.cast_ofNat,
      fourierTransitionProb_eq_periodicTransitionProb] using hγ.2.1 q (t.val : ℝ)

/-- End-to-end offshore wind 14-CCGT pipeline (Sections 2 + 3 + 4 + 6): any `4`-state hourly
annual Fourier net-demand transition model `γ ∈ PeriodicMarkovFeasible (fourierBasis 8760 r) π`
(`T = 8760 = 365 * 24` hours, e.g. `r = 1` as in Section 6, line 784) and cost `c` induce an
optimal `8760`-periodic cyclostationary `14`-CCGT thermal backup policy. -/
theorem exists_ccgt_optimal_of_fourierMarkovFeasible {r : ℕ} {π : Fin 4 → ℝ}
    {γ : Fin 4 → Fin 4 → Fin (2 * r + 1) → ℝ}
    (hγ : γ ∈ PeriodicMarkovFeasible (fourierBasis 8760 r) π)
    (c : CCGTState 4 14 → RampAction → ZMod 8760 → ℝ) :
    ∃ (y : CCGTState 4 14 → RampAction → ZMod 8760 → ℝ)
      (hP : IsPeriodicMDPTransition 8760
        (ccgtTransition (Gmax := 14) (sampledFourierTransition 8760 r γ)))
      (hy : IsMDPLPFeasible
        (ccgtTransition (Gmax := 14) (sampledFourierTransition 8760 r γ)) y),
      IsMDPLPOptimal
        (ccgtTransition (Gmax := 14) (sampledFourierTransition 8760 r γ)) c y ∧
      IsCyclostationary
        (fun t (ω : ℕ → CCGTState 4 14 × RampAction) ↦ ω t)
        (mdpTrajectoryLaw RampAction.stay
          (ccgtTransition (Gmax := 14) (sampledFourierTransition 8760 r γ)) y hP hy) 8760 := by
  refine exists_ccgt_optimal_cyclostationary_policy (Gmax := 14) (T := 8760)
    (fun q q' t ↦ ?_) (fun q t ↦ ?_) c
  · simpa only [sampledFourierTransition, Nat.cast_ofNat,
      fourierTransitionProb_eq_periodicTransitionProb] using (hγ.1 q q' (t.val : ℝ)).1
  · simpa only [sampledFourierTransition, Nat.cast_ofNat,
      fourierTransitionProb_eq_periodicTransitionProb] using hγ.2.1 q (t.val : ℝ)

end EndToEndPipelines

end Papers.arxiv_2409_10455
