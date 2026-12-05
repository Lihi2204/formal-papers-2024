module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "A probabilistic analysis on
   general probabilistic scheduling problems", arXiv:2401.15677 (v1),
   https://arxiv.org/abs/2401.15677, DOI: https://doi.org/10.1109/ISIT57864.2024.10619582.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.KernelConvergence
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2401_15677.Defs
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Process.Occupation

/-!
# Markovian Probabilistic Scheduling Problems: Ergodic Limits and Spectral Rates

This module formalizes the Markovian job-distribution specialization of general $m$-machine
probabilistic scheduling problems $\mathcal{S}_m = (\mathcal{J}, T, \mathcal{V}, \mathcal{P})$:

1. **Markovian job distributions (`IsMarkovDist`, `ProbSchedulingProblem.ofMarkov`)**:
   an $n$-job list distribution $P_{\mathcal{J}^n}$ is Markovian with initial distribution $\nu$ and
   transition kernel $\kappa$ when for every $m \in \mathbb{N}$, the $(m + 1)$-job distribution
   equals the $(m + 1)$-step Markov chain prefix law `ProbabilityTheory.markovChainPrefixLaw ν κ m`
   (equivalently, singleton path probabilities factor as
   $\nu(\{w_0\}) \prod_{i=0}^{m-1} \kappa(w_i, \{w_{i+1}\})$).
2. **Finite-state Markov ergodic theorem (`ae_tendsto_average_procTime_markovChainLaw`,
   `tendsto_prob_normTotalProcTime_sub_stationary_zero`)**:
   for any finite unichain Markov kernel $\kappa$ with unique stationary probability measure
   $\pi$, the Cesàro average processing time $n^{-1} \sum_{k=0}^{n-1} T(\omega_k)$ converges
   almost surely to $\mathbb{E}_\pi[T(J)]$, and the normalized total processing time
   $T_n(J^n) / (n v_{\mathrm{sum}})$ converges in probability to
   $\mathbb{E}_\pi[T(J)] / v_{\mathrm{sum}}$ for any initial distribution $\nu$.
3. **Average-case expectation, spectral rates, and strong converse**:
   under the unichain condition (equivalently, uniqueness of the invariant probability measure, and
   in particular for any irreducible finite Markov chain), the normalized expected optimal makespan
   $\frac{1}{n} \mathbb{E}_{J^n}[\mathrm{SPAN}(\phi_n^{\mathrm{opt}}, J^n)]$, the upper spectral
   rate $\bar{E}(\mathcal{S}_m)$, the lower spectral rate $\underline{E}(\mathcal{S}_m)$, and the
   optimal achievable rate $R(\mathcal{S}_m)$ all equal $\mathbb{E}_\pi[T(J)] / v_{\mathrm{sum}}$,
   establishing $\underline{E}(\mathcal{S}_m) = \bar{E}(\mathcal{S}_m)$.
4. **Active non-vacuity witness (`exampleMarkovSchedulingProblem`)**:
   a concrete two-state asymmetric unichain Markov scheduling problem on `Fin 2` jobs and `Fin 2`
   heterogeneous machines starting from a deterministic state, with stationary distribution
   $(3/5, 2/5)$ and exact limiting rate $4/3$.

## Main declarations

- **Markovian job distributions & constructor**: `ProbSchedulingProblem.IsMarkovDist`,
  `ProbSchedulingProblem.isMarkovDist_def`, `ProbSchedulingProblem.isMarkovDist_iff_singleton`,
  `ProbSchedulingProblem.ofMarkov`, `ProbSchedulingProblem.ofMarkov_procTime`,
  `ProbSchedulingProblem.ofMarkov_speed`, `ProbSchedulingProblem.ofMarkov_dist_zero`,
  `ProbSchedulingProblem.ofMarkov_dist_succ`, `ProbSchedulingProblem.isMarkovDist_ofMarkov`.
- **Markov ergodic laws**: `ProbSchedulingProblem.ae_tendsto_average_procTime_markovChainLaw` and
  `ProbSchedulingProblem.tendsto_prob_normTotalProcTime_sub_stationary_zero`.
- **Average-case expectation, spectral rates, and strong converse**:
  `ProbSchedulingProblem.tendsto_inv_mul_integral_optSpan_of_markov_unichain`,
  `ProbSchedulingProblem.upperSpecRate_of_markov_unichain`,
  `ProbSchedulingProblem.optRate_of_markov_unichain`,
  `ProbSchedulingProblem.lowerSpecRate_of_markov_unichain`, and
  `ProbSchedulingProblem.lowerSpecRate_eq_upperSpecRate_of_markov_unichain`, together with their
  unique-stationary-distribution (`_of_markov_existsUnique_stationary`), irreducible
  (`_of_markov_irreducible`), and stochastic-matrix (`_of_markov_matrix_unichain`) variants.
- **Benchmark witness**: `Papers.«arxiv-2401.15677».exampleMarkovMatrix`,
  `Papers.«arxiv-2401.15677».exampleMarkovKernel`, and
  `Papers.«arxiv-2401.15677».exampleMarkovSchedulingProblem`.

## Source correspondence

Corresponds to `arXiv:2401.15677v1` Section 1 (`Introduction_modi.tex`), Section 4
(`Proof_Expectation.tex`), Section 5 (`Characterization_E.tex`), and Appendix A (`Converse.tex`):
- Markovian job-list distribution $P_{\mathcal{J}^n}(j^n) = P(j_n \mid j_{n-1}) \cdots P(j_2 \mid
  j_1) P(j_1)$ (`Proof_Expectation.tex`, line 32): `ProbSchedulingProblem.IsMarkovDist`,
  `ProbSchedulingProblem.isMarkovDist_iff_singleton`, and `ProbSchedulingProblem.ofMarkov`.
- Almost-sure ergodic convergence $\frac{1}{n v_{\mathrm{sum}}} T_n(j^n) \overset{a.s.}{\to}
  \frac{1}{v_{\mathrm{sum}}} \mathbb{E}_J[T(J)]$ with respect to the stationary distribution
  (`Introduction_modi.tex`, line 154; `Proof_Expectation.tex`, line 34):
  `ProbSchedulingProblem.ae_tendsto_average_procTime_markovChainLaw` and
  `ProbSchedulingProblem.tendsto_prob_normTotalProcTime_sub_stationary_zero`.
- Proposition 2 (`Proof_Expectation.tex`, line 36):
  `ProbSchedulingProblem.tendsto_inv_mul_integral_optSpan_of_markov_unichain` and its stationary,
  irreducible, and matrix variants.
- Corollary 5 (`Characterization_E.tex`, line 146):
  `ProbSchedulingProblem.upperSpecRate_of_markov_unichain`,
  `ProbSchedulingProblem.optRate_of_markov_unichain`, and their stationary, irreducible, and
  matrix variants.
- Remark 1 (`Converse.tex`, line 25, Markov case):
  `ProbSchedulingProblem.lowerSpecRate_of_markov_unichain` and
  `ProbSchedulingProblem.lowerSpecRate_eq_upperSpecRate_of_markov_unichain`.
-/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2401_15677

section Core

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

namespace ProbSchedulingProblem

/-! ### 1. Markovian Job Distributions -/

/-- A probabilistic scheduling problem `S` has **Markovian job distributions** with initial law
`ν` and transition kernel `κ` if for every `m : ℕ`, the `(m + 1)`-job distribution `S.dist (m + 1)`
equals the `(m + 1)`-step Markov chain prefix law `ProbabilityTheory.markovChainPrefixLaw ν κ m`.
-/
def IsMarkovDist (S : ProbSchedulingProblem J M) (ν : Measure J)
    (κ : ProbabilityTheory.Kernel J J) [ProbabilityTheory.IsMarkovKernel κ] : Prop :=
  ∀ m : ℕ, S.dist (m + 1) = ProbabilityTheory.markovChainPrefixLaw ν κ m

/-- Definitional unfolding of `ProbSchedulingProblem.IsMarkovDist`. -/
theorem isMarkovDist_def (S : ProbSchedulingProblem J M) (ν : Measure J)
    (κ : ProbabilityTheory.Kernel J J) [ProbabilityTheory.IsMarkovKernel κ] :
    S.IsMarkovDist ν κ =
      ∀ m : ℕ, S.dist (m + 1) = ProbabilityTheory.markovChainPrefixLaw ν κ m :=
  rfl

/-- Characterization of `ProbSchedulingProblem.IsMarkovDist` by singleton trajectory masses:
`S.IsMarkovDist ν κ` holds if and only if every `(m + 1)`-job list `w` has mass
`ν {w 0} * ∏ i : Fin m, κ (w i.castSucc) {w i.succ}`. -/
theorem isMarkovDist_iff_singleton (S : ProbSchedulingProblem J M) (ν : Measure J)
    (κ : ProbabilityTheory.Kernel J J) [ProbabilityTheory.IsMarkovKernel κ] :
    S.IsMarkovDist ν κ ↔
      ∀ (m : ℕ) (w : Fin (m + 1) → J),
        S.dist (m + 1) {w} = ν {w 0} * ∏ i : Fin m, κ (w i.castSucc) {w i.succ} := by
  rw [isMarkovDist_def]
  refine ⟨fun h m w ↦ ?_, fun h m ↦ ?_⟩
  · rw [h m, ProbabilityTheory.markovChainPrefixLaw_apply_singleton]
  · refine Measure.ext_of_singleton fun w ↦ ?_
    rw [h m w, ProbabilityTheory.markovChainPrefixLaw_apply_singleton]

/-- Constructs a Markovian probabilistic scheduling problem from unit-speed job processing times
`procTime`, positive machine speeds `speed`, an initial job probability measure `ν`, and a Markov
transition kernel `κ`. -/
noncomputable def ofMarkov (procTime : J → ℕ) (speed : M → ℝ) (speed_pos : ∀ i : M, 0 < speed i)
    (ν : Measure J) [IsProbabilityMeasure ν] (κ : ProbabilityTheory.Kernel J J)
    [ProbabilityTheory.IsMarkovKernel κ] :
    ProbSchedulingProblem J M where
  procTime := procTime
  speed := speed
  speed_pos := speed_pos
  dist := fun n ↦ match n with
    | 0 => Measure.dirac Fin.elim0
    | m + 1 => ProbabilityTheory.markovChainPrefixLaw ν κ m
  isProbabilityMeasure_dist := fun n ↦ match n with
    | 0 => inferInstance
    | _ + 1 => inferInstance

@[simp] lemma ofMarkov_procTime (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (ν : Measure J) [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel J J) [ProbabilityTheory.IsMarkovKernel κ] :
    (ofMarkov procTime speed speed_pos ν κ).procTime = procTime := rfl

@[simp] lemma ofMarkov_speed (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (ν : Measure J) [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel J J) [ProbabilityTheory.IsMarkovKernel κ] :
    (ofMarkov procTime speed speed_pos ν κ).speed = speed := rfl

@[simp] lemma ofMarkov_dist_zero (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (ν : Measure J) [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel J J) [ProbabilityTheory.IsMarkovKernel κ] :
    (ofMarkov procTime speed speed_pos ν κ).dist 0 = Measure.dirac Fin.elim0 := rfl

@[simp] lemma ofMarkov_dist_succ (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (ν : Measure J) [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel J J) [ProbabilityTheory.IsMarkovKernel κ] (m : ℕ) :
    (ofMarkov procTime speed speed_pos ν κ).dist (m + 1) =
      ProbabilityTheory.markovChainPrefixLaw ν κ m := rfl

/-- The scheduling problem constructed by `ProbSchedulingProblem.ofMarkov` has Markovian job
distributions with initial law `ν` and transition kernel `κ`. -/
theorem isMarkovDist_ofMarkov (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (ν : Measure J) [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel J J) [ProbabilityTheory.IsMarkovKernel κ] :
    (ofMarkov procTime speed speed_pos ν κ).IsMarkovDist ν κ :=
  fun _ ↦ rfl

/-! ### 2. Finite-State Markov Ergodic Theorem -/

private lemma integrable_of_fintype {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) :
    Integrable f μ := by
  have := Fintype.ofFinite X
  exact Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ x : X, ‖f x‖) (Eventually.of_forall fun x ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ x))

/-- **Almost-sure Markov ergodic theorem for job processing times**: for a finite unichain Markov
kernel `κ` and any initial measure `ν`, the Cesàro average processing time along a sample path
converges almost surely under `TauCeti.Probability.markovChainLaw ν κ` to the stationary
expectation `∫ j, (S.procTime j : ℝ) ∂hκ.stationary`. -/
theorem ae_tendsto_average_procTime_markovChainLaw (S : ProbSchedulingProblem J M)
    (ν : Measure J) {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hκ : κ.IsUnichain) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν κ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (S.procTime (ω k) : ℝ))
        atTop (𝓝 (∫ j, (S.procTime j : ℝ) ∂hκ.stationary)) := by
  classical
  have hstat_prob : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  have hint_eq : ∫ j, (S.procTime j : ℝ) ∂hκ.stationary =
      ∑ y : J, (S.procTime y : ℝ) * hκ.stationary.real {y} := by
    rw [integral_fintype (integrable_of_fintype hκ.stationary _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hvis : ∀ y : J, ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν κ),
      Tendsto (fun n : ℕ ↦ (TauCeti.visitCount ω y n : ℝ) / n)
        atTop (𝓝 (hκ.stationary.real {y})) := by
    intro y
    filter_upwards [hκ.ae_tendsto_visitCount_div_markovChainLaw ν y] with ω hω
    exact (TauCeti.Probability.tendsto_visitCount_shift_iterate_div_iff ω y 1
      (hκ.stationary.real {y})).mp hω
  rw [hint_eq]
  filter_upwards [ae_all_iff.mpr hvis] with ω hω
  have hocc (n : ℕ) :
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (S.procTime (ω k) : ℝ) =
        ∑ y : J, (S.procTime y : ℝ) * ((TauCeti.visitCount ω y n : ℝ) / n) := by
    have hsum : ∑ k ∈ Finset.range n, (S.procTime (ω k) : ℝ) =
        ∑ y : J, (S.procTime y : ℝ) * (TauCeti.visitCount ω y n : ℝ) := by
      simp_rw [TauCeti.visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [div_eq_mul_inv]
    ring
  simp_rw [hocc]
  exact tendsto_finsetSum Finset.univ fun y _ ↦ (tendsto_const_nhds.mul (hω y))

/-- **Convergence in probability of normalized total processing time**: when `S` has Markovian job
distributions with initial probability measure `ν` and unichain transition kernel `κ`, the
normalized total processing time `S.normTotalProcTime` converges in probability to
`(∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum`. -/
theorem tendsto_prob_normTotalProcTime_sub_stationary_zero (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hκ : κ.IsUnichain) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J |
        ε < |S.normTotalProcTime js - (∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum|})
      atTop (𝓝 0) := by
  set P : Measure (ℕ → J) := TauCeti.Probability.markovChainLaw ν κ
  set c : ℝ := (∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum
  let f : ℕ → (ℕ → J) → ℝ := fun n ω ↦
    ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (S.procTime (ω k) : ℝ)) / S.vSum
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 c) := by
    filter_upwards [S.ae_tendsto_average_procTime_markovChainLaw ν hκ] with ω hω
    exact hω.div_const S.vSum
  have hmeas_proc : Measurable (fun j : J ↦ (S.procTime j : ℝ)) := measurable_of_countable _
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) P := fun n ↦ by
    have hm : Measurable (f n) := by
      refine ((Finset.measurable_sum _ fun k _ ↦
        hmeas_proc.comp (measurable_pi_apply k)).const_mul _).div_const _
    exact hm.aestronglyMeasurable
  have hinm : TendstoInMeasure P f atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae hf_meas hae
  have hprob_inm : Tendsto (fun n : ℕ ↦ P.real {ω : ℕ → J | ε ≤ ‖f n ω - c‖}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_norm.mp hinm) ε hε
  have hprob_succ : Tendsto (fun m : ℕ ↦ P.real {ω : ℕ → J | ε ≤ ‖f (m + 1) ω - c‖})
      atTop (𝓝 0) :=
    hprob_inm.comp (tendsto_add_atTop_nat 1)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hprob_succ
  have hm_dist : S.dist (m + 1) = P.map (fun ω (i : Fin (m + 1)) ↦ ω i) := by
    rw [isMarkovDist_def] at hMarkov
    rw [hMarkov m, ProbabilityTheory.markovChainPrefixLaw_def]
  have hA_meas : MeasurableSet
      {js : Fin (m + 1) → J | ε < |S.normTotalProcTime js - c|} :=
    measurableSet_lt measurable_const (measurable_of_countable _)
  rw [hm_dist, Measure.real_def, Measure.map_apply (by fun_prop) hA_meas, ← Measure.real_def]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_preimage, mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have hf_eq : S.normTotalProcTime (fun i : Fin (m + 1) ↦ ω i) = f (m + 1) ω := by
    rw [S.normTotalProcTime_def, S.totalProcTime_def, Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun k ↦ (S.procTime (ω k) : ℝ)) (m + 1)]
    dsimp only [f]
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_inv]
    ring
  rw [hf_eq] at hω
  exact hω.le

/-! ### 3. Average-Case Expectation, Spectral Rates, and Strong Converse -/

private lemma totalProcTime_div_vSum_le_optSpan (S : ProbSchedulingProblem J M) {n : ℕ}
    (js : Fin n → J) :
    (S.totalProcTime js : ℝ) / S.vSum ≤ S.optSpan js := by
  rw [S.optSpan_def js, S.vSum_def, S.totalProcTime_def js, Nat.cast_sum]
  exact Scheduling.sum_div_sum_le_optimalUniformMakespan (fun i ↦ S.speed_pos i)
    (fun k : Fin n ↦ (S.procTime (js k) : ℝ))

private lemma optSpan_le_totalProcTime_div_vSum_add (S : ProbSchedulingProblem J M) {n : ℕ}
    (js : Fin n → J) :
    S.optSpan js ≤ (S.totalProcTime js : ℝ) / S.vSum + (S.tMax : ℝ) / S.vMin := by
  rw [S.optSpan_def js, S.vSum_def, S.totalProcTime_def js, Nat.cast_sum]
  exact Scheduling.optimalUniformMakespan_le_sum_div_sum_add (fun i ↦ S.speed_pos i)
    S.vMin_pos (fun i ↦ S.vMin_le i) (Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
    (fun k ↦ Nat.cast_le.mpr (S.le_tMax (js k)))

private lemma stationary_expectation_div_vSum_bounds (S : ProbSchedulingProblem J M)
    (π : Measure J) [IsProbabilityMeasure π] :
    (S.tMin : ℝ) / S.vSum ≤ (∫ j, (S.procTime j : ℝ) ∂π) / S.vSum ∧
      (∫ j, (S.procTime j : ℝ) ∂π) / S.vSum ≤ (S.tMax : ℝ) / S.vSum := by
  have hmin : (S.tMin : ℝ) ≤ ∫ j, (S.procTime j : ℝ) ∂π := by
    calc (S.tMin : ℝ) = ∫ _, (S.tMin : ℝ) ∂π := by simp
      _ ≤ ∫ j, (S.procTime j : ℝ) ∂π :=
          integral_mono (integrable_const _) (integrable_of_fintype π _)
            (fun j ↦ Nat.cast_le.mpr (S.tMin_le j))
  have hmax : ∫ j, (S.procTime j : ℝ) ∂π ≤ (S.tMax : ℝ) := by
    calc ∫ j, (S.procTime j : ℝ) ∂π ≤ ∫ _, (S.tMax : ℝ) ∂π :=
          integral_mono (integrable_of_fintype π _) (integrable_const _)
            (fun j ↦ Nat.cast_le.mpr (S.le_tMax j))
      _ = (S.tMax : ℝ) := by simp
  exact ⟨div_le_div_of_nonneg_right hmin S.vSum_pos.le,
    div_le_div_of_nonneg_right hmax S.vSum_pos.le⟩

private lemma tendsto_integral_normTotalProcTime_of_tendsto_prob (S : ProbSchedulingProblem J M)
    {c : ℝ} (hc0 : 0 ≤ c) (hc_max : c ≤ (S.tMax : ℝ) / S.vSum)
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ js, S.normTotalProcTime js ∂(S.dist n)) atTop (𝓝 c) := by
  set M_bd : ℝ := (S.tMax : ℝ) / S.vSum
  have hM_nn : 0 ≤ M_bd := div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlim := Metric.tendsto_atTop.mp (hprob (ε / 2) hε2)
    ((ε / 2) / (M_bd + 1)) (by positivity)
  obtain ⟨N, hN⟩ := hlim
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  let A : Set (Fin n → J) := {js : Fin n → J | ε / 2 < |S.normTotalProcTime js - c|}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const (measurable_of_countable _)
  have hint_norm : Integrable (fun js : Fin n → J ↦ S.normTotalProcTime js) (S.dist n) :=
    integrable_of_fintype (S.dist n) _
  have hint_const : Integrable (fun _ : Fin n → J ↦ c) (S.dist n) := integrable_const c
  have hint_ind : Integrable (A.indicator (fun _ : Fin n → J ↦ M_bd)) (S.dist n) :=
    (integrable_const M_bd).indicator hA_meas
  have hpt (js : Fin n → J) :
      |S.normTotalProcTime js - c| ≤ ε / 2 + A.indicator (fun _ ↦ M_bd) js := by
    by_cases hjs : js ∈ A
    · rw [indicator_of_mem hjs]
      have h0 := S.normTotalProcTime_nonneg js
      have h1 := S.normTotalProcTime_le_tMax_div_vSum hn1 js
      have habs : |S.normTotalProcTime js - c| ≤ M_bd := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    · rw [indicator_of_notMem hjs, add_zero]
      simp only [A, mem_ofPred_eq, not_lt] at hjs
      exact hjs
  have hdiff : ∫ js, S.normTotalProcTime js ∂(S.dist n) - c =
      ∫ js, (S.normTotalProcTime js - c) ∂(S.dist n) := by
    rw [integral_sub hint_norm hint_const, integral_const, probReal_univ, one_smul]
  have habs_int : |∫ js, S.normTotalProcTime js ∂(S.dist n) - c| ≤
      ε / 2 + M_bd * (S.dist n).real A := by
    rw [hdiff]
    calc |∫ js, (S.normTotalProcTime js - c) ∂(S.dist n)|
        ≤ ∫ js, |S.normTotalProcTime js - c| ∂(S.dist n) := abs_integral_le_integral_abs
      _ ≤ ∫ js, (ε / 2 + A.indicator (fun _ ↦ M_bd) js) ∂(S.dist n) :=
          integral_mono (hint_norm.sub hint_const).abs ((integrable_const (ε / 2)).add hint_ind)
            hpt
      _ = ε / 2 + M_bd * (S.dist n).real A := by
          rw [integral_add (integrable_const (ε / 2)) hint_ind, integral_const, probReal_univ,
            one_smul, integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm]
  have hA_lt : (S.dist n).real A < (ε / 2) / (M_bd + 1) := by
    have hd := hN n hnN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
  have hprod_lt : M_bd * (S.dist n).real A < ε / 2 := by
    have hle : M_bd * (S.dist n).real A ≤ (M_bd + 1) * (S.dist n).real A :=
      mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
    have hlt : (M_bd + 1) * (S.dist n).real A < ε / 2 := by
      have hpos : 0 < M_bd + 1 := by positivity
      exact (lt_div_iff₀' hpos).mp hA_lt
    exact hle.trans_lt hlt
  rw [Real.dist_eq]
  linarith

private lemma tendsto_inv_mul_integral_optSpan_of_tendsto_prob (S : ProbSchedulingProblem J M)
    {c : ℝ} (hc0 : 0 ≤ c) (hc_max : c ≤ (S.tMax : ℝ) / S.vSum)
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n)) atTop (𝓝 c) := by
  have hnorm_lim := S.tendsto_integral_normTotalProcTime_of_tendsto_prob hc0 hc_max hprob
  have herr_lim : Tendsto (fun n : ℕ ↦
      (∫ js, S.normTotalProcTime js ∂(S.dist n)) + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin))
      atTop (𝓝 c) := by
    simpa only [Function.comp_def, add_zero, zero_mul] using
      hnorm_lim.add
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hnorm_lim herr_lim ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_fintype (S.dist n) _)
      ((integrable_of_fintype (S.dist n) _).const_mul _) fun js ↦ ?_
    have h := S.totalProcTime_div_vSum_le_optSpan js
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn_pos.le)
    have hid : (n : ℝ)⁻¹ * ((S.totalProcTime js : ℝ) / S.vSum) = S.normTotalProcTime js := by
      rw [S.normTotalProcTime_def, div_eq_inv_mul, div_eq_inv_mul, mul_inv]
      ring
    rwa [hid] at hmul
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hadd : (∫ js, S.normTotalProcTime js ∂(S.dist n)) +
        (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) =
        ∫ js, (S.normTotalProcTime js + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin)) ∂(S.dist n) := by
      rw [integral_add (integrable_of_fintype (S.dist n) _) (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [hadd, ← integral_const_mul]
    refine integral_mono ((integrable_of_fintype (S.dist n) _).const_mul _)
      ((integrable_of_fintype (S.dist n) _).add (integrable_const _)) fun js ↦ ?_
    have h := S.optSpan_le_totalProcTime_div_vSum_add js
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn_pos.le)
    have hid : (n : ℝ)⁻¹ * ((S.totalProcTime js : ℝ) / S.vSum) = S.normTotalProcTime js := by
      rw [S.normTotalProcTime_def, div_eq_inv_mul, div_eq_inv_mul, mul_inv]
      ring
    rw [mul_add, hid] at hmul
    exact hmul

private lemma upperSpecRate_eq_of_tendsto_prob (S : ProbSchedulingProblem J M) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|}) atTop (𝓝 0)) :
    S.upperSpecRate = c := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine S.upperSpecRate_le_of_tendsto (by linarith) ?_
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun js hjs ↦ ?_)
      (hprob ε hε)
    simp only [mem_ofPred_eq] at hjs ⊢
    exact (by linarith : ε < S.normTotalProcTime js - c).trans_le (le_abs_self _)
  · by_contra! hlt
    set ε : ℝ := (c - S.upperSpecRate) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hgt : S.upperSpecRate < c - 2 * ε := by dsimp only [ε]; linarith
    have h1 := S.tendsto_prob_normTotalProcTime_gt_of_gt_upperSpecRate hgt
    have h2 := hprob ε hε
    have hsum : Tendsto (fun n : ℕ ↦
        (S.dist n).real {js : Fin n → J | c - 2 * ε < S.normTotalProcTime js} +
          (S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|})
        atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    have hge1 : ∀ n : ℕ, (1 : ℝ) ≤
        (S.dist n).real {js : Fin n → J | c - 2 * ε < S.normTotalProcTime js} +
          (S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|} := by
      intro n
      have huniv : (univ : Set (Fin n → J)) ⊆
          {js : Fin n → J | c - 2 * ε < S.normTotalProcTime js} ∪
            {js : Fin n → J | ε < |S.normTotalProcTime js - c|} := by
        intro js _
        rcases lt_or_ge (c - 2 * ε) (S.normTotalProcTime js) with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          simp only [mem_ofPred_eq]
          have hsub : c - S.normTotalProcTime js ≤ |S.normTotalProcTime js - c| :=
            (le_abs_self _).trans_eq (abs_sub_comm _ _)
          exact (by linarith : ε < c - S.normTotalProcTime js).trans_le hsub
      calc (1 : ℝ) = (S.dist n).real univ := probReal_univ.symm
        _ ≤ (S.dist n).real ({js | c - 2 * ε < S.normTotalProcTime js} ∪
              {js | ε < |S.normTotalProcTime js - c|}) := measureReal_mono huniv
        _ ≤ (S.dist n).real {js | c - 2 * ε < S.normTotalProcTime js} +
              (S.dist n).real {js | ε < |S.normTotalProcTime js - c|} :=
            measureReal_union_le _ _
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall hge1)
    linarith

private lemma lowerSpecRate_eq_of_tendsto_prob (S : ProbSchedulingProblem J M) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|}) atTop (𝓝 0)) :
    S.lowerSpecRate = c := by
  have hup : S.upperSpecRate = c := S.upperSpecRate_eq_of_tendsto_prob hc0 hprob
  refine le_antisymm (S.lowerSpecRate_le_upperSpecRate.trans_eq hup) ?_
  by_contra! hlt
  have hlow0 : 0 ≤ S.lowerSpecRate := S.lowerSpecRate_nonneg
  set β : ℝ := (S.lowerSpecRate + c) / 2
  have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
  have hβc : 0 < c - β := by dsimp only [β]; linarith
  have htend : Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J | S.normTotalProcTime js < β}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun js hjs ↦ ?_)
      (hprob (c - β) hβc)
    simp only [mem_ofPred_eq] at hjs ⊢
    have hsub : c - S.normTotalProcTime js ≤ |S.normTotalProcTime js - c| :=
      (le_abs_self _).trans_eq (abs_sub_comm _ _)
    exact (by linarith : c - β < c - S.normTotalProcTime js).trans_le hsub
  have hle := S.le_lowerSpecRate_of_tendsto hβ0 htend
  dsimp only [β] at hle
  linarith

private lemma optRate_eq_of_tendsto_prob (S : ProbSchedulingProblem J M) {c : ℝ}
    (hc_min : (S.tMin : ℝ) / S.vSum ≤ c)
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|}) atTop (𝓝 0)) :
    S.optRate = c := by
  have hc0 : 0 ≤ c :=
    (div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le).trans hc_min
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨j₀, hj₀⟩ := S.exists_procTime_eq_tMin
    let discard : (n : ℕ) → Set (Fin n → J) := fun n ↦
      {js : Fin n → J | c + ε < S.normTotalProcTime js}
    have hnot_mem (n : ℕ) : (fun _ : Fin n ↦ j₀) ∉ discard n := by
      simp only [discard, mem_ofPred_eq, not_lt]
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [S.normTotalProcTime_def, Nat.cast_zero, zero_mul, div_zero]
        linarith
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [S.normTotalProcTime_def, S.totalProcTime_const, hj₀, Nat.cast_mul,
          mul_div_mul_left _ _ hn_pos.ne']
        linarith
    have hne (n : ℕ) : discard n ≠ univ := fun hemp ↦ by
      have hm : (fun _ : Fin n ↦ j₀) ∈ (univ : Set (Fin n → J)) := mem_univ _
      rw [← hemp] at hm
      exact hnot_mem n hm
    have hdisc_tend : Tendsto (fun n ↦ (S.dist n).real (discard n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun js hjs ↦ ?_)
        (hprob ε hε)
      simp only [discard, mem_ofPred_eq] at hjs ⊢
      exact (by linarith : ε < S.normTotalProcTime js - c).trans_le (le_abs_self _)
    have hcost_bound : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * S.cost (S.optScheduler n) (discard n) ≤
          c + ε + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hcost_le : S.cost (S.optScheduler n) (discard n) ≤
          (n : ℝ) * (c + ε) + (S.tMax : ℝ) / S.vMin := by
        refine (S.cost_le_iff (S.optScheduler n) ⟨fun _ ↦ j₀, hnot_mem n⟩ _).mpr fun js hjs ↦ ?_
        rw [S.span_optScheduler n js]
        simp only [discard, mem_ofPred_eq, not_lt] at hjs
        have htot : (S.totalProcTime js : ℝ) / S.vSum ≤ (n : ℝ) * (c + ε) := by
          rw [S.normTotalProcTime_def, div_le_iff₀ (mul_pos hn_pos S.vSum_pos)] at hjs
          rw [div_le_iff₀ S.vSum_pos]
          linarith
        linarith [S.optSpan_le_totalProcTime_div_vSum_add js]
      calc (n : ℝ)⁻¹ * S.cost (S.optScheduler n) (discard n)
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (c + ε) + (S.tMax : ℝ) / S.vMin) :=
            mul_le_mul_of_nonneg_left hcost_le (inv_nonneg.mpr hn_pos.le)
        _ = c + ε + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin) := by
            rw [mul_add, inv_mul_cancel_left₀ hn_pos.ne']
    have hlimsup_le : Filter.limsup (fun n : ℕ ↦
        (n : ℝ)⁻¹ * S.cost (S.optScheduler n) (discard n)) atTop ≤ c + ε := by
      have hlim_rhs : Tendsto (fun n : ℕ ↦ c + ε + (n : ℝ)⁻¹ * ((S.tMax : ℝ) / S.vMin))
          atTop (𝓝 (c + ε)) := by
        simpa only [Function.comp_def, add_zero, zero_mul] using
          tendsto_const_nhds.add
            ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const _)
      exact (limsup_le_limsup hcost_bound
        (S.isCoboundedUnder_inv_mul_cost _ _) hlim_rhs.isBoundedUnder_le).trans_eq
        hlim_rhs.limsup_eq
    exact S.optRate_le_of_isAchievableRate ⟨by linarith, S.optScheduler, discard, hne,
      hdisc_tend, hlimsup_le⟩
  · refine le_csInf S.nonempty_isAchievableRate ?_
    rintro R hR
    by_contra! hRc
    set ε : ℝ := (c - R) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨_, φ, discard, hne, hdisc_tend, hev⟩ :=
      (S.isAchievableRate_iff_eventually R).mp hR
    have h1 : ∀ᶠ n : ℕ in atTop, Dist.dist ((S.dist n).real (discard n)) 0 < 1 / 2 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hdisc_tend (1 / 2 : ℝ) (by norm_num))
    have h2 : ∀ᶠ n : ℕ in atTop,
        Dist.dist ((S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|}) 0 < 1 / 2 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp (hprob ε hε) (1 / 2 : ℝ) (by norm_num))
    obtain ⟨n, hn1, hn_disc, hn_prob, hn_cost⟩ :=
      ((eventually_ge_atTop 1).and (h1.and (h2.and (hev ε hε)))).exists
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_disc hn_prob
    have hsub : {js : Fin n → J | |S.normTotalProcTime js - c| ≤ ε} ⊆ discard n := by
      intro js hjs
      by_contra hnot
      simp only [mem_ofPred_eq, abs_le] at hjs
      have hspan_le : S.span (φ n) js ≤ (n : ℝ) * (R + ε) := by
        have h := mul_le_mul_of_nonneg_left hn_cost hn_pos.le
        rw [mul_inv_cancel_left₀ hn_pos.ne'] at h
        exact (S.span_le_cost (φ n) hnot).trans h
      have hspan_ge : (n : ℝ) * (c - ε) ≤ S.span (φ n) js := by
        have htot : (n : ℝ) * (c - ε) ≤ (S.totalProcTime js : ℝ) / S.vSum := by
          rw [S.normTotalProcTime_def] at hjs
          have h1 : (c - ε) * ((n : ℝ) * S.vSum) ≤ (S.totalProcTime js : ℝ) :=
            (le_div_iff₀ (mul_pos hn_pos S.vSum_pos)).mp (by linarith [hjs.1])
          exact (le_div_iff₀ S.vSum_pos).mpr (by linarith)
        exact (htot.trans (S.totalProcTime_div_vSum_le_optSpan js)).trans
          (S.optSpan_le_span (φ n) js)
      have hlt_mul : (n : ℝ) * (R + ε) < (n : ℝ) * (c - ε) := by
        apply mul_lt_mul_of_pos_left _ hn_pos
        dsimp only [ε]; linarith
      linarith
    have huniv : (univ : Set (Fin n → J)) ⊆
        {js : Fin n → J | |S.normTotalProcTime js - c| ≤ ε} ∪
          {js : Fin n → J | ε < |S.normTotalProcTime js - c|} := by
      intro js _
      rcases le_or_gt |S.normTotalProcTime js - c| ε with h | h
      · exact Or.inl h
      · exact Or.inr h
    have h1_le : (1 : ℝ) ≤ (S.dist n).real (discard n) +
        (S.dist n).real {js : Fin n → J | ε < |S.normTotalProcTime js - c|} := by
      calc (1 : ℝ) = (S.dist n).real univ := probReal_univ.symm
        _ ≤ (S.dist n).real ({js | |S.normTotalProcTime js - c| ≤ ε} ∪
              {js | ε < |S.normTotalProcTime js - c|}) := measureReal_mono huniv
        _ ≤ (S.dist n).real {js | |S.normTotalProcTime js - c| ≤ ε} +
              (S.dist n).real {js | ε < |S.normTotalProcTime js - c|} :=
            measureReal_union_le _ _
        _ ≤ (S.dist n).real (discard n) +
              (S.dist n).real {js | ε < |S.normTotalProcTime js - c|} :=
            add_le_add_left (measureReal_mono (μ := S.dist n) hsub) _
    linarith

/-- **Average-case asymptotic makespan for Markovian scheduling problems**: when `S` has Markovian
job distributions with initial probability measure `ν` and unichain transition kernel `κ`, the
normalized expected optimal makespan `(n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n)` converges to
`(∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum`. -/
theorem tendsto_inv_mul_integral_optSpan_of_markov_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hκ : κ.IsUnichain) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n))
      atTop (𝓝 ((∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum)) := by
  have hstat_prob : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  obtain ⟨hmin, hmax⟩ := S.stationary_expectation_div_vSum_bounds hκ.stationary
  have hc0 : 0 ≤ (∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum :=
    (div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le).trans hmin
  exact S.tendsto_inv_mul_integral_optSpan_of_tendsto_prob hc0 hmax
    (fun _ hε ↦ S.tendsto_prob_normTotalProcTime_sub_stationary_zero hMarkov hκ hε)

/-- **Upper spectral rate for Markovian scheduling problems**: when `S` has Markovian job
distributions with initial probability measure `ν` and unichain transition kernel `κ`, the upper
spectral rate `S.upperSpecRate` equals `(∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum`. -/
theorem upperSpecRate_of_markov_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hκ : κ.IsUnichain) :
    S.upperSpecRate = (∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum := by
  have hstat_prob : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  obtain ⟨hmin, _⟩ := S.stationary_expectation_div_vSum_bounds hκ.stationary
  have hc0 : 0 ≤ (∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum :=
    (div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le).trans hmin
  exact S.upperSpecRate_eq_of_tendsto_prob hc0
    (fun _ hε ↦ S.tendsto_prob_normTotalProcTime_sub_stationary_zero hMarkov hκ hε)

/-- **Optimal achievable rate for Markovian scheduling problems**: when `S` has Markovian job
distributions with initial probability measure `ν` and unichain transition kernel `κ`, the optimal
achievable rate `S.optRate` equals `(∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum`. -/
theorem optRate_of_markov_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hκ : κ.IsUnichain) :
    S.optRate = (∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum := by
  have hstat_prob : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  obtain ⟨hmin, _⟩ := S.stationary_expectation_div_vSum_bounds hκ.stationary
  exact S.optRate_eq_of_tendsto_prob hmin
    (fun _ hε ↦ S.tendsto_prob_normTotalProcTime_sub_stationary_zero hMarkov hκ hε)

/-- **Lower spectral rate for Markovian scheduling problems**: when `S` has Markovian job
distributions with initial probability measure `ν` and unichain transition kernel `κ`, the lower
spectral rate `S.lowerSpecRate` equals `(∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum`. -/
theorem lowerSpecRate_of_markov_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hκ : κ.IsUnichain) :
    S.lowerSpecRate = (∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum := by
  have hstat_prob : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  obtain ⟨hmin, _⟩ := S.stationary_expectation_div_vSum_bounds hκ.stationary
  have hc0 : 0 ≤ (∫ j, (S.procTime j : ℝ) ∂hκ.stationary) / S.vSum :=
    (div_nonneg (Nat.cast_nonneg _) S.vSum_pos.le).trans hmin
  exact S.lowerSpecRate_eq_of_tendsto_prob hc0
    (fun _ hε ↦ S.tendsto_prob_normTotalProcTime_sub_stationary_zero hMarkov hκ hε)

/-- **Strong converse condition for Markovian scheduling problems**: when `S` has Markovian job
distributions with initial probability measure `ν` and unichain transition kernel `κ`, the lower
and upper spectral rates coincide: `S.lowerSpecRate = S.upperSpecRate`. -/
theorem lowerSpecRate_eq_upperSpecRate_of_markov_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hκ : κ.IsUnichain) :
    S.lowerSpecRate = S.upperSpecRate :=
  (S.lowerSpecRate_of_markov_unichain hMarkov hκ).trans
    (S.upperSpecRate_of_markov_unichain hMarkov hκ).symm

/-! #### Unique-Stationary-Distribution and Irreducible Specializations -/

omit [Fintype J] [Nonempty J] in
/-- Identification of the chosen unique stationary probability measure with `IsUnichain.stationary`
on a finite state space. -/
theorem stationary_eq_of_existsUnique_invariant [Finite J] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hπ : ∃! π : Measure J, IsProbabilityMeasure π ∧ κ.Invariant π) :
    hπ.choose =
      ((ProbabilityTheory.Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mpr
        hπ).stationary := by
  let hκ :=
    (ProbabilityTheory.Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mpr hπ
  have hprob : IsProbabilityMeasure hπ.choose := hπ.choose_spec.1.1
  exact hκ.eq_stationary hπ.choose_spec.1.2

/-- Average-case asymptotic makespan for Markovian scheduling problems stated in terms of
existence and uniqueness of the invariant probability measure. -/
theorem tendsto_inv_mul_integral_optSpan_of_markov_existsUnique_stationary
    (S : ProbSchedulingProblem J M) {ν : Measure J} [IsProbabilityMeasure ν]
    {κ : ProbabilityTheory.Kernel J J} [ProbabilityTheory.IsMarkovKernel κ]
    (hMarkov : S.IsMarkovDist ν κ)
    (hπ : ∃! π : Measure J, IsProbabilityMeasure π ∧ κ.Invariant π) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n))
      atTop (𝓝 ((∫ j, (S.procTime j : ℝ) ∂hπ.choose) / S.vSum)) := by
  rw [stationary_eq_of_existsUnique_invariant hπ]
  exact S.tendsto_inv_mul_integral_optSpan_of_markov_unichain hMarkov
    ((ProbabilityTheory.Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mpr hπ)

/-- Upper spectral rate for Markovian scheduling problems stated in terms of existence and
uniqueness of the invariant probability measure. -/
theorem upperSpecRate_of_markov_existsUnique_stationary (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hπ : ∃! π : Measure J, IsProbabilityMeasure π ∧ κ.Invariant π) :
    S.upperSpecRate = (∫ j, (S.procTime j : ℝ) ∂hπ.choose) / S.vSum := by
  rw [stationary_eq_of_existsUnique_invariant hπ]
  exact S.upperSpecRate_of_markov_unichain hMarkov
    ((ProbabilityTheory.Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mpr hπ)

/-- Optimal achievable rate for Markovian scheduling problems stated in terms of existence and
uniqueness of the invariant probability measure. -/
theorem optRate_of_markov_existsUnique_stationary (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hπ : ∃! π : Measure J, IsProbabilityMeasure π ∧ κ.Invariant π) :
    S.optRate = (∫ j, (S.procTime j : ℝ) ∂hπ.choose) / S.vSum := by
  rw [stationary_eq_of_existsUnique_invariant hπ]
  exact S.optRate_of_markov_unichain hMarkov
    ((ProbabilityTheory.Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mpr hπ)

/-- Lower spectral rate for Markovian scheduling problems stated in terms of existence and
uniqueness of the invariant probability measure. -/
theorem lowerSpecRate_of_markov_existsUnique_stationary (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] (hMarkov : S.IsMarkovDist ν κ)
    (hπ : ∃! π : Measure J, IsProbabilityMeasure π ∧ κ.Invariant π) :
    S.lowerSpecRate = (∫ j, (S.procTime j : ℝ) ∂hπ.choose) / S.vSum := by
  rw [stationary_eq_of_existsUnique_invariant hπ]
  exact S.lowerSpecRate_of_markov_unichain hMarkov
    ((ProbabilityTheory.Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mpr hπ)

/-- Strong converse condition for Markovian scheduling problems stated in terms of existence and
uniqueness of the invariant probability measure. -/
theorem lowerSpecRate_eq_upperSpecRate_of_markov_existsUnique_stationary
    (S : ProbSchedulingProblem J M) {ν : Measure J} [IsProbabilityMeasure ν]
    {κ : ProbabilityTheory.Kernel J J} [ProbabilityTheory.IsMarkovKernel κ]
    (hMarkov : S.IsMarkovDist ν κ)
    (hπ : ∃! π : Measure J, IsProbabilityMeasure π ∧ κ.Invariant π) :
    S.lowerSpecRate = S.upperSpecRate :=
  S.lowerSpecRate_eq_upperSpecRate_of_markov_unichain hMarkov
    ((ProbabilityTheory.Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mpr hπ)

/-- Average-case asymptotic makespan for Markovian scheduling problems with an irreducible finite
Markov transition kernel. -/
theorem tendsto_inv_mul_integral_optSpan_of_markov_irreducible (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.Kernel.IsIrreducible Measure.count κ]
    (hMarkov : S.IsMarkovDist ν κ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n))
      atTop (𝓝 ((∫ j, (S.procTime j : ℝ)
        ∂(ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ).stationary) / S.vSum)) :=
  S.tendsto_inv_mul_integral_optSpan_of_markov_unichain hMarkov
    (ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ)

/-- Upper spectral rate for Markovian scheduling problems with an irreducible finite Markov
transition kernel. -/
theorem upperSpecRate_of_markov_irreducible (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.Kernel.IsIrreducible Measure.count κ]
    (hMarkov : S.IsMarkovDist ν κ) :
    S.upperSpecRate =
      (∫ j, (S.procTime j : ℝ)
        ∂(ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ).stationary) / S.vSum :=
  S.upperSpecRate_of_markov_unichain hMarkov
    (ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ)

/-- Optimal achievable rate for Markovian scheduling problems with an irreducible finite Markov
transition kernel. -/
theorem optRate_of_markov_irreducible (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.Kernel.IsIrreducible Measure.count κ]
    (hMarkov : S.IsMarkovDist ν κ) :
    S.optRate =
      (∫ j, (S.procTime j : ℝ)
        ∂(ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ).stationary) / S.vSum :=
  S.optRate_of_markov_unichain hMarkov
    (ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ)

/-- Lower spectral rate for Markovian scheduling problems with an irreducible finite Markov
transition kernel. -/
theorem lowerSpecRate_of_markov_irreducible (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.Kernel.IsIrreducible Measure.count κ]
    (hMarkov : S.IsMarkovDist ν κ) :
    S.lowerSpecRate =
      (∫ j, (S.procTime j : ℝ)
        ∂(ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ).stationary) / S.vSum :=
  S.lowerSpecRate_of_markov_unichain hMarkov
    (ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ)

/-- Strong converse condition for Markovian scheduling problems with an irreducible finite Markov
transition kernel. -/
theorem lowerSpecRate_eq_upperSpecRate_of_markov_irreducible (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {κ : ProbabilityTheory.Kernel J J}
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.Kernel.IsIrreducible Measure.count κ]
    (hMarkov : S.IsMarkovDist ν κ) :
    S.lowerSpecRate = S.upperSpecRate :=
  S.lowerSpecRate_eq_upperSpecRate_of_markov_unichain hMarkov
    (ProbabilityTheory.Kernel.isUnichain_of_isIrreducible κ)

/-! #### Matrix Unichain Bridge -/

section MatrixBridge

variable [DecidableEq J]

omit [Nonempty J] in
/-- For a unichain row-stochastic matrix `P`, integrating `f : J → ℝ` against the stationary
measure of its induced Markov kernel equals `∑ j : J, hP.stationary j * f j`. -/
theorem integral_stationary_toKernel_eq_sum {P : Matrix J J ℝ} (hP : P.IsUnichain) (f : J → ℝ) :
    (∫ j, f j ∂((Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
      hP.isStochasticMatrix).mp hP).stationary) = ∑ j : J, hP.stationary j * f j := by
  let hκ :=
    (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP
  have hstat_prob : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  rw [integral_fintype (integrable_of_fintype hκ.stationary f)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, hP.stationary_eq_toKernel_stationary j]

/-- Average-case asymptotic makespan for a Markovian scheduling problem driven by a unichain
row-stochastic matrix `P`. -/
theorem tendsto_inv_mul_integral_optSpan_of_markov_matrix_unichain
    (S : ProbSchedulingProblem J M) {ν : Measure J} [IsProbabilityMeasure ν]
    {P : Matrix J J ℝ} (hP : P.IsUnichain)
    (hMarkov : S.IsMarkovDist ν
      (Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, S.optSpan js ∂(S.dist n))
      atTop (𝓝 ((∑ j : J, hP.stationary j * (S.procTime j : ℝ)) / S.vSum)) := by
  have hlim := S.tendsto_inv_mul_integral_optSpan_of_markov_unichain hMarkov
    ((Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP)
  rwa [integral_stationary_toKernel_eq_sum hP] at hlim

/-- Upper spectral rate for a Markovian scheduling problem driven by a unichain row-stochastic
matrix `P`. -/
theorem upperSpecRate_of_markov_matrix_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {P : Matrix J J ℝ} (hP : P.IsUnichain)
    (hMarkov : S.IsMarkovDist ν
      (Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix))) :
    S.upperSpecRate = (∑ j : J, hP.stationary j * (S.procTime j : ℝ)) / S.vSum := by
  have h := S.upperSpecRate_of_markov_unichain hMarkov
    ((Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP)
  rwa [integral_stationary_toKernel_eq_sum hP] at h

/-- Optimal achievable rate for a Markovian scheduling problem driven by a unichain row-stochastic
matrix `P`. -/
theorem optRate_of_markov_matrix_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {P : Matrix J J ℝ} (hP : P.IsUnichain)
    (hMarkov : S.IsMarkovDist ν
      (Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix))) :
    S.optRate = (∑ j : J, hP.stationary j * (S.procTime j : ℝ)) / S.vSum := by
  have h := S.optRate_of_markov_unichain hMarkov
    ((Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP)
  rwa [integral_stationary_toKernel_eq_sum hP] at h

/-- Lower spectral rate for a Markovian scheduling problem driven by a unichain row-stochastic
matrix `P`. -/
theorem lowerSpecRate_of_markov_matrix_unichain (S : ProbSchedulingProblem J M)
    {ν : Measure J} [IsProbabilityMeasure ν] {P : Matrix J J ℝ} (hP : P.IsUnichain)
    (hMarkov : S.IsMarkovDist ν
      (Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix))) :
    S.lowerSpecRate = (∑ j : J, hP.stationary j * (S.procTime j : ℝ)) / S.vSum := by
  have h := S.lowerSpecRate_of_markov_unichain hMarkov
    ((Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hP.isStochasticMatrix).mp hP)
  rwa [integral_stationary_toKernel_eq_sum hP] at h

end MatrixBridge

end ProbSchedulingProblem

export ProbSchedulingProblem (
  IsMarkovDist isMarkovDist_def isMarkovDist_iff_singleton
  ofMarkov ofMarkov_procTime ofMarkov_speed ofMarkov_dist_zero ofMarkov_dist_succ
  isMarkovDist_ofMarkov
  ae_tendsto_average_procTime_markovChainLaw
  tendsto_prob_normTotalProcTime_sub_stationary_zero
  tendsto_inv_mul_integral_optSpan_of_markov_unichain
  upperSpecRate_of_markov_unichain
  optRate_of_markov_unichain
  lowerSpecRate_of_markov_unichain
  lowerSpecRate_eq_upperSpecRate_of_markov_unichain
  stationary_eq_of_existsUnique_invariant
  tendsto_inv_mul_integral_optSpan_of_markov_existsUnique_stationary
  upperSpecRate_of_markov_existsUnique_stationary
  optRate_of_markov_existsUnique_stationary
  lowerSpecRate_of_markov_existsUnique_stationary
  lowerSpecRate_eq_upperSpecRate_of_markov_existsUnique_stationary
  tendsto_inv_mul_integral_optSpan_of_markov_irreducible
  upperSpecRate_of_markov_irreducible
  optRate_of_markov_irreducible
  lowerSpecRate_of_markov_irreducible
  lowerSpecRate_eq_upperSpecRate_of_markov_irreducible
  integral_stationary_toKernel_eq_sum
  tendsto_inv_mul_integral_optSpan_of_markov_matrix_unichain
  upperSpecRate_of_markov_matrix_unichain
  optRate_of_markov_matrix_unichain
  lowerSpecRate_of_markov_matrix_unichain
)

end Core

/-! ### 4. Active Non-Vacuity Witness -/

section BenchmarkWitness

/-- Positive two-state Markov transition matrix on `Fin 2` with rows `(2/3, 1/3)` and `(1/2, 1/2)`.
-/
noncomputable def exampleMarkovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (2 / 3 : ℝ) else 1 / 3) else 1 / 2

lemma exampleMarkovMatrix_def :
    exampleMarkovMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (2 / 3 : ℝ) else 1 / 3) else 1 / 2 :=
  rfl

@[simp, grind =] lemma exampleMarkovMatrix_apply (i j : Fin 2) :
    exampleMarkovMatrix i j = if i = 0 then (if j = 0 then (2 / 3 : ℝ) else 1 / 3) else 1 / 2 :=
  rfl

/-- `exampleMarkovMatrix` is row-stochastic. -/
theorem isStochasticMatrix_exampleMarkovMatrix :
    ProbabilityTheory.IsStochasticMatrix exampleMarkovMatrix := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- `exampleMarkovMatrix` is unichain on `Fin 2`. -/
theorem isUnichain_exampleMarkovMatrix : exampleMarkovMatrix.IsUnichain := by
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos isStochasticMatrix_exampleMarkovMatrix]
  refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
  fin_cases x <;> norm_num

/-- The unique stationary distribution of `exampleMarkovMatrix` is `(3/5, 2/5)`. -/
theorem stationary_exampleMarkovMatrix :
    isUnichain_exampleMarkovMatrix.stationary =
      fun j : Fin 2 ↦ if j = 0 then (3 / 5 : ℝ) else (2 / 5 : ℝ) := by
  symm
  refine isUnichain_exampleMarkovMatrix.eq_stationary ?_ ?_
  · rw [ProbabilityTheory.isProbDist_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  · ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Markov transition kernel on `Fin 2` induced by `exampleMarkovMatrix`. -/
noncomputable def exampleMarkovKernel : ProbabilityTheory.Kernel (Fin 2) (Fin 2) :=
  Matrix.rowStochastic.toKernel
    (ProbabilityTheory.IsStochasticMatrix.toRowStochastic isStochasticMatrix_exampleMarkovMatrix)

lemma exampleMarkovKernel_def :
    exampleMarkovKernel =
      Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic
          isStochasticMatrix_exampleMarkovMatrix) :=
  rfl

/-- `exampleMarkovKernel` is a Markov kernel on `Fin 2`. -/
instance instIsMarkovKernelExampleMarkovKernel :
    ProbabilityTheory.IsMarkovKernel exampleMarkovKernel := by
  rw [exampleMarkovKernel_def]
  infer_instance

/-- `exampleMarkovKernel` is a unichain Markov kernel on `Fin 2`. -/
theorem isUnichain_exampleMarkovKernel : exampleMarkovKernel.IsUnichain :=
  (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
    isStochasticMatrix_exampleMarkovMatrix).mp isUnichain_exampleMarkovMatrix

/-- Concrete two-state Markovian scheduling problem on `Fin 2` jobs with processing times `![2, 7]`,
`Fin 2` heterogeneous machines with speeds `![1, 2]`, deterministic initial state `0`, and
transition kernel `exampleMarkovKernel`. -/
noncomputable def exampleMarkovSchedulingProblem : ProbSchedulingProblem (Fin 2) (Fin 2) :=
  ProbSchedulingProblem.ofMarkov ![2, 7] ![1, 2]
    (by intro i; fin_cases i <;> norm_num) (Measure.dirac (0 : Fin 2)) exampleMarkovKernel

/-- `exampleMarkovSchedulingProblem` has Markovian job distributions with initial law
`Measure.dirac 0` and transition kernel `exampleMarkovKernel`. -/
theorem isMarkovDist_exampleMarkovSchedulingProblem :
    exampleMarkovSchedulingProblem.IsMarkovDist (Measure.dirac (0 : Fin 2)) exampleMarkovKernel :=
  ProbSchedulingProblem.isMarkovDist_ofMarkov _ _ _ _ _

private lemma exampleMarkovSchedulingProblem_rate_eval :
    (∑ j : Fin 2, isUnichain_exampleMarkovMatrix.stationary j *
      (exampleMarkovSchedulingProblem.procTime j : ℝ)) /
      exampleMarkovSchedulingProblem.vSum = 4 / 3 := by
  have hv : exampleMarkovSchedulingProblem.vSum = 3 := by
    rw [ProbSchedulingProblem.vSum_def, exampleMarkovSchedulingProblem,
      ProbSchedulingProblem.ofMarkov_speed, Fin.sum_univ_two]
    norm_num
  have hproc : exampleMarkovSchedulingProblem.procTime = ![2, 7] :=
    ProbSchedulingProblem.ofMarkov_procTime _ _ _ _ _
  rw [hv, hproc, stationary_exampleMarkovMatrix, Fin.sum_univ_two]
  norm_num

/-- The upper spectral rate of `exampleMarkovSchedulingProblem` equals `4 / 3`. -/
theorem exampleMarkovSchedulingProblem_upperSpecRate :
    exampleMarkovSchedulingProblem.upperSpecRate = 4 / 3 := by
  rw [exampleMarkovSchedulingProblem.upperSpecRate_of_markov_matrix_unichain
    isUnichain_exampleMarkovMatrix isMarkovDist_exampleMarkovSchedulingProblem,
    exampleMarkovSchedulingProblem_rate_eval]

/-- The lower spectral rate of `exampleMarkovSchedulingProblem` equals `4 / 3`. -/
theorem exampleMarkovSchedulingProblem_lowerSpecRate :
    exampleMarkovSchedulingProblem.lowerSpecRate = 4 / 3 := by
  rw [exampleMarkovSchedulingProblem.lowerSpecRate_of_markov_matrix_unichain
    isUnichain_exampleMarkovMatrix isMarkovDist_exampleMarkovSchedulingProblem,
    exampleMarkovSchedulingProblem_rate_eval]

/-- The optimal achievable rate of `exampleMarkovSchedulingProblem` equals `4 / 3`. -/
theorem exampleMarkovSchedulingProblem_optRate :
    exampleMarkovSchedulingProblem.optRate = 4 / 3 := by
  rw [exampleMarkovSchedulingProblem.optRate_of_markov_matrix_unichain
    isUnichain_exampleMarkovMatrix isMarkovDist_exampleMarkovSchedulingProblem,
    exampleMarkovSchedulingProblem_rate_eval]

/-- The normalized expected optimal makespan of `exampleMarkovSchedulingProblem` converges to
`4 / 3`. -/
theorem exampleMarkovSchedulingProblem_tendsto_expectation :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ js, exampleMarkovSchedulingProblem.optSpan js
      ∂(exampleMarkovSchedulingProblem.dist n)) atTop (𝓝 (4 / 3)) := by
  have h :=
    exampleMarkovSchedulingProblem.tendsto_inv_mul_integral_optSpan_of_markov_matrix_unichain
      isUnichain_exampleMarkovMatrix isMarkovDist_exampleMarkovSchedulingProblem
  rwa [exampleMarkovSchedulingProblem_rate_eval] at h

end BenchmarkWitness

end Papers.arxiv_2401_15677

end
