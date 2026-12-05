module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FosterDrift
public import Papers.arxiv_2403_11443.MarkovChainTransition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.FactorialMoments
import TauCeti.Probability.Distributions.Poisson.StochasticOrder
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Upper Restricted Chain (`D/M/1`) and `M/D/1` Queueing Kernels & Stochastic Domination

This module formalizes the upper restricted Markov chain `(Y^T_σ)` and the departure-time kernels
and `n`-step stochastic domination of the standard (`𝒬`) and modified partial-initial-job (`𝒬'`)
`M/D/1` queues in Section 2.2.2 and Appendix `\ref{queue_appendix}` of Banerjee, Erera, and
Toriello (`arXiv:2403.11443`):

- **Upper restricted chain and `D/M/1` queue**: `upperRestrictedKernel` (`q^+_{i,j}`), its exact
  identification with the arrival-time DTMC `dm1ArrivalKernel`
  (`upperRestrictedKernel_eq_dm1ArrivalKernel`), unique stationary distribution `dm1StationaryDist`
  (`π⁺`), and finite stationary first moment `summable_mul_dm1StationaryDist`
  (`∑_{i=1}^∞ i π⁺_i < ∞`).
- **Standard and partial initial-job `M/D/1` departure-time chains**: `md1DepartureKernel` (`𝒬`,
  `\eqref{Q_dtmc}`), `partialMD1ZeroMeasure`, and `partialMD1DepartureKernel` (`𝒬'`,
  `\eqref{Q'_dtmc}`).
- **Strict Poisson PMF monotonicity and `n`-step stochastic domination**:
  `poissonMeasure_real_lt_of_lt` (`\eqref{partial_dv}`), `integral_mul_poissonMeasure_real_lt`,
  and `pow_partialMD1DepartureKernel_Ici_le` (`((𝒬' ^ n) 0) [k, ∞) ≤ ((𝒬 ^ n) 0) [k, ∞)`).

## Main declarations

- `Papers.«arxiv-2403.11443».upperRestrictedKernel`,
  `Papers.«arxiv-2403.11443».dm1ArrivalKernel`,
  `Papers.«arxiv-2403.11443».upperRestrictedKernel_eq_dm1ArrivalKernel`,
  `Papers.«arxiv-2403.11443».existsUnique_dm1StationaryDist`,
  `Papers.«arxiv-2403.11443».dm1StationaryDist`,
  `Papers.«arxiv-2403.11443».summable_mul_dm1StationaryDist`.
- `Papers.«arxiv-2403.11443».md1DepartureKernel`,
  `Papers.«arxiv-2403.11443».partialMD1ZeroMeasure`,
  `Papers.«arxiv-2403.11443».partialMD1DepartureKernel`,
  `Papers.«arxiv-2403.11443».poissonMeasure_real_lt_of_lt`,
  `Papers.«arxiv-2403.11443».integral_mul_poissonMeasure_real_lt`,
  `Papers.«arxiv-2403.11443».pow_partialMD1DepartureKernel_Ici_le`.

## Source correspondence

- `_main.tex`:
  - Section 2.2.2 & Appendix `\ref{queue_appendix}` (`\eqref{Q_dtmc}`, `\eqref{Q'_dtmc}`):
    `upperRestrictedKernel`, `dm1ArrivalKernel`, `md1DepartureKernel`,
    `partialMD1DepartureKernel`, `summable_mul_dm1StationaryDist`,
    `pow_partialMD1DepartureKernel_Ici_le`.
  - Appendix `\ref{proof:unif_floor_bound}` eq. `\eqref{partial_dv}`:
    `poissonMeasure_real_lt_of_lt`.

## Formalization notes

None directly proved in this file; see `Papers/arxiv-2403.11443/Errata.lean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Poisson Moment Helpers and Pushforward Expectation Identity -/

private theorem hasSum_poisson_one (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k}) 1 := by
  refine (hasSum_one_poissonMeasure r).congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton]

private theorem hasSum_poisson_id (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k} * (k : ℝ)) (r : ℝ) := by
  have h := hasSum_descFactorial_poissonMeasure r 1
  simp only [pow_one, Nat.descFactorial_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton]

private theorem hasSum_poisson_sq (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k} * (k : ℝ) ^ 2) ((r : ℝ) + (r : ℝ) ^ 2) := by
  have h := (hasSum_descFactorial_poissonMeasure r 1).add (hasSum_descFactorial_poissonMeasure r 2)
  simp only [pow_one, Nat.descFactorial_one] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [poissonMeasure_real_singleton]
  have hk2 : (k : ℝ) + (k.descFactorial 2 : ℝ) = (k : ℝ) ^ 2 := by
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      have hsub1 : m + 1 - 1 = m := by omega
      rw [hsub1]
      push_cast
      ring
  calc
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * (k : ℝ) ^ 2
      = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) *
          ((k : ℝ) + (k.descFactorial 2 : ℝ)) := by rw [← hk2]
    _ = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * (k : ℝ) +
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * (k.descFactorial 2 : ℝ) := by ring

private theorem summable_and_tsum_map_poissonMeasure {S : Type*} [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (r : ℝ≥0) (f : ℕ → S) {V : S → ℝ}
    (hV : ∀ j, 0 ≤ V j) {S_val : ℝ}
    (hsum : HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k} * V (f k)) S_val) :
    Summable (fun j : S ↦ ((poissonMeasure r).map f).real {j} * V j) ∧
      ∑' j : S, ((poissonMeasure r).map f).real {j} * V j = S_val := by
  let ν : Measure S := (poissonMeasure r).map f
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have henn : (∑' j : S, ENNReal.ofReal (ν.real {j} * V j)) = ENNReal.ofReal S_val := by
    have h1 : (∑' j : S, ENNReal.ofReal (ν.real {j} * V j)) =
        ∫⁻ j : S, ENNReal.ofReal (V j) ∂ν := by
      rw [lintegral_countable']
      refine tsum_congr fun j ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ν {j}), mul_comm]
    rw [h1]
    dsimp only [ν]
    rw [MeasureTheory.lintegral_map (f := fun j : S ↦ ENNReal.ofReal (V j))
      (ENNReal.measurable_ofReal.comp Measurable.of_discrete)
      Measurable.of_discrete, lintegral_countable']
    have h2 : (∑' k : ℕ, ENNReal.ofReal (V (f k)) * poissonMeasure r {k}) =
        ∑' k : ℕ, ENNReal.ofReal ((poissonMeasure r).real {k} * V (f k)) := by
      refine tsum_congr fun k ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
    rw [h2, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg measureReal_nonneg (hV (f k))) hsum.summable, hsum.tsum_eq]
  have hne : (∑' j : S, ENNReal.ofReal (ν.real {j} * V j)) ≠ ∞ := by
    rw [henn]
    exact ENNReal.ofReal_ne_top
  have hsumm : Summable (fun j : S ↦ ν.real {j} * V j) :=
    (ENNReal.summable_toReal hne).congr fun j ↦
      ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (hV j))
  have hS_nn : 0 ≤ S_val := hsum.nonneg fun k ↦ mul_nonneg measureReal_nonneg (hV (f k))
  have heq_ofReal : ENNReal.ofReal (∑' j : S, ν.real {j} * V j) = ENNReal.ofReal S_val := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg measureReal_nonneg (hV j)) hsumm]
    exact henn
  exact ⟨hsumm, (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun j ↦ mul_nonneg measureReal_nonneg (hV j)) hS_nn).mp heq_ofReal⟩

private theorem tsum_apply_singleton_eq_one_nat (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (∑' y : ℕ, ν {y}) = 1 := by
  have ht := Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, measure_univ] at ht
  exact ht

private theorem summable_real_singleton_nat (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Summable (fun y : ℕ ↦ ν.real {y}) :=
  ENNReal.summable_toReal (by rw [tsum_apply_singleton_eq_one_nat]; exact ENNReal.one_ne_top)

private theorem tsum_real_singleton_eq_one_nat (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (∑' y : ℕ, ν.real {y}) = 1 := by
  have ht := tsum_apply_singleton_eq_one_nat ν
  have hsr := summable_real_singleton_nat ν
  refine ENNReal.ofReal_eq_one.mp ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsr]
  exact (tsum_congr fun y ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]).trans ht

/-! ### 2. Upper Restricted Chain `(Y^T_σ)` and `D/M/1` Queue -/

/-- Upper restricted chain `(Y^T_σ)` on `ℕ`, obtained by pushing forward one-step transitions of
`relChainKernel lam₁ lam₂` from `i : ℕ` along `Int.toNat` (collapsing all excursions below the
`1`-line into the next return state `0`). -/
noncomputable def upperRestrictedKernel (lam₁ lam₂ : ℝ≥0) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun i : ℕ ↦ (relChainKernel lam₁ lam₂ (i : ℤ)).map Int.toNat

/-- Evaluation of `upperRestrictedKernel` at state `i : ℕ`. -/
@[simp]
theorem upperRestrictedKernel_apply (lam₁ lam₂ : ℝ≥0) (i : ℕ) :
    upperRestrictedKernel lam₁ lam₂ i = (relChainKernel lam₁ lam₂ (i : ℤ)).map Int.toNat := rfl

instance instIsMarkovKernelUpperRestrictedKernel (lam₁ lam₂ : ℝ≥0) :
    IsMarkovKernel (upperRestrictedKernel lam₁ lam₂) := by
  refine ⟨fun i ↦ ?_⟩
  rw [upperRestrictedKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Arrival-time discrete-time Markov chain of a `D/M/1` queue with arrival rate `1` and service
rate `μ`: from state `i : ℕ`, `N ~ Poisson(μ)` potential service completions occur during a unit
inter-arrival period, leaving `(i + 1 - N) ∨ 0 = i + 1 - N` customers just before the next
arrival. -/
noncomputable def dm1ArrivalKernel (μ : ℝ≥0) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun i : ℕ ↦ (poissonMeasure μ).map (fun k : ℕ ↦ i + 1 - k)

/-- Evaluation of `dm1ArrivalKernel` at state `i : ℕ`. -/
@[simp]
theorem dm1ArrivalKernel_apply (μ : ℝ≥0) (i : ℕ) :
    dm1ArrivalKernel μ i = (poissonMeasure μ).map (fun k : ℕ ↦ i + 1 - k) := rfl

instance instIsMarkovKernelDm1ArrivalKernel (μ : ℝ≥0) :
    IsMarkovKernel (dm1ArrivalKernel μ) := by
  refine ⟨fun i ↦ ?_⟩
  rw [dm1ArrivalKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Exact positive-target transition probabilities of `dm1ArrivalKernel μ`: for `j ≥ 1`,
`(dm1ArrivalKernel μ i).real {j}` equals `(poissonMeasure μ).real {i + 1 - j}` if `j ≤ i + 1`
and `0` otherwise. -/
theorem dm1ArrivalKernel_apply_singleton_pos (μ : ℝ≥0) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (dm1ArrivalKernel μ i).real {j} =
      if j ≤ i + 1 then (poissonMeasure μ).real {i + 1 - j} else 0 := by
  rw [dm1ArrivalKernel_apply, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton j)]
  by_cases hle : j ≤ i + 1
  · rw [ite_eq_left hle, ← measureReal_def]
    congr 1
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  · rw [ite_eq_right hle]
    have hempty : (fun k : ℕ ↦ i + 1 - k) ⁻¹' {j} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- Exact zero-target return probability of `dm1ArrivalKernel μ`:
`(dm1ArrivalKernel μ i).real {0} = (poissonMeasure μ).real (Set.Ici (i + 1))`. -/
theorem dm1ArrivalKernel_apply_singleton_zero (μ : ℝ≥0) (i : ℕ) :
    (dm1ArrivalKernel μ i).real {0} = (poissonMeasure μ).real (Set.Ici (i + 1)) := by
  rw [dm1ArrivalKernel_apply, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0), ← measureReal_def]
  congr 1
  ext k
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici]
  omega

/-- The upper restricted chain `(Y^T_σ)` has the exact same transition kernel as the arrival-time
DTMC of a `D/M/1` queue with service rate `lam₁ + lam₂`. -/
theorem upperRestrictedKernel_eq_dm1ArrivalKernel (lam₁ lam₂ : ℝ≥0) :
    upperRestrictedKernel lam₁ lam₂ = dm1ArrivalKernel (lam₁ + lam₂) := by
  ext i s hs
  refine congrArg (fun m : Measure ℕ ↦ m s) (Measure.ext_of_singleton (fun j ↦ ?_))
  have hpos_eq : ∀ m : ℕ, 1 ≤ m →
      upperRestrictedKernel lam₁ lam₂ i {m} = dm1ArrivalKernel (lam₁ + lam₂) i {m} := by
    intro m hm
    rw [upperRestrictedKernel_apply,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton m)]
    have hpre : Int.toNat ⁻¹' {m} = {(m : ℤ)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    rw [hpre]
    have hreal1 : (relChainKernel lam₁ lam₂ (i : ℤ)).real {(m : ℤ)} =
        (dm1ArrivalKernel (lam₁ + lam₂) i).real {m} := by
      rw [relChainKernel_apply_singleton_nonneg_pos lam₁ lam₂ (Int.natCast_nonneg i) (by omega),
        dm1ArrivalKernel_apply_singleton_pos (lam₁ + lam₂) i hm]
      have hiff : (m : ℤ) ≤ (i : ℤ) + 1 ↔ m ≤ i + 1 := by omega
      by_cases hm_le : m ≤ i + 1
      · rw [ite_eq_left (hiff.mpr hm_le), ite_eq_left hm_le]
        congr 2
        omega
      · rw [ite_eq_right (hiff.not.mpr hm_le), ite_eq_right hm_le]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal1
  rcases eq_or_ne j 0 with rfl | hj0
  · have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
      rw [Set.disjoint_singleton_left, Set.mem_Ici]
      omega
    have hunion : ({0} : Set ℕ) ∪ Set.Ici 1 = Set.univ := by
      ext m
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici, Set.mem_univ, iff_true]
      omega
    have hsum1 : upperRestrictedKernel lam₁ lam₂ i {0} +
        upperRestrictedKernel lam₁ lam₂ i (Set.Ici 1) = 1 := by
      rw [← measure_union hdisj measurableSet_Ici, hunion, measure_univ]
    have hsum2 : dm1ArrivalKernel (lam₁ + lam₂) i {0} +
        dm1ArrivalKernel (lam₁ + lam₂) i (Set.Ici 1) = 1 := by
      rw [← measure_union hdisj measurableSet_Ici, hunion, measure_univ]
    have hIci_eq : upperRestrictedKernel lam₁ lam₂ i (Set.Ici 1) =
        dm1ArrivalKernel (lam₁ + lam₂) i (Set.Ici 1) := by
      rw [← Measure.tsum_indicator_apply_singleton _ _ measurableSet_Ici,
        ← Measure.tsum_indicator_apply_singleton _ _ measurableSet_Ici]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : 1 ≤ m
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hm),
          Set.indicator_of_mem (Set.mem_Ici.mpr hm), hpos_eq m hm]
      · rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr hm),
          Set.indicator_of_notMem (Set.mem_Ici.not.mpr hm)]
    have hne : dm1ArrivalKernel (lam₁ + lam₂) i (Set.Ici 1) ≠ ∞ := measure_ne_top _ _
    rw [hIci_eq] at hsum1
    rw [add_comm] at hsum1 hsum2
    exact (ENNReal.add_right_inj hne).mp (hsum1.trans hsum2.symm)
  · exact hpos_eq j (Nat.pos_of_ne_zero hj0)

private theorem isIrreducible_dm1ArrivalKernel {μ : ℝ≥0} (hμ : 0 < μ) :
    (dm1ArrivalKernel μ).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hpos_real (x y : ℕ) (hxy : 0 < (dm1ArrivalKernel μ x).real {y}) :
      0 < dm1ArrivalKernel μ x {y} := by
    rw [measureReal_def, ENNReal.toReal_pos_iff] at hxy
    exact hxy.1
  have hup (i : ℕ) : (dm1ArrivalKernel μ).Reaches i (i + 1) := by
    refine Kernel.reaches_of_pos (hpos_real i (i + 1) ?_)
    rw [dm1ArrivalKernel_apply_singleton_pos μ i (by omega), ite_eq_left le_rfl, Nat.sub_self,
      poissonMeasure_real_singleton]
    have hμR : (0 : ℝ) < μ := hμ
    positivity
  have hdown (i : ℕ) : (dm1ArrivalKernel μ).Reaches (i + 1) i := by
    refine Kernel.reaches_of_pos (hpos_real (i + 1) i ?_)
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [dm1ArrivalKernel_apply_singleton_zero]
      have h2 : (poissonMeasure μ).real {2} ≤ (poissonMeasure μ).real (Set.Ici (0 + 1 + 1)) :=
        measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))
      rw [poissonMeasure_real_singleton] at h2
      have hμR : (0 : ℝ) < μ := hμ
      have hpos2 : 0 < Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ 2 / ((2 : ℕ)! : ℝ) := by positivity
      exact lt_of_lt_of_le hpos2 h2
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      rw [dm1ArrivalKernel_apply_singleton_pos μ (i + 1) hi1,
        ite_eq_left (by omega : i ≤ i + 1 + 1),
        show i + 1 + 1 - i = 2 by omega, poissonMeasure_real_singleton]
      have hμR : (0 : ℝ) < μ := hμ
      positivity
  intro a b
  rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Kernel.Reaches.refl a
    | succ k _ ih => exact ih.trans (hup k)
  · induction a, hba using Nat.le_induction with
    | base => exact Kernel.Reaches.refl b
    | succ k _ ih => exact (hdown k).trans ih

private theorem dm1ArrivalKernel_quad_drift (μ : ℝ≥0) (i : ℕ) :
    Summable (fun j : ℕ ↦ (dm1ArrivalKernel μ i).real {j} * (j : ℝ) ^ 2) ∧
      2 * ((μ : ℝ) - 1) * (i : ℝ) +
        ∑' j : ℕ, (dm1ArrivalKernel μ i).real {j} * (j : ℝ) ^ 2 ≤
          (i : ℝ) ^ 2 + (1 + (μ : ℝ) ^ 2) := by
  let a : ℝ := (i : ℝ) + 1
  have hsum_poly : HasSum (fun k : ℕ ↦ (poissonMeasure μ).real {k} * (a - (k : ℝ)) ^ 2)
      (a ^ 2 - 2 * a * (μ : ℝ) + (μ : ℝ) + (μ : ℝ) ^ 2) := by
    have h0 := (hasSum_poisson_one μ).mul_left (a ^ 2)
    have h1 := (hasSum_poisson_id μ).mul_left (2 * a)
    have h2 := hasSum_poisson_sq μ
    have hcomb := (h0.sub h1).add h2
    have hfun : (fun k : ℕ ↦ (poissonMeasure μ).real {k} * (a - (k : ℝ)) ^ 2) =
        fun k : ℕ ↦ a ^ 2 * (poissonMeasure μ).real {k} -
          2 * a * ((poissonMeasure μ).real {k} * (k : ℝ)) +
          (poissonMeasure μ).real {k} * (k : ℝ) ^ 2 := by
      ext k
      ring
    rw [hfun]
    simpa only [mul_one, add_assoc] using hcomb
  have hle_dom : ∀ k : ℕ, ((i + 1 - k : ℕ) : ℝ) ^ 2 ≤ (a - (k : ℝ)) ^ 2 := fun k ↦ by
    rcases le_or_gt k (i + 1) with hk | hk
    · have hsub : ((i + 1 - k : ℕ) : ℝ) = a - (k : ℝ) := by
        rw [Nat.cast_sub hk]
        push_cast [a]
        ring
      rw [hsub]
    · have hzero : i + 1 - k = 0 := Nat.sub_eq_zero_of_le hk.le
      rw [hzero, Nat.cast_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  have hsumm_le : Summable (fun k : ℕ ↦
      (poissonMeasure μ).real {k} * ((i + 1 - k : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hle_dom k) measureReal_nonneg)
      hsum_poly.summable
  obtain ⟨hsumm_a, htsum_a⟩ := summable_and_tsum_map_poissonMeasure μ
    (fun k : ℕ ↦ i + 1 - k) (V := fun j : ℕ ↦ ((j : ℝ)) ^ 2)
    (fun j ↦ sq_nonneg (j : ℝ)) hsumm_le.hasSum
  refine ⟨hsumm_a, ?_⟩
  have htsum_le : (∑' k : ℕ, (poissonMeasure μ).real {k} * ((i + 1 - k : ℕ) : ℝ) ^ 2) ≤
      a ^ 2 - 2 * a * (μ : ℝ) + (μ : ℝ) + (μ : ℝ) ^ 2 := by
    rw [← hsum_poly.tsum_eq]
    exact Summable.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (hle_dom k) measureReal_nonneg)
      hsumm_le hsum_poly.summable
  rw [dm1ArrivalKernel_apply, htsum_a]
  have halg : a ^ 2 - 2 * a * (μ : ℝ) + (μ : ℝ) + (μ : ℝ) ^ 2 =
      (i : ℝ) ^ 2 - 2 * ((μ : ℝ) - 1) * (i : ℝ) + (1 - (μ : ℝ) + (μ : ℝ) ^ 2) := by
    dsimp [a]
    ring
  have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := μ.coe_nonneg
  linarith

/-- Existence and uniqueness of the stationary distribution `π⁺` of `dm1ArrivalKernel μ`
(equivalently `upperRestrictedKernel lam₁ lam₂`) whenever `1 < (μ : ℝ)`. -/
theorem existsUnique_dm1StationaryDist {μ : ℝ≥0} (hμ : 1 < (μ : ℝ)) :
    ∃! π : Measure ℕ, IsProbabilityMeasure π ∧ (dm1ArrivalKernel μ).Invariant π := by
  have hμpos : 0 < μ := NNReal.coe_pos.mp (zero_lt_one.trans hμ)
  have : (dm1ArrivalKernel μ).IsIrreducible Measure.count := isIrreducible_dm1ArrivalKernel hμpos
  have hdrift_pos : 0 < 2 * ((μ : ℝ) - 1) := by linarith
  let M : ℕ := ⌈(2 + (μ : ℝ) ^ 2) / (2 * ((μ : ℝ) - 1))⌉₊
  let A : Set ℕ := Set.Iic M
  refine Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real
    (dm1ArrivalKernel μ) A (Set.finite_Iic M) ⟨0, Set.mem_Iic.mpr (Nat.zero_le M)⟩
    1 zero_lt_one (fun i : ℕ ↦ (i : ℝ) ^ 2) (fun i ↦ sq_nonneg _)
    (fun i hiA ↦ ?_) (fun i _ ↦ (dm1ArrivalKernel_quad_drift μ i).1)
  have hi_gt : M < i := not_le.mp (by simpa [A] using hiA)
  have hi_ge : (M : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi_gt
  have hM_ge : (2 + (μ : ℝ) ^ 2) / (2 * ((μ : ℝ) - 1)) ≤ (M : ℝ) := Nat.le_ceil _
  have hmul_ge : 2 + (μ : ℝ) ^ 2 ≤ 2 * ((μ : ℝ) - 1) * (M : ℝ) :=
    (div_le_iff₀' hdrift_pos).mp hM_ge
  obtain ⟨hsumm, hle⟩ := dm1ArrivalKernel_quad_drift μ i
  refine ⟨hsumm, ?_⟩
  have h2 : 2 * ((μ : ℝ) - 1) * (M : ℝ) ≤ 2 * ((μ : ℝ) - 1) * (i : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hdrift_pos.le
  linarith

/-- Unique stationary distribution `π⁺` on `ℕ` of the `D/M/1` arrival-time DTMC
`dm1ArrivalKernel μ` (and upper restricted chain `upperRestrictedKernel lam₁ lam₂`). -/
noncomputable def dm1StationaryDist (μ : ℝ≥0) : Measure ℕ :=
  if h : 1 < (μ : ℝ) then (existsUnique_dm1StationaryDist h).exists.choose else Measure.dirac 0

/-- Definitional unfolding of `dm1StationaryDist`. -/
theorem dm1StationaryDist_def (μ : ℝ≥0) :
    dm1StationaryDist μ =
      if h : 1 < (μ : ℝ) then (existsUnique_dm1StationaryDist h).exists.choose
      else Measure.dirac 0 := rfl

instance instIsProbabilityMeasureDm1StationaryDist (μ : ℝ≥0) :
    IsProbabilityMeasure (dm1StationaryDist μ) := by
  rw [dm1StationaryDist_def]
  split_ifs with h
  · exact (existsUnique_dm1StationaryDist h).exists.choose_spec.1
  · exact Measure.dirac.isProbabilityMeasure

theorem dm1StationaryDist_invariant {μ : ℝ≥0} (hμ : 1 < (μ : ℝ)) :
    (dm1ArrivalKernel μ).Invariant (dm1StationaryDist μ) := by
  rw [dm1StationaryDist_def, dite_eq_left hμ]
  exact (existsUnique_dm1StationaryDist hμ).exists.choose_spec.2

/-- Finiteness of the stationary first moment `∑_{i=1}^∞ i π⁺_i < ∞` for the `D/M/1` arrival-time
chain `dm1ArrivalKernel μ` (and upper restricted chain `upperRestrictedKernel lam₁ lam₂`) whenever
`1 < (μ : ℝ)`. -/
theorem summable_mul_dm1StationaryDist {μ : ℝ≥0} (hμ : 1 < (μ : ℝ)) :
    Summable (fun i : ℕ ↦ (dm1StationaryDist μ).real {i} * (i : ℝ)) := by
  have hinv := dm1StationaryDist_invariant hμ
  have hsumm_real : Summable (fun i : ℕ ↦ (dm1StationaryDist μ).real {i}) :=
    summable_real_singleton_nat (dm1StationaryDist μ)
  have hc_summ : Summable (fun i : ℕ ↦ (dm1StationaryDist μ).real {i} * (1 + (μ : ℝ) ^ 2)) :=
    hsumm_real.mul_right (1 + (μ : ℝ) ^ 2)
  have hres := Kernel.tsum_mul_le_of_foster_invariant (dm1ArrivalKernel μ) hinv
    (f := fun i : ℕ ↦ 2 * ((μ : ℝ) - 1) * (i : ℝ))
    (c := fun _ : ℕ ↦ 1 + (μ : ℝ) ^ 2)
    (V := fun i : ℕ ↦ (i : ℝ) ^ 2)
    (fun i ↦ mul_nonneg (by linarith) (Nat.cast_nonneg i))
    (fun _ ↦ by positivity)
    (fun i ↦ sq_nonneg _)
    (fun i ↦ (dm1ArrivalKernel_quad_drift μ i).1)
    (fun i ↦ (dm1ArrivalKernel_quad_drift μ i).2)
    hc_summ
  have hdrift_pos : 0 < 2 * ((μ : ℝ) - 1) := by linarith
  have hmul := hres.1.mul_right ((2 * ((μ : ℝ) - 1))⁻¹)
  refine hmul.congr fun i ↦ ?_
  field_simp [hdrift_pos.ne']

/-! ### 3. `M/D/1` and Partial-Job `M/D/1` Departure-Time Chains -/

/-- Departure-time DTMC `𝒬` (`\eqref{Q_dtmc}`) of a standard `M/D/1` queue with job arrival rate
`lam₁` and unit service rate: from `0`, transitions to `N ~ Poisson(lam₁)`; from `i ≥ 1`,
transitions to `(i - 1) + N`. -/
noncomputable def md1DepartureKernel (lam₁ : ℝ≥0) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun i : ℕ ↦ (poissonMeasure lam₁).map (fun k : ℕ ↦ (i - 1) + k)

/-- Evaluation of `md1DepartureKernel` at state `i : ℕ`. -/
@[simp]
theorem md1DepartureKernel_apply (lam₁ : ℝ≥0) (i : ℕ) :
    md1DepartureKernel lam₁ i = (poissonMeasure lam₁).map (fun k : ℕ ↦ (i - 1) + k) := rfl

instance instIsMarkovKernelMd1DepartureKernel (lam₁ : ℝ≥0) :
    IsMarkovKernel (md1DepartureKernel lam₁) := by
  refine ⟨fun i ↦ ?_⟩
  rw [md1DepartureKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Exact transition probabilities of `md1DepartureKernel lam₁` (`\eqref{Q_dtmc}`):
- from `i = 0`, transitions to `j` with probability `(poissonMeasure lam₁).real {j}`;
- from `i = m + 1`, transitions to `j` with probability `(poissonMeasure lam₁).real {j - m}` if
  `m ≤ j` and `0` otherwise. -/
theorem md1DepartureKernel_apply_singleton (lam₁ : ℝ≥0) (i j : ℕ) :
    (md1DepartureKernel lam₁ i).real {j} =
      if i - 1 ≤ j then (poissonMeasure lam₁).real {j - (i - 1)} else 0 := by
  rw [md1DepartureKernel_apply, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton j)]
  by_cases hle : i - 1 ≤ j
  · rw [ite_eq_left hle, ← measureReal_def]
    congr 1
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  · rw [ite_eq_right hle]
    have hempty : (fun k : ℕ ↦ (i - 1) + k) ⁻¹' {j} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hempty, measure_empty, ENNReal.toReal_zero]

/-- Initial partial-job distribution `∫_0^1 g(u) Po(u * lam₁) du` on `ℕ` for `𝒬'` when `g` is a
probability density on `(0, 1]`, falling back to `poissonMeasure lam₁` outside that regime so the
measure is unconditionally a probability measure. -/
noncomputable def partialMD1ZeroMeasure (lam₁ : ℝ≥0) (g : ℝ → ℝ) : Measure ℕ := by
  classical
  exact if (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) ∧ IntegrableOn g (Set.Ioc 0 1) ∧
      (∫ u in (0 : ℝ)..1, g u = 1) then
    Measure.sum fun k : ℕ ↦
      ENNReal.ofReal (∫ u in (0 : ℝ)..1,
        g u * (poissonMeasure (u.toNNReal * lam₁)).real {k}) • Measure.dirac k
  else poissonMeasure lam₁

private theorem hasSum_integral_mul_poisson_singleton' {g : ℝ → ℝ} (lam₁ : ℝ≥0)
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1)) :
    HasSum (fun k : ℕ ↦ ∫ u in (0 : ℝ)..1,
      g u * (poissonMeasure (u.toNNReal * lam₁)).real {k}) (∫ u in (0 : ℝ)..1, g u) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun k u ↦ g u * (poissonMeasure (u.toNNReal * lam₁)).real {k}
  have hmeas_rate : Measurable (fun u : ℝ ↦ u.toNNReal * lam₁) :=
    continuous_real_toNNReal.measurable.mul measurable_const
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) μ := by
    have hpois : Measurable (fun u : ℝ ↦ (poissonMeasure (u.toNNReal * lam₁)).real {k}) := by
      simp_rw [poissonMeasure_real_singleton]
      exact ((NNReal.continuous_coe.measurable.comp hmeas_rate).neg.exp.mul
        ((NNReal.continuous_coe.measurable.comp hmeas_rate).pow_const k)).div_const _
    exact hg_int.1.mul hpois.aestronglyMeasurable
  have hae_mem : ∀ᵐ u ∂μ, u ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hF_nonneg (k : ℕ) : ∀ᵐ u ∂μ, 0 ≤ F k u := by
    filter_upwards [hae_mem] with u hu
    exact mul_nonneg (hg0 u hu) measureReal_nonneg
  have h_bound (k : ℕ) : ∀ᵐ u ∂μ, ‖F k u‖ ≤ F k u := by
    filter_upwards [hF_nonneg k] with u hu
    rw [Real.norm_of_nonneg hu]
  have h_lim : ∀ᵐ u ∂μ, HasSum (fun k ↦ F k u) (g u) := by
    filter_upwards [hae_mem] with u _
    simpa [F, mul_one] using (hasSum_poisson_one (u.toNNReal * lam₁)).mul_left (g u)
  have bound_summable : ∀ᵐ u ∂μ, Summable (fun k ↦ F k u) := by
    filter_upwards [h_lim] with u hu
    exact hu.summable
  have h_int_bound : Integrable (fun u ↦ ∑' k, F k u) μ :=
    hg_int.congr_fun_ae (h_lim.mono fun u hu ↦ hu.tsum_eq.symm)
  have hsum := hasSum_integral_of_dominated_convergence F hF_meas h_bound bound_summable
    h_int_bound h_lim
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hsum

private theorem integral_mul_poisson_nonneg {g : ℝ → ℝ} (lam₁ : ℝ≥0)
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (k : ℕ) :
    0 ≤ ∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {k} := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_nonneg (hg0 u hu) measureReal_nonneg

instance instIsProbabilityMeasurePartialMD1ZeroMeasure (lam₁ : ℝ≥0) (g : ℝ → ℝ) :
    IsProbabilityMeasure (partialMD1ZeroMeasure lam₁ g) := by
  classical
  dsimp only [partialMD1ZeroMeasure]
  split_ifs with hg
  · refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    have hsum := hasSum_integral_mul_poisson_singleton' lam₁ hg.1 hg.2.1
    rw [hg.2.2] at hsum
    have hnonneg : ∀ k : ℕ, 0 ≤ ∫ u in (0 : ℝ)..1,
        g u * (poissonMeasure (u.toNNReal * lam₁)).real {k} :=
      fun k ↦ integral_mul_poisson_nonneg lam₁ hg.1 k
    have h1 := ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable
    rw [hsum.tsum_eq, ENNReal.ofReal_one] at h1
    exact h1.symm
  · infer_instance

/-- Exact singleton mass of `partialMD1ZeroMeasure lam₁ g` when `g` is a valid probability density
on `(0, 1]`. -/
theorem partialMD1ZeroMeasure_real_singleton (lam₁ : ℝ≥0) {g : ℝ → ℝ}
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) (k : ℕ) :
    (partialMD1ZeroMeasure lam₁ g).real {k} =
      ∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {k} := by
  classical
  have hg : (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) ∧ IntegrableOn g (Set.Ioc 0 1) ∧
      (∫ u in (0 : ℝ)..1, g u = 1) := ⟨hg0, hg_int, hg1⟩
  rw [measureReal_def, partialMD1ZeroMeasure, ite_eq_left hg,
    Measure.sum_apply _ (measurableSet_singleton k)]
  have hts : (∑' m : ℕ,
      (ENNReal.ofReal (∫ u in (0 : ℝ)..1,
          g u * (poissonMeasure (u.toNNReal * lam₁)).real {m}) • Measure.dirac m) {k}) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..1,
        g u * (poissonMeasure (u.toNNReal * lam₁)).real {k}) := by
    rw [tsum_eq_single k]
    · simp [Measure.dirac_apply_of_mem (Set.mem_singleton k)]
    · intro m hm
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hm), mul_zero]
  rw [hts, ENNReal.toReal_ofReal (integral_mul_poisson_nonneg lam₁ hg0 k)]

/-- Departure-time DTMC `𝒬'` (`\eqref{Q'_dtmc}`) of the modified `M/D/1` queue where the first
arriving job after each idle period is a partial job of size distributed according to `g`. -/
noncomputable def partialMD1DepartureKernel (lam₁ : ℝ≥0) (g : ℝ → ℝ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun i : ℕ ↦
    if i = 0 then partialMD1ZeroMeasure lam₁ g else md1DepartureKernel lam₁ i

/-- Evaluation of `partialMD1DepartureKernel` at state `i : ℕ`. -/
@[simp]
theorem partialMD1DepartureKernel_apply (lam₁ : ℝ≥0) (g : ℝ → ℝ) (i : ℕ) :
    partialMD1DepartureKernel lam₁ g i =
      if i = 0 then partialMD1ZeroMeasure lam₁ g else md1DepartureKernel lam₁ i := rfl

instance instIsMarkovKernelPartialMD1DepartureKernel (lam₁ : ℝ≥0) (g : ℝ → ℝ) :
    IsMarkovKernel (partialMD1DepartureKernel lam₁ g) := by
  refine ⟨fun i ↦ ?_⟩
  rw [partialMD1DepartureKernel_apply]
  split_ifs
  · exact instIsProbabilityMeasurePartialMD1ZeroMeasure lam₁ g
  · exact (instIsMarkovKernelMd1DepartureKernel lam₁).isProbabilityMeasure i

/-- Equation `\eqref{partial_dv}`: for any `ℓ ≥ 1` and `0 ≤ x < y` with `(y : ℝ) ≤ 1`,
`(poissonMeasure x).real {ℓ} < (poissonMeasure y).real {ℓ}`. -/
theorem poissonMeasure_real_lt_of_lt {x y : ℝ≥0} (hxy : x < y) (hy : (y : ℝ) ≤ 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (poissonMeasure x).real {ℓ} < (poissonMeasure y).real {ℓ} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_le_of_lt x.coe_nonneg (NNReal.coe_lt_coe.mpr hxy)
  rcases eq_or_lt_of_le x.coe_nonneg with hx0 | hx0
  · rw [← hx0, zero_pow (by omega : ℓ ≠ 0), mul_zero, zero_div]
    positivity
  · let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ ℓ / (ℓ ! : ℝ)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f
        (Real.exp (-t) * t ^ (ℓ - 1) * ((ℓ : ℝ) - t) / (ℓ ! : ℝ)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_neg t).exp
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ ℓ) ((ℓ : ℝ) * t ^ (ℓ - 1)) t :=
        hasDerivAt_pow ℓ t
      convert (h1.mul h2).div_const (ℓ ! : ℝ) using 1
      have hpow : t ^ ℓ = t ^ (ℓ - 1) * t := by
        conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_add, pow_one]
      rw [hpow]
      ring
    have hmono : StrictMonoOn f (Set.Icc (x : ℝ) (y : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun t ht ↦ ?_
      · dsimp [f]
        fun_prop
      · rw [interior_Icc] at ht
        rw [(hf_deriv t).deriv]
        have ht0 : 0 < t := hx0.trans ht.1
        have htl : t < (ℓ : ℝ) := by
          have h1l : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
          linarith [ht.2]
        have hnum_pos : 0 < Real.exp (-t) * t ^ (ℓ - 1) * ((ℓ : ℝ) - t) :=
          mul_pos (mul_pos (Real.exp_pos _) (pow_pos ht0 _)) (sub_pos.mpr htl)
        exact div_pos hnum_pos (by positivity)
    exact hmono (Set.left_mem_Icc.mpr (NNReal.coe_le_coe.mpr hxy.le))
      (Set.right_mem_Icc.mpr (NNReal.coe_le_coe.mpr hxy.le)) (NNReal.coe_lt_coe.mpr hxy)

/-- Strict domination of the `0 → ℓ` transition probabilities (`ℓ ≥ 1`) of `𝒬'` over `𝒬`
(Appendix `\ref{queue_appendix}`):
`(∫ u in 0..1, g u * Po(u.toNNReal * lam₁).real {ℓ}) < Po(lam₁).real {ℓ}`
whenever `0 < lam₁`, `(lam₁ : ℝ) < 1`, and `g` is a nonnegative density on `(0, 1]` integrating
to `1`. -/
theorem integral_mul_poissonMeasure_real_lt {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    (hlam₁_lt : (lam₁ : ℝ) < 1) {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u)
    (hg_int : IntegrableOn g (Set.Ioc 0 1)) (hg1 : ∫ u in (0 : ℝ)..1, g u = 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {ℓ}) <
      (poissonMeasure lam₁).real {ℓ} := by
  let c : ℝ := (poissonMeasure lam₁).real {ℓ}
  let ψ : ℝ → ℝ := fun u ↦ g u * (c - (poissonMeasure (u.toNNReal * lam₁)).real {ℓ})
  have hmeas_rate : Measurable (fun u : ℝ ↦ u.toNNReal * lam₁) :=
    continuous_real_toNNReal.measurable.mul measurable_const
  have hpois_meas : Measurable (fun u : ℝ ↦ (poissonMeasure (u.toNNReal * lam₁)).real {ℓ}) := by
    simp_rw [poissonMeasure_real_singleton]
    exact ((NNReal.continuous_coe.measurable.comp hmeas_rate).neg.exp.mul
      ((NNReal.continuous_coe.measurable.comp hmeas_rate).pow_const ℓ)).div_const _
  have hpois_bdd : ∀ u : ℝ, ‖c - (poissonMeasure (u.toNNReal * lam₁)).real {ℓ}‖ ≤ 2 := fun u ↦ by
    rw [Real.norm_eq_abs]
    have hc1 : c ≤ 1 := by
      dsimp [c]
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hp1 : (poissonMeasure (u.toNNReal * lam₁)).real {ℓ} ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hnn_c : 0 ≤ c := measureReal_nonneg
    have hnn_p : 0 ≤ (poissonMeasure (u.toNNReal * lam₁)).real {ℓ} := measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have hψ_int : IntegrableOn ψ (Set.Ioc 0 1) := by
    have hm : AEStronglyMeasurable ψ (volume.restrict (Set.Ioc 0 1)) :=
      hg_int.1.mul (measurable_const.sub hpois_meas).aestronglyMeasurable
    refine Integrable.mono' (hg_int.const_mul 2) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 u hu), ← Real.norm_eq_abs, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hpois_bdd u) (hg0 u hu)
  have hprod_int : IntegrableOn
      (fun u ↦ g u * (poissonMeasure (u.toNNReal * lam₁)).real {ℓ}) (Set.Ioc 0 1) := by
    have hsub : (fun u ↦ g u * (poissonMeasure (u.toNNReal * lam₁)).real {ℓ}) =
        fun u ↦ g u * c - ψ u := by
      ext u
      dsimp [ψ]
      ring
    rw [hsub]
    exact (hg_int.mul_const c).sub hψ_int
  have hψ_nonneg : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 1)), 0 ≤ ψ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    refine mul_nonneg (hg0 u hu) (sub_nonneg.mpr ?_)
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp [c]
    · exact (poissonMeasure_real_lt_of_lt (by
        rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hu.1.le]
        nlinarith [show (0 : ℝ) < lam₁ from hlam₁]) hlam₁_lt.le hℓ).le
  have hψ_pos : 0 < ∫ u in (0 : ℝ)..1, ψ u := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    by_contra! hle0
    have heq0 : ∫ u in Set.Ioc (0 : ℝ) 1, ψ u = 0 :=
      le_antisymm hle0 (integral_nonneg_of_ae hψ_nonneg)
    have hae0 : ψ =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hψ_nonneg hψ_int).mp heq0
    have hg_ae0 : g =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 := by
      have hne1 : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 1)), u ≠ (1 : ℝ) := by
        rw [ae_iff]
        have hsub : {u : ℝ | ¬ u ≠ 1} ⊆ ({1} : Set ℝ) := fun u hu ↦ by simpa using hu
        exact measure_mono_null hsub (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae0, hne1] with u hu hψu hu1
      have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1
      have hdiff_pos : 0 < c - (poissonMeasure (u.toNNReal * lam₁)).real {ℓ} :=
        sub_pos.mpr (poissonMeasure_real_lt_of_lt (by
          rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hu.1.le]
          nlinarith [show (0 : ℝ) < lam₁ from hlam₁]) hlam₁_lt.le hℓ)
      exact (mul_eq_zero.mp hψu).resolve_right hdiff_pos.ne'
    have hg_int0 : ∫ u in (0 : ℝ)..1, g u = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hg_ae0]
      simp
    linarith [hg1]
  have hid : (∫ u in (0 : ℝ)..1, g u * c) -
      (∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {ℓ}) =
      ∫ u in (0 : ℝ)..1, ψ u := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hg_int.mul_const c))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hprod_int)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [ψ]
    ring
  have hc_int : ∫ u in (0 : ℝ)..1, g u * c = c := by
    rw [intervalIntegral.integral_mul_const, hg1, one_mul]
  linarith

private theorem sum_range_measureReal_singleton (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    (∑ j ∈ Finset.range k, ν.real {j}) = ν.real (Set.Iio k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hdisj : Disjoint (Set.Iio m) ({m} : Set ℕ) := by
      rw [Set.disjoint_singleton_right, Set.mem_Iio]
      omega
    have hunion : Set.Iio m ∪ ({m} : Set ℕ) = Set.Iio (m + 1) := by
      ext j
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      omega
    rw [← measureReal_union hdisj (measurableSet_singleton m), hunion]

private theorem measureReal_Ici_eq_one_sub_sum_range (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (k : ℕ) :
    ν.real (Set.Ici k) = 1 - ∑ j ∈ Finset.range k, ν.real {j} := by
  rw [sum_range_measureReal_singleton]
  have hc := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Ici (a := k))
  rw [Set.compl_Ici] at hc
  linarith

private theorem partialMD1ZeroMeasure_real_Ici_le (lam₁ : ℝ≥0) {g : ℝ → ℝ}
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) (k : ℕ) :
    (partialMD1ZeroMeasure lam₁ g).real (Set.Ici k) ≤ (poissonMeasure lam₁).real (Set.Ici k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [measureReal_Ici_eq_one_sub_sum_range (partialMD1ZeroMeasure lam₁ g) k,
      measureReal_Ici_eq_one_sub_sum_range (poissonMeasure lam₁) k]
    suffices hle : (∑ j ∈ Finset.range k, (poissonMeasure lam₁).real {j}) ≤
        ∑ j ∈ Finset.range k, (partialMD1ZeroMeasure lam₁ g).real {j} by
      linarith
    simp_rw [partialMD1ZeroMeasure_real_singleton lam₁ hg0 hg_int hg1]
    have hmeas_rate : Measurable (fun u : ℝ ↦ u.toNNReal * lam₁) :=
      continuous_real_toNNReal.measurable.mul measurable_const
    have hint_j (j : ℕ) : IntegrableOn
        (fun u ↦ g u * (poissonMeasure (u.toNNReal * lam₁)).real {j}) (Set.Ioc 0 1) := by
      have hpois : Measurable (fun u : ℝ ↦ (poissonMeasure (u.toNNReal * lam₁)).real {j}) := by
        simp_rw [poissonMeasure_real_singleton]
        exact ((NNReal.continuous_coe.measurable.comp hmeas_rate).neg.exp.mul
          ((NNReal.continuous_coe.measurable.comp hmeas_rate).pow_const j)).div_const _
      refine Integrable.mono' hg_int (hg_int.1.mul hpois.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 u hu), abs_of_nonneg measureReal_nonneg]
      have hp1 : (poissonMeasure (u.toNNReal * lam₁)).real {j} ≤ 1 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      exact mul_le_of_le_one_right (hg0 u hu) hp1
    have hint_sum : ∀ s : Finset ℕ, IntegrableOn
        (fun u ↦ ∑ j ∈ s, g u * (poissonMeasure (u.toNNReal * lam₁)).real {j}) (Set.Ioc 0 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        exact (hint_j a).add ih
    rw [← intervalIntegral.integral_finsetSum (fun j _ ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hint_j j))]
    have hsum_id : (∑ j ∈ Finset.range k, (poissonMeasure lam₁).real {j}) =
        ∫ u in (0 : ℝ)..1, g u * ∑ j ∈ Finset.range k, (poissonMeasure lam₁).real {j} := by
      rw [intervalIntegral.integral_mul_const, hg1, one_mul]
    rw [hsum_id, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine integral_mono_ae (hg_int.mul_const _) (hint_sum (Finset.range k)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hg0 u hu)
    have h1 : (∑ j ∈ Finset.range k, (poissonMeasure lam₁).real {j}) =
        1 - (poissonMeasure lam₁).real (Set.Ici k) := by
      linarith [measureReal_Ici_eq_one_sub_sum_range (poissonMeasure lam₁) k]
    have h2 : (∑ j ∈ Finset.range k, (poissonMeasure (u.toNNReal * lam₁)).real {j}) =
        1 - (poissonMeasure (u.toNNReal * lam₁)).real (Set.Ici k) := by
      linarith [measureReal_Ici_eq_one_sub_sum_range (poissonMeasure (u.toNNReal * lam₁)) k]
    suffices hIci : (poissonMeasure (u.toNNReal * lam₁)).real (Set.Ici k) ≤
        (poissonMeasure lam₁).real (Set.Ici k) by
      linarith [h1, h2]
    have hrate_le : u.toNNReal * lam₁ ≤ lam₁ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hu.1.le]
      exact mul_le_of_le_one_left lam₁.coe_nonneg hu.2
    have hcdf := cdf_map_cast_poissonMeasure_le hrate_le ((k : ℝ) - 1 / 2)
    have hpre_Iic : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic ((k : ℝ) - 1 / 2) = Set.Iio k := by
      ext j
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Iio]
      constructor
      · intro hj
        by_contra! hkj
        have hkjR : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
        linarith
      · intro hj
        have hjR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
        linarith
    have hcast (r : ℝ≥0) : ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)).real
        (Set.Iic ((k : ℝ) - 1 / 2)) = 1 - (poissonMeasure r).real (Set.Ici k) := by
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete measurableSet_Iic,
        ← measureReal_def, hpre_Iic]
      have hc := probReal_compl_eq_one_sub (μ := poissonMeasure r) (measurableSet_Ici (a := k))
      rw [Set.compl_Ici] at hc
      exact hc
    have hcdf' : ((poissonMeasure lam₁).map (Nat.cast : ℕ → ℝ)).real
        (Set.Iic ((k : ℝ) - 1 / 2)) ≤
        ((poissonMeasure (u.toNNReal * lam₁)).map (Nat.cast : ℕ → ℝ)).real
        (Set.Iic ((k : ℝ) - 1 / 2)) := by
      simpa [cdf_eq_real] using hcdf
    rw [hcast lam₁, hcast (u.toNNReal * lam₁)] at hcdf'
    linarith

private theorem kernel_pow_zero_apply_real_mul (κ : Kernel ℕ ℕ)
    (h : ℕ → ℝ) (x : ℕ) :
    (∑' y : ℕ, ((κ ^ 0) x).real {y} * h y) = h x := by
  rw [pow_zero, Kernel.one_def, Kernel.id_apply, tsum_eq_single x]
  · simp [measureReal_def]
  · intro y hy
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy.symm), ENNReal.toReal_zero,
      zero_mul]

private theorem kernel_pow_succ_tsum_mul (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    (n : ℕ) (h : ℕ → ℝ) (B : ℝ) (hh0 : ∀ x, 0 ≤ h x) (hhB : ∀ x, h x ≤ B) (x : ℕ) :
    (∑' y : ℕ, ((κ ^ (n + 1)) x).real {y} * h y) =
      ∑' j : ℕ, (κ x).real {j} * (∑' y : ℕ, ((κ ^ n) j).real {y} * h y) := by
  have hcomp : ∀ y : ℕ, ((κ ^ (n + 1)) x) {y} = ∑' j : ℕ, (κ x) {j} * ((κ ^ n) j) {y} := by
    intro y
    change (((κ ^ n) ∘ₖ κ) x) {y} = _
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_countable']
    exact tsum_congr fun j ↦ mul_comm _ _
  have hsumm_κ : ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],
      Summable (fun y : ℕ ↦ ν.real {y} * B) :=
    fun ν _ ↦ (summable_real_singleton_nat ν).mul_right B
  have hsumm_y : Summable (fun y : ℕ ↦ ((κ ^ (n + 1)) x).real {y} * h y) :=
    Summable.of_norm_bounded (g := fun y : ℕ ↦ ((κ ^ (n + 1)) x).real {y} * B)
      (hsumm_κ ((κ ^ (n + 1)) x)) fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hh0 y))]
      exact mul_le_mul_of_nonneg_left (hhB y) measureReal_nonneg
  have henn_eq : (∑' y : ℕ, ENNReal.ofReal (((κ ^ (n + 1)) x).real {y} * h y)) =
      ∑' j : ℕ, ENNReal.ofReal
        ((κ x).real {j} * (∑' y : ℕ, ((κ ^ n) j).real {y} * h y)) := by
    have hL : (∑' y : ℕ, ENNReal.ofReal (((κ ^ (n + 1)) x).real {y} * h y)) =
        ∑' y : ℕ, ∑' j : ℕ, (κ x) {j} * (((κ ^ n) j) {y} * ENNReal.ofReal (h y)) := by
      refine tsum_congr fun y ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ _), hcomp y, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun j ↦ mul_assoc _ _ _
    rw [hL, tsum_comm]
    refine tsum_congr fun j ↦ ?_
    rw [ENNReal.tsum_mul_left]
    have hsumm_jy : Summable (fun y : ℕ ↦ ((κ ^ n) j).real {y} * h y) :=
      Summable.of_norm_bounded (g := fun y : ℕ ↦ ((κ ^ n) j).real {y} * B)
        (hsumm_κ ((κ ^ n) j)) fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hh0 y))]
        exact mul_le_mul_of_nonneg_left (hhB y) measureReal_nonneg
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top (κ x) {j}),
      ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg measureReal_nonneg (hh0 y)) hsumm_jy]
    congr 1
    refine tsum_congr fun y ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsumm_j : Summable (fun j : ℕ ↦
      (κ x).real {j} * (∑' y : ℕ, ((κ ^ n) j).real {y} * h y)) :=
    Summable.of_norm_bounded (g := fun j : ℕ ↦ (κ x).real {j} * B)
      (hsumm_κ (κ x)) fun j ↦ by
      have hnn : 0 ≤ ∑' y : ℕ, ((κ ^ n) j).real {y} * h y :=
        tsum_nonneg fun y ↦ mul_nonneg measureReal_nonneg (hh0 y)
      have hleB : (∑' y : ℕ, ((κ ^ n) j).real {y} * h y) ≤ B := by
        have hsumm_jy : Summable (fun y : ℕ ↦ ((κ ^ n) j).real {y} * h y) :=
          Summable.of_norm_bounded (g := fun y : ℕ ↦ ((κ ^ n) j).real {y} * B)
            (hsumm_κ ((κ ^ n) j)) fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hh0 y))]
            exact mul_le_mul_of_nonneg_left (hhB y) measureReal_nonneg
        have h1 : (∑' y : ℕ, ((κ ^ n) j).real {y} * h y) ≤
            ∑' y : ℕ, ((κ ^ n) j).real {y} * B :=
          Summable.tsum_le_tsum
            (fun y ↦ mul_le_mul_of_nonneg_left (hhB y) measureReal_nonneg)
            hsumm_jy (hsumm_κ ((κ ^ n) j))
        rw [tsum_mul_right, tsum_real_singleton_eq_one_nat, one_mul] at h1
        exact h1
      rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hnn)]
      exact mul_le_mul_of_nonneg_left hleB measureReal_nonneg
  have hnn1 : 0 ≤ ∑' y : ℕ, ((κ ^ (n + 1)) x).real {y} * h y :=
    tsum_nonneg fun y ↦ mul_nonneg measureReal_nonneg (hh0 y)
  have hnn2 : 0 ≤ ∑' j : ℕ, (κ x).real {j} * (∑' y : ℕ, ((κ ^ n) j).real {y} * h y) :=
    tsum_nonneg fun j ↦
      mul_nonneg measureReal_nonneg (tsum_nonneg fun y ↦ mul_nonneg measureReal_nonneg (hh0 y))
  have hlhs : ENNReal.ofReal (∑' y : ℕ, ((κ ^ (n + 1)) x).real {y} * h y) =
      ∑' y : ℕ, ENNReal.ofReal (((κ ^ (n + 1)) x).real {y} * h y) :=
    ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg measureReal_nonneg (hh0 y)) hsumm_y
  have hrhs : ENNReal.ofReal (∑' j : ℕ, (κ x).real {j} * (∑' y : ℕ, ((κ ^ n) j).real {y} * h y)) =
      ∑' j : ℕ, ENNReal.ofReal ((κ x).real {j} * (∑' y : ℕ, ((κ ^ n) j).real {y} * h y)) :=
    ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg measureReal_nonneg
        (tsum_nonneg fun y ↦ mul_nonneg measureReal_nonneg (hh0 y)))
      hsumm_j
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp (hlhs.trans (henn_eq.trans hrhs.symm))

private theorem md1DepartureKernel_real_Ici_mono (lam₁ : ℝ≥0) (m : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    (md1DepartureKernel lam₁ x).real (Set.Ici m) ≤
      (md1DepartureKernel lam₁ y).real (Set.Ici m) := by
  have h_univ_of_le (z : ℕ) (hmz : m ≤ z - 1) :
      (md1DepartureKernel lam₁ z).real (Set.Ici m) = 1 := by
    have hc := probReal_compl_eq_one_sub
      (μ := md1DepartureKernel lam₁ z) (measurableSet_Ici (a := m))
    have hc0 : (md1DepartureKernel lam₁ z).real (Set.Ici m)ᶜ = 0 := by
      rw [Set.compl_Ici, measureReal_def, md1DepartureKernel_apply,
        Measure.map_apply Measurable.of_discrete measurableSet_Iio]
      have hempty : (fun k : ℕ ↦ (z - 1) + k) ⁻¹' Set.Iio m = ∅ := by
        ext k
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        omega
      rw [hempty, measure_empty, ENNReal.toReal_zero]
    linarith
  have hle_pre (z : ℕ) (hz : z - 1 < m) :
      (md1DepartureKernel lam₁ z).real (Set.Ici m) =
        (poissonMeasure lam₁).real (Set.Ici (m - (z - 1))) := by
    rw [measureReal_def, md1DepartureKernel_apply,
      Measure.map_apply Measurable.of_discrete measurableSet_Ici, ← measureReal_def]
    congr 1
    ext k
    simp only [Set.mem_preimage, Set.mem_Ici]
    omega
  rcases le_or_gt m (y - 1) with hmy | hmy
  · rw [h_univ_of_le y hmy, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · have hmx : x - 1 < m := lt_of_le_of_lt (Nat.sub_le_sub_right hxy 1) hmy
    rw [hle_pre x hmx, hle_pre y hmy]
    exact measureReal_mono
      (Set.Ici_subset_Ici.mpr (Nat.sub_le_sub_left (Nat.sub_le_sub_right hxy 1) m))
      (measure_ne_top _ _)

private theorem partialMD1DepartureKernel_real_Ici_le (lam₁ : ℝ≥0) {g : ℝ → ℝ}
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) {a b : ℕ} (hab : a ≤ b) (m : ℕ) :
    (partialMD1DepartureKernel lam₁ g a).real (Set.Ici m) ≤
      (md1DepartureKernel lam₁ b).real (Set.Ici m) := by
  have h1 : (partialMD1DepartureKernel lam₁ g a).real (Set.Ici m) ≤
      (md1DepartureKernel lam₁ a).real (Set.Ici m) := by
    rw [partialMD1DepartureKernel_apply]
    split_ifs with ha0
    · subst ha0
      have h0 : md1DepartureKernel lam₁ 0 = poissonMeasure lam₁ := by
        rw [md1DepartureKernel_apply, zero_tsub]
        simp only [zero_add]
        exact Measure.map_id
      rw [h0]
      exact partialMD1ZeroMeasure_real_Ici_le lam₁ hg0 hg_int hg1 m
    · exact le_rfl
  exact h1.trans (md1DepartureKernel_real_Ici_mono lam₁ m hab)

private theorem measureReal_Ici_tendsto_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Tendsto (fun N : ℕ ↦ ν.real (Set.Ici (N + 1))) atTop (𝓝 0) := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), ν.real {j}) atTop (𝓝 1) := by
    have h := (summable_real_singleton_nat ν).hasSum.tendsto_sum_nat
    rw [tsum_real_singleton_eq_one_nat] at h
    exact h.comp (tendsto_add_atTop_nat 1)
  simp_rw [measureReal_Ici_eq_one_sub_sum_range]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum

private theorem tsum_indicator_Ici (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    (∑' y : ℕ, ν.real {y} * (if k ≤ y then (1 : ℝ) else 0)) = ν.real (Set.Ici k) := by
  have htot1 : Summable (fun y : ℕ ↦ ν.real {y} * (if k ≤ y then (1 : ℝ) else 0)) :=
    Summable.of_norm_bounded (g := fun y : ℕ ↦ ν.real {y}) (summable_real_singleton_nat ν)
      fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (by split_ifs <;> norm_num))]
        split_ifs <;> simp [measureReal_nonneg]
  have henn : (∑' y : ℕ, ENNReal.ofReal (ν.real {y} * (if k ≤ y then (1 : ℝ) else 0))) =
      ν (Set.Ici k) := by
    have ht := Measure.tsum_indicator_apply_singleton ν (Set.Ici k) measurableSet_Ici
    rw [← ht]
    refine tsum_congr fun y ↦ ?_
    by_cases hy : k ≤ y
    · simp [hy, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · simp [hy]
  have hof : ENNReal.ofReal (∑' y : ℕ, ν.real {y} * (if k ≤ y then (1 : ℝ) else 0)) =
      ENNReal.ofReal (ν.real (Set.Ici k)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ mul_nonneg measureReal_nonneg (by split_ifs <;> norm_num)) htot1, henn,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun y ↦ mul_nonneg measureReal_nonneg (by split_ifs <;> norm_num))
    measureReal_nonneg).mp hof

/-- Stochastic domination of `n`-step distributions between `𝒬'` (`partialMD1DepartureKernel`)
and `𝒬` (`md1DepartureKernel`): for every `n, k : ℕ`, the `n`-step tail mass of `𝒬'` from `0` on
`Set.Ici k` is bounded above by that of `𝒬`. -/
theorem pow_partialMD1DepartureKernel_Ici_le (lam₁ : ℝ≥0) {g : ℝ → ℝ}
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) (n k : ℕ) :
    ((partialMD1DepartureKernel lam₁ g ^ n) 0).real (Set.Ici k) ≤
      ((md1DepartureKernel lam₁ ^ n) 0).real (Set.Ici k) := by
  let κ₁ := partialMD1DepartureKernel lam₁ g
  let κ₂ := md1DepartureKernel lam₁
  have habel_fin : ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν] (H : ℕ → ℝ) (N : ℕ),
      (∑ j ∈ Finset.range (N + 1), ν.real {j} * H j) +
          ν.real (Set.Ici (N + 1)) * H N =
        H 0 + ∑ m ∈ Finset.range N, ν.real (Set.Ici (m + 1)) * (H (m + 1) - H m) := by
    intro ν _ H N
    induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
        Finset.sum_empty, add_zero]
      have htot : ν.real {0} + ν.real (Set.Ici 1) = 1 := by
        have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
          rw [Set.disjoint_singleton_left, Set.mem_Ici]
          omega
        have hunion : ({0} : Set ℕ) ∪ Set.Ici 1 = Set.univ := by
          ext j
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici, Set.mem_univ, iff_true]
          omega
        rw [← measureReal_union hdisj measurableSet_Ici, hunion, probReal_univ]
      calc
        ν.real {0} * H 0 + ν.real (Set.Ici 1) * H 0
          = (ν.real {0} + ν.real (Set.Ici 1)) * H 0 := by ring
        _ = H 0 := by rw [htot, one_mul]
    | succ N ihN =>
      have hsplit_tail : ν.real (Set.Ici (N + 1)) =
          ν.real {N + 1} + ν.real (Set.Ici (N + 1 + 1)) := by
        have hdisj : Disjoint ({N + 1} : Set ℕ) (Set.Ici (N + 1 + 1)) := by
          rw [Set.disjoint_singleton_left, Set.mem_Ici]
          omega
        have hunion : ({N + 1} : Set ℕ) ∪ Set.Ici (N + 1 + 1) = Set.Ici (N + 1) := by
          ext j
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici]
          omega
        rw [← hunion, measureReal_union hdisj measurableSet_Ici]
      rw [Finset.sum_range_succ (fun j ↦ ν.real {j} * H j) (N + 1),
        Finset.sum_range_succ (fun m ↦ ν.real (Set.Ici (m + 1)) * (H (m + 1) - H m)) N,
        hsplit_tail]
      rw [hsplit_tail] at ihN
      linarith [show (ν.real {N + 1} + ν.real (Set.Ici (N + 1 + 1))) * (H (N + 1) - H N) =
        (ν.real {N + 1} + ν.real (Set.Ici (N + 1 + 1))) * H (N + 1) -
          (ν.real {N + 1} + ν.real (Set.Ici (N + 1 + 1))) * H N by ring,
        show (ν.real {N + 1} + ν.real (Set.Ici (N + 1 + 1))) * H (N + 1) =
          ν.real {N + 1} * H (N + 1) + ν.real (Set.Ici (N + 1 + 1)) * H (N + 1) by ring]
  have hone_step : ∀ (H : ℕ → ℝ) (B : ℝ) (hH0 : ∀ x, 0 ≤ H x) (hHB : ∀ x, H x ≤ B)
      (hHmono : Monotone H) {a b : ℕ} (hab : a ≤ b),
      (∑' j : ℕ, (κ₁ a).real {j} * H j) ≤ ∑' j : ℕ, (κ₂ b).real {j} * H j := by
    intro H B hH0 hHB hHmono a b hab
    have hsumm (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] (x : ℕ) :
        Summable (fun j : ℕ ↦ (κ x).real {j} * H j) :=
      Summable.of_norm_bounded (g := fun j : ℕ ↦ (κ x).real {j} * B)
        ((summable_real_singleton_nat (κ x)).mul_right B) fun j ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hH0 j))]
        exact mul_le_mul_of_nonneg_left (hHB j) measureReal_nonneg
    have ht1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (κ₁ a).real {j} * H j)
        atTop (𝓝 (∑' j : ℕ, (κ₁ a).real {j} * H j)) :=
      (hsumm κ₁ a).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht2 : Tendsto (fun N : ℕ ↦
        (∑ j ∈ Finset.range (N + 1), (κ₂ b).real {j} * H j) + B * (κ₂ b).real (Set.Ici (N + 1)))
        atTop (𝓝 (∑' j : ℕ, (κ₂ b).real {j} * H j)) := by
      have ht_main : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (κ₂ b).real {j} * H j)
          atTop (𝓝 (∑' j : ℕ, (κ₂ b).real {j} * H j)) :=
        (hsumm κ₂ b).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have ht_err : Tendsto (fun N : ℕ ↦ B * (κ₂ b).real (Set.Ici (N + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (measureReal_Ici_tendsto_zero (κ₂ b)).const_mul B
      simpa only [add_zero] using ht_main.add ht_err
    refine le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall fun N ↦ ?_)
    have hfin1 := habel_fin (κ₁ a) H N
    have hfin2 := habel_fin (κ₂ b) H N
    have hsum_le : (∑ m ∈ Finset.range N, (κ₁ a).real (Set.Ici (m + 1)) * (H (m + 1) - H m)) ≤
        ∑ m ∈ Finset.range N, (κ₂ b).real (Set.Ici (m + 1)) * (H (m + 1) - H m) := by
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (partialMD1DepartureKernel_real_Ici_le lam₁ hg0 hg_int hg1 hab (m + 1))
        (sub_nonneg.mpr (hHmono (Nat.le_succ m)))
    have htail_le : (κ₂ b).real (Set.Ici (N + 1)) * H N ≤ B * (κ₂ b).real (Set.Ici (N + 1)) := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hHB N) measureReal_nonneg
    have htail1_nonneg : 0 ≤ (κ₁ a).real (Set.Ici (N + 1)) * H N :=
      mul_nonneg measureReal_nonneg (hH0 N)
    linarith
  have hκ₂_pow_mono : ∀ (m : ℕ) (H : ℕ → ℝ),
      (∀ x, 0 ≤ H x) → (∀ x, H x ≤ 1) → Monotone H →
      Monotone (fun j ↦ ∑' y : ℕ, ((κ₂ ^ m) j).real {y} * H y) := by
    intro m
    induction m with
    | zero =>
      intro H _ _ hHmono x y hxy
      simp only [kernel_pow_zero_apply_real_mul]
      exact hHmono hxy
    | succ d ihd =>
      intro H hH0 hH1 hHmono x y hxy
      dsimp only
      rw [kernel_pow_succ_tsum_mul κ₂ d H 1 hH0 hH1 x,
        kernel_pow_succ_tsum_mul κ₂ d H 1 hH0 hH1 y]
      let D : ℕ → ℝ := fun j ↦ ∑' z : ℕ, ((κ₂ ^ d) j).real {z} * H z
      have hD0 : ∀ j, 0 ≤ D j :=
        fun j ↦ tsum_nonneg fun z ↦ mul_nonneg measureReal_nonneg (hH0 z)
      have hD1 : ∀ j, D j ≤ 1 := fun j ↦ by
        have hs : Summable (fun z : ℕ ↦ ((κ₂ ^ d) j).real {z} * H z) :=
          Summable.of_norm_bounded (g := fun z : ℕ ↦ ((κ₂ ^ d) j).real {z} * (1 : ℝ))
            ((summable_real_singleton_nat ((κ₂ ^ d) j)).mul_right 1) fun z ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hH0 z))]
            exact mul_le_mul_of_nonneg_left (hH1 z) measureReal_nonneg
        have h1 : D j ≤ ∑' z : ℕ, ((κ₂ ^ d) j).real {z} * (1 : ℝ) :=
          Summable.tsum_le_tsum
            (fun z ↦ mul_le_mul_of_nonneg_left (hH1 z) measureReal_nonneg)
            hs ((summable_real_singleton_nat ((κ₂ ^ d) j)).mul_right 1)
        simpa [tsum_mul_right, tsum_real_singleton_eq_one_nat] using h1
      have hDmono : Monotone D := ihd H hH0 hH1 hHmono
      have hsumm_D (z : ℕ) : Summable (fun j : ℕ ↦ (κ₂ z).real {j} * D j) :=
        Summable.of_norm_bounded (g := fun j : ℕ ↦ (κ₂ z).real {j} * (1 : ℝ))
          ((summable_real_singleton_nat (κ₂ z)).mul_right 1) fun j ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hD0 j))]
          exact mul_le_mul_of_nonneg_left (hD1 j) measureReal_nonneg
      have ht_x : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (κ₂ x).real {j} * D j)
          atTop (𝓝 (∑' j : ℕ, (κ₂ x).real {j} * D j)) :=
        (hsumm_D x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have ht_y : Tendsto (fun N : ℕ ↦
          (∑ j ∈ Finset.range (N + 1), (κ₂ y).real {j} * D j) + (κ₂ y).real (Set.Ici (N + 1)))
          atTop (𝓝 (∑' j : ℕ, (κ₂ y).real {j} * D j)) := by
        have ht_main : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (κ₂ y).real {j} * D j)
            atTop (𝓝 (∑' j : ℕ, (κ₂ y).real {j} * D j)) :=
          (hsumm_D y).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        simpa only [add_zero] using ht_main.add (measureReal_Ici_tendsto_zero (κ₂ y))
      refine le_of_tendsto_of_tendsto ht_x ht_y (Filter.Eventually.of_forall fun N ↦ ?_)
      have hfin1 := habel_fin (κ₂ x) D N
      have hfin2 := habel_fin (κ₂ y) D N
      have hsum_le : (∑ j ∈ Finset.range N, (κ₂ x).real (Set.Ici (j + 1)) * (D (j + 1) - D j)) ≤
          ∑ j ∈ Finset.range N, (κ₂ y).real (Set.Ici (j + 1)) * (D (j + 1) - D j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (md1DepartureKernel_real_Ici_mono lam₁ (j + 1) hxy)
          (sub_nonneg.mpr (hDmono (Nat.le_succ j)))
      have htail_le : (κ₂ y).real (Set.Ici (N + 1)) * D N ≤ (κ₂ y).real (Set.Ici (N + 1)) :=
        mul_le_of_le_one_right measureReal_nonneg (hD1 N)
      have htail1_nonneg : 0 ≤ (κ₂ x).real (Set.Ici (N + 1)) * D N :=
        mul_nonneg measureReal_nonneg (hD0 N)
      linarith
  have hgen : ∀ (m : ℕ) (H : ℕ → ℝ),
      (∀ x, 0 ≤ H x) → (∀ x, H x ≤ 1) → Monotone H →
      ∀ {a b : ℕ}, a ≤ b →
        (∑' y : ℕ, ((κ₁ ^ m) a).real {y} * H y) ≤
          ∑' y : ℕ, ((κ₂ ^ m) b).real {y} * H y := by
    intro m
    induction m with
    | zero =>
      intro H _ _ hHmono a b hab
      rw [kernel_pow_zero_apply_real_mul, kernel_pow_zero_apply_real_mul]
      exact hHmono hab
    | succ m ih =>
      intro H hH0 hH1 hHmono a b hab
      let G₁ : ℕ → ℝ := fun j ↦ ∑' y : ℕ, ((κ₁ ^ m) j).real {y} * H y
      let G₂ : ℕ → ℝ := fun j ↦ ∑' y : ℕ, ((κ₂ ^ m) j).real {y} * H y
      have hG₂_0 : ∀ j, 0 ≤ G₂ j :=
        fun j ↦ tsum_nonneg fun y ↦ mul_nonneg measureReal_nonneg (hH0 y)
      have hG₂_1 : ∀ j, G₂ j ≤ 1 := fun j ↦ by
        have hsumm_jy : Summable (fun y : ℕ ↦ ((κ₂ ^ m) j).real {y} * H y) :=
          Summable.of_norm_bounded (g := fun y : ℕ ↦ ((κ₂ ^ m) j).real {y} * (1 : ℝ))
            ((summable_real_singleton_nat ((κ₂ ^ m) j)).mul_right 1) fun y ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hH0 y))]
            exact mul_le_mul_of_nonneg_left (hH1 y) measureReal_nonneg
        have h1 : G₂ j ≤ ∑' y : ℕ, ((κ₂ ^ m) j).real {y} * (1 : ℝ) :=
          Summable.tsum_le_tsum
            (fun y ↦ mul_le_mul_of_nonneg_left (hH1 y) measureReal_nonneg)
            hsumm_jy ((summable_real_singleton_nat ((κ₂ ^ m) j)).mul_right 1)
        simpa [tsum_mul_right, tsum_real_singleton_eq_one_nat] using h1
      have hG₂_mono : Monotone G₂ := hκ₂_pow_mono m H hH0 hH1 hHmono
      rw [kernel_pow_succ_tsum_mul κ₁ m H 1 hH0 hH1 a,
        kernel_pow_succ_tsum_mul κ₂ m H 1 hH0 hH1 b]
      have h1 : (∑' j : ℕ, (κ₁ a).real {j} * G₁ j) ≤
          ∑' j : ℕ, (κ₁ a).real {j} * G₂ j := by
        have hs1 : Summable (fun j : ℕ ↦ (κ₁ a).real {j} * G₁ j) :=
          Summable.of_norm_bounded (g := fun j : ℕ ↦ (κ₁ a).real {j} * (1 : ℝ))
            ((summable_real_singleton_nat (κ₁ a)).mul_right 1) fun j ↦ by
            have h0 : 0 ≤ G₁ j := tsum_nonneg fun y ↦ mul_nonneg measureReal_nonneg (hH0 y)
            have hle1 : G₁ j ≤ 1 := by
              have hsj : Summable (fun y : ℕ ↦ ((κ₁ ^ m) j).real {y} * H y) :=
                Summable.of_norm_bounded (g := fun y : ℕ ↦ ((κ₁ ^ m) j).real {y} * (1 : ℝ))
                  ((summable_real_singleton_nat ((κ₁ ^ m) j)).mul_right 1) fun y ↦ by
                  rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hH0 y))]
                  exact mul_le_mul_of_nonneg_left (hH1 y) measureReal_nonneg
              have hle' : G₁ j ≤ ∑' y : ℕ, ((κ₁ ^ m) j).real {y} * (1 : ℝ) :=
                Summable.tsum_le_tsum
                  (fun y ↦ mul_le_mul_of_nonneg_left (hH1 y) measureReal_nonneg)
                  hsj ((summable_real_singleton_nat ((κ₁ ^ m) j)).mul_right 1)
              simpa [tsum_mul_right, tsum_real_singleton_eq_one_nat] using hle'
            rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg h0)]
            exact mul_le_mul_of_nonneg_left hle1 measureReal_nonneg
        have hs2 : Summable (fun j : ℕ ↦ (κ₁ a).real {j} * G₂ j) :=
          Summable.of_norm_bounded (g := fun j : ℕ ↦ (κ₁ a).real {j} * (1 : ℝ))
            ((summable_real_singleton_nat (κ₁ a)).mul_right 1) fun j ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hG₂_0 j))]
            exact mul_le_mul_of_nonneg_left (hG₂_1 j) measureReal_nonneg
        exact Summable.tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left (ih H hH0 hH1 hHmono le_rfl) measureReal_nonneg)
          hs1 hs2
      exact h1.trans (hone_step G₂ 1 hG₂_0 hG₂_1 hG₂_mono hab)
  have hgoal := hgen n (fun y : ℕ ↦ if k ≤ y then (1 : ℝ) else 0)
    (fun _ ↦ by split_ifs <;> norm_num)
    (fun _ ↦ by split_ifs <;> norm_num)
    (fun x y hxy ↦ by
      dsimp only
      split_ifs with hx hy <;> first | exact le_rfl | exact zero_le_one | omega)
    (le_refl 0)
  simpa only [tsum_indicator_Ici] using hgoal

end Papers.arxiv_2403_11443
