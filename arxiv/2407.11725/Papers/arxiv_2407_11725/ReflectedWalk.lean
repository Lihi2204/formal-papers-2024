module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Christensen, "Revisiting the Langlie
   procedure", arXiv:2407.11725v1 (2024-07-16), https://arxiv.org/abs/2407.11725v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Invariance

/-!
# Reflected Random Walk on ℕ and Recurrence Properties

This module formalizes the nearest-neighbor random walk on `ℕ` with reflection at the origin
(`0 ↦ 1`, and for `k ≥ 1`, `k ↦ k + 1` with probability `p` and `k ↦ k - 1` with probability
`1 - p`), proves irreducibility for `0 < p < 1`, constructs its explicit geometric stationary
distribution and deduces positive recurrence and almost-sure infinite visits for `0 < p < 1/2`,
and transfers these results to arbitrary real-valued reflected random walks
`IsReflectedRandomWalk p P B Z` with `B 1 = 1` and `B (n + 1) = |B n + Z (n + 1)|`.

## Main declarations

* `Papers.arxiv_2407_11725.reflectedWalkKernel`,
  `Papers.arxiv_2407_11725.isIrreducible_count_reflectedWalkKernel`: the Markov transition kernel
  on `ℕ` for the reflected random walk and its irreducibility for `0 < p < 1`.
* `Papers.arxiv_2407_11725.reflectedWalkStationaryPMF`,
  `Papers.arxiv_2407_11725.reflectedWalkStationary`,
  `Papers.arxiv_2407_11725.invariant_reflectedWalkStationary`: explicit geometric stationary
  distribution for `p < 1 / 2`.
* `Papers.arxiv_2407_11725.reflectedWalkKernel_isPositiveRecurrent`,
  `Papers.arxiv_2407_11725.ae_infinite_reflectedWalkKernel_visits`: positive recurrence and
  almost-sure infinite visits to every state for `0 < p < 1 / 2`.
* `Papers.arxiv_2407_11725.IsReflectedRandomWalk`, `Papers.arxiv_2407_11725.reflectedNatVal`,
  `Papers.arxiv_2407_11725.IsReflectedRandomWalk.hasLaw_markovChainLaw`,
  `Papers.arxiv_2407_11725.IsReflectedRandomWalk.pathLaw_eq`,
  `Papers.arxiv_2407_11725.IsReflectedRandomWalk.prefixLaw_eq`: characterization of general
  reflected random walks, identification with the canonical Markov chain law on `ℕ`, and equality
  of shifted path and finite-dimensional prefix laws.
* `Papers.arxiv_2407_11725.IsReflectedRandomWalk.prob_infinitelyOften_eq_one`,
  `Papers.arxiv_2407_11725.IsReflectedRandomWalk.prob_bounded_eq_zero`,
  `Papers.arxiv_2407_11725.exists_isReflectedRandomWalk`: almost-sure infinite visits, zero
  probability of bounded trajectories for `0 < p < 1 / 2`, and canonical realization on an
  infinite product of unit uniform laws.

## Source correspondence

* `main.tex`:
  * Lemma 3.3:
    `Papers.arxiv_2407_11725.IsReflectedRandomWalk.prob_infinitelyOften_eq_one`,
    `Papers.arxiv_2407_11725.IsReflectedRandomWalk.prob_bounded_eq_zero`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal unitInterval

namespace Papers.arxiv_2407_11725

/-! ### 1. Reflected Walk Markov Kernel on `ℕ` -/

section Kernel

/-- The Markov transition kernel on `ℕ` of a nearest-neighbor random walk with reflection at `0`:
from `0` it steps deterministically to `1`, and from `k ≥ 1` it steps to `k + 1` with probability
`p` and to `k - 1` with probability `1 - p`. -/
noncomputable def reflectedWalkKernel (p : unitInterval) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun k ↦
    if k = 0 then Measure.dirac 1 else bernoulliMeasure (k + 1) (k - 1) p

/-- Definitional unfolding of `Papers.arxiv_2407_11725.reflectedWalkKernel`. -/
theorem reflectedWalkKernel_def (p : unitInterval) :
    reflectedWalkKernel p =
      Kernel.ofFunOfCountable fun k ↦
        if k = 0 then Measure.dirac 1 else bernoulliMeasure (k + 1) (k - 1) p :=
  rfl

/-- Row evaluation of `Papers.arxiv_2407_11725.reflectedWalkKernel` at state `k : ℕ`. -/
theorem reflectedWalkKernel_apply (p : unitInterval) (k : ℕ) :
    reflectedWalkKernel p k =
      if k = 0 then Measure.dirac 1 else bernoulliMeasure (k + 1) (k - 1) p :=
  rfl

/-- `reflectedWalkKernel p` is a Markov kernel for every `p : unitInterval`. -/
instance instIsMarkovKernelReflectedWalkKernel (p : unitInterval) :
    IsMarkovKernel (reflectedWalkKernel p) :=
  ⟨fun k ↦ by
    rw [reflectedWalkKernel_apply]
    split_ifs <;> infer_instance⟩

/-- From `0`, `reflectedWalkKernel p` transitions deterministically to `1`. -/
@[simp, grind =]
theorem reflectedWalkKernel_zero (p : unitInterval) :
    reflectedWalkKernel p 0 = Measure.dirac 1 := by
  simp [reflectedWalkKernel_apply]

/-- From `k + 1`, `reflectedWalkKernel p` jumps to `k + 2` with probability `p` and to `k` with
probability `1 - p`. -/
@[simp, grind =]
theorem reflectedWalkKernel_succ (p : unitInterval) (k : ℕ) :
    reflectedWalkKernel p (k + 1) = bernoulliMeasure (k + 2) k p := by
  simp [reflectedWalkKernel_apply]

/-- From `0`, the transition probability to `1` is `1`. -/
theorem reflectedWalkKernel_apply_zero_one (p : unitInterval) :
    reflectedWalkKernel p 0 {1} = 1 := by
  simp

/-- From `k + 1`, the transition probability to `k + 2` is `ENNReal.ofReal p`. -/
theorem reflectedWalkKernel_apply_succ_add_one (p : unitInterval) (k : ℕ) :
    reflectedWalkKernel p (k + 1) {k + 2} = ENNReal.ofReal p := by
  rw [reflectedWalkKernel_succ, bernoulliMeasure_apply_of_mem_of_notMem p
    (measurableSet_singleton _) (Set.mem_singleton _) (by simp)]
  exact ENNReal.ofReal_coe_nnreal.symm

/-- From `k + 1`, the transition probability to `k` is `ENNReal.ofReal (1 - (p : ℝ))`. -/
theorem reflectedWalkKernel_apply_succ_sub_one (p : unitInterval) (k : ℕ) :
    reflectedWalkKernel p (k + 1) {k} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [reflectedWalkKernel_succ, bernoulliMeasure_apply_of_notMem_of_mem p
    (measurableSet_singleton _) (by simp) (Set.mem_singleton _)]
  rw [← unitInterval.coe_symm_eq p,
    ← unitInterval.coe_toNNReal (unitInterval.symm p), ENNReal.ofReal_coe_nnreal]

/-- Singleton transition mass of `reflectedWalkKernel p` from state `k` to state `m`. -/
theorem reflectedWalkKernel_apply_singleton (p : unitInterval) (k m : ℕ) :
    reflectedWalkKernel p k {m} =
      if k = 0 then (if m = 1 then 1 else 0)
      else if m = k + 1 then ENNReal.ofReal p
      else if m = k - 1 then ENNReal.ofReal (1 - (p : ℝ)) else 0 := by
  cases k with
  | zero =>
    simp only [reflectedWalkKernel_zero, ↓reduceIte, Measure.dirac_apply' _
      (measurableSet_singleton _), Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    by_cases hm : 1 = m
    · simp [hm]
    · simp [hm, ne_comm.mp hm]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hm1 : m = k + 2
    · rw [hm1, ite_eq_left rfl]
      exact reflectedWalkKernel_apply_succ_add_one p k
    · by_cases hm2 : m = k
      · rw [ite_eq_right hm1, hm2, ite_eq_left rfl]
        exact reflectedWalkKernel_apply_succ_sub_one p k
      · rw [ite_eq_right hm1, ite_eq_right hm2, reflectedWalkKernel_succ,
          bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton _)]
        · simp [ne_comm.mp hm1]
        · simp [ne_comm.mp hm2]

/-- For `0 < (p : ℝ) < 1`, `reflectedWalkKernel p` is irreducible with respect to `Measure.count`
on `ℕ`. -/
theorem isIrreducible_count_reflectedWalkKernel (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : (reflectedWalkKernel p).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hup (n : ℕ) : (reflectedWalkKernel p).Reaches n (n + 1) := Kernel.reaches_of_pos <| by
    cases n with
    | zero =>
      rw [reflectedWalkKernel_apply_zero_one]
      exact zero_lt_one
    | succ k =>
      rw [reflectedWalkKernel_apply_succ_add_one]
      exact ENNReal.ofReal_pos.mpr hp0
  have hdown (n : ℕ) : (reflectedWalkKernel p).Reaches (n + 1) n := Kernel.reaches_of_pos <| by
    rw [reflectedWalkKernel_apply_succ_sub_one]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)
  intro a b
  rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Kernel.Reaches.refl a
    | succ k _ ih => exact ih.trans (hup k)
  · induction a, hba using Nat.le_induction with
    | base => exact Kernel.Reaches.refl b
    | succ k _ ih => exact (hdown k).trans ih

end Kernel

/-! ### 2. Explicit Stationary Distribution & Positive Recurrence (`0 < p < 1 / 2`) -/

section Stationary

/-- Real-valued geometric stationary weights on `ℕ` for `reflectedWalkKernel p`. -/
noncomputable def reflectedWalkStationaryRealWeight (p : unitInterval) : ℕ → ℝ
  | 0 => (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)))
  | k + 1 => (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2) * ((p : ℝ) / (1 - (p : ℝ))) ^ k

/-- Value of `reflectedWalkStationaryRealWeight` at `0`. -/
theorem reflectedWalkStationaryRealWeight_zero (p : unitInterval) :
    reflectedWalkStationaryRealWeight p 0 = (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ))) :=
  rfl

/-- Value of `reflectedWalkStationaryRealWeight` at `k + 1`. -/
theorem reflectedWalkStationaryRealWeight_succ (p : unitInterval) (k : ℕ) :
    reflectedWalkStationaryRealWeight p (k + 1) =
      (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2) * ((p : ℝ) / (1 - (p : ℝ))) ^ k :=
  rfl

/-- Nonnegativity of `reflectedWalkStationaryRealWeight` for `(p : ℝ) < 1 / 2`. -/
theorem reflectedWalkStationaryRealWeight_nonneg (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2)
    (k : ℕ) : 0 ≤ reflectedWalkStationaryRealWeight p k := by
  have h1p : 0 < 1 - (p : ℝ) := by linarith
  have h12p : 0 < 1 - 2 * (p : ℝ) := by linarith
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  cases k with
  | zero =>
    rw [reflectedWalkStationaryRealWeight_zero]
    positivity
  | succ k =>
    rw [reflectedWalkStationaryRealWeight_succ]
    positivity

/-- The stationary weights `ENNReal.ofReal (reflectedWalkStationaryRealWeight p k)` sum to `1`
when `(p : ℝ) < 1 / 2`. -/
theorem hasSum_reflectedWalkStationaryWeight (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2) :
    HasSum (fun k ↦ ENNReal.ofReal (reflectedWalkStationaryRealWeight p k)) 1 := by
  refine CompleteLattice.summable.hasSum_iff.mpr ?_
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have h12p_pos : 0 < 1 - 2 * (p : ℝ) := by linarith
  have hp_nonneg : 0 ≤ (p : ℝ) := p.2.1
  have hr_nonneg : 0 ≤ (p : ℝ) / (1 - (p : ℝ)) := div_nonneg hp_nonneg h1p_pos.le
  have hr_lt_one : (p : ℝ) / (1 - (p : ℝ)) < 1 := by
    rw [div_lt_one h1p_pos]
    linarith
  have h1mr_pos : 0 < 1 - (p : ℝ) / (1 - (p : ℝ)) := sub_pos.mpr hr_lt_one
  have hc_nonneg : 0 ≤ (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2) := by positivity
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have htail :
      ∑' k : ℕ, ENNReal.ofReal (reflectedWalkStationaryRealWeight p (k + 1)) =
        ENNReal.ofReal ((1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2) *
          (1 - (p : ℝ) / (1 - (p : ℝ)))⁻¹) := by
    have hpow (k : ℕ) :
        ENNReal.ofReal (reflectedWalkStationaryRealWeight p (k + 1)) =
          ENNReal.ofReal ((1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2)) *
            (ENNReal.ofReal ((p : ℝ) / (1 - (p : ℝ)))) ^ k := by
      rw [reflectedWalkStationaryRealWeight_succ, ENNReal.ofReal_mul hc_nonneg,
        ENNReal.ofReal_pow hr_nonneg]
    simp_rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_nonneg,
      ← ENNReal.ofReal_inv_of_pos h1mr_pos, ← ENNReal.ofReal_mul hc_nonneg]
  rw [htail, ← ENNReal.ofReal_add (reflectedWalkStationaryRealWeight_nonneg p hp12 0)
    (mul_nonneg hc_nonneg (inv_nonneg.mpr h1mr_pos.le))]
  have hreal :
      reflectedWalkStationaryRealWeight p 0 +
        (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2) *
          (1 - (p : ℝ) / (1 - (p : ℝ)))⁻¹ = 1 := by
    rw [reflectedWalkStationaryRealWeight_zero]
    have h1p_ne : 1 - (p : ℝ) ≠ 0 := h1p_pos.ne'
    have h12p_ne : 1 - 2 * (p : ℝ) ≠ 0 := h12p_pos.ne'
    have hdiv : 1 - (p : ℝ) / (1 - (p : ℝ)) = (1 - 2 * (p : ℝ)) / (1 - (p : ℝ)) := by
      field_simp
      ring
    rw [hdiv, inv_div]
    field_simp
    ring
  rw [hreal, ENNReal.ofReal_one]

/-- The explicit geometric stationary probability mass function on `ℕ` for `reflectedWalkKernel p`
when `(p : ℝ) < 1 / 2`: weight `(1 - 2 * p) / (2 * (1 - p))` at `0` and
`(1 - 2 * p) / (2 * (1 - p)^2) * (p / (1 - p))^k` at `k + 1`. -/
noncomputable def reflectedWalkStationaryPMF (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2) :
    PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (reflectedWalkStationaryRealWeight p k),
    hasSum_reflectedWalkStationaryWeight p hp12⟩

/-- Value of `reflectedWalkStationaryPMF` at `0`. -/
@[simp, grind =]
theorem reflectedWalkStationaryPMF_zero (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2) :
    reflectedWalkStationaryPMF p hp12 0 =
      ENNReal.ofReal ((1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)))) :=
  rfl

/-- Value of `reflectedWalkStationaryPMF` at `k + 1`. -/
@[simp, grind =]
theorem reflectedWalkStationaryPMF_succ (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2) (k : ℕ) :
    reflectedWalkStationaryPMF p hp12 (k + 1) =
      ENNReal.ofReal ((1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2) *
        ((p : ℝ) / (1 - (p : ℝ))) ^ k) :=
  rfl

/-- The explicit geometric stationary probability measure on `ℕ` for `reflectedWalkKernel p` when
`(p : ℝ) < 1 / 2`. -/
noncomputable def reflectedWalkStationary (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2) :
    Measure ℕ :=
  (reflectedWalkStationaryPMF p hp12).toMeasure

/-- Definitional unfolding of `Papers.arxiv_2407_11725.reflectedWalkStationary`. -/
theorem reflectedWalkStationary_def (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2) :
    reflectedWalkStationary p hp12 = (reflectedWalkStationaryPMF p hp12).toMeasure :=
  rfl

/-- `reflectedWalkStationary p hp12` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureReflectedWalkStationary (p : unitInterval)
    (hp12 : (p : ℝ) < 1 / 2) : IsProbabilityMeasure (reflectedWalkStationary p hp12) := by
  rw [reflectedWalkStationary_def]
  infer_instance

/-- Singleton evaluation of `Papers.arxiv_2407_11725.reflectedWalkStationary`. -/
@[simp, grind =]
theorem reflectedWalkStationary_apply_singleton (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2)
    (k : ℕ) : reflectedWalkStationary p hp12 {k} = reflectedWalkStationaryPMF p hp12 k := by
  rw [reflectedWalkStationary_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- For `(p : ℝ) < 1 / 2`, `reflectedWalkStationary p hp12` is invariant for
`reflectedWalkKernel p`. -/
theorem invariant_reflectedWalkStationary (p : unitInterval) (hp12 : (p : ℝ) < 1 / 2) :
    (reflectedWalkKernel p).Invariant (reflectedWalkStationary p hp12) := by
  rw [Kernel.invariant_iff_singleton]
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have h1p_ne : 1 - (p : ℝ) ≠ 0 := h1p_pos.ne'
  have hp_nonneg : 0 ≤ (p : ℝ) := p.2.1
  have hw0_nonneg : 0 ≤ (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ))) := by
    have : 0 ≤ 1 - 2 * (p : ℝ) := by linarith
    positivity
  have hwk_nonneg (k : ℕ) :
      0 ≤ (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2) * ((p : ℝ) / (1 - (p : ℝ))) ^ k := by
    have : 0 ≤ 1 - 2 * (p : ℝ) := by linarith
    positivity
  intro y
  rcases y with _ | y
  · rw [tsum_eq_single 1]
    · rw [reflectedWalkStationary_apply_singleton, reflectedWalkStationaryPMF_succ,
        reflectedWalkStationary_apply_singleton, reflectedWalkStationaryPMF_zero,
        reflectedWalkKernel_apply_succ_sub_one, ← ENNReal.ofReal_mul (hwk_nonneg 0)]
      congr 1
      field_simp
    · intro x hx
      rw [reflectedWalkKernel_apply_singleton]
      rcases x with _ | x
      · simp
      · have hx0 : 0 ≠ x := fun h ↦ hx (by omega)
        simp [hx0]
  · rcases y with _ | k
    · have hsum :
          ∑' x : ℕ, reflectedWalkStationary p hp12 {x} * reflectedWalkKernel p x {1} =
            ∑ x ∈ ({0, 2} : Finset ℕ),
              reflectedWalkStationary p hp12 {x} * reflectedWalkKernel p x {1} := by
        refine tsum_eq_sum fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [reflectedWalkKernel_apply_singleton]
        rcases x with _ | x
        · exact absurd rfl hx.1
        · have h2 : (1 : ℕ) ≠ x := by omega
          simp [h2]
      rw [hsum, Finset.sum_pair (by decide)]
      rw [reflectedWalkStationary_apply_singleton, reflectedWalkStationaryPMF_zero,
        reflectedWalkKernel_apply_zero_one, mul_one,
        reflectedWalkStationary_apply_singleton, reflectedWalkStationaryPMF_succ,
        reflectedWalkKernel_apply_succ_sub_one,
        reflectedWalkStationary_apply_singleton, reflectedWalkStationaryPMF_succ,
        ← ENNReal.ofReal_mul (hwk_nonneg 1),
        ← ENNReal.ofReal_add hw0_nonneg (mul_nonneg (hwk_nonneg 1) h1p_pos.le)]
      congr 1
      field_simp
      ring
    · have hsum :
          ∑' x : ℕ, reflectedWalkStationary p hp12 {x} * reflectedWalkKernel p x {k + 2} =
            ∑ x ∈ ({k + 1, k + 3} : Finset ℕ),
              reflectedWalkStationary p hp12 {x} * reflectedWalkKernel p x {k + 2} := by
        refine tsum_eq_sum fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [reflectedWalkKernel_apply_singleton]
        rcases x with _ | x
        · simp
        · have h1 : k ≠ x := by omega
          have h2 : k + 2 ≠ x := by omega
          simp [h1, h2]
      rw [hsum, Finset.sum_pair (by omega)]
      rw [reflectedWalkStationary_apply_singleton, reflectedWalkStationaryPMF_succ,
        reflectedWalkKernel_apply_succ_add_one p k,
        reflectedWalkStationary_apply_singleton, reflectedWalkStationaryPMF_succ,
        reflectedWalkKernel_apply_succ_sub_one p (k + 2),
        reflectedWalkStationary_apply_singleton, reflectedWalkStationaryPMF_succ,
        ← ENNReal.ofReal_mul (hwk_nonneg k), ← ENNReal.ofReal_mul (hwk_nonneg (k + 2)),
        ← ENNReal.ofReal_add (mul_nonneg (hwk_nonneg k) hp_nonneg)
          (mul_nonneg (hwk_nonneg (k + 2)) h1p_pos.le)]
      congr 1
      set r := (p : ℝ) / (1 - (p : ℝ))
      set c := (1 - 2 * (p : ℝ)) / (2 * (1 - (p : ℝ)) ^ 2)
      have hr2 : r ^ (k + 2) = r ^ k * r ^ 2 := by rw [pow_add]
      have hr1 : r ^ (k + 1) = r ^ k * r := by rw [pow_succ]
      rw [hr2, hr1]
      have hmid : (p : ℝ) + r ^ 2 * (1 - (p : ℝ)) = r := by
        dsimp only [r]
        field_simp
        ring
      calc
        c * r ^ k * (p : ℝ) + c * (r ^ k * r ^ 2) * (1 - (p : ℝ))
            = c * r ^ k * ((p : ℝ) + r ^ 2 * (1 - (p : ℝ))) := by ring
        _ = c * (r ^ k * r) := by rw [hmid]; ring

/-- For `0 < (p : ℝ) < 1 / 2`, every state `x : ℕ` is positive recurrent for
`reflectedWalkKernel p`. -/
theorem reflectedWalkKernel_isPositiveRecurrent (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp12 : (p : ℝ) < 1 / 2) (x : ℕ) : (reflectedWalkKernel p).IsPositiveRecurrent x := by
  have : (reflectedWalkKernel p).IsIrreducible Measure.count :=
    isIrreducible_count_reflectedWalkKernel p hp0 (by linarith)
  exact (invariant_reflectedWalkStationary p hp12).isPositiveRecurrent_of_isIrreducible x

/-- For `0 < (p : ℝ) < 1 / 2`, almost every trajectory of the Markov chain started at `1` visits
every state `m : ℕ` infinitely often. -/
theorem ae_infinite_reflectedWalkKernel_visits (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp12 : (p : ℝ) < 1 / 2) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac 1) (reflectedWalkKernel p),
      ∀ m : ℕ, {n | ω n = m}.Infinite := by
  have : (reflectedWalkKernel p).IsIrreducible Measure.count :=
    isIrreducible_count_reflectedWalkKernel p hp0 (by linarith)
  have hrec := (reflectedWalkKernel_isPositiveRecurrent p hp0 hp12 1).isRecurrent
  exact hrec.ae_forall_infinite_setOf_eq (Measure.dirac 1)

end Stationary

/-! ### 3. General `IsReflectedRandomWalk`, Markov Identification, and Recurrence -/

section ReflectedWalk

/-- Predicate characterizing a reflected random walk `B` with step probability `p` driven by
independent `{-1, +1}`-valued increments `Z`: for `n ≥ 1`, `Z n` is measurable and takes values in
`{-1, 1}` with `P(Z n = 1) = p`, `(Z (n + 1))_{n ≥ 0}` are mutually independent, `B 1 = 1`, and
`B (n + 1) = |B n + Z (n + 1)|`. -/
def IsReflectedRandomWalk {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (P : Measure Ω)
    (B Z : ℕ → Ω → ℝ) : Prop :=
  (∀ n ≥ 1, Measurable (Z n)) ∧
  (∀ n ≥ 1, Measurable (B n)) ∧
  (∀ n ≥ 1, ∀ ω, Z n ω = 1 ∨ Z n ω = -1) ∧
  iIndepFun (fun n : ℕ ↦ Z (n + 1)) P ∧
  (∀ n ≥ 1, P.real {ω | Z n ω = 1} = p) ∧
  (∀ ω, B 1 ω = 1) ∧
  ∀ n ≥ 1, ∀ ω, B (n + 1) ω = |B n ω + Z (n + 1) ω|

/-- Definitional unfolding of `Papers.arxiv_2407_11725.IsReflectedRandomWalk`. -/
theorem isReflectedRandomWalk_def {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (P : Measure Ω)
    (B Z : ℕ → Ω → ℝ) :
    IsReflectedRandomWalk p P B Z ↔
      (∀ n ≥ 1, Measurable (Z n)) ∧
      (∀ n ≥ 1, Measurable (B n)) ∧
      (∀ n ≥ 1, ∀ ω, Z n ω = 1 ∨ Z n ω = -1) ∧
      iIndepFun (fun n : ℕ ↦ Z (n + 1)) P ∧
      (∀ n ≥ 1, P.real {ω | Z n ω = 1} = p) ∧
      (∀ ω, B 1 ω = 1) ∧
      ∀ n ≥ 1, ∀ ω, B (n + 1) ω = |B n ω + Z (n + 1) ω| :=
  Iff.rfl

/-- Equivalence characterization of `Papers.arxiv_2407_11725.IsReflectedRandomWalk`. -/
@[simp, grind =]
theorem isReflectedRandomWalk_iff {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (P : Measure Ω)
    (B Z : ℕ → Ω → ℝ) :
    IsReflectedRandomWalk p P B Z ↔
      (∀ n ≥ 1, Measurable (Z n)) ∧
      (∀ n ≥ 1, Measurable (B n)) ∧
      (∀ n ≥ 1, ∀ ω, Z n ω = 1 ∨ Z n ω = -1) ∧
      iIndepFun (fun n : ℕ ↦ Z (n + 1)) P ∧
      (∀ n ≥ 1, P.real {ω | Z n ω = 1} = p) ∧
      (∀ ω, B 1 ω = 1) ∧
      ∀ n ≥ 1, ∀ ω, B (n + 1) ω = |B n ω + Z (n + 1) ω| :=
  Iff.rfl

/-- Natural-number projection of a real-valued reflected walk `B` at time `n`, equal to
`Int.toNat ⌊B n ω⌋` for `n ≥ 1` and `0` at `n = 0`. -/
noncomputable def reflectedNatVal {Ω : Type*} (B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  if 1 ≤ n then Int.toNat ⌊B n ω⌋ else 0

/-- Definitional unfolding of `Papers.arxiv_2407_11725.reflectedNatVal`. -/
theorem reflectedNatVal_def {Ω : Type*} (B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    reflectedNatVal B n ω = if 1 ≤ n then Int.toNat ⌊B n ω⌋ else 0 :=
  rfl

/-- At `n = 0`, `reflectedNatVal B 0 ω = 0`. -/
@[simp, grind =]
theorem reflectedNatVal_zero {Ω : Type*} (B : ℕ → Ω → ℝ) (ω : Ω) :
    reflectedNatVal B 0 ω = 0 := by
  simp [reflectedNatVal_def]

/-- For `1 ≤ n`, `reflectedNatVal B n ω = Int.toNat ⌊B n ω⌋`. -/
theorem reflectedNatVal_of_one_le {Ω : Type*} (B : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    reflectedNatVal B n ω = Int.toNat ⌊B n ω⌋ := by
  simp [reflectedNatVal_def, hn]

namespace IsReflectedRandomWalk

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} {P : Measure Ω} {B Z : ℕ → Ω → ℝ}

/-- Each increment `Z n` (`n ≥ 1`) of a reflected random walk is measurable. -/
theorem measurable_Z (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (Z n) :=
  h.1 n hn

/-- Each position `B n` (`n ≥ 1`) of a reflected random walk is measurable. -/
theorem measurable_B (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (B n) :=
  h.2.1 n hn

/-- Each increment `Z n` (`n ≥ 1`) takes values in `{-1, 1}`. -/
theorem eq_one_or_eq_neg_one (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    Z n ω = 1 ∨ Z n ω = -1 :=
  h.2.2.1 n hn ω

/-- The shifted increment sequence `n ↦ Z (n + 1)` is mutually independent under `P`. -/
theorem iIndepFun (h : IsReflectedRandomWalk p P B Z) :
    ProbabilityTheory.iIndepFun (fun n : ℕ ↦ Z (n + 1)) P :=
  h.2.2.2.1

/-- For `n ≥ 1`, `P.real {ω | Z n ω = 1} = p`. -/
theorem measureReal_eq_one (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | Z n ω = 1} = p :=
  h.2.2.2.2.1 n hn

/-- At `n = 1`, `B 1 ω = 1` for all `ω`. -/
theorem base (h : IsReflectedRandomWalk p P B Z) (ω : Ω) : B 1 ω = 1 :=
  h.2.2.2.2.2.1 ω

/-- For `n ≥ 1`, `B (n + 1) ω = |B n ω + Z (n + 1) ω|`. -/
theorem step (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    B (n + 1) ω = |B n ω + Z (n + 1) ω| :=
  h.2.2.2.2.2.2 n hn ω

/-- Under a probability measure, the upward step probability `p` lies in `[0, 1]`. -/
theorem mem_unitInterval [IsProbabilityMeasure P] (h : IsReflectedRandomWalk p P B Z) :
    p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← h.measureReal_eq_one le_rfl]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For every `n ≥ 1` and `ω : Ω`, `B n ω` equals the cast of a natural number. -/
theorem exists_nat (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∃ k : ℕ, B n ω = (k : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by simp [h.base ω]⟩
  | succ m hm ih =>
    obtain ⟨k, hk⟩ := ih
    rw [h.step hm ω, hk]
    rcases h.eq_one_or_eq_neg_one (Nat.le_add_left 1 m) ω with hz | hz
    · refine ⟨k + 1, ?_⟩
      rw [hz, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)]
    · cases k with
      | zero => exact ⟨1, by simp [hz]⟩
      | succ k =>
        refine ⟨k, ?_⟩
        rw [hz, Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + -1 = (k : ℝ) by ring,
          abs_of_nonneg (Nat.cast_nonneg k)]

/-- For `n ≥ 1`, `0 ≤ B n ω`. -/
theorem nonneg (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    0 ≤ B n ω := by
  obtain ⟨k, hk⟩ := h.exists_nat hn ω
  rw [hk]
  exact Nat.cast_nonneg k

/-- For `n ≥ 1`, casting `reflectedNatVal B n ω` back to `ℝ` recovers `B n ω`. -/
theorem coe_reflectedNatVal (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ((reflectedNatVal B n ω : ℕ) : ℝ) = B n ω := by
  obtain ⟨k, hk⟩ := h.exists_nat hn ω
  rw [reflectedNatVal_of_one_le B hn ω, hk, Int.floor_natCast, Int.toNat_natCast]

/-- For every `n : ℕ`, `reflectedNatVal B n` is measurable. -/
theorem measurable_reflectedNatVal (h : IsReflectedRandomWalk p P B Z) (n : ℕ) :
    Measurable (reflectedNatVal B n) := by
  by_cases hn : 1 ≤ n
  · have heq : reflectedNatVal B n = fun ω ↦ Int.toNat ⌊B n ω⌋ := by
      ext ω
      exact reflectedNatVal_of_one_le B hn ω
    rw [heq]
    exact Measurable.comp (g := Int.toNat) Measurable.of_discrete
      (Measurable.comp (Int.measurable_floor (R := ℝ)) (h.measurable_B hn))
  · have hn0 : n = 0 := by omega
    subst hn0
    have heq : reflectedNatVal B 0 = fun _ ↦ 0 := funext (reflectedNatVal_zero B)
    rw [heq]
    exact measurable_const

/-- At `n = 1`, `reflectedNatVal B 1 ω = 1`. -/
theorem reflectedNatVal_one (h : IsReflectedRandomWalk p P B Z) (ω : Ω) :
    reflectedNatVal B 1 ω = 1 := by
  apply Nat.cast_injective (R := ℝ)
  rw [h.coe_reflectedNatVal le_rfl ω, h.base ω, Nat.cast_one]

/-- Natural-number transition recurrence for `reflectedNatVal B` at `n ≥ 1`. -/
theorem reflectedNatVal_succ (h : IsReflectedRandomWalk p P B Z) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    reflectedNatVal B (n + 1) ω =
      if reflectedNatVal B n ω = 0 then 1
      else if Z (n + 1) ω = 1 then reflectedNatVal B n ω + 1
      else reflectedNatVal B n ω - 1 := by
  apply Nat.cast_injective (R := ℝ)
  rw [h.coe_reflectedNatVal (Nat.le_trans hn (Nat.le_succ n)) ω, h.step hn ω,
    ← h.coe_reflectedNatVal hn ω]
  set k := reflectedNatVal B n ω
  rcases h.eq_one_or_eq_neg_one (Nat.le_add_left 1 n) ω with hz | hz
  · cases k with
    | zero => simp [hz]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, hz, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (by positivity)]
  · cases k with
    | zero => simp [hz]
    | succ k =>
      have hz_ne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [Nat.succ_ne_zero, ↓reduceIte, hz, ite_eq_right hz_ne, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + -1 = (k : ℝ) by ring]
      rw [abs_of_nonneg (Nat.cast_nonneg k)]

end Projections

section MarkovLaw

private noncomputable def walkState : ℕ → (ℕ → ℝ) → ℕ
  | 0, _ => 1
  | m + 1, z =>
    let prev := walkState m z
    if prev = 0 then 1 else if z (m + 1) = 1 then prev + 1 else prev - 1

private lemma walkState_eq_reflectedNatVal {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} {P : Measure Ω}
    {B Z : ℕ → Ω → ℝ} (h : IsReflectedRandomWalk p P B Z) (m : ℕ) (ω : Ω) :
    walkState m (fun k ↦ Z (k + 1) ω) = reflectedNatVal B (m + 1) ω := by
  induction m with
  | zero => exact (h.reflectedNatVal_one ω).symm
  | succ m ih =>
    simp only [walkState, ih]
    exact (h.reflectedNatVal_succ (Nat.succ_le_succ (Nat.zero_le m)) ω).symm

private lemma walkState_congr_range {m n : ℕ} (hmn : m ≤ n) {z₁ z₂ : ℕ → ℝ}
    (hz : ∀ k ∈ Finset.range (n + 1), z₁ k = z₂ k) :
    walkState m z₁ = walkState m z₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : m ≤ n := Nat.le_of_succ_le hmn
    have hm1 : m + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)
    simp only [walkState, ih hm, hz (m + 1) hm1]

private lemma measurable_walkState_finset (n m : ℕ) :
    Measurable fun u : (Finset.range (n + 1)) → ℝ ↦
      walkState m (fun k ↦ if hk : k ∈ Finset.range (n + 1) then u ⟨k, hk⟩ else 0) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hstep :
        Measurable fun u : (Finset.range (n + 1)) → ℝ ↦
          if hk : m + 1 ∈ Finset.range (n + 1) then u ⟨m + 1, hk⟩ else 0 := by
      by_cases hk : m + 1 ∈ Finset.range (n + 1)
      · simp only [hk, ↓reduceDIte]
        exact measurable_pi_apply (⟨m + 1, hk⟩ : Finset.range (n + 1))
      · simp only [hk, ↓reduceDIte]
        exact measurable_const
    have hp0 : MeasurableSet {u : (Finset.range (n + 1)) → ℝ |
        walkState m (fun k ↦ if hk : k ∈ Finset.range (n + 1) then u ⟨k, hk⟩ else 0) = 0} :=
      ih (measurableSet_singleton 0)
    have hz1 : MeasurableSet {u : (Finset.range (n + 1)) → ℝ |
        (if hk : m + 1 ∈ Finset.range (n + 1) then u ⟨m + 1, hk⟩ else 0) = 1} :=
      hstep (measurableSet_singleton 1)
    have hadd : Measurable fun u : (Finset.range (n + 1)) → ℝ ↦
        walkState m (fun k ↦ if hk : k ∈ Finset.range (n + 1) then u ⟨k, hk⟩ else 0) + 1 :=
      Measurable.comp (g := fun k : ℕ ↦ k + 1) Measurable.of_discrete ih
    have hsub : Measurable fun u : (Finset.range (n + 1)) → ℝ ↦
        walkState m (fun k ↦ if hk : k ∈ Finset.range (n + 1) then u ⟨k, hk⟩ else 0) - 1 :=
      Measurable.comp (g := fun k : ℕ ↦ k - 1) Measurable.of_discrete ih
    exact Measurable.ite hp0 measurable_const (Measurable.ite hz1 hadd hsub)

private lemma indepFun_prefix_next {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} {P : Measure Ω}
    {B Z : ℕ → Ω → ℝ} (h : IsReflectedRandomWalk p P B Z) (n : ℕ) :
    IndepFun (fun ω (i : Fin (n + 1)) ↦ reflectedNatVal B (i.1 + 1) ω) (Z (n + 2)) P := by
  let S : Finset ℕ := Finset.range (n + 1)
  let T : Finset ℕ := {n + 1}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]
    exact lt_irrefl (n + 1)
  have hZ_meas (k : ℕ) : Measurable (fun ω ↦ Z (k + 1) ω) :=
    h.measurable_Z (Nat.succ_le_succ (Nat.zero_le k))
  have hind := h.iIndepFun.indepFun_finset S T hST hZ_meas
  let φ : (S → ℝ) → (Fin (n + 1) → ℕ) := fun u i ↦
    walkState i.1 (fun k ↦ if hk : k ∈ S then u ⟨k, hk⟩ else 0)
  let ψ : (T → ℝ) → ℝ := fun v ↦ v (⟨n + 1, Finset.mem_singleton_self (n + 1)⟩ : T)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ measurable_walkState_finset n i.1
  have hψ : Measurable ψ :=
    measurable_pi_apply (⟨n + 1, Finset.mem_singleton_self (n + 1)⟩ : T)
  have hcomp := hind.comp hφ hψ
  have hleft : (φ ∘ fun ω (i : S) ↦ Z (i.1 + 1) ω) =
      fun ω (i : Fin (n + 1)) ↦ reflectedNatVal B (i.1 + 1) ω := by
    ext ω i
    simp only [Function.comp_apply, φ]
    rw [walkState_congr_range (z₂ := fun k ↦ Z (k + 1) ω)
      (Nat.lt_succ_iff.mp i.isLt) (fun k hk ↦ dite_eq_left hk)]
    exact walkState_eq_reflectedNatVal h i.1 ω
  have hright : (ψ ∘ fun ω (i : T) ↦ Z (i.1 + 1) ω) = Z (n + 2) := rfl
  rwa [hleft, hright] at hcomp

private lemma reflectedNatVal_succ_eq_iff {Ω : Type*} [MeasurableSpace Ω] {p : ℝ}
    {P : Measure Ω} {B Z : ℕ → Ω → ℝ} (h : IsReflectedRandomWalk p P B Z) {n k' nxt : ℕ}
    {ω : Ω} (hk : reflectedNatVal B (n + 1) ω = k' + 1) :
    reflectedNatVal B (n + 2) ω = nxt ↔
      (nxt = k' + 2 ∧ Z (n + 2) ω = 1) ∨ (nxt = k' ∧ Z (n + 2) ω = -1) := by
  have hn1 := h.reflectedNatVal_succ (Nat.succ_le_succ (Nat.zero_le n)) ω
  rw [hn1, hk, ite_eq_right (Nat.succ_ne_zero k')]
  rcases h.eq_one_or_eq_neg_one (n := n + 2) (by omega) ω with hz | hz
  · rw [ite_eq_left hz, hz]
    constructor
    · intro heq; exact Or.inl ⟨heq.symm, rfl⟩
    · rintro (⟨heq, _⟩ | ⟨_, hneg⟩)
      · exact heq.symm
      · norm_num at hneg
  · have hzne : Z (n + 2) ω ≠ 1 := by rw [hz]; norm_num
    rw [ite_eq_right hzne, Nat.add_sub_cancel, hz]
    constructor
    · intro heq; exact Or.inr ⟨heq.symm, rfl⟩
    · rintro (⟨_, hpos⟩ | ⟨heq, _⟩)
      · norm_num at hpos
      · exact heq.symm

private lemma measure_prefix_inter_step_eq {Ω : Type*} [MeasurableSpace Ω] {p : ℝ}
    {P : Measure Ω} {B Z : ℕ → Ω → ℝ} (h : IsReflectedRandomWalk p P B Z) (n : ℕ)
    (wInit : Fin (n + 1) → ℕ) (c : ℝ) :
    P ({ω | ∀ i : Fin (n + 1), reflectedNatVal B (i.1 + 1) ω = wInit i} ∩
        {ω | Z (n + 2) ω = c}) =
      P {ω | ∀ i : Fin (n + 1), reflectedNatVal B (i.1 + 1) ω = wInit i} *
        P {ω | Z (n + 2) ω = c} := by
  have hEInit :
      {ω | ∀ i : Fin (n + 1), reflectedNatVal B (i.1 + 1) ω = wInit i} =
        (fun ω (i : Fin (n + 1)) ↦ reflectedNatVal B (i.1 + 1) ω) ⁻¹' {wInit} := by
    ext ω; simp [funext_iff]
  have hpre : Z (n + 2) ⁻¹' {c} = {ω | Z (n + 2) ω = c} := rfl
  have heq := (indepFun_prefix_next h n).measure_inter_preimage_eq_mul {wInit} {c}
    (measurableSet_singleton wInit) (measurableSet_singleton c)
  rw [hEInit, ← hpre, heq]

/-- A reflected random walk `B` with step probability `p ∈ [0, 1]` shifted to `ℕ`-valued
positions `n ↦ reflectedNatVal B (n + 1)` has path law `markovChainLaw (Measure.dirac 1)
(reflectedWalkKernel ⟨p, hp0, hp1⟩)`. -/
theorem hasLaw_markovChainLaw {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B Z : ℕ → Ω → ℝ} (h : IsReflectedRandomWalk p P B Z)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasLaw (fun ω n ↦ reflectedNatVal B (n + 1) ω)
      (markovChainLaw (Measure.dirac 1) (reflectedWalkKernel ⟨p, hp0, hp1⟩)) P := by
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  let κ := reflectedWalkKernel pI
  let X : ℕ → Ω → ℕ := fun n ω ↦ reflectedNatVal B (n + 1) ω
  have hX_meas (n : ℕ) : Measurable (X n) := h.measurable_reflectedNatVal (n + 1)
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (Measure.dirac 1) κ
    (fun n ↦ (hX_meas n).aemeasurable)]
  intro n w
  rw [prefixLaw_singleton_eq_measure (fun n ↦ (hX_meas n).aemeasurable) w]
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    by_cases hw : w 0 = 1
    · have huniv : {ω | ∀ i : Fin 1, X i.1 ω = w i} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro i
        rw [Fin.fin_one_eq_zero i, hw]
        exact h.reflectedNatVal_one ω
      rw [huniv, measure_univ, ite_eq_left hw.symm]
    · have hempty : {ω | ∀ i : Fin 1, X i.1 ω = w i} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨0, fun heq ↦ hw (heq.symm.trans (h.reflectedNatVal_one ω))⟩
      rw [hempty, measure_empty, ite_eq_right (Ne.symm hw)]
  | succ n ih =>
    let wInit : Fin (n + 1) → ℕ := Fin.init w
    let EInit : Set Ω := {ω | ∀ i : Fin (n + 1), X i.1 ω = wInit i}
    let k := w (Fin.last n).castSucc
    let nxt := w (Fin.last (n + 1))
    have hE_split : {ω | ∀ i : Fin (n + 2), X i.1 ω = w i} =
        EInit ∩ {ω | X (n + 1) ω = nxt} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, EInit, wInit, nxt]
      exact ⟨fun hw ↦ ⟨fun i ↦ hw i.castSucc, hw (Fin.last (n + 1))⟩,
        fun ⟨hi, hn⟩ i ↦ Fin.lastCases hn hi i⟩
    have hprod_split :
        (Measure.dirac (1 : ℕ)) {w 0} * ∏ i : Fin (n + 1), κ (w i.castSucc) {w i.succ} =
          ((Measure.dirac (1 : ℕ)) {wInit 0} * ∏ i : Fin n, κ (wInit i.castSucc) {wInit i.succ}) *
            κ k {nxt} := by
      rw [Fin.prod_univ_castSucc, ← mul_assoc]; rfl
    rw [hprod_split, ← ih wInit, hE_split]
    have hX_last (ω : Ω) (hω : ω ∈ EInit) : X n ω = k := hω (Fin.last n)
    have hZ_prob_one : P {ω | Z (n + 2) ω = 1} = ENNReal.ofReal p := by
      rw [← h.measureReal_eq_one (n := n + 2) (by omega), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P _)]
    have hZ_prob_neg_one : P {ω | Z (n + 2) ω = -1} = ENNReal.ofReal (1 - p) := by
      have hcompl : {ω | Z (n + 2) ω = -1} = {ω | Z (n + 2) ω = 1}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        rcases h.eq_one_or_eq_neg_one (n := n + 2) (by omega) ω with hz | hz <;>
          simp [hz] <;> norm_num
      have hZ_meas1 : MeasurableSet {ω | Z (n + 2) ω = 1} :=
        (h.measurable_Z (by omega)) (measurableSet_singleton 1)
      rw [hcompl, measure_compl hZ_meas1 (measure_ne_top P _), measure_univ, hZ_prob_one,
        ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp0]
    cases hk : k with
    | zero =>
      by_cases hnxt : nxt = 1
      · have hinter : EInit ∩ {ω | X (n + 1) ω = nxt} = EInit := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro hω
          have hn1 := h.reflectedNatVal_succ (Nat.succ_le_succ (Nat.zero_le n)) ω
          have hk0 : reflectedNatVal B (n + 1) ω = 0 := hk ▸ hX_last ω hω
          change reflectedNatVal B (n + 2) ω = nxt
          rw [hn1, hk0, ite_eq_left rfl, hnxt]
        rw [hinter, hnxt, reflectedWalkKernel_apply_zero_one, mul_one]
      · have hinter : EInit ∩ {ω | X (n + 1) ω = nxt} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro hω hnx
          have hn1 := h.reflectedNatVal_succ (Nat.succ_le_succ (Nat.zero_le n)) ω
          have hk0 : reflectedNatVal B (n + 1) ω = 0 := hk ▸ hX_last ω hω
          change reflectedNatVal B (n + 2) ω = nxt at hnx
          rw [hn1, hk0, ite_eq_left rfl] at hnx
          exact hnxt hnx.symm
        have hzero : κ 0 {nxt} = 0 := by rw [reflectedWalkKernel_apply_singleton]; simp [hnxt]
        rw [hinter, measure_empty, hzero, mul_zero]
    | succ k' =>
      by_cases hnxt1 : nxt = k' + 2
      · have hinter : EInit ∩ {ω | X (n + 1) ω = nxt} = EInit ∩ {ω | Z (n + 2) ω = 1} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact and_congr_right fun hω ↦ by
            rw [reflectedNatVal_succ_eq_iff h (hk ▸ hX_last ω hω)]
            simp [hnxt1]
        rw [hinter, measure_prefix_inter_step_eq h n wInit 1, hZ_prob_one, hnxt1]
        exact congrArg (P EInit * ·) (reflectedWalkKernel_apply_succ_add_one pI k').symm
      · by_cases hnxt2 : nxt = k'
        · have hinter : EInit ∩ {ω | X (n + 1) ω = nxt} = EInit ∩ {ω | Z (n + 2) ω = -1} := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
            exact and_congr_right fun hω ↦ by
              rw [reflectedNatVal_succ_eq_iff h (hk ▸ hX_last ω hω)]
              simp [hnxt2]
          rw [hinter, measure_prefix_inter_step_eq h n wInit (-1), hZ_prob_neg_one, hnxt2]
          exact congrArg (P EInit * ·) (reflectedWalkKernel_apply_succ_sub_one pI k').symm
        · have hinter : EInit ∩ {ω | X (n + 1) ω = nxt} = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_and]
            intro hω hnx
            have hcases := (reflectedNatVal_succ_eq_iff h (hk ▸ hX_last ω hω)).mp hnx
            rcases hcases with ⟨h1, _⟩ | ⟨h2, _⟩ <;> contradiction
          have hzero : κ (k' + 1) {nxt} = 0 := by
            rw [reflectedWalkKernel_apply_singleton]; simp [hnxt1, hnxt2]
          rw [hinter, measure_empty, hzero, mul_zero]

/-- Any two reflected random walks with the same upward step probability `p` have the same
shifted path law `(B 1, B 2, ...)`. -/
theorem pathLaw_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {p : ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {B₁ Z₁ : ℕ → Ω₁ → ℝ} {B₂ Z₂ : ℕ → Ω₂ → ℝ}
    (h₁ : IsReflectedRandomWalk p P₁ B₁ Z₁) (h₂ : IsReflectedRandomWalk p P₂ B₂ Z₂) :
    pathLaw P₁ (fun k ω ↦ B₁ (k + 1) ω) = pathLaw P₂ (fun k ω ↦ B₂ (k + 1) ω) := by
  have hp := h₁.mem_unitInterval
  have hlaw₁ := h₁.hasLaw_markovChainLaw hp.1 hp.2
  have hlaw₂ := h₂.hasLaw_markovChainLaw hp.1 hp.2
  let ψ : (ℕ → ℕ) → (ℕ → ℝ) := fun x k ↦ (x k : ℝ)
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun k ↦ Measurable.of_discrete.comp (measurable_pi_apply k)
  have hf₁ : Measurable (fun ω k ↦ reflectedNatVal B₁ (k + 1) ω) :=
    measurable_pi_iff.mpr fun k ↦ h₁.measurable_reflectedNatVal (k + 1)
  have hf₂ : Measurable (fun ω k ↦ reflectedNatVal B₂ (k + 1) ω) :=
    measurable_pi_iff.mpr fun k ↦ h₂.measurable_reflectedNatVal (k + 1)
  have hc₁ : ψ ∘ (fun ω k ↦ reflectedNatVal B₁ (k + 1) ω) = fun ω k ↦ B₁ (k + 1) ω := by
    ext ω k
    exact h₁.coe_reflectedNatVal (Nat.succ_le_succ (Nat.zero_le k)) ω
  have hc₂ : ψ ∘ (fun ω k ↦ reflectedNatVal B₂ (k + 1) ω) = fun ω k ↦ B₂ (k + 1) ω := by
    ext ω k
    exact h₂.coe_reflectedNatVal (Nat.succ_le_succ (Nat.zero_le k)) ω
  rw [pathLaw_def, pathLaw_def, ← hc₁, ← hc₂, ← Measure.map_map hψ hf₁, ← Measure.map_map hψ hf₂,
    hlaw₁.map_eq, hlaw₂.map_eq]

/-- Any two reflected random walks with the same upward step probability `p` have the same
finite-dimensional prefix laws `(B 1, ..., B n)`. -/
theorem prefixLaw_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {p : ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {B₁ Z₁ : ℕ → Ω₁ → ℝ} {B₂ Z₂ : ℕ → Ω₂ → ℝ}
    (h₁ : IsReflectedRandomWalk p P₁ B₁ Z₁) (h₂ : IsReflectedRandomWalk p P₂ B₂ Z₂) (n : ℕ) :
    prefixLaw P₁ (fun k ω ↦ B₁ (k + 1) ω) n = prefixLaw P₂ (fun k ω ↦ B₂ (k + 1) ω) n := by
  have hB₁ : AEMeasurable (fun ω k ↦ B₁ (k + 1) ω) P₁ :=
    (measurable_pi_iff.mpr fun k ↦ h₁.measurable_B (Nat.succ_le_succ (Nat.zero_le k))).aemeasurable
  have hB₂ : AEMeasurable (fun ω k ↦ B₂ (k + 1) ω) P₂ :=
    (measurable_pi_iff.mpr fun k ↦ h₂.measurable_B (Nat.succ_le_succ (Nat.zero_le k))).aemeasurable
  rw [← map_prefixProj_pathLaw P₁ hB₁ n, ← map_prefixProj_pathLaw P₂ hB₂ n, h₁.pathLaw_eq h₂]

end MarkovLaw

section Recurrence

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} {P : Measure Ω} {B Z : ℕ → Ω → ℝ}

/-- For `0 < p < 1 / 2`, almost every trajectory of a reflected random walk visits every natural
number `m : ℕ` infinitely often. -/
theorem ae_infinite_visits [IsProbabilityMeasure P] (h : IsReflectedRandomWalk p P B Z)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite := by
  let pI : unitInterval := ⟨p, hp0.le, by linarith⟩
  have hlaw := h.hasLaw_markovChainLaw pI.2.1 pI.2.2
  have hae := ae_infinite_reflectedWalkKernel_visits pI hp0 hp12
  have hmeas : MeasurableSet {x : ℕ → ℕ | ∀ m : ℕ, {n | x n = m}.Infinite} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m ↦ measurableSet_setOf_infinite_setOf_eq
      (fun n ↦ measurable_pi_apply n) (measurableSet_singleton m)
  rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable hmeas] at hae
  filter_upwards [hae] with ω hω m
  refine Set.Infinite.mono (s := (fun n ↦ n + 1) '' {n | reflectedNatVal B (n + 1) ω = m}) ?_ ?_
  · rintro _ ⟨n, hn, rfl⟩
    refine ⟨Nat.le_add_left 1 n, ?_⟩
    rw [← h.coe_reflectedNatVal (Nat.le_add_left 1 n) ω]
    exact congrArg Nat.cast hn
  · exact (hω m).image Nat.succ_injective.injOn

/-- The event that a reflected random walk visits `(m : ℝ)` infinitely often is measurable. -/
theorem measurableSet_infinitelyOften_eq (h : IsReflectedRandomWalk p P B Z) (m : ℕ) :
    MeasurableSet (⋂ k ≥ 1, ⋃ n ≥ k, {ω | B n ω = (m : ℝ)}) :=
  MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
    MeasurableSet.biUnion (Set.to_countable _) fun n hn ↦
      (h.measurable_B (le_trans (by omega) hn)) (measurableSet_singleton (m : ℝ))

omit [MeasurableSpace Ω] in
/-- The event `{ω | {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite}` coincides with
`⋂ k ≥ 1, ⋃ n ≥ k, {ω | B n ω = (m : ℝ)}`. -/
theorem setOf_infinite_eq_biInter_biUnion (B : ℕ → Ω → ℝ) (m : ℕ) :
    {ω | {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite} =
      ⋂ k ≥ 1, ⋃ n ≥ k, {ω | B n ω = (m : ℝ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
  constructor
  · intro hinf k _
    obtain ⟨n, hn, hkn⟩ := hinf.exists_gt k
    exact ⟨n, hkn.le, hn.2⟩
  · intro hforall
    refine Set.infinite_of_forall_exists_gt fun k ↦ ?_
    obtain ⟨n, hn_ge, hBn⟩ := hforall (k + 1) (Nat.le_add_left 1 k)
    exact ⟨n, ⟨by omega, hBn⟩, by omega⟩

/-- The event `{ω | {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite}` is measurable. -/
theorem measurableSet_infinite_setOf_eq (h : IsReflectedRandomWalk p P B Z) (m : ℕ) :
    MeasurableSet {ω | {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite} := by
  rw [setOf_infinite_eq_biInter_biUnion]
  exact h.measurableSet_infinitelyOften_eq m

/-- For `0 < p < 1 / 2` and any natural number `m : ℕ`, the event that `{n | 1 ≤ n ∧ B n ω = m}`
is infinite has probability `1`. -/
theorem prob_infinite_setOf_eq_one [IsProbabilityMeasure P] (h : IsReflectedRandomWalk p P B Z)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (m : ℕ) :
    P {ω | {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite} = 1 := by
  have hmeas := h.measurableSet_infinite_setOf_eq m
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite} := by
    filter_upwards [h.ae_infinite_visits hp0 hp12] with ω hω
    exact hω m
  have hnull : P {ω | {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite}ᶜ = 0 := ae_iff.mp hae
  rw [prob_compl_eq_one_sub hmeas] at hnull
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hnull)

/-- For `0 < p < 1 / 2` and any natural number `m : ℕ`, a reflected random walk visits `(m : ℝ)`
infinitely often with probability `1`. -/
theorem prob_infinitelyOften_eq_one [IsProbabilityMeasure P] (h : IsReflectedRandomWalk p P B Z)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (m : ℕ) :
    P (⋂ k ≥ 1, ⋃ n ≥ k, {ω | B n ω = (m : ℝ)}) = 1 := by
  rw [← setOf_infinite_eq_biInter_biUnion]
  exact h.prob_infinite_setOf_eq_one hp0 hp12 m

/-- The event `{ω | ∃ M : ℝ, ∀ n ≥ 1, B n ω ≤ M}` is measurable. -/
theorem measurableSet_bddAbove (h : IsReflectedRandomWalk p P B Z) :
    MeasurableSet {ω | ∃ M : ℝ, ∀ n ≥ 1, B n ω ≤ M} := by
  have heq : {ω | ∃ M : ℝ, ∀ n ≥ 1, B n ω ≤ M} =
      ⋃ k : ℕ, ⋂ n ≥ 1, {ω | B n ω ≤ (k : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_ge M
    exact ⟨k, fun n hn ↦ (hM n hn).trans hk⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.biInter (Set.to_countable _) fun n hn ↦
    (h.measurable_B hn) measurableSet_Iic

/-- The event `{ω | ∃ M : ℝ, ∀ n ≥ 1, |B n ω| ≤ M}` is measurable. -/
theorem measurableSet_bounded (h : IsReflectedRandomWalk p P B Z) :
    MeasurableSet {ω | ∃ M : ℝ, ∀ n ≥ 1, |B n ω| ≤ M} := by
  have heq : {ω | ∃ M : ℝ, ∀ n ≥ 1, |B n ω| ≤ M} =
      {ω | ∃ M : ℝ, ∀ n ≥ 1, B n ω ≤ M} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ (le_abs_self (B n ω)).trans (hM n hn)⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ ?_⟩⟩
    rw [abs_of_nonneg (h.nonneg hn ω)]
    exact hM n hn
  rw [heq]
  exact h.measurableSet_bddAbove

/-- For `0 < p < 1 / 2`, a reflected random walk is bounded above with probability `0`. -/
theorem prob_bddAbove_eq_zero [IsProbabilityMeasure P] (h : IsReflectedRandomWalk p P B Z)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    P {ω | ∃ M : ℝ, ∀ n ≥ 1, B n ω ≤ M} = 0 := by
  refine measure_mono_null (t := {ω | ∀ m : ℕ, {n | 1 ≤ n ∧ B n ω = (m : ℝ)}.Infinite}ᶜ) ?_ ?_
  · intro ω ⟨M, hM⟩ hinf
    obtain ⟨m, hm⟩ := exists_nat_gt M
    obtain ⟨n, hn, hBn⟩ := (hinf m).nonempty
    exact absurd (hBn ▸ hM n hn) (not_le_of_gt hm)
  · exact ae_iff.mp (h.ae_infinite_visits hp0 hp12)

/-- For `0 < p < 1 / 2`, a reflected random walk has bounded trajectories with probability `0`. -/
theorem prob_bounded_eq_zero [IsProbabilityMeasure P] (h : IsReflectedRandomWalk p P B Z)
    (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    P {ω | ∃ M : ℝ, ∀ n ≥ 1, |B n ω| ≤ M} = 0 := by
  refine measure_mono_null (s := {ω | ∃ M : ℝ, ∀ n ≥ 1, |B n ω| ≤ M})
    (t := {ω | ∃ M : ℝ, ∀ n ≥ 1, B n ω ≤ M}) ?_ (h.prob_bddAbove_eq_zero hp0 hp12)
  intro ω ⟨M, hM⟩
  exact ⟨M, fun n hn ↦ (le_abs_self (B n ω)).trans (hM n hn)⟩

end Recurrence

end IsReflectedRandomWalk

/-! ### 4. Canonical Construction on Product of Unit Uniform Measures -/

section Canonical

private noncomputable def canonicalStep (p : ℝ) (x : ℝ) : ℝ :=
  if x ≤ p then 1 else -1

private noncomputable def canonicalZ (p : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  canonicalStep p (ω n)

private noncomputable def canonicalB (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, ω => |canonicalB p (n + 1) ω + canonicalZ p (n + 2) ω|

/-- For every `p ∈ [0, 1]`, there exists a reflected random walk `(B, Z)` on the canonical
probability space `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ unitUniformMeasure))`. -/
theorem exists_isReflectedRandomWalk {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ B Z : ℕ → (ℕ → ℝ) → ℝ,
      IsReflectedRandomWalk p (Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)) B Z := by
  have hstep_meas : Measurable (canonicalStep p) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hZ_meas (n : ℕ) : Measurable (canonicalZ p n) :=
    hstep_meas.comp (measurable_pi_apply n)
  have hB_meas (n : ℕ) : Measurable (canonicalB p n) := by
    induction n using Nat.twoStepInduction with
    | zero => exact measurable_const
    | one => exact measurable_const
    | more k _ ih => exact continuous_abs.measurable.comp (ih.add (hZ_meas (k + 2)))
  refine ⟨canonicalB p, canonicalZ p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n _ ↦ hZ_meas n
  · exact fun n _ ↦ hB_meas n
  · intro n _ ω
    simp only [canonicalZ, canonicalStep]
    split_ifs <;> simp
  · have hind := iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ unitUniformMeasure) (X := fun _ : ℕ ↦ canonicalStep p)
      (fun _ ↦ hstep_meas)
    exact hind.precomp Nat.succ_injective
  · intro n _
    have hpre : {ω : ℕ → ℝ | canonicalZ p n ω = 1} = (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Set.Iic p := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, canonicalZ, canonicalStep]
      split_ifs with hle
      · simp [hle]
      · simp [hle, show (-1 : ℝ) ≠ 1 by norm_num]
    rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply n) measurableSet_Iic,
      Measure.infinitePi_map_eval, ← measureReal_def]
    exact measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hp0, hp1⟩
  · intro ω
    rfl
  · intro n hn ω
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rfl

end Canonical

end ReflectedWalk

end Papers.arxiv_2407_11725
