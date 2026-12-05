module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17344.DirectedGraphPoset
public import TauCeti.Probability.MarkovChain.ClosedClass

import TauCeti.Probability.Kernel.PMF

/-!
# Discrete Markov Kernels, Random Walk Laws, and Recurrence vs. Transience

This module formalizes the real transition operator, discrete Markov kernel, homogeneous random walk
law, state and class recurrence/transience, Green-series criteria, and essential-class comparison
from Section 2.2 of `main.tex` (`arXiv:2406.17344`), equipping any
state space `V` internally with the discrete measurable space `⊤ : MeasurableSpace V` so that no
`[MeasurableSpace V]` or `[MeasurableSingletonClass V]` hypothesis is exposed on public signatures.

## Mathematical overview

1. **Real transition operator, discrete Markov kernel, trajectory law, and graph-kernel bridges**:
   `transRealOp` recovering `transMatPow π n x y` on singleton indicators, point masses, and
   finitely supported functions; `transitionKernel` and `randomWalkLaw` on `(V, ⊤)` proving
   `((transitionKernel π) ^ n) x {y} = ENNReal.ofReal (transMatPow π n x y)` and the `n`-step
   marginal identity `randomWalkLaw π x {ω | ω n = y} = ENNReal.ofReal (transMatPow π n x y)`; and
   equivalences between graph predicates and Markov-kernel predicates on countable state spaces.
2. **Recurrence, transience, zero-one law, and Green-series criteria**: `IsRecurrentState`,
   `IsTransientState`, zero-one law for infinitely many visits
   (`IsTransitionMatrix.isTransientState_iff_measure_infinite_eq_zero`), and extended-real / real
   diagonal Green-series criteria (`IsTransitionMatrix.isTransientState_iff_tsum_lt_top`,
   `IsTransitionMatrix.isTransientState_iff_summable`,
   `IsTransitionMatrix.isRecurrentState_iff_tsum_eq_top`,
   `IsTransitionMatrix.isRecurrentState_iff_not_summable`).
3. **Class invariance and essential-class comparison**: invariance across communicating states
   (`Communicates.isRecurrentState_iff`, `Communicates.isTransientState_iff`), recurrent and
   transient classes (`IsRecurrentClass`, `IsTransientClass`), recurrent vs. finite essential
   classes (`IsRecurrentClass.isEssentialClass`, `IsEssentialClass.isRecurrentClass_of_finite`),
   finite-state recurrence characterization
   (`IsTransitionMatrix.isRecurrentState_iff_forall_reaches`), and a joint 3-state non-vacuity
   witness (`exists_three_state_directed_walk_witness`).

## Main declarations

- `Papers.arxiv_2406_17344.transRealOp`,
  `Papers.arxiv_2406_17344.transRealOp_iterate_indicator_singleton`,
  `Papers.arxiv_2406_17344.transRealOp_iterate_single`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.transRealOp_iterate_of_finite_support`,
  `Papers.arxiv_2406_17344.transitionKernel`, `Papers.arxiv_2406_17344.randomWalkLaw`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isMarkovKernel_transitionKernel`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.transitionKernel_pow_apply_singleton`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.randomWalkLaw_setOf_eval_eq`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.reaches_iff_kernelReaches`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.communicates_iff_kernelCommunicates`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.irreducibleClass_eq_communicatingClass`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isClosedStateSet_iff_isClosedSet`
- `Papers.arxiv_2406_17344.IsRecurrentState`, `Papers.arxiv_2406_17344.IsTransientState`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isRecurrentState_iff_isRecurrent`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isTransientState_iff_isTransient`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isTransientState_iff_measure_infinite_eq_zero`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isTransientState_iff_summable`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isTransientState_iff_tsum_lt_top`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isRecurrentState_iff_not_summable`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isRecurrentState_iff_tsum_eq_top`
- `Papers.arxiv_2406_17344.Communicates.isRecurrentState_iff`,
  `Papers.arxiv_2406_17344.Communicates.isTransientState_iff`,
  `Papers.arxiv_2406_17344.IsRecurrentClass`, `Papers.arxiv_2406_17344.IsTransientClass`,
  `Papers.arxiv_2406_17344.IsRecurrentClass.isEssentialClass`,
  `Papers.arxiv_2406_17344.IsEssentialClass.isRecurrentClass_of_finite`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.isRecurrentState_iff_forall_reaches`,
  `Papers.arxiv_2406_17344.exists_three_state_directed_walk_witness`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 2.2, lines 352–443):
  - Transition operator, random walk law, and `n`-step marginal formula (lines 352–356):
    `transRealOp`, `IsTransitionMatrix.transRealOp_iterate_of_finite_support`, `transitionKernel`,
    `randomWalkLaw`, `IsTransitionMatrix.randomWalkLaw_setOf_eval_eq`.
  - Recurrence, transience, and zero-one law (lines 396–405; Woess 2009, Theorem 3.2):
    `IsRecurrentState`, `IsTransientState`,
    `IsTransitionMatrix.isTransientState_iff_measure_infinite_eq_zero`.
  - `\label{thm:defrectr}` (lines 408–420; Woess 2009, Theorem 3.4(a)):
    `IsTransitionMatrix.isTransientState_iff_summable`,
    `IsTransitionMatrix.isTransientState_iff_tsum_lt_top`,
    `IsTransitionMatrix.isRecurrentState_iff_not_summable`,
    `IsTransitionMatrix.isRecurrentState_iff_tsum_eq_top`.
  - Class invariance of recurrence and transience (lines 423–427):
    `Communicates.isRecurrentState_iff`, `Communicates.isTransientState_iff`,
    `IsRecurrentClass`, `IsTransientClass`.
  - `\label{lem:recvsess}` (lines 429–433; Woess 2009, Theorem 3.4(b)–(c)):
    `IsRecurrentClass.isEssentialClass`, `IsEssentialClass.isRecurrentClass_of_finite`.
  - Finite-state recurrence corollary (lines 437–441):
    `IsTransitionMatrix.isRecurrentState_iff_forall_reaches`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2406_17344

section OperatorKernelAndRandomWalkLaw
variable {V : Type*}

/-- The real transition operator `𝒫 : (V → ℝ) → (V → ℝ)` acting via `(𝒫 f)(x) = ∑' y, π x y * f y`.
-/
noncomputable def transRealOp (π : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ := ∑' y, π x y * f y

theorem transRealOp_def (π : V → V → ℝ) (f : V → ℝ) (x : V) :
    transRealOp π f x = ∑' y, π x y * f y := by rfl

@[simp, grind =] theorem transRealOp_apply (π : V → V → ℝ) (f : V → ℝ) (x : V) :
    transRealOp π f x = ∑' y, π x y * f y := by rfl

/-- Iterating `transRealOp π` `n` times on the singleton indicator `Set.indicator {y} 1` recovers
the matrix element `transMatPow π n x y`. -/
@[simp, grind =] theorem transRealOp_iterate_indicator_singleton
    (π : V → V → ℝ) (n : ℕ) (x y : V) :
    ((transRealOp π)^[n] (Set.indicator {y} 1)) x = transMatPow π n x y := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, transMatPow_zero]
    by_cases hxy : x = y <;> simp [hxy]
  | succ n ih =>
    rw [Function.iterate_succ_apply', show (transRealOp π)^[n] (Set.indicator {y} 1) =
      fun z ↦ transMatPow π n z y from funext ih]
    exact (transMatPow_succ π n x y).symm

/-- Iterating `transRealOp π` `n` times on `Pi.single y 1` (using classical decidability so no
`[DecidableEq V]` binder is needed) recovers `transMatPow π n x y`. -/
theorem transRealOp_iterate_single (π : V → V → ℝ) (n : ℕ) (x y : V) :
    (let _ := Classical.decEq V; ((transRealOp π)^[n] (Pi.single y 1)) x) =
      transMatPow π n x y := by
  let _ := Classical.decEq V
  have heq : (Pi.single y (1 : ℝ) : V → ℝ) = Set.indicator {y} 1 := by
    funext z
    by_cases hzy : z = y
    · subst hzy; rw [Pi.single_eq_same, Set.indicator_of_mem (Set.mem_singleton z), Pi.one_apply]
    · rw [Pi.single_eq_of_ne hzy, Set.indicator_of_notMem (by simpa using hzy)]
  change ((transRealOp π)^[n] (Pi.single y 1)) x = transMatPow π n x y
  rw [heq, transRealOp_iterate_indicator_singleton]

/-- Action of `(transRealOp π)^[n]` on any finitely supported (compactly supported) function
`f : V → ℝ` for a transition matrix `π`. -/
theorem IsTransitionMatrix.transRealOp_iterate_of_finite_support {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {f : V → ℝ} (hf : f.support.Finite) (n : ℕ) (x : V) :
    ((transRealOp π)^[n] f) x =
      ∑' y, Papers.arxiv_2406_17344.transMatPow π n x y * f y := by
  obtain ⟨s, hs⟩ := hf.exists_finset_coe
  have hfin (m : ℕ) (z : V) :
      (∑' y, Papers.arxiv_2406_17344.transMatPow π m z y * f y) =
        ∑ y ∈ s, Papers.arxiv_2406_17344.transMatPow π m z y * f y :=
    tsum_eq_sum fun y hy ↦ by
      by_cases hfy : f y = 0
      · simp [hfy]
      · exact (hy (by simpa using (hs ▸ hfy : y ∈ (s : Set V)))).elim
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, tsum_eq_single x]
    · simp
    · intro y hy; rw [transMatPow_zero_of_ne π hy.symm, zero_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', show (transRealOp π)^[n] f =
      fun z ↦ ∑' y, Papers.arxiv_2406_17344.transMatPow π n z y * f y from funext ih]
    have hsum_term (y : V) :
        Summable (fun z ↦ π x z * (Papers.arxiv_2406_17344.transMatPow π n z y * f y)) :=
      ((hπ.summable_transMatPow_mul 1 n x y).mul_right (f y)).congr fun z ↦ by
        rw [transMatPow_one, mul_assoc]
    rw [transRealOp_apply, hfin (n + 1) x]
    simp_rw [hfin n, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun y _ ↦ hsum_term y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [tsum_mul_right, transMatPow_succ]

/-- The canonical discrete kernel on `(V, ⊤)` associated with `π : V → V → ℝ`, sending `x` to
`∑_y ENNReal.ofReal (π x y) • δ_y`. -/
noncomputable def transitionKernel (π : V → V → ℝ) : @Kernel V V ⊤ ⊤ :=
  let _ : MeasurableSpace V := ⊤
  { toFun := fun x ↦ Measure.sum fun y ↦ ENNReal.ofReal (π x y) • Measure.dirac y
    measurable' := measurable_from_top }

theorem transitionKernel_def (π : V → V → ℝ) :
    transitionKernel π =
      (let _ : MeasurableSpace V := ⊤
      ({ toFun := fun x ↦ Measure.sum fun y ↦ ENNReal.ofReal (π x y) • Measure.dirac y
         measurable' := measurable_from_top } : Kernel V V)) := by rfl

theorem transitionKernel_apply (π : V → V → ℝ) (x : V) :
    transitionKernel π x =
      (let _ : MeasurableSpace V := ⊤
      Measure.sum fun y ↦ ENNReal.ofReal (π x y) • Measure.dirac y) := by rfl

/-- Singleton transition mass of `transitionKernel π` at `(x, y)` is `ENNReal.ofReal (π x y)`. -/
@[simp, grind =] theorem transitionKernel_apply_singleton (π : V → V → ℝ) (x y : V) :
    transitionKernel π x {y} = ENNReal.ofReal (π x y) := by
  let _ : MeasurableSpace V := ⊤
  have hy_meas : MeasurableSet ({y} : Set V) := trivial
  change (Measure.sum fun z ↦ ENNReal.ofReal (π x z) • Measure.dirac z) {y} =
    ENNReal.ofReal (π x y)
  rw [Measure.sum_apply _ hy_meas, tsum_eq_single y]
  · simp [Measure.dirac_apply' _ hy_meas]
  · intro z hz
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hy_meas,
      Set.indicator_of_notMem (by simpa using hz), mul_zero]

/-- Under `IsTransitionMatrix π`, `transitionKernel π` is a Markov kernel on `(V, ⊤)`. -/
theorem IsTransitionMatrix.isMarkovKernel_transitionKernel {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) :
    @IsMarkovKernel V V ⊤ ⊤ (transitionKernel π) := by
  let _ : MeasurableSpace V := ⊤
  refine ⟨fun x ↦ ⟨?_⟩⟩
  change (Measure.sum fun z ↦ ENNReal.ofReal (π x z) • Measure.dirac z) Set.univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one,
    ← ENNReal.ofReal_tsum_of_nonneg (hπ.nonneg x) (hπ.summable x), hπ.tsum_eq_one x,
    ENNReal.ofReal_one]

/-- On an at most countable state space `V`, the `n`-th power of `transitionKernel π` assigns mass
`ENNReal.ofReal (transMatPow π n x y)` to `{y}` from `x`. -/
theorem IsTransitionMatrix.transitionKernel_pow_apply_singleton [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (n : ℕ) (x y : V) :
    (let _ : MeasurableSpace V := ⊤; ((transitionKernel π) ^ n) x {y}) =
      ENNReal.ofReal (Papers.arxiv_2406_17344.transMatPow π n x y) := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hy_meas : MeasurableSet ({y} : Set V) := trivial
  induction n generalizing x with
  | zero =>
    rw [show ((transitionKernel π) ^ 0 : Kernel V V) = Kernel.id from rfl,
      Kernel.id_apply, Measure.dirac_apply' _ hy_meas, transMatPow_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Set.indicator_of_notMem (by simpa using hxy), ite_eq_right hxy, ENNReal.ofReal_zero]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add_apply_singleton (transitionKernel π) 1 n x y, pow_one]
    simp_rw [transitionKernel_apply_singleton, ih]
    have hmul : ∀ z, ENNReal.ofReal (π x z) *
        ENNReal.ofReal (Papers.arxiv_2406_17344.transMatPow π n z y) =
        ENNReal.ofReal (π x z * Papers.arxiv_2406_17344.transMatPow π n z y) :=
      fun z ↦ (ENNReal.ofReal_mul (hπ.nonneg x z)).symm
    have hsum : Summable (fun z ↦ π x z * Papers.arxiv_2406_17344.transMatPow π n z y) :=
      (hπ.summable_transMatPow_mul 1 n x y).congr fun z ↦ by rw [transMatPow_one]
    simp_rw [hmul]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun z ↦ mul_nonneg (hπ.nonneg x z) (hπ.transMatPow_nonneg n z y)) hsum,
      Nat.add_comm 1 n, transMatPow_succ]

/-- The trajectory law on `(ℕ → V, ∏_n ⊤)` of the homogeneous random walk started at `x` with
transition matrix `π`, equal to `markovChainLaw (Measure.dirac x) (transitionKernel π)` when
`transitionKernel π` is a Markov kernel and `0` otherwise. -/
noncomputable def randomWalkLaw (π : V → V → ℝ) (x : V) :
    @Measure (ℕ → V) (@MeasurableSpace.pi ℕ (fun _ ↦ V) (fun _ ↦ ⊤)) :=
  let _ : MeasurableSpace V := ⊤
  let _ := Classical.propDecidable (IsMarkovKernel (transitionKernel π))
  if _ : IsMarkovKernel (transitionKernel π) then
    markovChainLaw (Measure.dirac x) (transitionKernel π)
  else 0

theorem randomWalkLaw_def (π : V → V → ℝ) (x : V) :
    randomWalkLaw π x =
      (let _ : MeasurableSpace V := ⊤
      let _ := Classical.propDecidable (IsMarkovKernel (transitionKernel π))
      if _ : IsMarkovKernel (transitionKernel π) then
        markovChainLaw (Measure.dirac x) (transitionKernel π)
      else 0) := by rfl

/-- For any transition matrix `π`, `randomWalkLaw π x` coincides with
`markovChainLaw (Measure.dirac x) (transitionKernel π)` on `(V, ⊤)`. -/
theorem IsTransitionMatrix.randomWalkLaw_eq {π : V → V → ℝ} (hπ : IsTransitionMatrix π) (x : V) :
    randomWalkLaw π x =
      (let _ : MeasurableSpace V := ⊤
      have _ := hπ.isMarkovKernel_transitionKernel
      markovChainLaw (Measure.dirac x) (transitionKernel π)) := by
  rw [randomWalkLaw_def]
  let _ : MeasurableSpace V := ⊤
  exact dite_eq_left hπ.isMarkovKernel_transitionKernel

/-- Under `IsTransitionMatrix π`, `randomWalkLaw π x` is a probability measure on `ℕ → V`. -/
theorem IsTransitionMatrix.isProbabilityMeasure_randomWalkLaw {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    @IsProbabilityMeasure (ℕ → V) (@MeasurableSpace.pi ℕ (fun _ ↦ V) (fun _ ↦ ⊤))
      (randomWalkLaw π x) := by
  let _ : MeasurableSpace V := ⊤
  have _ := hπ.isMarkovKernel_transitionKernel
  rw [hπ.randomWalkLaw_eq x]
  infer_instance

/-- Marginal identity `ℙ(X_n = y | X_0 = x) = π^{(n)}(x, y)` on an at most countable state space
`V`. -/
theorem IsTransitionMatrix.randomWalkLaw_setOf_eval_eq [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (n : ℕ) (x y : V) :
    randomWalkLaw π x {ω : ℕ → V | ω n = y} =
      ENNReal.ofReal (Papers.arxiv_2406_17344.transMatPow π n x y) := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have _ := hπ.isMarkovKernel_transitionKernel
  rw [hπ.randomWalkLaw_eq x, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind ((transitionKernel π) ^ n).measurable]
  exact hπ.transitionKernel_pow_apply_singleton n x y

/-- On an at most countable state space `V`, graph reachability `Reaches π x y` coincides with
kernel reachability `(transitionKernel π).Reaches x y`. -/
theorem IsTransitionMatrix.reaches_iff_kernelReaches [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {x y : V} :
    Reaches π x y ↔ (let _ : MeasurableSpace V := ⊤; (transitionKernel π).Reaches x y) := by
  let _ : MeasurableSpace V := ⊤
  rw [hπ.reaches_iff_exists_transMatPow_pos, Kernel.reaches_def]
  refine exists_congr fun n ↦ ?_
  rw [hπ.transitionKernel_pow_apply_singleton n x y, ENNReal.ofReal_pos]

/-- On an at most countable state space `V`, `Communicates π x y` coincides with
`(transitionKernel π).Communicates x y`. -/
theorem IsTransitionMatrix.communicates_iff_kernelCommunicates [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {x y : V} :
    Communicates π x y ↔
      (let _ : MeasurableSpace V := ⊤; (transitionKernel π).Communicates x y) := by
  let _ : MeasurableSpace V := ⊤
  rw [communicates_iff, Kernel.communicates_def, hπ.reaches_iff_kernelReaches,
    hπ.reaches_iff_kernelReaches]

/-- On an at most countable state space `V`, `irreducibleClass π x` coincides with
`(transitionKernel π).communicatingClass x`. -/
theorem IsTransitionMatrix.irreducibleClass_eq_communicatingClass [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    irreducibleClass π x =
      (let _ : MeasurableSpace V := ⊤; (transitionKernel π).communicatingClass x) := by
  let _ : MeasurableSpace V := ⊤
  ext y
  rw [mem_irreducibleClass_iff, Kernel.mem_communicatingClass_iff]
  exact hπ.communicates_iff_kernelCommunicates

/-- On an at most countable state space `V`, `IsClosedStateSet π W` coincides with
`(transitionKernel π).IsClosedSet W` for any transition matrix `π`. -/
theorem IsTransitionMatrix.isClosedStateSet_iff_isClosedSet [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {W : Set V} :
    IsClosedStateSet π W ↔
      (let _ : MeasurableSpace V := ⊤; (transitionKernel π).IsClosedSet W) := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  rw [Kernel.isClosedSet_iff_forall_reaches_mem, isClosedStateSet_iff]
  refine forall₂_congr fun x _ ↦ forall_congr' fun y ↦ ?_
  rw [hπ.reaches_iff_kernelReaches]

end OperatorKernelAndRandomWalkLaw

section RecurrenceAndTransience
variable {V : Type*}

/-- A state `x : V` is *recurrent* for `π` if the random walk started at `x` visits `x` infinitely
often with probability `1`. -/
def IsRecurrentState (π : V → V → ℝ) (x : V) : Prop :=
  randomWalkLaw π x {ω : ℕ → V | {n : ℕ | ω n = x}.Infinite} = 1

theorem isRecurrentState_def (π : V → V → ℝ) (x : V) :
    IsRecurrentState π x = (randomWalkLaw π x {ω : ℕ → V | {n : ℕ | ω n = x}.Infinite} = 1) := by
  rfl

@[simp, grind =] theorem isRecurrentState_iff {π : V → V → ℝ} {x : V} :
    IsRecurrentState π x ↔ randomWalkLaw π x {ω : ℕ → V | {n : ℕ | ω n = x}.Infinite} = 1 := .rfl

/-- A state `x : V` is *transient* for `π` if it is not recurrent. -/
def IsTransientState (π : V → V → ℝ) (x : V) : Prop := ¬ IsRecurrentState π x

theorem isTransientState_def (π : V → V → ℝ) (x : V) :
    IsTransientState π x = ¬ IsRecurrentState π x := by rfl

@[simp, grind =] theorem isTransientState_iff {π : V → V → ℝ} {x : V} :
    IsTransientState π x ↔ ¬ IsRecurrentState π x := .rfl

theorem not_isTransientState_iff {π : V → V → ℝ} {x : V} :
    ¬ IsTransientState π x ↔ IsRecurrentState π x := by
  rw [isTransientState_iff, not_not]

/-- For any transition matrix `π` over a state space `V`, infinitely-many-visits recurrence
`IsRecurrentState π x` is equivalent to positive-time-return kernel recurrence
`(transitionKernel π).IsRecurrent x`. -/
theorem IsTransitionMatrix.isRecurrentState_iff_isRecurrent {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    IsRecurrentState π x ↔
      (let _ : MeasurableSpace V := ⊤
      have _ := hπ.isMarkovKernel_transitionKernel
      (transitionKernel π).IsRecurrent x) := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have _ := hπ.isMarkovKernel_transitionKernel
  rw [isRecurrentState_iff, hπ.randomWalkLaw_eq x]
  by_cases hrec : (transitionKernel π).IsRecurrent x
  · refine ⟨fun _ ↦ hrec, fun _ ↦ ?_⟩
    have hae := (transitionKernel π).ae_infinite_setOf_eq_markovChainLaw_dirac
      (Kernel.isRecurrent_iff.mp hrec)
    rw [measure_congr (ae_eq_univ.mpr (mem_ae_iff.mp hae)), measure_univ]
  · refine ⟨fun hinf ↦ (hrec ?_).elim, fun h ↦ (hrec h).elim⟩
    have hlt : markovChainLaw (Measure.dirac x) (transitionKernel π)
        {ω | hittingAfter (fun n ω ↦ ω n) {x} 1 ω ≠ ⊤} < 1 :=
      Kernel.isTransient_iff_return_probability_lt_one.mp (Kernel.isTransient_iff.mpr hrec)
    have hzero := Measure.markovChainLaw_setOf_infinite_setOf_eq_eq_zero
      (Measure.dirac x) (transitionKernel π) hlt
    exact (one_ne_zero (hinf.symm.trans hzero)).elim

/-- For any transition matrix `π` over a state space `V`, `IsTransientState π x` coincides with
kernel transience `(transitionKernel π).IsTransient x`. -/
theorem IsTransitionMatrix.isTransientState_iff_isTransient {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    IsTransientState π x ↔
      (let _ : MeasurableSpace V := ⊤
      have _ := hπ.isMarkovKernel_transitionKernel
      (transitionKernel π).IsTransient x) := by
  rw [isTransientState_iff, hπ.isRecurrentState_iff_isRecurrent x]
  let _ : MeasurableSpace V := ⊤
  have _ := hπ.isMarkovKernel_transitionKernel
  exact Kernel.isTransient_iff.symm

/-- Zero-one law for transient states: for any transition matrix `π` over a state space `V`, a
state `x` is transient if and only if the probability of visiting `x` infinitely often is `0`. -/
theorem IsTransitionMatrix.isTransientState_iff_measure_infinite_eq_zero
    {π : V → V → ℝ} (hπ : IsTransitionMatrix π) (x : V) :
    IsTransientState π x ↔ randomWalkLaw π x {ω : ℕ → V | {n : ℕ | ω n = x}.Infinite} = 0 := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have _ := hπ.isMarkovKernel_transitionKernel
  refine ⟨fun htr ↦ ?_, fun h0 ↦ isTransientState_iff.mpr fun h1 ↦
    one_ne_zero (h1.symm.trans h0)⟩
  have htr' := (hπ.isTransientState_iff_isTransient x).mp htr
  rw [hπ.randomWalkLaw_eq x]
  exact Measure.markovChainLaw_setOf_infinite_setOf_eq_eq_zero (Measure.dirac x)
    (transitionKernel π) (Kernel.isTransient_iff_return_probability_lt_one.mp htr')

/-- Extended-real Green-series criterion for recurrence: on an at most countable state space `V`,
`x` is recurrent if and only if `∑' n : ℕ, ENNReal.ofReal (transMatPow π n x x) = ⊤`. -/
theorem IsTransitionMatrix.isRecurrentState_iff_tsum_eq_top [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    IsRecurrentState π x ↔
      ∑' n : ℕ, ENNReal.ofReal (Papers.arxiv_2406_17344.transMatPow π n x x) = ⊤ := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have _ := hπ.isMarkovKernel_transitionKernel
  rw [hπ.isRecurrentState_iff_isRecurrent x, Kernel.isRecurrent_iff_tsum_eq_top]
  simp_rw [hπ.transitionKernel_pow_apply_singleton _ x x]

/-- Extended-real Green-series criterion for transience: on an at most countable state space `V`,
`x` is transient if and only if `∑' n : ℕ, ENNReal.ofReal (transMatPow π n x x) < ⊤`. -/
theorem IsTransitionMatrix.isTransientState_iff_tsum_lt_top [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    IsTransientState π x ↔
      ∑' n : ℕ, ENNReal.ofReal (Papers.arxiv_2406_17344.transMatPow π n x x) < ⊤ := by
  rw [isTransientState_iff, hπ.isRecurrentState_iff_tsum_eq_top, lt_top_iff_ne_top]

/-- Real summability Green-series criterion for transience: on an at most countable state space
`V`, `x` is transient if and only if `fun n ↦ transMatPow π n x x` is summable in `ℝ`. -/
theorem IsTransitionMatrix.isTransientState_iff_summable [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    IsTransientState π x ↔ Summable (fun n ↦ Papers.arxiv_2406_17344.transMatPow π n x x) := by
  rw [hπ.isTransientState_iff_tsum_lt_top]
  refine ⟨fun hlt ↦ ?_, fun hs ↦ hs.tsum_ofReal_lt_top⟩
  refine summable_of_sum_le (fun n ↦ hπ.transMatPow_nonneg n x x)
    (c := (∑' n : ℕ, ENNReal.ofReal (Papers.arxiv_2406_17344.transMatPow π n x x)).toReal)
    fun u ↦ ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal hlt.ne,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hπ.transMatPow_nonneg i x x]
  exact sum_le_tsum u

/-- Real divergence Green-series criterion for recurrence: on an at most countable state space `V`,
`x` is recurrent if and only if `fun n ↦ transMatPow π n x x` is not summable in `ℝ`. -/
theorem IsTransitionMatrix.isRecurrentState_iff_not_summable [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    IsRecurrentState π x ↔
      ¬ Summable (fun n ↦ Papers.arxiv_2406_17344.transMatPow π n x x) := by
  rw [← not_iff_not, not_not, ← isTransientState_iff, hπ.isTransientState_iff_summable]

/-- Recurrence is invariant across communicating states: if `Communicates π x y`, then `x` is
recurrent if and only if `y` is recurrent. -/
theorem Communicates.isRecurrentState_iff [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {x y : V} (hxy : Communicates π x y) :
    IsRecurrentState π x ↔ IsRecurrentState π y := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have _ := hπ.isMarkovKernel_transitionKernel
  rw [hπ.isRecurrentState_iff_isRecurrent, hπ.isRecurrentState_iff_isRecurrent]
  exact (hπ.communicates_iff_kernelCommunicates.mp hxy).isRecurrent_iff

/-- Transience is invariant across communicating states: if `Communicates π x y`, then `x` is
transient if and only if `y` is transient. -/
theorem Communicates.isTransientState_iff [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {x y : V} (hxy : Communicates π x y) :
    IsTransientState π x ↔ IsTransientState π y := by
  rw [Papers.arxiv_2406_17344.isTransientState_iff,
    Papers.arxiv_2406_17344.isTransientState_iff]
  exact not_congr (Communicates.isRecurrentState_iff hπ hxy)

/-- An irreducible class `C` is a *recurrent class* if all its states are recurrent. -/
def IsRecurrentClass (π : V → V → ℝ) (C : Set V) : Prop :=
  IsIrreducibleClass π C ∧ ∀ x ∈ C, IsRecurrentState π x

theorem isRecurrentClass_def (π : V → V → ℝ) (C : Set V) :
    IsRecurrentClass π C = (IsIrreducibleClass π C ∧ ∀ x ∈ C, IsRecurrentState π x) := by rfl

@[simp, grind =] theorem isRecurrentClass_iff {π : V → V → ℝ} {C : Set V} :
    IsRecurrentClass π C ↔ IsIrreducibleClass π C ∧ ∀ x ∈ C, IsRecurrentState π x := .rfl

theorem IsRecurrentClass.isIrreducibleClass {π : V → V → ℝ} {C : Set V}
    (hC : IsRecurrentClass π C) : IsIrreducibleClass π C := hC.1

theorem IsRecurrentClass.isRecurrentState {π : V → V → ℝ} {C : Set V}
    (hC : IsRecurrentClass π C) {x : V} (hx : x ∈ C) : IsRecurrentState π x := hC.2 x hx

/-- On an at most countable state space `V`, an irreducible class is recurrent if and only if it
contains at least one recurrent state. -/
theorem IsTransitionMatrix.isRecurrentClass_iff_exists [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {C : Set V} :
    IsRecurrentClass π C ↔ IsIrreducibleClass π C ∧ ∃ x ∈ C, IsRecurrentState π x := by
  refine ⟨fun ⟨hC, hall⟩ ↦ ?_, fun ⟨hC, x, hx, hrec⟩ ↦ ⟨hC, fun y hy ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hC.nonempty
    exact ⟨hC, x, hx, hall x hx⟩
  · exact ((hC.communicates hx hy).isRecurrentState_iff hπ).mp hrec

/-- An irreducible class `C` is a *transient class* if all its states are transient. -/
def IsTransientClass (π : V → V → ℝ) (C : Set V) : Prop :=
  IsIrreducibleClass π C ∧ ∀ x ∈ C, IsTransientState π x

theorem isTransientClass_def (π : V → V → ℝ) (C : Set V) :
    IsTransientClass π C = (IsIrreducibleClass π C ∧ ∀ x ∈ C, IsTransientState π x) := by rfl

@[simp, grind =] theorem isTransientClass_iff {π : V → V → ℝ} {C : Set V} :
    IsTransientClass π C ↔ IsIrreducibleClass π C ∧ ∀ x ∈ C, IsTransientState π x := .rfl

theorem IsTransientClass.isIrreducibleClass {π : V → V → ℝ} {C : Set V}
    (hC : IsTransientClass π C) : IsIrreducibleClass π C := hC.1

theorem IsTransientClass.isTransientState {π : V → V → ℝ} {C : Set V}
    (hC : IsTransientClass π C) {x : V} (hx : x ∈ C) : IsTransientState π x := hC.2 x hx

/-- On an at most countable state space `V`, an irreducible class is transient if and only if it
contains at least one transient state. -/
theorem IsTransitionMatrix.isTransientClass_iff_exists [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {C : Set V} :
    IsTransientClass π C ↔ IsIrreducibleClass π C ∧ ∃ x ∈ C, IsTransientState π x := by
  refine ⟨fun ⟨hC, hall⟩ ↦ ?_, fun ⟨hC, x, hx, htr⟩ ↦ ⟨hC, fun y hy ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hC.nonempty
    exact ⟨hC, x, hx, hall x hx⟩
  · exact ((hC.communicates hx hy).isTransientState_iff hπ).mp htr

/-- Every irreducible class of a transition matrix on an at most countable state space is either a
recurrent class or a transient class. -/
theorem IsIrreducibleClass.isRecurrentClass_or_isTransientClass [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {C : Set V} (hC : IsIrreducibleClass π C) :
    IsRecurrentClass π C ∨ IsTransientClass π C := by
  obtain ⟨x, hx⟩ := hC.nonempty
  by_cases hrec : IsRecurrentState π x
  · exact .inl (hπ.isRecurrentClass_iff_exists.mpr ⟨hC, x, hx, hrec⟩)
  · exact .inr (hπ.isTransientClass_iff_exists.mpr ⟨hC, x, hx, hrec⟩)

/-- Every recurrent class on an at most countable state space is an essential class. -/
theorem IsRecurrentClass.isEssentialClass [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {C : Set V} (hC : IsRecurrentClass π C) :
    IsEssentialClass π C := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have _ := hπ.isMarkovKernel_transitionKernel
  obtain ⟨x, rfl⟩ := isIrreducibleClass_iff.mp hC.1
  refine isEssentialClass_irreducibleClass_iff.mpr fun y hxy ↦ ?_
  have hx_rec := (hπ.isRecurrentState_iff_isRecurrent x).mp (hC.2 x (mem_irreducibleClass_self x))
  exact hπ.reaches_iff_kernelReaches.mpr
    (hx_rec.reaches_of_reaches (hπ.reaches_iff_kernelReaches.mp hxy))

/-- Every finite essential class on an at most countable state space is a recurrent class. -/
theorem IsEssentialClass.isRecurrentClass_of_finite [Countable V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {C : Set V} (hC : IsEssentialClass π C) (hfin : C.Finite) :
    IsRecurrentClass π C := by
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have _ := hπ.isMarkovKernel_transitionKernel
  have _ : Finite C := hfin.to_subtype
  have hmeas : MeasurableSet C := trivial
  have hclosed : (transitionKernel π).IsClosedSet C :=
    hπ.isClosedStateSet_iff_isClosedSet.mp hC.isClosedStateSet
  have _ : IsMarkovKernel ((transitionKernel π).subtype hmeas) :=
    ((transitionKernel π).isMarkovKernel_subtype_iff_isClosedSet hmeas).mpr hclosed
  have _ : Kernel.IsIrreducible Measure.count ((transitionKernel π).subtype hmeas) :=
    (Kernel.isIrreducible_subtype_iff hmeas hclosed).mpr fun a ha b hb ↦
      hπ.communicates_iff_kernelCommunicates.mp (hC.isIrreducibleClass.communicates ha hb)
  refine ⟨hC.isIrreducibleClass, fun x hx ↦ (hπ.isRecurrentState_iff_isRecurrent x).mpr ?_⟩
  exact ((transitionKernel π).isRecurrent_subtype_iff hmeas ⟨x, hx⟩).mp
    (Kernel.isRecurrent_of_finite (κ := (transitionKernel π).subtype hmeas) ⟨x, hx⟩)

/-- Over a finite state space `V`, a state `x` is recurrent if and only if
`Reaches π x y → Reaches π y x` for every `y : V`. -/
theorem IsTransitionMatrix.isRecurrentState_iff_forall_reaches [Finite V] {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) (x : V) :
    IsRecurrentState π x ↔ ∀ y, Reaches π x y → Reaches π y x := by
  refine ⟨fun hx ↦ ?_, fun hret ↦ ?_⟩
  · have hclass : IsRecurrentClass π (irreducibleClass π x) :=
      hπ.isRecurrentClass_iff_exists.mpr
        ⟨isIrreducibleClass_irreducibleClass π x, x, mem_irreducibleClass_self x, hx⟩
    exact isEssentialClass_irreducibleClass_iff.mp (hclass.isEssentialClass hπ)
  · have hess : IsEssentialClass π (irreducibleClass π x) :=
      isEssentialClass_irreducibleClass_iff.mpr hret
    have hrec : IsRecurrentClass π (irreducibleClass π x) :=
      hess.isRecurrentClass_of_finite hπ (Set.toFinite _)
    exact hrec.2 x (mem_irreducibleClass_self x)

end RecurrenceAndTransience

section NonVacuityWitness

/-- Joint non-vacuity witness on a directed `3`-state space `Fin 3`: `0` moves with probability
`1 / 2` each to `1` and `2`, while `1` and `2` cycle deterministically (`1 ↔ 2`), yielding a
locally finite loop-free transition matrix with transient non-essential class `{0}` strictly below
the non-singleton finite essential recurrent class `{1, 2}`. -/
theorem exists_three_state_directed_walk_witness :
    ∃ π : Fin 3 → Fin 3 → ℝ,
      IsTransitionMatrix π ∧
        IsLocallyFiniteTransMatrix π ∧
        HasNoNonAbsorbingLoops π ∧
        IsTransientClass π (irreducibleClass π 0) ∧
        ¬ IsEssentialClass π (irreducibleClass π 0) ∧
        IsEssentialClass π (irreducibleClass π 1) ∧
        IsRecurrentClass π (irreducibleClass π 1) ∧
        irreducibleClass π 1 = ({1, 2} : Set (Fin 3)) ∧
        ClassReaches π (irreducibleClass π 0) (irreducibleClass π 1) := by
  let π : Fin 3 → Fin 3 → ℝ
    | 0, 0 => 0
    | 0, 1 => 1 / 2
    | 0, 2 => 1 / 2
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 0
  have hπ : IsTransitionMatrix π := by
    refine isTransitionMatrix_iff.mpr ⟨fun x y ↦ ?_, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    · fin_cases x <;> fin_cases y <;> dsimp [π] <;> norm_num
    · rw [tsum_fintype, Fin.sum_univ_three]
      fin_cases x <;> dsimp [π] <;> norm_num
  have hlf : IsLocallyFiniteTransMatrix π :=
    isLocallyFiniteTransMatrix_iff.mpr fun _ ↦ Set.toFinite _
  have hloops : HasNoNonAbsorbingLoops π := hasNoNonAbsorbingLoops_iff.mpr fun x ↦ by
    fin_cases x <;> dsimp [π] <;> norm_num
  have h01 : Reaches π 0 1 := AdjStep.reaches (adjStep_iff.mpr (by dsimp [π]; norm_num))
  have h12 : Reaches π 1 2 := AdjStep.reaches (adjStep_iff.mpr (by dsimp [π]; norm_num))
  have h21 : Reaches π 2 1 := AdjStep.reaches (adjStep_iff.mpr (by dsimp [π]; norm_num))
  have hnot0 : ∀ y : Fin 3, Reaches π y 0 → y = 0 := fun y hy ↦ by
    have hclosed : IsClosedStateSet π ({1, 2} : Set (Fin 3)) := by
      refine isClosedStateSet_iff_forall_adjStep.mpr fun a ha b hab ↦ ?_
      rcases ha with rfl | rfl <;> fin_cases b <;> simp_all [π]
    by_contra hy0
    have hy12 : y ∈ ({1, 2} : Set (Fin 3)) := by
      fin_cases y <;> simp_all
    have h012 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hclosed.mem_of_reaches hy12 hy
    simp at h012
  have hnot_ess0 : ¬ IsEssentialClass π (irreducibleClass π 0) := by
    rw [isEssentialClass_irreducibleClass_iff]
    intro h
    exact absurd (hnot0 1 (h 1 h01)) (by decide)
  have htr0 : IsTransientState π 0 := by
    rw [isTransientState_iff, hπ.isRecurrentState_iff_forall_reaches]
    intro h
    exact absurd (hnot0 1 (h 1 h01)) (by decide)
  have htr_class0 : IsTransientClass π (irreducibleClass π 0) :=
    hπ.isTransientClass_iff_exists.mpr
      ⟨isIrreducibleClass_irreducibleClass π 0, 0, mem_irreducibleClass_self 0, htr0⟩
  have hclass1 : irreducibleClass π 1 = ({1, 2} : Set (Fin 3)) := by
    ext y
    fin_cases y
    · simp only [Fin.zero_eta, Fin.isValue, mem_irreducibleClass_iff, communicates_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff, zero_ne_one, Fin.reduceEq, or_self, iff_false]
      exact fun h ↦ absurd (hnot0 1 h.1) (by decide)
    · simp
    · simp [h12, h21]
  have hess1 : IsEssentialClass π (irreducibleClass π 1) := by
    rw [isEssentialClass_irreducibleClass_iff]
    intro y h1y
    fin_cases y
    · exact absurd (hnot0 1 h1y) (by decide)
    · exact .refl 1
    · exact h21
  have hrec1 : IsRecurrentClass π (irreducibleClass π 1) :=
    hess1.isRecurrentClass_of_finite hπ (Set.toFinite _)
  refine ⟨π, hπ, hlf, hloops, htr_class0, hnot_ess0, hess1, hrec1, hclass1,
    classReaches_iff.mpr ⟨0, mem_irreducibleClass_self 0, 1, mem_irreducibleClass_self 1, h01⟩⟩

end NonVacuityWitness

end Papers.arxiv_2406_17344

end
