module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Rossini, Felix M. Weidner, Joachim
   Ankerhold, Hans A. Kestler, "A Novel Quantum Algorithm for Efficient Attractor Search in Gene
   Regulatory Networks", arXiv:2408.08814, https://arxiv.org/abs/2408.08814. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08814.QuantumCircuit

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# End-to-End Quantum Attractor Search Algorithm and Concrete Witnesses

This module proves the main end-to-end correctness and exact run-complexity theorems of Rossini,
Weidner, Ankerhold, and Kestler (`arXiv:2408.08814`, Abstract, Section "Results", Section
"Algorithm description", and Section "Conclusions", `main.tex:41, 70, 78, 92-96, 136-178`).

## Main definitions

* `Papers.arxiv_2408_08814.runOneState`: output state of Run 1 (Hadamard layer followed by
  `T`-step reversible Boolean-network evolution `\hat{T}_T`, `main.tex:92, 139`).
* `Papers.arxiv_2408_08814.preparedState`: output state of Part 1 (uniform superposition with
  previously discovered attractor basins suppressed by `J` iterations of `\hat{S}_T`,
  `main.tex:141-171`).
* `Papers.arxiv_2408_08814.searchRunState`: output state of Part 2 (`\hat{T}_T` applied to
  `preparedState`, `main.tex:173`).
* `Papers.arxiv_2408_08814.runState`, `discoveredAfter`, `IsValidSearchTrace`: multi-run
  iterative attractor-search execution traces (`main.tex:94-96`).
* `Papers.arxiv_2408_08814.exampleBN3` and `Papers.arxiv_2408_08814.exampleBN5`: concrete
  non-degenerate 3-gene (static + dynamic 2-cycle) and 5-gene (`4`/`28` basin-size regime) Boolean
  network witnesses demonstrating joint hypothesis non-vacuity.

## Main results

* `Papers.arxiv_2408_08814.measureProb_runOneState_attractor` and
  `measureProb_runOneState_allAttractorStates`: Run 1 measures an attractor state with probability
  `1`, hitting each attractor `A` with probability `|basin f A| / 2^n > 0`.
* `Papers.arxiv_2408_08814.measureProb_searchRunState_discovered_eq_zero`,
  `measureProb_searchRunState_nonAttractor_eq_zero`,
  `measureProb_searchRunState_undiscovered_eq_one`, and
  `measureProb_searchRunState_undiscovered_attractor`: each subsequent run suppresses all
  previously discovered attractors and non-attractors to exact probability `0`, and measures an
  undiscovered static or dynamic attractor with probability `1`.
* `Papers.arxiv_2408_08814.all_attractors_discovered_of_valid_length_eq` and
  `Papers.arxiv_2408_08814.exists_valid_search_trace_exact_runs`: iterative execution finds all
  `K = (attractors f).card` attractors of any synchronous `n`-gene Boolean network in exactly `K`
  runs.
-/

public section

namespace Papers.arxiv_2408_08814

open Cslib.Quantum Finset Function

section EvolutionMeasurement

/-- **Final-register measurement probability after `\hat{T}_T`**: measuring register `T` of
`\hat{T}_T (embedZeroAncillas n T ψ)` on event `S` yields the total squared amplitude of all
initial states `x` with `f^[T] x ∈ S`. -/
theorem measureProb_timeEvolution_embedZeroAncillas {n : ℕ} (f : BooleanState n → BooleanState n)
    (T : ℕ) (ψ : Qubits n) (S : Finset (BooleanState n)) :
    measureProb (unitaryEquiv (timeEvolution f T) (embedZeroAncillas n T ψ))
        (finalRegEvent n T S) =
      ∑ x ∈ Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ S), ‖ψ.ofLp x‖ ^ 2 := by
  have horth : Orthonormal ℂ (fun x : BooleanState n ↦ ket (initBasis n T x)) := by
    refine ⟨fun x ↦ norm_ket _, fun x y hxy ↦ ?_⟩
    dsimp only
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ket_apply]
    by_cases hwx : w = initBasis n T x
    · subst hwx
      have hne : initBasis n T x ≠ initBasis n T y := fun h ↦ hxy (initBasis_injective n T h)
      simp [hne]
    · simp [hwx]
  have h1 (x : BooleanState n) (hx : f^[T] x ∈ S) :
      measureProb ((unitaryEquiv (timeEvolution f T)).toLinearIsometry (ket (initBasis n T x)))
        (finalRegEvent n T S) = 1 := by
    change measureProb (unitaryEquiv (timeEvolution f T) (ket (initBasis n T x)))
      (finalRegEvent n T S) = 1
    rw [timeEvolution_ket_initBasis, measureProb_ket]
    simp only [mem_finalRegEvent_iff, readReg_last_trajectoryBasis, hx, ↓reduceIte]
  have h0 (x : BooleanState n) (hx : f^[T] x ∉ S) :
      measureProb ((unitaryEquiv (timeEvolution f T)).toLinearIsometry (ket (initBasis n T x)))
        (finalRegEvent n T S) = 0 := by
    change measureProb (unitaryEquiv (timeEvolution f T) (ket (initBasis n T x)))
      (finalRegEvent n T S) = 0
    rw [timeEvolution_ket_initBasis, measureProb_ket]
    simp only [mem_finalRegEvent_iff, readReg_last_trajectoryBasis, hx, ↓reduceIte]
  have hemb :
      embedZeroAncillas n T ψ = ∑ x : BooleanState n, ψ.ofLp x • ket (initBasis n T x) := by
    calc
      embedZeroAncillas n T ψ = embedZeroAncillas n T (∑ x, ψ.ofLp x • ket x) := by
        rw [sum_smul_ket]
      _ = ∑ x : BooleanState n, ψ.ofLp x • ket (initBasis n T x) := by
        simp only [map_sum, map_smul, embedZeroAncillas_ket]
  rw [hemb]
  exact measureProb_map_sum_orthonormal (unitaryEquiv (timeEvolution f T)).toLinearIsometry horth
    (fun x ↦ ψ.ofLp x) (finalRegEvent n T S) (fun x ↦ f^[T] x ∈ S) h1 h0

/-- Once converged by step `T`, `preimageT f T (discoveredStates D)` equals
`discoveredBasin f D`. -/
theorem preimageT_discoveredStates_eq_discoveredBasin {n : ℕ}
    {f : BooleanState n → BooleanState n} {T : ℕ} (hT : HasConvergedBy f T)
    {D : Finset (Finset (BooleanState n))} (hD : D ⊆ attractors f) :
    preimageT f T (discoveredStates D) = discoveredBasin f D := by
  ext x
  rw [mem_preimageT_iff, mem_discoveredBasin_iff_iterate_mem hT hD]

end EvolutionMeasurement

section RunOne

/-- **Run 1 quantum state** (`main.tex:92, 139`): Hadamard layer on register `0` followed by
`T`-step reversible Boolean-network evolution `\hat{T}_T`. -/
noncomputable def runOneState {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) :
    Qubits ((T + 1) * n) :=
  unitaryEquiv (timeEvolution f T)
    (Circuit.eval (hadamardCircuit0 n T) (ket (allZero ((T + 1) * n))))

/-- `runOneState f T` is a unit quantum state. -/
theorem norm_runOneState {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) :
    ‖runOneState f T‖ = 1 := by
  rw [runOneState, LinearIsometryEquiv.norm_map, hadamardCircuit0_eval_allZero,
    LinearIsometry.norm_map, norm_uniformState]

/-- **Run 1 exact measurement probability for any attractor `A`** (`main.tex:92`):
`measureProb (runOneState f T) (finalRegEvent n T A) = |basin f A| / 2^n`. -/
theorem measureProb_runOneState_attractor {n : ℕ} {f : BooleanState n → BooleanState n} {T : ℕ}
    (hT : HasConvergedBy f T) {A : Finset (BooleanState n)} (hA : A ∈ attractors f) :
    measureProb (runOneState f T) (finalRegEvent n T A) =
      ((basin f A).card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  rw [runOneState, hadamardCircuit0_eval_allZero, measureProb_timeEvolution_embedZeroAncillas]
  have hfilt : Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ A) = basin f A := by
    ext x
    simp [mem_basin_iff_iterate_mem hT hA]
  have hcard : Fintype.card (BooleanState n) = 2 ^ n := card_booleanState n
  have hpos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [hfilt]
  have hterm :
      ∑ x ∈ basin f A, ‖(uniformState : Qubits n).ofLp x‖ ^ 2 =
        ∑ _x ∈ basin f A, (((2 ^ n : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [uniformState_apply, hcard, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Every attractor `A` has strictly positive measurement probability in Run 1. -/
theorem measureProb_runOneState_attractor_pos {n : ℕ} {f : BooleanState n → BooleanState n} {T : ℕ}
    (hT : HasConvergedBy f T) {A : Finset (BooleanState n)} (hA : A ∈ attractors f) :
    0 < measureProb (runOneState f T) (finalRegEvent n T A) := by
  rw [measureProb_runOneState_attractor hT hA]
  have hcard : 0 < (basin f A).card := Finset.card_pos.mpr (basin_nonempty_of_mem_attractors hA)
  exact div_pos (Nat.cast_pos.mpr hcard) (by positivity)

/-- **Run 1 measures an attractor state with probability `1`** (`main.tex:92`). -/
theorem measureProb_runOneState_allAttractorStates {n : ℕ} {f : BooleanState n → BooleanState n}
    {T : ℕ} (hT : HasConvergedBy f T) :
    measureProb (runOneState f T) (finalRegEvent n T (allAttractorStates f)) = 1 := by
  rw [runOneState, hadamardCircuit0_eval_allZero, measureProb_timeEvolution_embedZeroAncillas]
  have hfilt : Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ allAttractorStates f) =
      Finset.univ := by
    ext x
    simp [mem_allAttractorStates_iff, (hasConvergedBy_iff f T).mp hT x]
  rw [hfilt, ← EuclideanSpace.norm_sq_eq, norm_uniformState, one_pow]

/-- Run 1 measures any non-attractor state with probability `0` (`main.tex:92`). -/
theorem measureProb_runOneState_nonAttractor_eq_zero {n : ℕ} {f : BooleanState n → BooleanState n}
    {T : ℕ} (hT : HasConvergedBy f T) :
    measureProb (runOneState f T) (finalRegEvent n T (allAttractorStates f)ᶜ) = 0 := by
  have hcompl : finalRegEvent n T (allAttractorStates f)ᶜ =
      (finalRegEvent n T (allAttractorStates f))ᶜ := by
    ext w
    simp [mem_finalRegEvent_iff]
  rw [hcompl, measureProb_compl, norm_runOneState, one_pow,
    measureProb_runOneState_allAttractorStates hT, sub_self]

/-- Any positive-probability outcome `y` of Run 1 is a periodic (attractor) state whose orbit lies
in `attractors f` (`main.tex:92, 96`). -/
theorem attractorOrbit_mem_attractors_of_runOne_pos {n : ℕ} {f : BooleanState n → BooleanState n}
    {T : ℕ} (hT : HasConvergedBy f T) {y : BooleanState n}
    (hy : 0 < measureProb (runOneState f T) (finalRegEvent n T {y})) :
    y ∈ periodicPts f ∧ attractorOrbit f y ∈ attractors f := by
  have hy_per : y ∈ periodicPts f := by
    by_contra hnot
    have hsub : finalRegEvent n T {y} ⊆ finalRegEvent n T (allAttractorStates f)ᶜ := by
      intro w hw
      rw [mem_finalRegEvent_iff, Finset.mem_singleton] at hw
      rw [mem_finalRegEvent_iff, Finset.mem_compl, mem_allAttractorStates_iff, hw]
      exact hnot
    have hle := measureProb_mono (runOneState f T) hsub
    rw [measureProb_runOneState_nonAttractor_eq_zero hT] at hle
    linarith
  exact ⟨hy_per, mem_attractors_iff.mpr ⟨y, hy_per, rfl⟩⟩

end RunOne

section SubsequentRuns

/-- **Part 1 prepared state** (`main.tex:141-171`): starting from the uniform superposition on
register `0`, applies `J = suppressionSteps M (2^n)` iterations of
`\hat{S}_T(discoveredStates D, φ)` with `M = (discoveredBasin f D).card` and
`φ = suppressionPhase M (2^n)`. -/
noncomputable def preparedState {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (D : Finset (Finset (BooleanState n))) : Qubits ((T + 1) * n) :=
  let M := (discoveredBasin f D).card
  let J := suppressionSteps M (2 ^ n)
  let φ := suppressionPhase M (2 ^ n)
  unitaryEquiv (suppressionOp f T (discoveredStates D) φ ^ J)
    (Circuit.eval (hadamardCircuit0 n T) (ket (allZero ((T + 1) * n))))

/-- **Part 2 final state** (`main.tex:173`): applies the reversible time-evolution operator
`\hat{T}_T` to `preparedState f T D` before measuring the final register `T`. -/
noncomputable def searchRunState {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (D : Finset (Finset (BooleanState n))) : Qubits ((T + 1) * n) :=
  unitaryEquiv (timeEvolution f T) (preparedState f T D)

/-- `preparedState f T D` is a unit quantum state. -/
theorem norm_preparedState {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (D : Finset (Finset (BooleanState n))) :
    ‖preparedState f T D‖ = 1 := by
  rw [preparedState, LinearIsometryEquiv.norm_map, hadamardCircuit0_eval_allZero,
    LinearIsometry.norm_map, norm_uniformState]

/-- `searchRunState f T D` is a unit quantum state. -/
theorem norm_searchRunState {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (D : Finset (Finset (BooleanState n))) :
    ‖searchRunState f T D‖ = 1 := by
  rw [searchRunState, LinearIsometryEquiv.norm_map, norm_preparedState]

/-- **Part 1 exact basin suppression theorem** (`main.tex:139-171`): for any nonempty proper subset
`D ⊂ attractors f`, Part 1 produces a unit-phase multiple of the uniform superposition over all
states outside `discoveredBasin f D`, with all `T` ancilla registers restored to `|0⟩_n`. -/
theorem preparedState_exact {n : ℕ} {f : BooleanState n → BooleanState n} {T : ℕ}
    (hT : HasConvergedBy f T) {D : Finset (Finset (BooleanState n))}
    (hne : D.Nonempty) (hD : D ⊂ attractors f) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      preparedState f T D = c • embedZeroAncillas n T (unmarkedState (discoveredBasin f D)) := by
  have hsub : D ⊆ attractors f := hD.subset
  have hpre : preimageT f T (discoveredStates D) = discoveredBasin f D :=
    preimageT_discoveredStates_eq_discoveredBasin hT hsub
  have hcard : Fintype.card (BooleanState n) = 2 ^ n := card_booleanState n
  have hpos : 0 < (discoveredBasin f D).card := card_discoveredBasin_pos hsub hne
  have hlt : (discoveredBasin f D).card < Fintype.card (BooleanState n) :=
    card_discoveredBasin_lt hD
  have hexact := abstractSuppressionOp_pow_exact (B := discoveredBasin f D) hpos hlt
    (le_refl (suppressionSteps (discoveredBasin f D).card (Fintype.card (BooleanState n))))
  rcases hexact with ⟨c, hc, hstate⟩
  refine ⟨c, hc, ?_⟩
  dsimp only [preparedState]
  rw [hadamardCircuit0_eval_allZero, suppressionOp_pow_embedZeroAncillas, hpre, ← hcard,
    suppressionPhase_eq, hstate, map_smul]

/-- **Part 2 exact probability formula for any subset `S` of final-register states**:
the probability of observing `S` in register `T` equals the fraction of unsuppressed states whose
`T`-step evolution lands in `S`. -/
theorem measureProb_searchRunState_event {n : ℕ} {f : BooleanState n → BooleanState n} {T : ℕ}
    (hT : HasConvergedBy f T) {D : Finset (Finset (BooleanState n))}
    (hne : D.Nonempty) (hD : D ⊂ attractors f) (S : Finset (BooleanState n)) :
    measureProb (searchRunState f T D) (finalRegEvent n T S) =
      ((Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ S ∧ x ∉ discoveredBasin f D)).card :
        ℝ) / ((2 ^ n - (discoveredBasin f D).card : ℕ) : ℝ) := by
  have hcard : Fintype.card (BooleanState n) = 2 ^ n := card_booleanState n
  have hlt : (discoveredBasin f D).card < 2 ^ n := by
    rw [← hcard]; exact card_discoveredBasin_lt hD
  have hU : (0 : ℝ) < (2 ^ n - (discoveredBasin f D).card : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  rcases preparedState_exact hT hne hD with ⟨c, hc, hprep⟩
  rw [searchRunState, hprep, map_smul, measureProb_smul, hc, one_pow, one_mul,
    measureProb_timeEvolution_embedZeroAncillas]
  have hsplit :
      ∑ x ∈ Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ S),
          ‖(unmarkedState (discoveredBasin f D)).ofLp x‖ ^ 2 =
        ∑ x ∈ Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ S),
          (if x ∉ discoveredBasin f D then
            ((2 ^ n - (discoveredBasin f D).card : ℕ) : ℝ)⁻¹ else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [unmarkedState_apply, hcard]
    by_cases hx : x ∈ discoveredBasin f D
    · simp [hx]
    · simp only [hx, ↓reduceIte, not_false_eq_true, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hU.le]
  rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  have hfilt_eq :
      (Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ S)).filter
          (fun x : BooleanState n ↦ x ∉ discoveredBasin f D) =
        Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ S ∧ x ∉ discoveredBasin f D) := by
    ext x
    simp [Finset.mem_filter]
  rw [hfilt_eq]

/-- **Exact suppression of previously discovered attractors** (`main.tex:41, 94, 173`):
measuring the final register yields any previously discovered attractor with probability `0`. -/
theorem measureProb_searchRunState_discovered_eq_zero {n : ℕ}
    {f : BooleanState n → BooleanState n} {T : ℕ} (hT : HasConvergedBy f T)
    {D : Finset (Finset (BooleanState n))} (hne : D.Nonempty) (hD : D ⊂ attractors f) :
    measureProb (searchRunState f T D) (finalRegEvent n T (discoveredStates D)) = 0 := by
  rw [measureProb_searchRunState_event hT hne hD]
  have hempty :
      Finset.univ.filter
        (fun x : BooleanState n ↦ f^[T] x ∈ discoveredStates D ∧ x ∉ discoveredBasin f D) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and, not_not]
    intro hx
    exact (mem_discoveredBasin_iff_iterate_mem hT hD.subset x).mpr hx
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Non-attractor states are measured with probability `0` on every subsequent run. -/
theorem measureProb_searchRunState_nonAttractor_eq_zero {n : ℕ}
    {f : BooleanState n → BooleanState n} {T : ℕ} (hT : HasConvergedBy f T)
    {D : Finset (Finset (BooleanState n))} (hne : D.Nonempty) (hD : D ⊂ attractors f) :
    measureProb (searchRunState f T D) (finalRegEvent n T (allAttractorStates f)ᶜ) = 0 := by
  rw [measureProb_searchRunState_event hT hne hD]
  have hempty :
      Finset.univ.filter
        (fun x : BooleanState n ↦ f^[T] x ∈ (allAttractorStates f)ᶜ ∧ x ∉ discoveredBasin f D) =
        ∅ := by
    ext x
    simp [mem_allAttractorStates_iff, (hasConvergedBy_iff f T).mp hT x]
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Exact measurement probability of each undiscovered attractor `A ∈ attractors f \ D`**
(`main.tex:94, 173`): `measureProb = |basin f A| / (2^n - M) > 0`. -/
theorem measureProb_searchRunState_undiscovered_attractor {n : ℕ}
    {f : BooleanState n → BooleanState n} {T : ℕ} (hT : HasConvergedBy f T)
    {D : Finset (Finset (BooleanState n))} (hne : D.Nonempty) (hD : D ⊂ attractors f)
    {A : Finset (BooleanState n)} (hA : A ∈ attractors f \ D) :
    measureProb (searchRunState f T D) (finalRegEvent n T A) =
      ((basin f A).card : ℝ) / ((2 ^ n - (discoveredBasin f D).card : ℕ) : ℝ) := by
  rw [measureProb_searchRunState_event hT hne hD]
  have hA_att : A ∈ attractors f := (Finset.mem_sdiff.mp hA).1
  have hA_notD : A ∉ D := (Finset.mem_sdiff.mp hA).2
  have hfilt :
      Finset.univ.filter (fun x : BooleanState n ↦ f^[T] x ∈ A ∧ x ∉ discoveredBasin f D) =
        basin f A := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_basin_iff_iterate_mem hT hA_att]
    constructor
    · exact And.left
    · intro hxA
      refine ⟨hxA, ?_⟩
      intro hxD
      rcases (mem_discoveredBasin_iff f D x).mp hxD with ⟨B, hBD, hxB⟩
      have hAB : A = B :=
        (existsUnique_attractor_mem_basin f x).unique
          ⟨hA_att, (mem_basin_iff_iterate_mem hT hA_att x).mpr hxA⟩ ⟨hD.subset hBD, hxB⟩
      exact hA_notD (hAB ▸ hBD)
  rw [hfilt]

/-- Every undiscovered attractor has strictly positive probability on the next run. -/
theorem measureProb_searchRunState_undiscovered_attractor_pos {n : ℕ}
    {f : BooleanState n → BooleanState n} {T : ℕ} (hT : HasConvergedBy f T)
    {D : Finset (Finset (BooleanState n))} (hne : D.Nonempty) (hD : D ⊂ attractors f)
    {A : Finset (BooleanState n)} (hA : A ∈ attractors f \ D) :
    0 < measureProb (searchRunState f T D) (finalRegEvent n T A) := by
  rw [measureProb_searchRunState_undiscovered_attractor hT hne hD hA]
  have hcard : Fintype.card (BooleanState n) = 2 ^ n := card_booleanState n
  have hlt : (discoveredBasin f D).card < 2 ^ n := by
    rw [← hcard]; exact card_discoveredBasin_lt hD
  have hApos : 0 < (basin f A).card :=
    Finset.card_pos.mpr (basin_nonempty_of_mem_attractors (Finset.mem_sdiff.mp hA).1)
  exact div_pos (Nat.cast_pos.mpr hApos) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt))

/-- **Guaranteed discovery of a new attractor with probability `1`** (`main.tex:41, 70, 94, 173`):
measuring the final register yields a state belonging to an undiscovered attractor
`A ∈ attractors f \ D` with exact probability `1`. -/
theorem measureProb_searchRunState_undiscovered_eq_one {n : ℕ}
    {f : BooleanState n → BooleanState n} {T : ℕ} (hT : HasConvergedBy f T)
    {D : Finset (Finset (BooleanState n))} (hne : D.Nonempty) (hD : D ⊂ attractors f) :
    measureProb (searchRunState f T D) (finalRegEvent n T (discoveredStates (attractors f \ D))) =
      1 := by
  rw [measureProb_searchRunState_event hT hne hD]
  have hcard : Fintype.card (BooleanState n) = 2 ^ n := card_booleanState n
  have hlt : (discoveredBasin f D).card < 2 ^ n := by
    rw [← hcard]; exact card_discoveredBasin_lt hD
  have hU : ((2 ^ n - (discoveredBasin f D).card : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)).ne'
  have hfilt :
      Finset.univ.filter
          (fun x : BooleanState n ↦
            f^[T] x ∈ discoveredStates (attractors f \ D) ∧ x ∉ discoveredBasin f D) =
        (discoveredBasin f D)ᶜ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rw [← mem_discoveredBasin_iff_iterate_mem hT Finset.sdiff_subset x,
      ← compl_discoveredBasin_eq hD.subset, Finset.mem_compl, and_self]
  rw [hfilt, Finset.card_compl, hcard, div_self hU]

/-- Any positive-probability outcome `y` of a subsequent run is a periodic state belonging to a
strictly new attractor `attractorOrbit f y ∈ attractors f \ D` (`main.tex:94, 96`). -/
theorem attractorOrbit_mem_sdiff_of_searchRun_pos {n : ℕ} {f : BooleanState n → BooleanState n}
    {T : ℕ} (hT : HasConvergedBy f T) {D : Finset (Finset (BooleanState n))}
    (hne : D.Nonempty) (hD : D ⊂ attractors f) {y : BooleanState n}
    (hy : 0 < measureProb (searchRunState f T D) (finalRegEvent n T {y})) :
    y ∈ periodicPts f ∧ attractorOrbit f y ∈ attractors f \ D := by
  have hy_in : y ∈ discoveredStates (attractors f \ D) := by
    by_contra hnot
    have hsub : finalRegEvent n T {y} ⊆
        (finalRegEvent n T (discoveredStates (attractors f \ D)))ᶜ := by
      intro w hw
      rw [mem_finalRegEvent_iff, Finset.mem_singleton] at hw
      rw [Finset.mem_compl, mem_finalRegEvent_iff, hw]
      exact hnot
    have hle := measureProb_mono (searchRunState f T D) hsub
    rw [measureProb_compl, norm_searchRunState, one_pow,
      measureProb_searchRunState_undiscovered_eq_one hT hne hD, sub_self] at hle
    linarith
  rcases (mem_discoveredStates_iff _ y).mp hy_in with ⟨A, hA_sdiff, hyA⟩
  have hinfo := attractorOrbit_eq_of_mem_attractor (Finset.mem_sdiff.mp hA_sdiff).1 hyA
  exact ⟨hinfo.1, hinfo.2.symm ▸ hA_sdiff⟩

end SubsequentRuns

section IterativeAlgorithm

/-- Unified quantum state prepared and evolved on a run given previously discovered attractors `D`:
Run 1 when `D = ∅`, and basin-suppressed search when `D` is nonempty (`main.tex:92-94, 139`). -/
noncomputable def runState {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (D : Finset (Finset (BooleanState n))) : Qubits ((T + 1) * n) :=
  if D = ∅ then runOneState f T else searchRunState f T D

/-- Set of attractors discovered after observing the sequence `trace` of final-register states
and classically completing each cycle via `attractorOrbit f` (`main.tex:96`). -/
noncomputable def discoveredAfter {n : ℕ} (f : BooleanState n → BooleanState n)
    (trace : List (BooleanState n)) : Finset (Finset (BooleanState n)) :=
  trace.toFinset.image (attractorOrbit f)

/-- A sequence of measurement outcomes `trace` is a valid execution trace of the iterative quantum
attractor-search algorithm if at each step `i`, the discovered attractors `D` form a proper subset
of `attractors f` and outcome `trace[i]` has strictly positive measurement probability under
`runState f T D`. -/
def IsValidSearchTrace {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (ys : List (BooleanState n)) : Prop :=
  ∀ (i : ℕ) (hi : i < ys.length),
    let D := discoveredAfter f (ys.take i)
    D ⊂ attractors f ∧ 0 < measureProb (runState f T D) (finalRegEvent n T {ys[i]})

/-- Helper characterizing the outcome of a single step of `runState f T D`. -/
theorem attractorOrbit_mem_sdiff_of_runState_pos {n : ℕ} {f : BooleanState n → BooleanState n}
    {T : ℕ} (hT : HasConvergedBy f T) {D : Finset (Finset (BooleanState n))}
    (hD : D ⊂ attractors f) {y : BooleanState n}
    (hy : 0 < measureProb (runState f T D) (finalRegEvent n T {y})) :
    y ∈ periodicPts f ∧ attractorOrbit f y ∈ attractors f \ D := by
  by_cases hE : D = ∅
  · subst hE
    simp only [runState, ↓reduceIte] at hy
    have h := attractorOrbit_mem_attractors_of_runOne_pos hT hy
    exact ⟨h.1, by simpa using h.2⟩
  · simp only [runState, hE, ↓reduceIte] at hy
    exact attractorOrbit_mem_sdiff_of_searchRun_pos hT (Finset.nonempty_iff_ne_empty.mpr hE) hD hy

/-- Every valid execution trace discovers a distinct new attractor on every run:
`discoveredAfter f trace ⊆ attractors f` and `(discoveredAfter f trace).card = trace.length`
(`main.tex:41, 70, 94`). -/
theorem discoveredAfter_of_valid {n : ℕ} {f : BooleanState n → BooleanState n} {T : ℕ}
    (hT : HasConvergedBy f T) {trace : List (BooleanState n)}
    (htrace : IsValidSearchTrace f T trace) :
    discoveredAfter f trace ⊆ attractors f ∧ (discoveredAfter f trace).card = trace.length := by
  induction trace using List.reverseRecOn with
  | nil =>
    simp [discoveredAfter]
  | append_singleton l y ih =>
    have hl : IsValidSearchTrace f T l := by
      intro i hi
      have h := htrace i (by simp; omega)
      have htake : (l ++ [y]).take i = l.take i := List.take_append_of_le_length (le_of_lt hi)
      have hget : (l ++ [y])[i]'(by simp; omega) = l[i]'hi := List.getElem_append_left hi
      simpa [htake, hget] using h
    rcases ih hl with ⟨hl_sub, hl_card⟩
    have hlast := htrace l.length (by simp)
    have htake : (l ++ [y]).take l.length = l := by simp
    have hget : (l ++ [y])[l.length]'(by simp) = y := by simp
    simp only [htake, hget] at hlast
    have hnew := attractorOrbit_mem_sdiff_of_runState_pos hT hlast.1 hlast.2
    have hA_att : attractorOrbit f y ∈ attractors f := (Finset.mem_sdiff.mp hnew.2).1
    have hA_not : attractorOrbit f y ∉ discoveredAfter f l := (Finset.mem_sdiff.mp hnew.2).2
    have hdisc :
        discoveredAfter f (l ++ [y]) = insert (attractorOrbit f y) (discoveredAfter f l) := by
      unfold discoveredAfter
      simp [List.toFinset_append]
    rw [hdisc]
    refine ⟨Finset.insert_subset hA_att hl_sub, ?_⟩
    rw [Finset.card_insert_of_notMem hA_not, hl_card, List.length_append, List.length_singleton]

/-- No valid execution trace can exceed `K = (attractors f).card` runs. -/
theorem length_le_card_attractors_of_valid {n : ℕ} {f : BooleanState n → BooleanState n} {T : ℕ}
    (hT : HasConvergedBy f T) {trace : List (BooleanState n)}
    (htrace : IsValidSearchTrace f T trace) :
    trace.length ≤ (attractors f).card := by
  rcases discoveredAfter_of_valid hT htrace with ⟨hsub, hcard⟩
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- **Exact `K`-run completeness theorem** (`main.tex:41, 70, 94, 178`):
every valid execution trace of length `K = (attractors f).card` discovers ALL attractors of the
Boolean network, and the combined basin covers all `2^n` states. -/
theorem all_attractors_discovered_of_valid_length_eq {n : ℕ}
    {f : BooleanState n → BooleanState n} {T : ℕ} (hT : HasConvergedBy f T)
    {trace : List (BooleanState n)} (htrace : IsValidSearchTrace f T trace)
    (hlen : trace.length = (attractors f).card) :
    discoveredAfter f trace = attractors f ∧
      discoveredBasin f (discoveredAfter f trace) = Finset.univ := by
  rcases discoveredAfter_of_valid hT htrace with ⟨hsub, hcard⟩
  have heq : discoveredAfter f trace = attractors f :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨heq, ?_⟩
  rw [heq, discoveredBasin_attractors_eq]

/-- Fewer than `K = (attractors f).card` runs cannot discover all attractors. -/
theorem discoveredAfter_ne_attractors_of_lt {n : ℕ} {f : BooleanState n → BooleanState n}
    {trace : List (BooleanState n)} (hlt : trace.length < (attractors f).card) :
    discoveredAfter f trace ≠ attractors f := by
  intro heq
  have hle : (discoveredAfter f trace).card ≤ trace.length := by
    calc
      (discoveredAfter f trace).card ≤ trace.toFinset.card := Finset.card_image_le
      _ ≤ trace.length := List.toFinset_card_le trace
  rw [heq] at hle
  omega

/-- **Existence of an exact `K`-run discovery trace** (`main.tex:94, 178`):
for every synchronous `n`-gene Boolean network `f` and every convergence horizon `T` with
`HasConvergedBy f T`, there exists a valid execution trace of length `K = (attractors f).card`
discovering all `K` attractors in `K` runs. -/
theorem exists_valid_search_trace_exact_runs {n : ℕ} (f : BooleanState n → BooleanState n)
    {T : ℕ} (hT : HasConvergedBy f T) :
    ∃ trace : List (BooleanState n),
      IsValidSearchTrace f T trace ∧
      trace.length = (attractors f).card ∧
      discoveredAfter f trace = attractors f := by
  have hstep : ∀ k ≤ (attractors f).card,
      ∃ trace : List (BooleanState n), IsValidSearchTrace f T trace ∧ trace.length = k := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], ?_, rfl⟩
      intro i hi
      simp at hi
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨l, hl, hlen⟩
      rcases discoveredAfter_of_valid hT hl with ⟨hsub, hcard⟩
      have hssub : discoveredAfter f l ⊂ attractors f :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq] at hcard; omega⟩
      have hexists_y : ∃ y : BooleanState n,
          0 < measureProb (runState f T (discoveredAfter f l)) (finalRegEvent n T {y}) := by
        have htotal_pos :
            0 < measureProb (runState f T (discoveredAfter f l))
              (finalRegEvent n T (discoveredStates (attractors f \ discoveredAfter f l))) := by
          by_cases hE : discoveredAfter f l = ∅
          · rw [runState, ite_eq_left hE, hE, Finset.sdiff_empty, discoveredStates_attractors_eq,
              measureProb_runOneState_allAttractorStates hT]
            norm_num
          · rw [runState, ite_eq_right hE,
              measureProb_searchRunState_undiscovered_eq_one hT
                (Finset.nonempty_iff_ne_empty.mpr hE) hssub]
            norm_num
        have hsum_eq :
            measureProb (runState f T (discoveredAfter f l))
                (finalRegEvent n T (discoveredStates (attractors f \ discoveredAfter f l))) =
              ∑ y ∈ discoveredStates (attractors f \ discoveredAfter f l),
                measureProb (runState f T (discoveredAfter f l)) (finalRegEvent n T {y}) := by
          unfold measureProb
          have hbiU :
              finalRegEvent n T (discoveredStates (attractors f \ discoveredAfter f l)) =
                (discoveredStates (attractors f \ discoveredAfter f l)).biUnion
                  (fun y ↦ finalRegEvent n T {y}) := by
            ext w
            simp [mem_finalRegEvent_iff]
          rw [hbiU, Finset.sum_biUnion]
          intro y₁ _ y₂ _ hne
          change Disjoint (finalRegEvent n T {y₁}) (finalRegEvent n T {y₂})
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          rw [mem_finalRegEvent_iff, Finset.mem_singleton] at hw₁ hw₂
          exact hne (hw₁.symm.trans hw₂)
        rw [hsum_eq] at htotal_pos
        by_contra hall
        push Not at hall
        have hle0 :
            ∑ y ∈ discoveredStates (attractors f \ discoveredAfter f l),
                measureProb (runState f T (discoveredAfter f l)) (finalRegEvent n T {y}) ≤ 0 :=
          Finset.sum_nonpos fun y _ ↦ hall y
        linarith
      rcases hexists_y with ⟨y, hy⟩
      refine ⟨l ++ [y], ?_, by simp [hlen]⟩
      intro i hi
      by_cases hil : i < l.length
      · have htake : (l ++ [y]).take i = l.take i := List.take_append_of_le_length (le_of_lt hil)
        have hget : (l ++ [y])[i]'hi = l[i]'hil := List.getElem_append_left hil
        simpa [htake, hget] using hl i hil
      · have hi_eq : i = l.length := by
          simp at hi
          omega
        subst hi_eq
        have htake : (l ++ [y]).take l.length = l := by simp
        have hget : (l ++ [y])[l.length]'hi = y := by simp
        simpa [htake, hget] using And.intro hssub hy
  rcases hstep (attractors f).card (le_refl _) with ⟨trace, htrace, hlen⟩
  exact ⟨trace, htrace, hlen, (all_attractors_discovered_of_valid_length_eq hT htrace hlen).1⟩

end IterativeAlgorithm

section ConcreteWitnesses

/-- Concrete non-degenerate 3-gene synchronous Boolean network (`2^3 = 8` states) with transient
depth `2`, one static attractor `{(false, false, false)}` (basin size `4`), and one dynamic
2-cycle attractor `{(true, false, false), (true, true, false)}` (basin size `4`). -/
def exampleBN3 (x : BooleanState 3) : BooleanState 3 :=
  ![x 0, if x 0 then !x 1 else x 2, false]

/-- The static attractor `(false, false, false)` of `exampleBN3`. -/
def bn3Static : BooleanState 3 := ![false, false, false]

/-- First state `(true, false, false)` of the dynamic 2-cycle of `exampleBN3`. -/
def bn3Dyn0 : BooleanState 3 := ![true, false, false]

private def bn3Dyn1 : BooleanState 3 := ![true, true, false]

/-- `bn3Static` is a static attractor of `exampleBN3`. -/
theorem exampleBN3_static_attractor : IsStaticAttractor exampleBN3 bn3Static := by
  rw [isStaticAttractor_iff]
  ext i
  fin_cases i <;> rfl

/-- `bn3Dyn0` belongs to a dynamic 2-cycle attractor of `exampleBN3`. -/
theorem exampleBN3_dynamic_attractor : IsDynamicAttractorState exampleBN3 bn3Dyn0 := by
  rw [isDynamicAttractorState_iff]
  have hper2 : IsPeriodicPt exampleBN3 2 bn3Dyn0 := by
    change exampleBN3 (exampleBN3 bn3Dyn0) = bn3Dyn0
    ext i
    fin_cases i <;> rfl
  have hnotfix : ¬ IsFixedPt exampleBN3 bn3Dyn0 := by
    intro h
    have h1 := congrFun h 1
    revert h1
    decide
  have hper : bn3Dyn0 ∈ periodicPts exampleBN3 := mk_mem_periodicPts (by norm_num) hper2
  have hpos : 0 < minimalPeriod exampleBN3 bn3Dyn0 :=
    minimalPeriod_pos_iff_mem_periodicPts.mpr hper
  have hne1 : minimalPeriod exampleBN3 bn3Dyn0 ≠ 1 := by
    intro h1
    exact hnotfix (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
  exact ⟨hper, by omega⟩

/-- `exampleBN3` converges to its attractors by step `T = 2`. -/
theorem exampleBN3_hasConvergedBy_two : HasConvergedBy exampleBN3 2 := by
  rw [hasConvergedBy_iff]
  intro x
  have hcases : exampleBN3^[2] x = bn3Static ∨ exampleBN3^[2] x = bn3Dyn0 ∨
      exampleBN3^[2] x = bn3Dyn1 := by
    revert x
    decide
  rcases hcases with h | h | h
  · rw [h]
    exact (mem_periodicPts_iff_static_or_dynamic _ _).mpr (Or.inl exampleBN3_static_attractor)
  · rw [h]
    exact ((isDynamicAttractorState_iff _ _).mp exampleBN3_dynamic_attractor).1
  · rw [h]
    have h1 : exampleBN3 bn3Dyn0 = bn3Dyn1 := by
      ext i
      fin_cases i <;> rfl
    rw [← h1]
    rcases mem_periodicPts.mp
      ((isDynamicAttractorState_iff _ _).mp exampleBN3_dynamic_attractor).1 with ⟨p, hp, hper⟩
    exact mk_mem_periodicPts hp hper.apply

/-- Joint non-vacuity witness on `exampleBN3`: exhibits a 3-gene Boolean network with both a
static attractor and a dynamic 2-cycle whose full attractor set is discovered in `2` runs. -/
theorem exampleBN3_joint_witness :
    HasConvergedBy exampleBN3 2 ∧
    (∃ s, IsStaticAttractor exampleBN3 s) ∧
    (∃ d, IsDynamicAttractorState exampleBN3 d) ∧
    ∃ trace : List (BooleanState 3),
      IsValidSearchTrace exampleBN3 2 trace ∧
      trace.length = (attractors exampleBN3).card ∧
      discoveredAfter exampleBN3 trace = attractors exampleBN3 :=
  ⟨exampleBN3_hasConvergedBy_two, ⟨bn3Static, exampleBN3_static_attractor⟩,
    ⟨bn3Dyn0, exampleBN3_dynamic_attractor⟩,
    exists_valid_search_trace_exact_runs exampleBN3 exampleBN3_hasConvergedBy_two⟩

/-- Concrete 5-gene synchronous Boolean network (`2^5 = 32` states) with two static attractors
having basin sizes `4` and `28`, illustrating both the single-step (`M / N = 4 / 32 < 3 / 4`,
`J = 1`) and multi-step (`M / N = 28 / 32 > 3 / 4`, `J = 2`) regimes matching the basin-size
split of the 5-gene Giacomantonio example (`main.tex:111`). -/
def exampleBN5 (x : BooleanState 5) : BooleanState 5 :=
  if !x 0 && !x 1 && !x 2 then
    fun _ ↦ false
  else
    fun _ ↦ true

/-- The small-basin static attractor `00000` (basin size `4`) of `exampleBN5`. -/
def bn5Small : BooleanState 5 := fun _ ↦ false

/-- The large-basin static attractor `11111` (basin size `28`) of `exampleBN5`. -/
def bn5Large : BooleanState 5 := fun _ ↦ true

/-- `exampleBN5` converges in `T = 1` step. -/
theorem exampleBN5_hasConvergedBy_one : HasConvergedBy exampleBN5 1 := by
  rw [hasConvergedBy_iff]
  intro x
  have h0 : IsStaticAttractor exampleBN5 bn5Small := by
    rw [isStaticAttractor_iff]
    ext i; fin_cases i <;> rfl
  have h1 : IsStaticAttractor exampleBN5 bn5Large := by
    rw [isStaticAttractor_iff]
    ext i; fin_cases i <;> rfl
  change exampleBN5 x ∈ periodicPts exampleBN5
  unfold exampleBN5
  split_ifs
  · exact (mem_periodicPts_iff_static_or_dynamic _ _).mpr (Or.inl h0)
  · exact (mem_periodicPts_iff_static_or_dynamic _ _).mpr (Or.inl h1)

/-- `exampleBN5` has exact basin sizes `4` (small attractor) and `28` (large attractor), requiring
`J = 1` and `J = 2` suppression iterations respectively, and achieving exact `0`/`1` measurement
probabilities in both directions. -/
theorem exampleBN5_two_regimes_witness :
    (basin exampleBN5 {bn5Small}).card = 4 ∧
    (basin exampleBN5 {bn5Large}).card = 28 ∧
    suppressionSteps (basin exampleBN5 {bn5Small}).card (2 ^ 5) = 1 ∧
    suppressionSteps (basin exampleBN5 {bn5Large}).card (2 ^ 5) = 2 ∧
    measureProb (searchRunState exampleBN5 1 {{bn5Large}}) (finalRegEvent 5 1 {bn5Large}) = 0 ∧
    measureProb (searchRunState exampleBN5 1 {{bn5Large}}) (finalRegEvent 5 1 {bn5Small}) = 1 := by
  have hT := exampleBN5_hasConvergedBy_one
  have hSmallFix : IsStaticAttractor exampleBN5 bn5Small := by
    rw [isStaticAttractor_iff]
    ext i; fin_cases i <;> rfl
  have hLargeFix : IsStaticAttractor exampleBN5 bn5Large := by
    rw [isStaticAttractor_iff]
    ext i; fin_cases i <;> rfl
  have hSmallOrbit : attractorOrbit exampleBN5 bn5Small = {bn5Small} :=
    attractorOrbit_eq_singleton_of_static hSmallFix
  have hLargeOrbit : attractorOrbit exampleBN5 bn5Large = {bn5Large} :=
    attractorOrbit_eq_singleton_of_static hLargeFix
  have hSmallAtt : ({bn5Small} : Finset (BooleanState 5)) ∈ attractors exampleBN5 := by
    rw [← hSmallOrbit]
    exact mem_attractors_iff.mpr ⟨bn5Small,
      (mem_periodicPts_iff_static_or_dynamic _ _).mpr (Or.inl hSmallFix), rfl⟩
  have hLargeAtt : ({bn5Large} : Finset (BooleanState 5)) ∈ attractors exampleBN5 := by
    rw [← hLargeOrbit]
    exact mem_attractors_iff.mpr ⟨bn5Large,
      (mem_periodicPts_iff_static_or_dynamic _ _).mpr (Or.inl hLargeFix), rfl⟩
  have hSmallBasin : basin exampleBN5 {bn5Small} =
      Finset.univ.filter (fun x : BooleanState 5 ↦ !x 0 && !x 1 && !x 2) := by
    ext x
    rw [mem_basin_iff_iterate_mem hT hSmallAtt, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Function.iterate_one, Finset.mem_singleton]
    unfold exampleBN5
    split_ifs with h
    · simp only [h, iff_true]; rfl
    · constructor
      · intro heq
        have h0 := congrFun heq 0
        simp [bn5Small] at h0
      · intro h'
        exact absurd h' h
  have hLargeBasin : basin exampleBN5 {bn5Large} =
      Finset.univ.filter (fun x : BooleanState 5 ↦ !(!x 0 && !x 1 && !x 2)) := by
    ext x
    rw [mem_basin_iff_iterate_mem hT hLargeAtt, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Function.iterate_one, Finset.mem_singleton]
    unfold exampleBN5
    split_ifs with h
    · constructor
      · intro heq
        have h0 := congrFun heq 0
        simp [bn5Large] at h0
      · simp [h]
    · simp only [Bool.not_eq_true', h, iff_true]; rfl
  have hcardS : (basin exampleBN5 {bn5Small}).card = 4 := by
    rw [hSmallBasin]
    decide
  have hcardL : (basin exampleBN5 {bn5Large}).card = 28 := by
    rw [hLargeBasin]
    decide
  have hAttEq : attractors exampleBN5 = {{bn5Small}, {bn5Large}} := by
    ext A
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hA
      rcases nonempty_of_mem_attractors hA with ⟨x, hxA⟩
      have h1 : exampleBN5 x ∈ A := iterate_mem_of_mem_attractors hA hxA 1
      have horb : attractorOrbit exampleBN5 (exampleBN5 x) = A :=
        (attractorOrbit_eq_of_mem_attractor hA h1).2
      unfold exampleBN5 at horb
      split_ifs at horb
      · left; exact horb.symm.trans hSmallOrbit
      · right; exact horb.symm.trans hLargeOrbit
    · rintro (rfl | rfl)
      · exact hSmallAtt
      · exact hLargeAtt
  have hneSL : ({bn5Small} : Finset (BooleanState 5)) ≠ {bn5Large} := by
    intro h
    have hmem : bn5Small ∈ ({bn5Large} : Finset (BooleanState 5)) := h ▸ Finset.mem_singleton_self _
    have h0 := congrFun (Finset.mem_singleton.mp hmem) 0
    simp [bn5Small, bn5Large] at h0
  have hssub : ({({bn5Large} : Finset (BooleanState 5))} : Finset (Finset (BooleanState 5))) ⊂
      attractors exampleBN5 := by
    rw [hAttEq]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro A hA
      simp only [Finset.mem_singleton] at hA
      simp [hA]
    · intro heq
      have hmem : ({bn5Small} : Finset (BooleanState 5)) ∈
          ({({bn5Large} : Finset (BooleanState 5))} : Finset (Finset (BooleanState 5))) :=
        heq.symm ▸ Finset.mem_insert_self _ _
      exact hneSL (Finset.mem_singleton.mp hmem)
  have hzero := measureProb_searchRunState_discovered_eq_zero hT
    (Finset.singleton_nonempty _) hssub
  have hone := measureProb_searchRunState_undiscovered_eq_one hT
    (Finset.singleton_nonempty _) hssub
  have hdiscL : discoveredStates ({({bn5Large} : Finset (BooleanState 5))} :
      Finset (Finset (BooleanState 5))) = {bn5Large} :=
    discoveredStates_singleton _
  have hsdiff : attractors exampleBN5 \ {{bn5Large}} = {{bn5Small}} := by
    rw [hAttEq]
    ext A
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl
      exact ⟨Or.inl rfl, hneSL⟩
  have hdiscS : discoveredStates (attractors exampleBN5 \ {{bn5Large}}) = {bn5Small} := by
    rw [hsdiff]
    exact discoveredStates_singleton _
  rw [hdiscL] at hzero
  rw [hdiscS] at hone
  refine ⟨hcardS, hcardL, ?_, ?_, hzero, hone⟩
  · rw [hcardS]; exact suppressionSteps_four_thirtytwo
  · rw [hcardL]; exact suppressionSteps_twentyeight_thirtytwo

end ConcreteWitnesses

end Papers.arxiv_2408_08814
