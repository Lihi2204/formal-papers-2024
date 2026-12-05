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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Synchronous Boolean Networks, Attractors, and Basins of Attraction

This module formalizes the finite dynamical systems foundation of Rossini, Weidner, Ankerhold, and
Kestler (`arXiv:2408.08814`, Section "Results", `main.tex:75-96`): synchronous Boolean networks on
`n` Boolean variables (`Fin n → Bool`, cardinality `2^n`), static and dynamic attractors, basins of
attraction, finite-time convergence to attractors, and the basin partition of the state space.

All results are proved in generality for an arbitrary finite state space `α` (`[Fintype α]`) and
specialize immediately to `BooleanState n := Fin n → Bool`.

## Main definitions

* `Papers.arxiv_2408_08814.BooleanState`: the `2^n`-element state space `Fin n → Bool`.
* `Papers.arxiv_2408_08814.IsStaticAttractor`: fixed points (`Function.IsFixedPt f x`).
* `Papers.arxiv_2408_08814.IsDynamicAttractorState`: periodic states of minimal period `≥ 2`.
* `Papers.arxiv_2408_08814.attractorOrbit`: the finite cycle `{f^[k] x | k < minimalPeriod f x}`.
* `Papers.arxiv_2408_08814.attractors`: the `Finset` of all attractors (cycles) of `f`.
* `Papers.arxiv_2408_08814.HasConvergedBy`: every state reaches `Function.periodicPts f` by
  step `T`.
* `Papers.arxiv_2408_08814.basin`: the basin of attraction `{x | ∃ t, f^[t] x ∈ A}`.
* `Papers.arxiv_2408_08814.discoveredStates` and `Papers.arxiv_2408_08814.discoveredBasin`:
  the union of states and basins for a collection `D` of discovered attractors.

## Main results

* `Papers.arxiv_2408_08814.hasConvergedBy_of_pred_card_le`: every finite dynamical system
  converges to its attractors within `Fintype.card α - 1` steps.
* `Papers.arxiv_2408_08814.mem_basin_iff_iterate_mem`: once converged by step `T`, membership in
  the basin of an attractor `A` is equivalent to `f^[T] x ∈ A`.
* `Papers.arxiv_2408_08814.existsUnique_attractor_mem_basin` and
  `Papers.arxiv_2408_08814.sum_card_basin`: the basins of distinct attractors partition the
  entire state space.
-/

public section

namespace Papers.arxiv_2408_08814

open Finset Function

/-- The state space `{0, 1}^n` of an `n`-gene synchronous Boolean network (`main.tex:80`). -/
abbrev BooleanState (n : ℕ) : Type := Fin n → Bool

/-- An `n`-gene synchronous Boolean network has `2^n` states (`main.tex:80`). -/
theorem card_booleanState (n : ℕ) : Fintype.card (BooleanState n) = 2 ^ n := by
  simp [BooleanState]

section GeneralDynamics

variable {α : Type*}

/-- A state `x` is a static attractor if it is a fixed point of `f` (`main.tex:96`). -/
def IsStaticAttractor (f : α → α) (x : α) : Prop :=
  IsFixedPt f x

/-- A state `x` belongs to a dynamic attractor if it is periodic with minimal period at least `2`
(`main.tex:96`). -/
def IsDynamicAttractorState (f : α → α) (x : α) : Prop :=
  x ∈ periodicPts f ∧ 2 ≤ minimalPeriod f x

/-- Characterization of static attractors as fixed points `f x = x`. -/
theorem isStaticAttractor_iff (f : α → α) (x : α) :
    IsStaticAttractor f x ↔ f x = x :=
  Iff.rfl

/-- Characterization of dynamic attractor states as periodic states of minimal period `≥ 2`. -/
theorem isDynamicAttractorState_iff (f : α → α) (x : α) :
    IsDynamicAttractorState f x ↔ x ∈ periodicPts f ∧ 2 ≤ minimalPeriod f x :=
  Iff.rfl

/-- Every periodic (attractor) state is either a static attractor or belongs to a dynamic
attractor (`main.tex:96`). -/
theorem mem_periodicPts_iff_static_or_dynamic (f : α → α) (x : α) :
    x ∈ periodicPts f ↔ IsStaticAttractor f x ∨ IsDynamicAttractorState f x := by
  constructor
  · intro hx
    have hpos : 0 < minimalPeriod f x := minimalPeriod_pos_iff_mem_periodicPts.mpr hx
    by_cases h1 : minimalPeriod f x = 1
    · left
      exact minimalPeriod_eq_one_iff_isFixedPt.mp h1
    · right
      exact ⟨hx, by omega⟩
  · rintro (hfix | ⟨hx, _⟩)
    · exact mk_mem_periodicPts Nat.one_pos (hfix.isPeriodicPt 1)
    · exact hx

/-- Static and dynamic attractor states are mutually exclusive. -/
theorem not_isStaticAttractor_and_isDynamicAttractorState (f : α → α) (x : α) :
    ¬ (IsStaticAttractor f x ∧ IsDynamicAttractorState f x) := by
  rintro ⟨hfix, _, h2⟩
  have h1 : minimalPeriod f x = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  omega

/-- `f` has converged to its attractors by time `T` if `f^[T] x` is periodic for every state `x`
(`main.tex:92, 149`). -/
def HasConvergedBy (f : α → α) (T : ℕ) : Prop :=
  ∀ x : α, f^[T] x ∈ periodicPts f

/-- Characterization of `HasConvergedBy f T`. -/
theorem hasConvergedBy_iff (f : α → α) (T : ℕ) :
    HasConvergedBy f T ↔ ∀ x : α, f^[T] x ∈ periodicPts f :=
  Iff.rfl

/-- Once `f` has converged by step `T`, it remains converged at every step `T' ≥ T`. -/
theorem HasConvergedBy.mono {f : α → α} {T T' : ℕ} (h : HasConvergedBy f T) (hTT' : T ≤ T') :
    HasConvergedBy f T' := by
  intro x
  have hT := h x
  rcases mem_periodicPts.mp hT with ⟨p, hp, hper⟩
  have hdiff : f^[T'] x = f^[T' - T] (f^[T] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hTT']
  rw [hdiff]
  exact mk_mem_periodicPts hp (hper.apply_iterate (T' - T))

end GeneralDynamics

section OrbitDynamics

variable {α : Type*} [DecidableEq α]

/-- The finite periodic orbit (attractor cycle) generated by iterating `f` from `x`
(`main.tex:96`). For `x ∈ periodicPts f`, this is the unique attractor containing `x`. -/
noncomputable def attractorOrbit (f : α → α) (x : α) : Finset α :=
  (Finset.range (minimalPeriod f x)).image fun k ↦ f^[k] x

/-- Characterization of membership in `attractorOrbit f x` for a periodic state `x`. -/
theorem mem_attractorOrbit_iff {f : α → α} {x : α} (hx : x ∈ periodicPts f) (y : α) :
    y ∈ attractorOrbit f x ↔ ∃ k : ℕ, f^[k] x = y := by
  have hpos : 0 < minimalPeriod f x := minimalPeriod_pos_iff_mem_periodicPts.mpr hx
  have hper : IsPeriodicPt f (minimalPeriod f x) x := isPeriodicPt_minimalPeriod f x
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k % minimalPeriod f x, Finset.mem_range.mpr (Nat.mod_lt k hpos),
      ?_⟩
    exact hper.iterate_mod_apply k

/-- Every periodic state belongs to its own attractor orbit. -/
theorem mem_attractorOrbit_self {f : α → α} {x : α} (hx : x ∈ periodicPts f) :
    x ∈ attractorOrbit f x :=
  (mem_attractorOrbit_iff hx x).mpr ⟨0, rfl⟩

/-- Every state in the attractor orbit of a periodic state is periodic. -/
theorem mem_periodicPts_of_mem_attractorOrbit {f : α → α} {x y : α}
    (hx : x ∈ periodicPts f) (hy : y ∈ attractorOrbit f x) :
    y ∈ periodicPts f := by
  rcases (mem_attractorOrbit_iff hx y).mp hy with ⟨k, rfl⟩
  rcases mem_periodicPts.mp hx with ⟨p, hp, hper⟩
  exact mk_mem_periodicPts hp (hper.apply_iterate k)

/-- An attractor orbit is invariant under `f`. -/
theorem apply_mem_attractorOrbit {f : α → α} {x y : α}
    (hx : x ∈ periodicPts f) (hy : y ∈ attractorOrbit f x) :
    f y ∈ attractorOrbit f x := by
  rcases (mem_attractorOrbit_iff hx y).mp hy with ⟨k, rfl⟩
  exact (mem_attractorOrbit_iff hx _).mpr ⟨k + 1, by rw [Function.iterate_succ_apply']⟩

/-- An attractor orbit is invariant under arbitrary iterates `f^[t]`. -/
theorem iterate_mem_attractorOrbit {f : α → α} {x y : α}
    (hx : x ∈ periodicPts f) (hy : y ∈ attractorOrbit f x) (t : ℕ) :
    f^[t] y ∈ attractorOrbit f x := by
  induction t with
  | zero => exact hy
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact apply_mem_attractorOrbit hx ih

/-- Any state in `attractorOrbit f x` generates the exact same attractor orbit. -/
theorem attractorOrbit_eq_of_mem {f : α → α} {x y : α}
    (hx : x ∈ periodicPts f) (hy : y ∈ attractorOrbit f x) :
    attractorOrbit f y = attractorOrbit f x := by
  have hy_per : y ∈ periodicPts f := mem_periodicPts_of_mem_attractorOrbit hx hy
  rcases (mem_attractorOrbit_iff hx y).mp hy with ⟨k, rfl⟩
  have hpos : 0 < minimalPeriod f x := minimalPeriod_pos_iff_mem_periodicPts.mpr hx
  have hper : IsPeriodicPt f (minimalPeriod f x) x := isPeriodicPt_minimalPeriod f x
  ext z
  rw [mem_attractorOrbit_iff hy_per, mem_attractorOrbit_iff hx]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, by rw [Function.iterate_add_apply]⟩
  · rintro ⟨m, rfl⟩
    let p := minimalPeriod f x
    have hmul : k ≤ k * p + m := by
      have hp1 : 1 ≤ p := hpos
      nlinarith
    refine ⟨k * p + m - k, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmul, Nat.add_comm (k * p) m,
      Function.iterate_add_apply]
    have hmp : f^[k * p] x = x := by
      simpa [p, Nat.mul_comm] using (hper.mul_const k).eq
    rw [hmp]

/-- The cardinality of `attractorOrbit f x` equals `minimalPeriod f x`. -/
theorem card_attractorOrbit (f : α → α) (x : α) :
    (attractorOrbit f x).card = minimalPeriod f x := by
  unfold attractorOrbit
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact iterate_injOn_Iio_minimalPeriod hi hj hij

/-- A state is a static attractor iff its attractor orbit is a singleton. -/
theorem isStaticAttractor_iff_card_attractorOrbit_eq_one (f : α → α) (x : α) :
    IsStaticAttractor f x ↔ (attractorOrbit f x).card = 1 := by
  rw [card_attractorOrbit, isStaticAttractor_iff]
  exact (minimalPeriod_eq_one_iff_isFixedPt (f := f) (x := x)).symm

/-- For a static attractor, its attractor orbit is `{x}`. -/
theorem attractorOrbit_eq_singleton_of_static {f : α → α} {x : α} (hx : IsStaticAttractor f x) :
    attractorOrbit f x = {x} := by
  have h1 : minimalPeriod f x = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hx
  simp [attractorOrbit, h1]

/-- The set `τ` of all states belonging to a collection `D` of discovered attractors
(`main.tex:151-153`). -/
def discoveredStates (D : Finset (Finset α)) : Finset α :=
  D.biUnion id

/-- Membership characterization for `discoveredStates D`. -/
theorem mem_discoveredStates_iff (D : Finset (Finset α)) (x : α) :
    x ∈ discoveredStates D ↔ ∃ A ∈ D, x ∈ A := by
  simp [discoveredStates]

/-- `discoveredStates` of a singleton `{A}` is `A`. -/
theorem discoveredStates_singleton (A : Finset α) :
    discoveredStates {A} = A := by
  simp [discoveredStates]

end OrbitDynamics

section FintypeOnlyDynamics

variable {α : Type*} [Fintype α]

/-- The set of all attractor states (union of all static and dynamic attractors). -/
noncomputable def allAttractorStates (f : α → α) : Finset α :=
  by
    classical
    exact Finset.univ.filter fun x ↦ x ∈ periodicPts f

/-- Membership characterization for `allAttractorStates f`. -/
theorem mem_allAttractorStates_iff (f : α → α) (x : α) :
    x ∈ allAttractorStates f ↔ x ∈ periodicPts f := by
  classical
  simp [allAttractorStates]

/-- Every state in a finite state space reaches a periodic point within `Fintype.card α - 1`
steps (pigeonhole principle on the state transition graph, `main.tex:92`). -/
theorem hasConvergedBy_of_pred_card_le (f : α → α) {T : ℕ} (hT : Fintype.card α - 1 ≤ T) :
    HasConvergedBy f T := by
  intro x
  have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card α + 1) ↦ f^[k.1] x) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hij, hne⟩
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  have hper : IsPeriodicPt f (j.1 - i.1) (f^[i.1] x) := by
    change f^[j.1 - i.1] (f^[i.1] x) = f^[i.1] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hij]
  have hi_per : f^[i.1] x ∈ periodicPts f := mk_mem_periodicPts (by omega) hper
  have hi_le : i.1 ≤ T := by omega
  rcases mem_periodicPts.mp hi_per with ⟨p, hp, hper'⟩
  have hdiff : f^[T] x = f^[T - i.1] (f^[i.1] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi_le]
  rw [hdiff]
  exact mk_mem_periodicPts hp (hper'.apply_iterate (T - i.1))

/-- The basin of attraction of a set of states `A` is the set of all states whose forward
trajectory eventually enters `A` (`main.tex:94, 148`). -/
noncomputable def basin (f : α → α) (A : Finset α) : Finset α :=
  by
    classical
    exact Finset.univ.filter fun x ↦ ∃ t : ℕ, f^[t] x ∈ A

/-- Membership characterization for `basin f A`. -/
theorem mem_basin_iff (f : α → α) (A : Finset α) (x : α) :
    x ∈ basin f A ↔ ∃ t : ℕ, f^[t] x ∈ A := by
  classical
  simp [basin]

/-- Every attractor is contained in its own basin of attraction. -/
theorem subset_basin (f : α → α) (A : Finset α) : A ⊆ basin f A := by
  intro x hx
  exact (mem_basin_iff f A x).mpr ⟨0, hx⟩

end FintypeOnlyDynamics

section FiniteDynamics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite set of all attractors (distinct periodic cycles) of `f` (`main.tex:78, 92`). -/
noncomputable def attractors (f : α → α) : Finset (Finset α) :=
  by
    classical
    exact (Finset.univ.filter (fun x ↦ x ∈ periodicPts f)).image (attractorOrbit f)

/-- Membership characterization for `attractors f`. -/
theorem mem_attractors_iff {f : α → α} {A : Finset α} :
    A ∈ attractors f ↔ ∃ x ∈ periodicPts f, attractorOrbit f x = A := by
  classical
  simp [attractors]

/-- Every state in an attractor is periodic and generates that attractor. -/
theorem attractorOrbit_eq_of_mem_attractor {f : α → α} {A : Finset α}
    (hA : A ∈ attractors f) {y : α} (hy : y ∈ A) :
    y ∈ periodicPts f ∧ attractorOrbit f y = A := by
  rcases mem_attractors_iff.mp hA with ⟨x, hx, rfl⟩
  exact ⟨mem_periodicPts_of_mem_attractorOrbit hx hy, attractorOrbit_eq_of_mem hx hy⟩

/-- Every attractor is nonempty. -/
theorem nonempty_of_mem_attractors {f : α → α} {A : Finset α} (hA : A ∈ attractors f) :
    A.Nonempty := by
  rcases mem_attractors_iff.mp hA with ⟨x, hx, rfl⟩
  exact ⟨x, mem_attractorOrbit_self hx⟩

/-- Distinct attractors are disjoint. -/
theorem disjoint_of_mem_attractors {f : α → α} {A B : Finset α}
    (hA : A ∈ attractors f) (hB : B ∈ attractors f) (hne : A ≠ B) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro y hyA hyB
  have h1 := (attractorOrbit_eq_of_mem_attractor hA hyA).2
  have h2 := (attractorOrbit_eq_of_mem_attractor hB hyB).2
  exact hne (h1.symm.trans h2)

/-- Every attractor is closed under `f^[t]`. -/
theorem iterate_mem_of_mem_attractors {f : α → α} {A : Finset α}
    (hA : A ∈ attractors f) {y : α} (hy : y ∈ A) (t : ℕ) :
    f^[t] y ∈ A := by
  rcases mem_attractors_iff.mp hA with ⟨x, hx, rfl⟩
  exact iterate_mem_attractorOrbit hx hy t

/-- Every nonempty finite dynamical system has at least one attractor. -/
theorem attractors_nonempty [Nonempty α] (f : α → α) : (attractors f).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty α›
  have hx := hasConvergedBy_of_pred_card_le f (le_refl _) x
  exact ⟨attractorOrbit f (f^[Fintype.card α - 1] x),
    mem_attractors_iff.mpr ⟨_, hx, rfl⟩⟩

/-- Every attractor has a nonempty basin of attraction. -/
theorem basin_nonempty_of_mem_attractors {f : α → α} {A : Finset α} (hA : A ∈ attractors f) :
    (basin f A).Nonempty :=
  (nonempty_of_mem_attractors hA).mono (subset_basin f A)

/-- **Basin-evolution equivalence**: once `f` has converged to its attractors by step `T`, a state
`x` lies in the basin of an attractor `A` if and only if `f^[T] x ∈ A` (`main.tex:149-153`). -/
theorem mem_basin_iff_iterate_mem {f : α → α} {T : ℕ} (hT : HasConvergedBy f T)
    {A : Finset α} (hA : A ∈ attractors f) (x : α) :
    x ∈ basin f A ↔ f^[T] x ∈ A := by
  constructor
  · intro hx
    rcases (mem_basin_iff f A x).mp hx with ⟨t, ht⟩
    let k := max t T
    have hkA : f^[k] x ∈ A := by
      have hdiff : f^[k] x = f^[k - t] (f^[t] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_max_left t T)]
      rw [hdiff]
      exact iterate_mem_of_mem_attractors hA ht (k - t)
    have hTx : f^[T] x ∈ periodicPts f := hT x
    have hk_orbit : f^[k] x ∈ attractorOrbit f (f^[T] x) := by
      refine (mem_attractorOrbit_iff hTx _).mpr ⟨k - T, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_max_right t T)]
    have hEq1 : attractorOrbit f (f^[k] x) = attractorOrbit f (f^[T] x) :=
      attractorOrbit_eq_of_mem hTx hk_orbit
    have hEq2 : attractorOrbit f (f^[k] x) = A :=
      (attractorOrbit_eq_of_mem_attractor hA hkA).2
    have hOrbitEq : attractorOrbit f (f^[T] x) = A := hEq1.symm.trans hEq2
    rw [← hOrbitEq]
    exact mem_attractorOrbit_self hTx
  · intro hTx
    exact (mem_basin_iff f A x).mpr ⟨T, hTx⟩

/-- Every state belongs to the basin of a unique attractor. -/
theorem existsUnique_attractor_mem_basin (f : α → α) (x : α) :
    ∃! A, A ∈ attractors f ∧ x ∈ basin f A := by
  have hT : HasConvergedBy f (Fintype.card α - 1) :=
    hasConvergedBy_of_pred_card_le f (le_refl _)
  let A₀ := attractorOrbit f (f^[Fintype.card α - 1] x)
  have hA₀ : A₀ ∈ attractors f := mem_attractors_iff.mpr ⟨_, hT x, rfl⟩
  have hxA₀ : x ∈ basin f A₀ :=
    (mem_basin_iff_iterate_mem hT hA₀ x).mpr (mem_attractorOrbit_self (hT x))
  refine ⟨A₀, ⟨hA₀, hxA₀⟩, ?_⟩
  rintro B ⟨hB, hxB⟩
  have h1 : f^[Fintype.card α - 1] x ∈ B := (mem_basin_iff_iterate_mem hT hB x).mp hxB
  exact (attractorOrbit_eq_of_mem_attractor hB h1).2.symm

/-- Basins of distinct attractors are disjoint. -/
theorem disjoint_basin_of_mem_attractors {f : α → α} {A B : Finset α}
    (hA : A ∈ attractors f) (hB : B ∈ attractors f) (hne : A ≠ B) :
    Disjoint (basin f A) (basin f B) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  exact hne ((existsUnique_attractor_mem_basin f x).unique ⟨hA, hxA⟩ ⟨hB, hxB⟩)

/-- The union of all attractor basins is the entire state space. -/
theorem biUnion_basin_eq_univ (f : α → α) :
    (attractors f).biUnion (basin f) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  rcases (existsUnique_attractor_mem_basin f x).exists with ⟨A, hA, hx⟩
  exact ⟨A, hA, hx⟩

/-- The basin sizes of all attractors sum to the total number of states. -/
theorem sum_card_basin (f : α → α) :
    ∑ A ∈ attractors f, (basin f A).card = Fintype.card α := by
  have hdisj : Set.PairwiseDisjoint (↑(attractors f) : Set (Finset α)) (basin f) := by
    intro A hA B hB hne
    exact disjoint_basin_of_mem_attractors hA hB hne
  rw [← Finset.card_biUnion hdisj, biUnion_basin_eq_univ, Finset.card_univ]

/-- The union of the basins of attraction of all attractors in `D` (`main.tex:148`). -/
noncomputable def discoveredBasin (f : α → α) (D : Finset (Finset α)) : Finset α :=
  D.biUnion (basin f)

/-- Membership characterization for `discoveredBasin f D`. -/
theorem mem_discoveredBasin_iff (f : α → α) (D : Finset (Finset α)) (x : α) :
    x ∈ discoveredBasin f D ↔ ∃ A ∈ D, x ∈ basin f A := by
  simp [discoveredBasin]

/-- The combined basin of all attractors covers the entire state space. -/
theorem discoveredBasin_attractors_eq (f : α → α) :
    discoveredBasin f (attractors f) = Finset.univ :=
  biUnion_basin_eq_univ f

/-- All attractor states equal the union of all attractors. -/
theorem discoveredStates_attractors_eq (f : α → α) :
    discoveredStates (attractors f) = allAttractorStates f := by
  ext x
  rw [mem_discoveredStates_iff, mem_allAttractorStates_iff]
  constructor
  · rintro ⟨A, hA, hx⟩
    exact (attractorOrbit_eq_of_mem_attractor hA hx).1
  · intro hx
    exact ⟨attractorOrbit f x, mem_attractors_iff.mpr ⟨x, hx, rfl⟩, mem_attractorOrbit_self hx⟩

/-- Once converged by step `T`, a state lies in the combined basin of discovered attractors `D` if
and only if its `T`-step image lies in `discoveredStates D` (`main.tex:149-153`). -/
theorem mem_discoveredBasin_iff_iterate_mem {f : α → α} {T : ℕ} (hT : HasConvergedBy f T)
    {D : Finset (Finset α)} (hD : D ⊆ attractors f) (x : α) :
    x ∈ discoveredBasin f D ↔ f^[T] x ∈ discoveredStates D := by
  rw [mem_discoveredBasin_iff, mem_discoveredStates_iff]
  constructor
  · rintro ⟨A, hAD, hx⟩
    exact ⟨A, hAD, (mem_basin_iff_iterate_mem hT (hD hAD) x).mp hx⟩
  · rintro ⟨A, hAD, hTx⟩
    exact ⟨A, hAD, (mem_basin_iff_iterate_mem hT (hD hAD) x).mpr hTx⟩

/-- The cardinality of `discoveredBasin f D` is the sum of the basin sizes of attractors in `D`. -/
theorem card_discoveredBasin {f : α → α} {D : Finset (Finset α)} (hD : D ⊆ attractors f) :
    (discoveredBasin f D).card = ∑ A ∈ D, (basin f A).card := by
  refine Finset.card_biUnion ?_
  intro A hA B hB hne
  exact disjoint_basin_of_mem_attractors (hD hA) (hD hB) hne

/-- The combined basin of a nonempty collection of attractors is nonempty. -/
theorem card_discoveredBasin_pos {f : α → α} {D : Finset (Finset α)}
    (hD : D ⊆ attractors f) (hne : D.Nonempty) :
    0 < (discoveredBasin f D).card := by
  rcases hne with ⟨A, hAD⟩
  rcases basin_nonempty_of_mem_attractors (hD hAD) with ⟨x, hx⟩
  exact Finset.card_pos.mpr ⟨x, (mem_discoveredBasin_iff f D x).mpr ⟨A, hAD, hx⟩⟩

/-- The combined basin of a proper subset of attractors has size strictly smaller than
`Fintype.card α`. -/
theorem card_discoveredBasin_lt {f : α → α} {D : Finset (Finset α)}
    (hD : D ⊂ attractors f) :
    (discoveredBasin f D).card < Fintype.card α := by
  rcases Finset.exists_of_ssubset hD with ⟨A, hA, hAnD⟩
  rcases basin_nonempty_of_mem_attractors hA with ⟨x, hxA⟩
  have hxn : x ∉ discoveredBasin f D := by
    intro hxD
    rcases (mem_discoveredBasin_iff f D x).mp hxD with ⟨B, hBD, hxB⟩
    have hdisj := disjoint_basin_of_mem_attractors hA (hD.subset hBD) (fun h ↦ hAnD (h ▸ hBD))
    exact Finset.disjoint_left.mp hdisj hxA hxB
  have hssub : discoveredBasin f D ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun h ↦ hxn (h ▸ Finset.mem_univ x)
  simpa using Finset.card_lt_card hssub

/-- The complement of `discoveredBasin f D` is the union of the basins of undiscovered
attractors `attractors f \ D`. -/
theorem compl_discoveredBasin_eq {f : α → α} {D : Finset (Finset α)}
    (hD : D ⊆ attractors f) :
    (discoveredBasin f D)ᶜ = discoveredBasin f (attractors f \ D) := by
  ext x
  rw [Finset.mem_compl, mem_discoveredBasin_iff, mem_discoveredBasin_iff]
  rcases (existsUnique_attractor_mem_basin f x) with ⟨A, ⟨hA, hxA⟩, huniq⟩
  constructor
  · intro hnot
    refine ⟨A, Finset.mem_sdiff.mpr ⟨hA, fun hAD ↦ hnot ⟨A, hAD, hxA⟩⟩, hxA⟩
  · rintro ⟨B, hBsdiff, hxB⟩ ⟨C, hCD, hxC⟩
    have hBA : B = A := huniq B ⟨(Finset.mem_sdiff.mp hBsdiff).1, hxB⟩
    have hCA : C = A := huniq C ⟨hD hCD, hxC⟩
    exact (Finset.mem_sdiff.mp hBsdiff).2 (hBA ▸ hCA ▸ hCD)

end FiniteDynamics

end Papers.arxiv_2408_08814
