module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis David Rivera, "A convergence not
   metrizable", arXiv:2410.12792 (v1), https://arxiv.org/abs/2410.12792v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Separation.Basic

/-!
# Strongly Second Countable Spaces and Path-Component Hypotheses

This module formalizes the foundational definitions and domain examples from Luis David Rivera,
*A convergence not metrizable* (`arXiv:2410.12792v1`):

1. **Strongly second countable spaces (`IsStronglySecondCountable`)**: topological (in particular,
   metric) spaces admitting a countable dense subset whose complement is also dense.
2. **Cardinality and enumeration properties**: any nonempty $T_1$ (in particular, metric) strongly
   second countable space is infinite, its witnessing countable dense subset is infinite, and it
   admits an injective sequence `e : ℕ → M` whose range is dense and co-dense.
3. **Intended-domain witnesses**: `ℝ` is strongly second countable (witnessed by `ℚ` and `ℝ \ ℚ`),
   and `ℝ` has a non-unitary path-component.

## Main declarations

- `Papers.arxiv_2410_12792.IsStronglySecondCountable`: predicate asserting the existence of a
  countable dense subset with dense complement.
- `Papers.arxiv_2410_12792.isStronglySecondCountable_def`,
  `Papers.arxiv_2410_12792.isStronglySecondCountable_iff`: definitional unfolding lemmas.
- `Papers.arxiv_2410_12792.IsStronglySecondCountable.infinite`,
  `Papers.arxiv_2410_12792.IsStronglySecondCountable.exists_injective_enumeration`: structural
  consequences on nonempty $T_1$ spaces.
- `Papers.arxiv_2410_12792.isStronglySecondCountable_real`: `ℝ` is strongly second countable.
- `Papers.arxiv_2410_12792.exists_nontrivial_pathComponent_iff`,
  `Papers.arxiv_2410_12792.exists_nontrivial_pathComponent_real`: characterization and `ℝ`
  witness for having a non-unitary path-component.

## Source correspondence

- `A_convergence_not_metrizable.tex`:
  - Lines 91–95: Definition (strongly second countable metric space).
  - Lines 97–99: Example (`ℝ` with `ℚ` and `ℝ \ ℚ`).
  - Lines 105–106 & 119–121 & 132: hypotheses of the main proposition (non-unitary path-component
    and enumeration of `D`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2410_12792

/-- A topological (in particular, metric) space `M` is **strongly second countable** if there
exists a countable dense subset `D ⊆ M` whose complement `Dᶜ` is also dense in `M`. -/
@[expose]
def IsStronglySecondCountable (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ D : Set M, D.Countable ∧ Dense D ∧ Dense Dᶜ

/-- Unfolds `IsStronglySecondCountable M` to its existential characterization. -/
theorem isStronglySecondCountable_def (M : Type*) [TopologicalSpace M] :
    IsStronglySecondCountable M = ∃ D : Set M, D.Countable ∧ Dense D ∧ Dense Dᶜ :=
  rfl

/-- Characterization of `IsStronglySecondCountable M` via a countable dense set with dense
complement. -/
@[simp, grind =]
theorem isStronglySecondCountable_iff (M : Type*) [TopologicalSpace M] :
    IsStronglySecondCountable M ↔ ∃ D : Set M, D.Countable ∧ Dense D ∧ Dense Dᶜ :=
  Iff.rfl

/-- In a nonempty $T_1$ space, any dense subset `D` whose complement `Dᶜ` is also dense must be
infinite (since a finite subset of a $T_1$ space is closed, so density would force `D = univ`). -/
theorem infinite_of_dense_of_dense_compl {M : Type*} [TopologicalSpace M] [T1Space M] [Nonempty M]
    {D : Set M} (hD : Dense D) (hDc : Dense Dᶜ) : D.Infinite := by
  intro hfin
  have hD_univ : D = univ := by
    rw [← hfin.isClosed.closure_eq]
    exact hD.closure_eq
  have hDc_empty : Dᶜ = ∅ := by simp [hD_univ]
  have hne : (Dᶜ : Set M).Nonempty := hDc.nonempty
  simp [hDc_empty] at hne

/-- Any nonempty $T_1$ (in particular, metric) strongly second countable space is infinite. -/
theorem IsStronglySecondCountable.infinite {M : Type*} [TopologicalSpace M] [T1Space M]
    [Nonempty M] (hM : IsStronglySecondCountable M) : Infinite M := by
  obtain ⟨D, _, hD, hDc⟩ := hM
  exact (infinite_of_dense_of_dense_compl hD hDc).to_type

/-- Any nonempty $T_1$ (in particular, metric) strongly second countable space admits an injective
sequence `e : ℕ → M` whose range is countable, dense, and has dense complement. -/
theorem IsStronglySecondCountable.exists_injective_enumeration {M : Type*} [TopologicalSpace M]
    [T1Space M] [Nonempty M] (hM : IsStronglySecondCountable M) :
    ∃ e : ℕ → M, Injective e ∧ Dense (range e) ∧ Dense (range e)ᶜ := by
  obtain ⟨D, hD_count, hD_dense, hDc_dense⟩ := hM
  have hD_inf : D.Infinite := infinite_of_dense_of_dense_compl hD_dense hDc_dense
  have : Countable D := hD_count.to_subtype
  have : Infinite D := hD_inf.to_subtype
  have : Encodable D := Encodable.ofCountable D
  let f : D ≃ ℕ := (Denumerable.ofEncodableOfInfinite D).eqv
  have hrange : range (fun n ↦ (f.symm n : M)) = D := by
    ext x
    simp only [mem_range]
    refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ (f.symm n).2, fun hx ↦ ⟨f ⟨x, hx⟩, by simp⟩⟩
  refine ⟨fun n ↦ (f.symm n : M), ?_, ?_, ?_⟩
  · intro m n hmn
    exact f.symm.injective (Subtype.ext hmn)
  · rwa [hrange]
  · rwa [hrange]

/-- The real line `ℝ` with its standard metric topology is strongly second countable, witnessed by
the countable dense subset `ℚ` (`Set.range ((↑) : ℚ → ℝ)`) and its dense complement `ℝ \ ℚ`. -/
theorem isStronglySecondCountable_real : IsStronglySecondCountable ℝ := by
  refine ⟨range ((↑) : ℚ → ℝ), countable_range _, Rat.denseRange_cast, ?_⟩
  have hcompl : (range ((↑) : ℚ → ℝ))ᶜ = {x : ℝ | Irrational x} := by
    ext x
    simp [Irrational]
  rw [hcompl]
  exact dense_irrational

/-- A topological space `N` has a non-unitary (nontrivial) path-component if and only if there
exist two distinct points `a ≠ b` in `N` joined by a continuous path. -/
theorem exists_nontrivial_pathComponent_iff {N : Type*} [TopologicalSpace N] :
    (∃ y : N, (pathComponent y).Nontrivial) ↔ ∃ a b : N, a ≠ b ∧ Joined a b := by
  constructor
  · rintro ⟨y, a, ha, b, hb, hab⟩
    exact ⟨a, b, hab, ha.symm.trans hb⟩
  · rintro ⟨a, b, hab, hj⟩
    exact ⟨a, a, mem_pathComponent_self a, b, hj, hab⟩

/-- The real line `ℝ` has a non-unitary path-component (containing `0` and `1`). -/
theorem exists_nontrivial_pathComponent_real :
    ∃ y : ℝ, (pathComponent y).Nontrivial := by
  rw [exists_nontrivial_pathComponent_iff]
  refine ⟨0, 1, zero_ne_one, ?_⟩
  exact ⟨⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩, by simp, by simp⟩

end Papers.arxiv_2410_12792
