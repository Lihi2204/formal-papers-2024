module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin, Asmaa
   Abdo, Mohammad Alcheikh, "Optimal Convergence Rate for Mirror Descent Methods with special
   Time-Varying Step Sizes Rules", arXiv:2401.04754, https://arxiv.org/abs/2401.04754. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04754.ConstrainedMirror
public import Papers.arxiv_2401_04754.FunctionalConstraintsCore

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Strong

/-!
# Adaptive Mirror Descent for Many Functional Constraints: Core Theory and Rates

This module formalizes the modified adaptive mirror-descent method for optimization problems with
many functional constraints and its repaired convergence theorems and complexity remarks under
standard Lean axioms for `arXiv:2401.04754` ("Optimal Convergence Rate for Mirror Descent Methods
with special Time-Varying Step Sizes Rules").

## Main declarations

- Multi-constraint productive / non-productive partition, adaptive step sizes, runs, and
  zero-subgradient optimality guard:
  `manyProductiveSteps`, `manyProductiveSteps_def`, `mem_manyProductiveSteps_iff`,
  `manyNonproductiveSteps`, `manyNonproductiveSteps_def`, `mem_manyNonproductiveSteps_iff`,
  `manyProductiveSteps_disj_manyNonproductiveSteps`,
  `manyProductiveSteps_union_manyNonproductiveSteps`,
  `sum_manyProductiveSteps_add_manyNonproductiveSteps`,
  `manyProductiveSteps_card_add_manyNonproductiveSteps_card`,
  `manyProductiveSteps_eq_productiveSteps_maxConstraint`,
  `manyNonproductiveSteps_eq_nonproductiveSteps_maxConstraint`,
  `adaptiveGradNorm`, `adaptiveGradNorm_def`, `adaptiveGradNorm_of_mem_manyProductiveSteps`,
  `adaptiveGradNorm_of_mem_manyNonproductiveSteps`,
  `adaptiveStepSize`, `adaptiveStepSize_def`, `adaptiveStepSize_pos_of_pos`,
  `adaptiveStepSize_of_mem_manyProductiveSteps`, `adaptiveStepSize_of_mem_manyNonproductiveSteps`,
  `adaptiveManyConstrAvg`, `adaptiveManyConstrAvg_def`, `adaptiveManyConstrAvg_eq_weightedAvg`,
  `adaptiveManyConstrAvg_zero`, `IsAdaptiveManyConstrRun`, `isAdaptiveManyConstrRun_def`,
  `isEpsSolution_of_mem_manyProductiveSteps_norm_zero`, `norm_pos_of_subdiffOn_violated`,
  `adaptiveManyConstrQIdx`, `adaptiveManyConstrQIdx_def`, `lt_of_adaptiveManyConstrQIdx`,
  `adaptiveManyConstrRun`, `adaptiveManyConstrRun_def`, `adaptiveManyConstrRun_zero`,
  `adaptiveManyConstrRun_one`, `adaptiveManyConstrRun_succ`,
  `adaptiveManyConstrRun_isEpsSolution_or_run`,
  `adaptiveStoppingCriterion`, `adaptiveStoppingCriterion_def`.
- Repaired convergence theorems and `m ≥ 1` complexity analysis:
  `theorem_alg4_m_neg_one`, `theorem_alg4_of_anti`, `theorem_alg4_strict_of_anti_of_lt`,
  `remark_alg4_intermediate_le`, `remark_alg4_m_ge_one_of_lower_bound`, `remark_alg4_m_ge_one`.

## Source correspondence

- `mainFullpaper.tex`:
  - `\label{alg_new_constraints_modif}`: `manyProductiveSteps`, `manyNonproductiveSteps`,
    `adaptiveGradNorm`, `adaptiveStepSize`, `adaptiveManyConstrAvg`, `IsAdaptiveManyConstrRun`,
    `isEpsSolution_of_mem_manyProductiveSteps_norm_zero`, `norm_pos_of_subdiffOn_violated`,
    `adaptiveManyConstrRun`, `adaptiveManyConstrRun_isEpsSolution_or_run`,
    `adaptiveStoppingCriterion`.
  - `\label{theorem_alg4}`: `theorem_alg4_m_neg_one`,
    `theorem_alg4_of_anti`, `theorem_alg4_strict_of_anti_of_lt`.
  - Remark following `\label{theorem_alg4}` (`m ≥ 1` complexity):
    `remark_alg4_intermediate_le`, `remark_alg4_m_ge_one_of_lower_bound`, `remark_alg4_m_ge_one`.

## Formalization Notes

See `README.md#formalization-notes` and
`Papers/arxiv_2401_04754/FunctionalConstraintsManyExamples.lean` for compiling counterexamples
documenting the exact scope of the unamended theorem and complexity remark.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Multi-Constraint Step Partition, Adaptive Step Sizes, and Constructive Run -/

section AdaptiveManyConstrSetup

section ManyStepPartition

variable {E : Type*}

/-- The set `I ⊆ Icc 1 k` of productive iterations (`∀ s : Fin p, g s (x i) ≤ ε`) for a family
of `p` functional constraints `g : Fin p → E → ℝ`. -/
noncomputable def manyProductiveSteps {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E)
    (k : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun i ↦ ∀ s : Fin p, g s (x i) ≤ ε) (Classical.decPred _) (Finset.Icc 1 k)

theorem manyProductiveSteps_def {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E) (k : ℕ) :
    manyProductiveSteps g ε x k =
      @Finset.filter ℕ (fun i ↦ ∀ s : Fin p, g s (x i) ≤ ε) (Classical.decPred _)
        (Finset.Icc 1 k) := rfl

@[simp, grind =]
theorem mem_manyProductiveSteps_iff {p : ℕ} {g : Fin p → E → ℝ} {ε : ℝ} {x : ℕ → E}
    {k i : ℕ} :
    i ∈ manyProductiveSteps g ε x k ↔ i ∈ Finset.Icc 1 k ∧ ∀ s : Fin p, g s (x i) ≤ ε := by
  simp [manyProductiveSteps_def]

/-- The set `J ⊆ Icc 1 k` of non-productive iterations (`∃ s : Fin p, ε < g s (x j)`) for a
family of `p` functional constraints `g : Fin p → E → ℝ`. -/
noncomputable def manyNonproductiveSteps {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E)
    (k : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun j ↦ ∃ s : Fin p, ε < g s (x j)) (Classical.decPred _) (Finset.Icc 1 k)

theorem manyNonproductiveSteps_def {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E) (k : ℕ) :
    manyNonproductiveSteps g ε x k =
      @Finset.filter ℕ (fun j ↦ ∃ s : Fin p, ε < g s (x j)) (Classical.decPred _)
        (Finset.Icc 1 k) := rfl

@[simp, grind =]
theorem mem_manyNonproductiveSteps_iff {p : ℕ} {g : Fin p → E → ℝ} {ε : ℝ} {x : ℕ → E}
    {k j : ℕ} :
    j ∈ manyNonproductiveSteps g ε x k ↔ j ∈ Finset.Icc 1 k ∧ ∃ s : Fin p, ε < g s (x j) := by
  simp [manyNonproductiveSteps_def]

/-- Multi-constraint productive and non-productive step sets are disjoint. -/
theorem manyProductiveSteps_disj_manyNonproductiveSteps {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ)
    (x : ℕ → E) (k : ℕ) :
    Disjoint (manyProductiveSteps g ε x k) (manyNonproductiveSteps g ε x k) := by
  rw [Finset.disjoint_left]
  intro i hiI hiJ
  obtain ⟨s, hs⟩ := (mem_manyNonproductiveSteps_iff.mp hiJ).2
  linarith [(mem_manyProductiveSteps_iff.mp hiI).2 s]

/-- Multi-constraint productive and non-productive step sets partition `Finset.Icc 1 k`. -/
theorem manyProductiveSteps_union_manyNonproductiveSteps {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ)
    (x : ℕ → E) (k : ℕ) :
    manyProductiveSteps g ε x k ∪ manyNonproductiveSteps g ε x k = Finset.Icc 1 k := by
  ext i
  simp only [Finset.mem_union, mem_manyProductiveSteps_iff, mem_manyNonproductiveSteps_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
  by_cases hprod : ∀ s : Fin p, g s (x i) ≤ ε
  · exact Or.inl ⟨hi, hprod⟩
  · push Not at hprod; exact Or.inr ⟨hi, hprod⟩

/-- Partition identity for sums over `Finset.Icc 1 k` into multi-constraint productive and
non-productive steps. -/
theorem sum_manyProductiveSteps_add_manyNonproductiveSteps {M : Type*} [AddCommMonoid M]
    {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E) (k : ℕ) (φ : ℕ → M) :
    (∑ i ∈ manyProductiveSteps g ε x k, φ i) + (∑ j ∈ manyNonproductiveSteps g ε x k, φ j) =
      ∑ i ∈ Finset.Icc 1 k, φ i := by
  rw [← Finset.sum_union (manyProductiveSteps_disj_manyNonproductiveSteps g ε x k),
    manyProductiveSteps_union_manyNonproductiveSteps]

/-- Cardinality identity `|I| + |J| = k` for multi-constraint productive and non-productive steps.
-/
theorem manyProductiveSteps_card_add_manyNonproductiveSteps_card {p : ℕ} (g : Fin p → E → ℝ)
    (ε : ℝ) (x : ℕ → E) (k : ℕ) :
    (manyProductiveSteps g ε x k).card + (manyNonproductiveSteps g ε x k).card = k := by
  rw [← Finset.card_union_of_disjoint (manyProductiveSteps_disj_manyNonproductiveSteps g ε x k),
    manyProductiveSteps_union_manyNonproductiveSteps, Nat.card_Icc, Nat.add_sub_cancel]

/-- For `p ≥ 1` (`[NeZero p]`), `manyProductiveSteps g ε x k` coincides with
`productiveSteps (maxConstraint g) ε x k`. -/
theorem manyProductiveSteps_eq_productiveSteps_maxConstraint {p : ℕ} [NeZero p]
    (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E) (k : ℕ) :
    manyProductiveSteps g ε x k = productiveSteps (maxConstraint g) ε x k := by
  ext i
  rw [mem_manyProductiveSteps_iff, mem_productiveSteps_iff, maxConstraint_le_iff]

/-- For `p ≥ 1` (`[NeZero p]`), `manyNonproductiveSteps g ε x k` coincides with
`nonproductiveSteps (maxConstraint g) ε x k`. -/
theorem manyNonproductiveSteps_eq_nonproductiveSteps_maxConstraint {p : ℕ} [NeZero p]
    (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E) (k : ℕ) :
    manyNonproductiveSteps g ε x k = nonproductiveSteps (maxConstraint g) ε x k := by
  ext j
  rw [mem_manyNonproductiveSteps_iff, mem_nonproductiveSteps_iff]
  constructor
  · rintro ⟨hj, s, hs⟩; exact ⟨hj, hs.trans_le (le_maxConstraint g s (x j))⟩
  · rintro ⟨hj, hmax⟩
    refine ⟨hj, ?_⟩
    by_contra hno
    push Not at hno
    exact hmax.not_ge (maxConstraint_le_iff.mpr hno)

/-- Violated-constraint index selector returning an index `s : Fin p` with `ε < g s x` whenever
one exists, defaulting to `0` otherwise (`[NeZero p]`). -/
noncomputable def adaptiveManyConstrQIdx {p : ℕ} [NeZero p] (g : Fin p → E → ℝ) (ε : ℝ)
    (x : E) : Fin p :=
  @dite (Fin p) (∃ s : Fin p, ε < g s x) (Classical.propDecidable _) Classical.choose (fun _ ↦ 0)

theorem adaptiveManyConstrQIdx_def {p : ℕ} [NeZero p] (g : Fin p → E → ℝ) (ε : ℝ) (x : E) :
    adaptiveManyConstrQIdx g ε x =
      @dite (Fin p) (∃ s : Fin p, ε < g s x) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ 0) := rfl

theorem lt_of_adaptiveManyConstrQIdx {p : ℕ} [NeZero p] {g : Fin p → E → ℝ} {ε : ℝ} {x : E}
    (hex : ∃ s : Fin p, ε < g s x) :
    ε < g (adaptiveManyConstrQIdx g ε x) x := by
  rw [adaptiveManyConstrQIdx_def, dite_eq_left hex]
  exact Classical.choose_spec hex

end ManyStepPartition

section AdaptiveDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adaptive dual-norm coefficient `L_i`: `‖df i‖` on productive iterations
(`∀ s : Fin p, g s (x i) ≤ ε`) and `‖dg i‖` on non-productive iterations. -/
noncomputable def adaptiveGradNorm {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E)
    (df dg : ℕ → StrongDual ℝ E) (i : ℕ) : ℝ :=
  @ite ℝ (∀ s : Fin p, g s (x i) ≤ ε) (Classical.propDecidable _) ‖df i‖ ‖dg i‖

theorem adaptiveGradNorm_def {p : ℕ} (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E)
    (df dg : ℕ → StrongDual ℝ E) (i : ℕ) :
    adaptiveGradNorm g ε x df dg i =
      @ite ℝ (∀ s : Fin p, g s (x i) ≤ ε) (Classical.propDecidable _) ‖df i‖ ‖dg i‖ := rfl

theorem adaptiveGradNorm_of_mem_manyProductiveSteps {p : ℕ} {g : Fin p → E → ℝ} {ε : ℝ}
    {x : ℕ → E} (df dg : ℕ → StrongDual ℝ E) {k i : ℕ}
    (hi : i ∈ manyProductiveSteps g ε x k) :
    adaptiveGradNorm g ε x df dg i = ‖df i‖ := by
  rw [adaptiveGradNorm_def, ite_eq_left (mem_manyProductiveSteps_iff.mp hi).2]

theorem adaptiveGradNorm_of_mem_manyNonproductiveSteps {p : ℕ} {g : Fin p → E → ℝ} {ε : ℝ}
    {x : ℕ → E} (df dg : ℕ → StrongDual ℝ E) {k j : ℕ}
    (hj : j ∈ manyNonproductiveSteps g ε x k) :
    adaptiveGradNorm g ε x df dg j = ‖dg j‖ := by
  obtain ⟨s, hs⟩ := (mem_manyNonproductiveSteps_iff.mp hj).2
  have hnot : ¬ ∀ s' : Fin p, g s' (x j) ≤ ε := fun h ↦ hs.not_ge (h s)
  rw [adaptiveGradNorm_def, ite_eq_right hnot]

/-- Adaptive mirror-descent step size `γ_i = √(2 * σ) / (adaptiveGradNorm g ε x df dg i * √i)`.
-/
noncomputable def adaptiveStepSize {p : ℕ} (σ : ℝ) (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E)
    (df dg : ℕ → StrongDual ℝ E) (i : ℕ) : ℝ :=
  Real.sqrt (2 * σ) / (adaptiveGradNorm g ε x df dg i * Real.sqrt (i : ℝ))

theorem adaptiveStepSize_def {p : ℕ} (σ : ℝ) (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E)
    (df dg : ℕ → StrongDual ℝ E) (i : ℕ) :
    adaptiveStepSize σ g ε x df dg i =
      Real.sqrt (2 * σ) / (adaptiveGradNorm g ε x df dg i * Real.sqrt (i : ℝ)) := rfl

theorem adaptiveStepSize_pos_of_pos {p : ℕ} {σ : ℝ} {g : Fin p → E → ℝ} {ε : ℝ} {x : ℕ → E}
    {df dg : ℕ → StrongDual ℝ E} {i : ℕ} (hσ : 0 < σ) (hi : 1 ≤ i)
    (hL : 0 < adaptiveGradNorm g ε x df dg i) :
    0 < adaptiveStepSize σ g ε x df dg i := by
  rw [adaptiveStepSize_def]
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem adaptiveStepSize_of_mem_manyProductiveSteps {p : ℕ} (σ : ℝ) {g : Fin p → E → ℝ}
    {ε : ℝ} {x : ℕ → E} (df dg : ℕ → StrongDual ℝ E) {k i : ℕ}
    (hi : i ∈ manyProductiveSteps g ε x k) :
    adaptiveStepSize σ g ε x df dg i = Real.sqrt (2 * σ) / (‖df i‖ * Real.sqrt (i : ℝ)) := by
  rw [adaptiveStepSize_def, adaptiveGradNorm_of_mem_manyProductiveSteps df dg hi]

theorem adaptiveStepSize_of_mem_manyNonproductiveSteps {p : ℕ} (σ : ℝ) {g : Fin p → E → ℝ}
    {ε : ℝ} {x : ℕ → E} (df dg : ℕ → StrongDual ℝ E) {k j : ℕ}
    (hj : j ∈ manyNonproductiveSteps g ε x k) :
    adaptiveStepSize σ g ε x df dg j = Real.sqrt (2 * σ) / (‖dg j‖ * Real.sqrt (j : ℝ)) := by
  rw [adaptiveStepSize_def, adaptiveGradNorm_of_mem_manyNonproductiveSteps df dg hj]

/-- Power-weighted ergodic output `xHat` of the adaptive many-constraint mirror-descent method
over `I = manyProductiveSteps g ε x k`. -/
noncomputable def adaptiveManyConstrAvg {p : ℕ} (σ : ℝ) (g : Fin p → E → ℝ) (ε m : ℝ)
    (x : ℕ → E) (df : ℕ → StrongDual ℝ E) (k : ℕ) : E :=
  weightedAvg (manyProductiveSteps g ε x k)
    (fun i ↦ (Real.sqrt (2 * σ) / (‖df i‖ * Real.sqrt (i : ℝ))) ^ (-m)) x

theorem adaptiveManyConstrAvg_def {p : ℕ} (σ : ℝ) (g : Fin p → E → ℝ) (ε m : ℝ) (x : ℕ → E)
    (df : ℕ → StrongDual ℝ E) (k : ℕ) :
    adaptiveManyConstrAvg σ g ε m x df k =
      weightedAvg (manyProductiveSteps g ε x k)
        (fun i ↦ (Real.sqrt (2 * σ) / (‖df i‖ * Real.sqrt (i : ℝ))) ^ (-m)) x := rfl

theorem adaptiveManyConstrAvg_eq_weightedAvg {p : ℕ} (σ : ℝ) (g : Fin p → E → ℝ) (ε m : ℝ)
    (x : ℕ → E) (df dg : ℕ → StrongDual ℝ E) (k : ℕ) :
    adaptiveManyConstrAvg σ g ε m x df k =
      weightedAvg (manyProductiveSteps g ε x k)
        (fun i ↦ (adaptiveStepSize σ g ε x df dg i) ^ (-m)) x := by
  rw [adaptiveManyConstrAvg_def, weightedAvg_def, weightedAvg_def]
  have h1 : (∑ i ∈ manyProductiveSteps g ε x k,
      (Real.sqrt (2 * σ) / (‖df i‖ * Real.sqrt (i : ℝ))) ^ (-m)) =
      ∑ i ∈ manyProductiveSteps g ε x k, (adaptiveStepSize σ g ε x df dg i) ^ (-m) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [adaptiveStepSize_of_mem_manyProductiveSteps σ df dg hi]
  have h2 : (∑ i ∈ manyProductiveSteps g ε x k,
      (Real.sqrt (2 * σ) / (‖df i‖ * Real.sqrt (i : ℝ))) ^ (-m) • x i) =
      ∑ i ∈ manyProductiveSteps g ε x k,
        (adaptiveStepSize σ g ε x df dg i) ^ (-m) • x i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [adaptiveStepSize_of_mem_manyProductiveSteps σ df dg hi]
  rw [h1, h2]

@[simp, grind =]
theorem adaptiveManyConstrAvg_zero {p : ℕ} (σ : ℝ) (g : Fin p → E → ℝ) (ε : ℝ) (x : ℕ → E)
    (df : ℕ → StrongDual ℝ E) (k : ℕ) :
    adaptiveManyConstrAvg σ g ε 0 x df k =
      ((manyProductiveSteps g ε x k).card : ℝ)⁻¹ •
        ∑ i ∈ manyProductiveSteps g ε x k, x i := by
  rw [adaptiveManyConstrAvg_def, weightedAvg_rpow_zero]

/-- Relational predicate characterizing a `k`-step trajectory `x : ℕ → E` of the adaptive
mirror-descent method for `p` functional constraints `g : Fin p → E → ℝ`:
1. `x i ∈ Q` for all `i ∈ Icc 1 (k + 1)`;
2. on productive steps `i ∈ I`, `df i ∈ subdiffOn f Q (x i)` with `0 < ‖df i‖` and `x (i + 1)`
   minimizes `bregmanProxObj ψ (df i) (adaptiveStepSize σ g ε x df dg i)⁻¹ (x i)` on `Q`;
3. on non-productive steps `j ∈ J`, `qIdx j : Fin p` witnesses `ε < g (qIdx j) (x j)`,
   `dg j ∈ subdiffOn (g (qIdx j)) Q (x j)` with `0 < ‖dg j‖`, and `x (j + 1)` minimizes
   `bregmanProxObj ψ (dg j) (adaptiveStepSize σ g ε x df dg j)⁻¹ (x j)` on `Q`. -/
def IsAdaptiveManyConstrRun {p : ℕ} (Q : Set E) (ψ f : E → ℝ) (g : Fin p → E → ℝ)
    (σ ε : ℝ) (qIdx : ℕ → Fin p) (df dg : ℕ → StrongDual ℝ E) (x : ℕ → E) (k : ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 (k + 1), x i ∈ Q) ∧
    (∀ i ∈ manyProductiveSteps g ε x k,
      df i ∈ subdiffOn f Q (x i) ∧ 0 < ‖df i‖ ∧
      IsMinOn (Optimization.bregmanProxObj ψ (df i) (adaptiveStepSize σ g ε x df dg i)⁻¹ (x i))
        Q (x (i + 1))) ∧
    (∀ j ∈ manyNonproductiveSteps g ε x k,
      ε < g (qIdx j) (x j) ∧ dg j ∈ subdiffOn (g (qIdx j)) Q (x j) ∧ 0 < ‖dg j‖ ∧
      IsMinOn (Optimization.bregmanProxObj ψ (dg j) (adaptiveStepSize σ g ε x df dg j)⁻¹ (x j))
        Q (x (j + 1)))

theorem isAdaptiveManyConstrRun_def {p : ℕ} (Q : Set E) (ψ f : E → ℝ) (g : Fin p → E → ℝ)
    (σ ε : ℝ) (qIdx : ℕ → Fin p) (df dg : ℕ → StrongDual ℝ E) (x : ℕ → E) (k : ℕ) :
    IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k ↔
      (∀ i ∈ Finset.Icc 1 (k + 1), x i ∈ Q) ∧
        (∀ i ∈ manyProductiveSteps g ε x k,
          df i ∈ subdiffOn f Q (x i) ∧ 0 < ‖df i‖ ∧
          IsMinOn (Optimization.bregmanProxObj ψ (df i) (adaptiveStepSize σ g ε x df dg i)⁻¹ (x i))
            Q (x (i + 1))) ∧
        (∀ j ∈ manyNonproductiveSteps g ε x k,
          ε < g (qIdx j) (x j) ∧ dg j ∈ subdiffOn (g (qIdx j)) Q (x j) ∧ 0 < ‖dg j‖ ∧
          IsMinOn (Optimization.bregmanProxObj ψ (dg j) (adaptiveStepSize σ g ε x df dg j)⁻¹ (x j))
            Q (x (j + 1))) := Iff.rfl

/-- **Zero-subgradient optimality guard (productive step)**: if `i ∈ manyProductiveSteps g ε x k`,
`x i ∈ Q`, `df i ∈ subdiffOn f Q (x i)` with `‖df i‖ = 0`, `xStar ∈ Q`, and `0 ≤ ε`, then
`x i ∈ Q` is already an exact constrained minimizer (`f (x i) - f xStar ≤ 0 ≤ ε`) and satisfies
`∀ s : Fin p, g s (x i) ≤ ε`. -/
theorem isEpsSolution_of_mem_manyProductiveSteps_norm_zero {p : ℕ} {Q : Set E} {f : E → ℝ}
    {g : Fin p → E → ℝ} {ε : ℝ} {x : ℕ → E} {df : ℕ → StrongDual ℝ E} {k i : ℕ} {xStar : E}
    (hi : i ∈ manyProductiveSteps g ε x k) (hxi : x i ∈ Q) (hdf : df i ∈ subdiffOn f Q (x i))
    (hzero : ‖df i‖ = 0) (hxStar : xStar ∈ Q) (hε : 0 ≤ ε) :
    x i ∈ Q ∧ f (x i) - f xStar ≤ 0 ∧ f (x i) - f xStar ≤ ε ∧ ∀ s : Fin p, g s (x i) ≤ ε := by
  have hsub := hdf xStar hxStar
  have hdf0 : df i = 0 := norm_eq_zero.mp hzero
  rw [hdf0, zero_apply, add_zero] at hsub
  have hle0 : f (x i) - f xStar ≤ 0 := sub_nonpos.mpr hsub
  exact ⟨hxi, hle0, hle0.trans hε, (mem_manyProductiveSteps_iff.mp hi).2⟩

/-- **Automatic non-zero subgradient on violated constraints**: if `xStar ∈ Q`, `0 ≤ ε`,
`ε < gs xj`, `gs xStar ≤ 0`, and `v ∈ subdiffOn gs Q xj`, then `0 < ‖v‖`. -/
theorem norm_pos_of_subdiffOn_violated {Q : Set E} {gs : E → ℝ} {ε : ℝ} {xj xStar : E}
    {v : StrongDual ℝ E} (hxStar : xStar ∈ Q) (hε : 0 ≤ ε)
    (hgt : ε < gs xj) (hfeas : gs xStar ≤ 0) (hv : v ∈ subdiffOn gs Q xj) :
    0 < ‖v‖ := by
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
  · exfalso
    have hsub := hv xStar hxStar
    have hv0 : v = 0 := norm_eq_zero.mp h0.symm
    rw [hv0, zero_apply, add_zero] at hsub
    linarith
  · exact hpos

/-- Constructive `1`-indexed recursion generating iterates of the adaptive mirror-descent method
for `p` functional constraints (`[NeZero p]`). When a productive iterate has `‖chooseSubgrad f Q
Mf xk‖ = 0`, the sequence stays stationary at `xk` rather than dividing by zero. -/
noncomputable def adaptiveManyConstrRun {p : ℕ} [NeZero p] (Q : Set E) (ψ f : E → ℝ)
    (g : Fin p → E → ℝ) (σ Mf Mg ε : ℝ) (x1 : E) : ℕ → E
  | 0 => x1
  | 1 => x1
  | k + 2 =>
      let xk := adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 (k + 1)
      let v : StrongDual ℝ E :=
        @ite (StrongDual ℝ E) (∀ s : Fin p, g s xk ≤ ε) (Classical.propDecidable _)
          (chooseSubgrad f Q Mf xk)
          (chooseSubgrad (g (adaptiveManyConstrQIdx g ε xk)) Q Mg xk)
      if ‖v‖ = 0 then xk
      else
        let γk : ℝ := Real.sqrt (2 * σ) / (‖v‖ * Real.sqrt (((k + 1 : ℕ) : ℝ)))
        Optimization.bregmanProx Q ψ v γk⁻¹ xk

theorem adaptiveManyConstrRun_def {p : ℕ} [NeZero p] (Q : Set E) (ψ f : E → ℝ)
    (g : Fin p → E → ℝ) (σ Mf Mg ε : ℝ) (x1 : E) (n : ℕ) :
    adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 n =
      match n with
      | 0 => x1
      | 1 => x1
      | k + 2 =>
          let xk := adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 (k + 1)
          let v : StrongDual ℝ E :=
            @ite (StrongDual ℝ E) (∀ s : Fin p, g s xk ≤ ε) (Classical.propDecidable _)
              (chooseSubgrad f Q Mf xk)
              (chooseSubgrad (g (adaptiveManyConstrQIdx g ε xk)) Q Mg xk)
          if ‖v‖ = 0 then xk
          else
            let γk : ℝ := Real.sqrt (2 * σ) / (‖v‖ * Real.sqrt (((k + 1 : ℕ) : ℝ)))
            Optimization.bregmanProx Q ψ v γk⁻¹ xk := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

@[simp, grind =]
theorem adaptiveManyConstrRun_zero {p : ℕ} [NeZero p] (Q : Set E) (ψ f : E → ℝ)
    (g : Fin p → E → ℝ) (σ Mf Mg ε : ℝ) (x1 : E) :
    adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 0 = x1 := rfl

@[simp, grind =]
theorem adaptiveManyConstrRun_one {p : ℕ} [NeZero p] (Q : Set E) (ψ f : E → ℝ)
    (g : Fin p → E → ℝ) (σ Mf Mg ε : ℝ) (x1 : E) :
    adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 1 = x1 := rfl

theorem adaptiveManyConstrRun_succ {p : ℕ} [NeZero p] (Q : Set E) (ψ f : E → ℝ)
    (g : Fin p → E → ℝ) (σ Mf Mg ε : ℝ) (x1 : E) {k : ℕ} (hk : 1 ≤ k) :
    adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 (k + 1) =
      let xk := adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 k
      let v : StrongDual ℝ E :=
        @ite (StrongDual ℝ E) (∀ s : Fin p, g s xk ≤ ε) (Classical.propDecidable _)
          (chooseSubgrad f Q Mf xk)
          (chooseSubgrad (g (adaptiveManyConstrQIdx g ε xk)) Q Mg xk)
      if ‖v‖ = 0 then xk
      else
        let γk : ℝ := Real.sqrt (2 * σ) / (‖v‖ * Real.sqrt (k : ℝ))
        Optimization.bregmanProx Q ψ v γk⁻¹ xk := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m]; rfl

/-- **Constructive dichotomy for `adaptiveManyConstrRun`**: for every horizon `k`, either some
productive iterate `i ∈ manyProductiveSteps g ε x k` already attains `f (x i) ≤ f xStar` with
`∀ s, g s (x i) ≤ ε`, or `adaptiveManyConstrRun` forms a valid `IsAdaptiveManyConstrRun` with
nonzero adaptive step sizes and subgradients bounded by `Mf` and `Mg`. -/
theorem adaptiveManyConstrRun_isEpsSolution_or_run {p : ℕ} [NeZero p] {Q : Set E}
    {ψ f : E → ℝ} {g : Fin p → E → ℝ} {σ Mf Mg ε : ℝ} {x1 xStar : E}
    (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q)
    (hf_conv : ConvexOn ℝ Q f) (hMf : 0 ≤ Mf)
    (hf_lip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ Mf * ‖u - v‖)
    (hg_conv : ∀ s : Fin p, ConvexOn ℝ Q (g s)) (hMg : 0 ≤ Mg)
    (hg_lip : ∀ s : Fin p, ∀ u ∈ Q, ∀ v ∈ Q, |g s u - g s v| ≤ Mg * ‖u - v‖)
    (hε : 0 ≤ ε) (hx1 : x1 ∈ Q) (hxStar : xStar ∈ feasibleSet Q g) (k : ℕ) :
    let x := adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1
    let qIdx : ℕ → Fin p := fun i ↦ adaptiveManyConstrQIdx g ε (x i)
    let df : ℕ → StrongDual ℝ E := fun i ↦ chooseSubgrad f Q Mf (x i)
    let dg : ℕ → StrongDual ℝ E := fun j ↦ chooseSubgrad (g (qIdx j)) Q Mg (x j)
    (∃ i ∈ manyProductiveSteps g ε x k, f (x i) ≤ f xStar ∧ ∀ s : Fin p, g s (x i) ≤ ε) ∨
      (IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k ∧
        (∀ i : ℕ, ‖df i‖ ≤ Mf) ∧ (∀ j : ℕ, ‖dg j‖ ≤ Mg)) := by
  set x := adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1
  set qIdx : ℕ → Fin p := fun i ↦ adaptiveManyConstrQIdx g ε (x i)
  set df : ℕ → StrongDual ℝ E := fun i ↦ chooseSubgrad f Q Mf (x i)
  set dg : ℕ → StrongDual ℝ E := fun j ↦ chooseSubgrad (g (qIdx j)) Q Mg (x j)
  have hx_mem : ∀ n : ℕ, x n ∈ Q := fun n ↦ by
    induction n with
    | zero => exact hx1
    | succ m ih =>
      cases m with
      | zero => exact hx1
      | succ r =>
        change adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 (r + 2) ∈ Q
        rw [adaptiveManyConstrRun_def]
        dsimp only; split_ifs
        · exact ih
        · exact Optimization.bregmanProx_mem _ _ _ hQ_comp ⟨x1, hx1⟩ hψ_cont
        · exact ih
        · exact Optimization.bregmanProx_mem _ _ _ hQ_comp ⟨x1, hx1⟩ hψ_cont
  by_cases hzero : ∃ i ∈ manyProductiveSteps g ε x k, ‖df i‖ = 0
  · obtain ⟨i, hiI, hzi⟩ := hzero
    obtain ⟨hxStar_Q, -⟩ := mem_feasibleSet_iff.mp hxStar
    obtain ⟨-, hgap0, -, hgs⟩ :=
      isEpsSolution_of_mem_manyProductiveSteps_norm_zero hiI (hx_mem i)
        (chooseSubgrad_mem_subdiffOn hf_conv hMf hf_lip (hx_mem i)) hzi hxStar_Q hε
    exact Or.inl ⟨i, hiI, sub_nonpos.mp hgap0, hgs⟩
  · push Not at hzero
    refine Or.inr ⟨⟨fun i _ ↦ hx_mem i, fun i hiI ↦ ?_, fun j hjJ ↦ ?_⟩,
      fun i ↦ norm_chooseSubgrad_le f Q hMf (x i),
      fun j ↦ norm_chooseSubgrad_le (g (qIdx j)) Q hMg (x j)⟩
    · have hdf_sub : df i ∈ subdiffOn f Q (x i) :=
        chooseSubgrad_mem_subdiffOn hf_conv hMf hf_lip (hx_mem i)
      have hdf_pos : 0 < ‖df i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hzero i hiI))
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (mem_manyProductiveSteps_iff.mp hiI).1).1
      have hprod : ∀ s : Fin p, g s (x i) ≤ ε := (mem_manyProductiveSteps_iff.mp hiI).2
      have hx_eq : x (i + 1) =
          Optimization.bregmanProx Q ψ (df i) (adaptiveStepSize σ g ε x df dg i)⁻¹ (x i) := by
        rw [show x (i + 1) = adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 (i + 1) from rfl,
          adaptiveManyConstrRun_succ Q ψ f g σ Mf Mg ε x1 hi1]
        dsimp only
        have hite_v : @ite (StrongDual ℝ E) (∀ s : Fin p, g s (x i) ≤ ε)
            (Classical.propDecidable _) (chooseSubgrad f Q Mf (x i))
            (chooseSubgrad (g (adaptiveManyConstrQIdx g ε (x i))) Q Mg (x i)) = df i := by
          rw [ite_eq_left hprod]
        rw [hite_v, ite_eq_right hdf_pos.ne',
          adaptiveStepSize_of_mem_manyProductiveSteps σ df dg hiI]
      refine ⟨hdf_sub, hdf_pos, ?_⟩
      rw [hx_eq]
      exact Optimization.isMinOn_bregmanProx _ _ _ hQ_comp ⟨x1, hx1⟩ hψ_cont
    · obtain ⟨hj_Icc, hex⟩ := mem_manyNonproductiveSteps_iff.mp hjJ
      have hlt : ε < g (qIdx j) (x j) := lt_of_adaptiveManyConstrQIdx hex
      have hdg_sub : dg j ∈ subdiffOn (g (qIdx j)) Q (x j) :=
        chooseSubgrad_mem_subdiffOn (hg_conv (qIdx j)) hMg (hg_lip (qIdx j)) (hx_mem j)
      obtain ⟨hxStar_Q, hg_xStar⟩ := mem_feasibleSet_iff.mp hxStar
      have hdg_pos : 0 < ‖dg j‖ :=
        norm_pos_of_subdiffOn_violated hxStar_Q hε hlt (hg_xStar (qIdx j)) hdg_sub
      have hnot : ¬ ∀ s : Fin p, g s (x j) ≤ ε := fun h ↦ hlt.not_ge (h (qIdx j))
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
      have hx_eq : x (j + 1) =
          Optimization.bregmanProx Q ψ (dg j) (adaptiveStepSize σ g ε x df dg j)⁻¹ (x j) := by
        rw [show x (j + 1) = adaptiveManyConstrRun Q ψ f g σ Mf Mg ε x1 (j + 1) from rfl,
          adaptiveManyConstrRun_succ Q ψ f g σ Mf Mg ε x1 hj1]
        dsimp only
        have hite_v : @ite (StrongDual ℝ E) (∀ s : Fin p, g s (x j) ≤ ε)
            (Classical.propDecidable _) (chooseSubgrad f Q Mf (x j))
            (chooseSubgrad (g (adaptiveManyConstrQIdx g ε (x j))) Q Mg (x j)) = dg j := by
          rw [ite_eq_right hnot]
        rw [hite_v, ite_eq_right hdg_pos.ne',
          adaptiveStepSize_of_mem_manyNonproductiveSteps σ df dg hjJ]
      refine ⟨hlt, hdg_sub, hdg_pos, ?_⟩
      rw [hx_eq]
      exact Optimization.isMinOn_bregmanProx _ _ _ hQ_comp ⟨x1, hx1⟩ hψ_cont

/-- Online stopping inequality for the modified adaptive mirror-descent method with many
functional constraints. -/
noncomputable def adaptiveStoppingCriterion {p : ℕ} (σ θ1 M ε m : ℝ) (g : Fin p → E → ℝ)
    (x : ℕ → E) (df dg : ℕ → StrongDual ℝ E) (k : ℕ) : Prop :=
  θ1 * (M * Real.sqrt (k : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) +
      (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
        ((∑ i ∈ manyProductiveSteps g ε x k, (Real.sqrt (i : ℝ)) ^ (m - 1) * ‖df i‖ ^ (m + 1)) +
          (∑ j ∈ manyNonproductiveSteps g ε x k,
            (Real.sqrt (j : ℝ)) ^ (m - 1) * ‖dg j‖ ^ (m + 1))) ≤
    ε * ∑ i ∈ Finset.Icc 1 k, (adaptiveGradNorm g ε x df dg i * Real.sqrt (i : ℝ) /
      Real.sqrt (2 * σ)) ^ m

theorem adaptiveStoppingCriterion_def {p : ℕ} (σ θ1 M ε m : ℝ) (g : Fin p → E → ℝ)
    (x : ℕ → E) (df dg : ℕ → StrongDual ℝ E) (k : ℕ) :
    adaptiveStoppingCriterion σ θ1 M ε m g x df dg k ↔
      θ1 * (M * Real.sqrt (k : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) +
          (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
            ((∑ i ∈ manyProductiveSteps g ε x k,
                (Real.sqrt (i : ℝ)) ^ (m - 1) * ‖df i‖ ^ (m + 1)) +
              (∑ j ∈ manyNonproductiveSteps g ε x k,
                (Real.sqrt (j : ℝ)) ^ (m - 1) * ‖dg j‖ ^ (m + 1))) ≤
        ε * ∑ i ∈ Finset.Icc 1 k,
          (adaptiveGradNorm g ε x df dg i * Real.sqrt (i : ℝ) / Real.sqrt (2 * σ)) ^ m :=
  Iff.rfl

end AdaptiveDefs

end AdaptiveManyConstrSetup

/-! ### Repaired Convergence Theorems and Complexity Analysis for Many Functional Constraints -/

section TheoremAlg4AndRemark

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bregmanDiv_nonneg_of_sc {Q : Set E} {ψ : E → ℝ} {σ : ℝ} {u v : E}
    (hψ : StrongConvexOn Q σ ψ) (hσ : 0 ≤ σ) (hu : u ∈ Q) (hv : v ∈ Q)
    (hdiff : DifferentiableAt ℝ ψ v) :
    0 ≤ bregmanDivergence ψ u v :=
  (by positivity : 0 ≤ (σ / 2) * ‖v - u‖ ^ 2).trans
    (bregmanDivergence_ge_half_sigma_norm_sq hψ hu hv hdiff)

private lemma adaptiveStepSize_rpow_neg {σ L : ℝ} {i : ℕ} (hσ : 0 < σ) (hL : 0 < L)
    (hi : 1 ≤ i) (r : ℝ) :
    (Real.sqrt (2 * σ) / (L * Real.sqrt (i : ℝ))) ^ (-r) =
      (L * Real.sqrt (i : ℝ) / Real.sqrt (2 * σ)) ^ r := by
  have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hsi_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hdiv_nn : 0 ≤ Real.sqrt (2 * σ) / (L * Real.sqrt (i : ℝ)) := by positivity
  rw [Real.rpow_neg hdiv_nn, ← Real.inv_rpow hdiv_nn, inv_div]

private lemma adaptive_subgrad_sq_term_eq {σ L m : ℝ} {i : ℕ} (hσ : 0 < σ) (hL : 0 < L)
    (hi : 1 ≤ i) :
    (2 * σ)⁻¹ * ((Real.sqrt (2 * σ) / (L * Real.sqrt (i : ℝ))) ^ (-(m - 1)) * L ^ 2) =
      (Real.sqrt (2 * σ)) ^ (-(m + 1)) * ((Real.sqrt (i : ℝ)) ^ (m - 1) * L ^ (m + 1)) := by
  have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hsi_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [adaptiveStepSize_rpow_neg hσ hL hi (m - 1),
    Real.div_rpow (by positivity) h2σ_pos.le,
    Real.mul_rpow hL.le hsi_pos.le]
  have hinv_2σ : (2 * σ)⁻¹ = (Real.sqrt (2 * σ)) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg h2σ_pos.le, Real.rpow_two, Real.sq_sqrt (by positivity)]
  have hL_sq : L ^ 2 = L ^ (2 : ℝ) := (Real.rpow_two L).symm
  rw [hinv_2σ, hL_sq]
  have hL_pow : L ^ (m - 1) * L ^ (2 : ℝ) = L ^ (m + 1) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have hs_pow : (Real.sqrt (2 * σ)) ^ (-2 : ℝ) * ((Real.sqrt (2 * σ)) ^ (m - 1))⁻¹ =
      (Real.sqrt (2 * σ)) ^ (-(m + 1)) := by
    rw [← Real.rpow_neg h2σ_pos.le, ← Real.rpow_add h2σ_pos]; congr 1; ring
  calc
    (Real.sqrt (2 * σ)) ^ (-2 : ℝ) *
        (L ^ (m - 1) * (Real.sqrt (i : ℝ)) ^ (m - 1) / (Real.sqrt (2 * σ)) ^ (m - 1) *
          L ^ (2 : ℝ))
        = ((Real.sqrt (2 * σ)) ^ (-2 : ℝ) * ((Real.sqrt (2 * σ)) ^ (m - 1))⁻¹) *
            ((Real.sqrt (i : ℝ)) ^ (m - 1) * (L ^ (m - 1) * L ^ (2 : ℝ))) := by
          rw [div_eq_mul_inv]; ring
    _ = (Real.sqrt (2 * σ)) ^ (-(m + 1)) * ((Real.sqrt (i : ℝ)) ^ (m - 1) * L ^ (m + 1)) := by
          rw [hs_pow, hL_pow]

private lemma adaptive_many_weighted_sum_le {p : ℕ} {Q : Set E} {ψ f : E → ℝ} {g : Fin p → E → ℝ}
    {σ ε m : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {k : ℕ}
    {xStar : E} (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) (hxStar : xStar ∈ Q)
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k) :
    let γ := adaptiveStepSize σ g ε x df dg
    (∑ i ∈ manyProductiveSteps g ε x k, (γ i) ^ (-m) * (f (x i) - f xStar)) +
        (∑ j ∈ manyNonproductiveSteps g ε x k,
          (γ j) ^ (-m) * (g (qIdx j) (x j) - g (qIdx j) xStar)) ≤
      (∑ i ∈ Finset.Icc 1 k,
        (γ i) ^ (-(m + 1)) *
          (bregmanDivergence ψ xStar (x i) - bregmanDivergence ψ xStar (x (i + 1)))) +
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
          ((∑ i ∈ manyProductiveSteps g ε x k, (Real.sqrt (i : ℝ)) ^ (m - 1) * ‖df i‖ ^ (m + 1)) +
            (∑ j ∈ manyNonproductiveSteps g ε x k,
              (Real.sqrt (j : ℝ)) ^ (m - 1) * ‖dg j‖ ^ (m + 1))) := by
  set γ := adaptiveStepSize σ g ε x df dg
  have hrpow_step : ∀ {L Δ : ℝ} {i : ℕ}, 0 < L → 1 ≤ i →
      (Real.sqrt (2 * σ) / (L * Real.sqrt (i : ℝ))) ^ (-m) *
          (Δ / (Real.sqrt (2 * σ) / (L * Real.sqrt (i : ℝ))) +
            (Real.sqrt (2 * σ) / (L * Real.sqrt (i : ℝ))) * L ^ 2 / (2 * σ)) =
        (Real.sqrt (2 * σ) / (L * Real.sqrt (i : ℝ))) ^ (-(m + 1)) * Δ +
          (Real.sqrt (2 * σ)) ^ (-(m + 1)) * ((Real.sqrt (i : ℝ)) ^ (m - 1) * L ^ (m + 1)) := by
    intro L Δ i hL hi
    have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
    have hsi_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    set γ0 : ℝ := Real.sqrt (2 * σ) / (L * Real.sqrt (i : ℝ))
    have hγ0_pos : 0 < γ0 := by positivity
    have h1 : γ0 ^ (-m) / γ0 = γ0 ^ (-(m + 1)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hγ0_pos]; congr 1; ring
    have h2 : γ0 ^ (-m) * γ0 = γ0 ^ (-(m - 1)) := by
      nth_rw 2 [← Real.rpow_one γ0]; rw [← Real.rpow_add hγ0_pos]; congr 1; ring
    calc
      γ0 ^ (-m) * (Δ / γ0 + γ0 * L ^ 2 / (2 * σ))
          = (γ0 ^ (-m) / γ0) * Δ + (2 * σ)⁻¹ * ((γ0 ^ (-m) * γ0) * L ^ 2) := by ring
      _ = γ0 ^ (-(m + 1)) * Δ + (2 * σ)⁻¹ * (γ0 ^ (-(m - 1)) * L ^ 2) := by rw [h1, h2]
      _ = γ0 ^ (-(m + 1)) * Δ +
            (Real.sqrt (2 * σ)) ^ (-(m + 1)) * ((Real.sqrt (i : ℝ)) ^ (m - 1) * L ^ (m + 1)) := by
          rw [adaptive_subgrad_sq_term_eq hσ hL hi]
  have hI : ∀ i ∈ manyProductiveSteps g ε x k,
      (γ i) ^ (-m) * (f (x i) - f xStar) ≤
        (γ i) ^ (-(m + 1)) *
          (bregmanDivergence ψ xStar (x i) - bregmanDivergence ψ xStar (x (i + 1))) +
          (Real.sqrt (2 * σ)) ^ (-(m + 1)) * ((Real.sqrt (i : ℝ)) ^ (m - 1) * ‖df i‖ ^ (m + 1)) :=
    fun i hi ↦ by
      obtain ⟨hi_Icc, -⟩ := mem_manyProductiveSteps_iff.mp hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_Icc).1
      obtain ⟨hdf, hdf_pos, hmin⟩ := hrun.2.1 i hi
      have hγi_eq : γ i = Real.sqrt (2 * σ) / (‖df i‖ * Real.sqrt (i : ℝ)) :=
        adaptiveStepSize_of_mem_manyProductiveSteps σ df dg hi
      have hγi_pos : 0 < γ i := adaptiveStepSize_pos_of_pos hσ hi1
        ((adaptiveGradNorm_of_mem_manyProductiveSteps df dg hi).symm ▸ hdf_pos)
      have hxi : x i ∈ Q := hrun.1 i (Finset.mem_Icc.mpr ⟨hi1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hi_Icc).2⟩)
      have hxi1 : x (i + 1) ∈ Q := hrun.1 (i + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i,
        Nat.add_le_add_right (Finset.mem_Icc.mp hi_Icc).2 1⟩)
      have hmul := mul_le_mul_of_nonneg_left
        (mirror_step_subgrad_le hψ hσ hγi_pos hxi1 hxi hxStar hmin
          (hdiff _ hxi1) (hdiff _ hxi) hdf)
        (Real.rpow_nonneg hγi_pos.le (-m))
      rw [hγi_eq] at hmul ⊢
      exact hmul.trans_eq (hrpow_step hdf_pos hi1)
  have hJ : ∀ j ∈ manyNonproductiveSteps g ε x k,
      (γ j) ^ (-m) * (g (qIdx j) (x j) - g (qIdx j) xStar) ≤
        (γ j) ^ (-(m + 1)) *
          (bregmanDivergence ψ xStar (x j) - bregmanDivergence ψ xStar (x (j + 1))) +
          (Real.sqrt (2 * σ)) ^ (-(m + 1)) * ((Real.sqrt (j : ℝ)) ^ (m - 1) * ‖dg j‖ ^ (m + 1)) :=
    fun j hj ↦ by
      obtain ⟨hj_Icc, -⟩ := mem_manyNonproductiveSteps_iff.mp hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
      obtain ⟨-, hdg, hdg_pos, hmin⟩ := hrun.2.2 j hj
      have hγj_eq : γ j = Real.sqrt (2 * σ) / (‖dg j‖ * Real.sqrt (j : ℝ)) :=
        adaptiveStepSize_of_mem_manyNonproductiveSteps σ df dg hj
      have hγj_pos : 0 < γ j := adaptiveStepSize_pos_of_pos hσ hj1
        ((adaptiveGradNorm_of_mem_manyNonproductiveSteps df dg hj).symm ▸ hdg_pos)
      have hxj : x j ∈ Q := hrun.1 j (Finset.mem_Icc.mpr ⟨hj1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hj_Icc).2⟩)
      have hxj1 : x (j + 1) ∈ Q := hrun.1 (j + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j,
        Nat.add_le_add_right (Finset.mem_Icc.mp hj_Icc).2 1⟩)
      have hmul := mul_le_mul_of_nonneg_left
        (mirror_step_subgrad_le hψ hσ hγj_pos hxj1 hxj hxStar hmin
          (hdiff _ hxj1) (hdiff _ hxj) hdg)
        (Real.rpow_nonneg hγj_pos.le (-m))
      rw [hγj_eq] at hmul ⊢
      exact hmul.trans_eq (hrpow_step hdg_pos hj1)
  have hsumI := Finset.sum_le_sum hI
  have hsumJ := Finset.sum_le_sum hJ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumI hsumJ
  have hpart := sum_manyProductiveSteps_add_manyNonproductiveSteps g ε x k
    (fun i ↦ (γ i) ^ (-(m + 1)) *
      (bregmanDivergence ψ xStar (x i) - bregmanDivergence ψ xStar (x (i + 1))))
  linarith

private lemma adaptive_stopping_rhs_split {p : ℕ} (σ ε m : ℝ) (g : Fin p → E → ℝ) (x : ℕ → E)
    (df dg : ℕ → StrongDual ℝ E) (k : ℕ) (hσ : 0 < σ)
    (hL_pos : ∀ i ∈ Finset.Icc 1 k, 0 < adaptiveGradNorm g ε x df dg i) :
    ε * ∑ i ∈ Finset.Icc 1 k,
        (adaptiveGradNorm g ε x df dg i * Real.sqrt (i : ℝ) / Real.sqrt (2 * σ)) ^ m =
      ε * (∑ i ∈ manyProductiveSteps g ε x k, (adaptiveStepSize σ g ε x df dg i) ^ (-m)) +
        ε * (∑ j ∈ manyNonproductiveSteps g ε x k, (adaptiveStepSize σ g ε x df dg j) ^ (-m)) := by
  have hcongr : ∑ i ∈ Finset.Icc 1 k,
      (adaptiveGradNorm g ε x df dg i * Real.sqrt (i : ℝ) / Real.sqrt (2 * σ)) ^ m =
      ∑ i ∈ Finset.Icc 1 k, (adaptiveStepSize σ g ε x df dg i) ^ (-m) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [adaptiveStepSize_def,
      adaptiveStepSize_rpow_neg hσ (hL_pos i hi) (Finset.mem_Icc.mp hi).1 m]
  rw [hcongr, ← sum_manyProductiveSteps_add_manyNonproductiveSteps g ε x k
    (fun i ↦ (adaptiveStepSize σ g ε x df dg i) ^ (-m)), mul_add]

private lemma adaptive_many_nonproductive_gap_ge {p : ℕ} {g : Fin p → E → ℝ} {ε m : ℝ}
    {qIdx : ℕ → Fin p} {σ : ℝ} {x : ℕ → E} {df dg : ℕ → StrongDual ℝ E} {k : ℕ} {xStar : E}
    (hσ : 0 < σ) (hxStar : ∀ s : Fin p, g s xStar ≤ 0)
    (hq : ∀ j ∈ manyNonproductiveSteps g ε x k, ε < g (qIdx j) (x j))
    (hdg_pos : ∀ j ∈ manyNonproductiveSteps g ε x k, 0 < ‖dg j‖) :
    ε * ∑ j ∈ manyNonproductiveSteps g ε x k, (adaptiveStepSize σ g ε x df dg j) ^ (-m) ≤
      ∑ j ∈ manyNonproductiveSteps g ε x k,
        (adaptiveStepSize σ g ε x df dg j) ^ (-m) * (g (qIdx j) (x j) - g (qIdx j) xStar) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hγ_pos := adaptiveStepSize_pos_of_pos hσ
    (Finset.mem_Icc.mp (mem_manyNonproductiveSteps_iff.mp hj).1).1
    ((adaptiveGradNorm_of_mem_manyNonproductiveSteps df dg hj).symm ▸ hdg_pos j hj)
  have hw_pos : 0 < (adaptiveStepSize σ g ε x df dg j) ^ (-m) := Real.rpow_pos_of_pos hγ_pos _
  nlinarith [hq j hj, hxStar (qIdx j)]

private lemma adaptive_many_nonproductive_gap_gt {p : ℕ} {g : Fin p → E → ℝ} {ε m : ℝ}
    {qIdx : ℕ → Fin p} {σ : ℝ} {x : ℕ → E} {df dg : ℕ → StrongDual ℝ E} {k : ℕ} {xStar : E}
    (hσ : 0 < σ) (hxStar : ∀ s : Fin p, g s xStar ≤ 0)
    (hJ_ne : (manyNonproductiveSteps g ε x k).Nonempty)
    (hq : ∀ j ∈ manyNonproductiveSteps g ε x k, ε < g (qIdx j) (x j))
    (hdg_pos : ∀ j ∈ manyNonproductiveSteps g ε x k, 0 < ‖dg j‖) :
    ε * ∑ j ∈ manyNonproductiveSteps g ε x k, (adaptiveStepSize σ g ε x df dg j) ^ (-m) <
      ∑ j ∈ manyNonproductiveSteps g ε x k,
        (adaptiveStepSize σ g ε x df dg j) ^ (-m) * (g (qIdx j) (x j) - g (qIdx j) xStar) := by
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty hJ_ne fun j hj ↦ ?_
  have hγ_pos := adaptiveStepSize_pos_of_pos hσ
    (Finset.mem_Icc.mp (mem_manyNonproductiveSteps_iff.mp hj).1).1
    ((adaptiveGradNorm_of_mem_manyNonproductiveSteps df dg hj).symm ▸ hdg_pos j hj)
  have hw_pos : 0 < (adaptiveStepSize σ g ε x df dg j) ^ (-m) := Real.rpow_pos_of_pos hγ_pos _
  nlinarith [hq j hj, hxStar (qIdx j)]

private lemma adaptiveGradNorm_pos_of_run {p : ℕ} {Q : Set E} {ψ f : E → ℝ} {g : Fin p → E → ℝ}
    {σ ε : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {k : ℕ}
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k) :
    ∀ i ∈ Finset.Icc 1 k, 0 < adaptiveGradNorm g ε x df dg i := fun i hi ↦ by
  rcases Finset.mem_union.mp ((manyProductiveSteps_union_manyNonproductiveSteps g ε x k).symm ▸ hi)
    with hiI | hjJ
  · rw [adaptiveGradNorm_of_mem_manyProductiveSteps df dg hiI]; exact (hrun.2.1 i hiI).2.1
  · rw [adaptiveGradNorm_of_mem_manyNonproductiveSteps df dg hjJ]; exact (hrun.2.2 i hjJ).2.2.1

private lemma adaptive_finalize_outputs {p : ℕ} {Q : Set E} {ψ f : E → ℝ} {g : Fin p → E → ℝ}
    {σ ε m : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {k : ℕ}
    (xStar : E) (hσ : 0 < σ) (hQ_conv : Convex ℝ Q)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ∀ s : Fin p, ConvexOn ℝ Q (g s))
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k)
    (hI_ne : (manyProductiveSteps g ε x k).Nonempty) :
    let I := manyProductiveSteps g ε x k
    let γ := adaptiveStepSize σ g ε x df dg
    let xHat := adaptiveManyConstrAvg σ g ε m x df k
    0 < ∑ i ∈ I, (γ i) ^ (-m) ∧
      xHat ∈ Q ∧
      (∀ s : Fin p, g s xHat ≤ ε) ∧
      (∑ i ∈ I, (γ i) ^ (-m)) * (f xHat - f xStar) ≤
        ∑ i ∈ I, (γ i) ^ (-m) * (f (x i) - f xStar) := by
  set I := manyProductiveSteps g ε x k
  set γ := adaptiveStepSize σ g ε x df dg
  set xHat := adaptiveManyConstrAvg σ g ε m x df k
  have hγ_pos : ∀ i ∈ I, 0 < γ i := fun i hi ↦
    adaptiveStepSize_pos_of_pos hσ (Finset.mem_Icc.mp (mem_manyProductiveSteps_iff.mp hi).1).1
      ((adaptiveGradNorm_of_mem_manyProductiveSteps df dg hi).symm ▸ (hrun.2.1 i hi).2.1)
  have hw_pos : ∀ i ∈ I, 0 < (γ i) ^ (-m) := fun i hi ↦ Real.rpow_pos_of_pos (hγ_pos i hi) _
  have hw_sum_pos : 0 < ∑ i ∈ I, (γ i) ^ (-m) := Finset.sum_pos hw_pos hI_ne
  have hxI_Q : ∀ i ∈ I, x i ∈ Q := fun i hi ↦
    hrun.1 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (mem_manyProductiveSteps_iff.mp hi).1).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp (mem_manyProductiveSteps_iff.mp hi).1).2⟩)
  have hxHat_eq : xHat = weightedAvg I (fun i ↦ (γ i) ^ (-m)) x :=
    adaptiveManyConstrAvg_eq_weightedAvg σ g ε m x df dg k
  refine ⟨hw_sum_pos, ?_, fun s ↦ ?_, ?_⟩
  · rw [hxHat_eq]; exact weightedAvg_mem_of_pos hQ_conv hI_ne hw_pos hxI_Q
  · rw [hxHat_eq]
    exact convexOn_weightedAvg_le_const (hg_conv s) (fun i hi ↦ (hw_pos i hi).le)
      hw_sum_pos hxI_Q fun i hi ↦ (mem_manyProductiveSteps_iff.mp hi).2 s
  · rw [hxHat_eq]; exact convexOn_weightedAvg_le_of_pos hf_conv hI_ne hw_pos hxI_Q xStar

/-- **Unconditional `m = -1` convergence guarantee for adaptive many-constraint mirror descent**:
at `m = -1`, neither adaptive step-size monotonicity nor the Bregman domination condition is
required; once `adaptiveStoppingCriterion` holds at iteration `k ≥ 1`, `manyProductiveSteps` is
nonempty, `xHat ∈ Q` satisfies `f xHat - f xStar ≤ ε` and `∀ s, g s xHat ≤ ε`, and strict
`< ε` holds whenever `manyNonproductiveSteps` is nonempty. -/
theorem theorem_alg4_m_neg_one {p : ℕ} {Q : Set E} {ψ f : E → ℝ} {g : Fin p → E → ℝ}
    {σ θ1 M ε : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {k : ℕ}
    {xStar : E} (hk : 1 ≤ k) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) (hf_conv : ConvexOn ℝ Q f)
    (hg_conv : ∀ s : Fin p, ConvexOn ℝ Q (g s)) (hxStar : xStar ∈ feasibleSet Q g)
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k)
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hstop : adaptiveStoppingCriterion σ θ1 M ε (-1) g x df dg k) :
    let xHat := adaptiveManyConstrAvg σ g ε (-1) x df k
    (manyProductiveSteps g ε x k).Nonempty ∧ xHat ∈ Q ∧ f xHat - f xStar ≤ ε ∧
      (∀ s : Fin p, g s xHat ≤ ε) ∧
      ((manyNonproductiveSteps g ε x k).Nonempty → f xHat - f xStar < ε) := by
  set I := manyProductiveSteps g ε x k
  set J := manyNonproductiveSteps g ε x k
  set γ := adaptiveStepSize σ g ε x df dg
  set xHat := adaptiveManyConstrAvg σ g ε (-1) x df k
  obtain ⟨hxStar_Q, hg_xStar⟩ := mem_feasibleSet_iff.mp hxStar
  have hL_pos := adaptiveGradNorm_pos_of_run hrun
  have hsum_step := adaptive_many_weighted_sum_le (m := -1) hψ hσ hdiff hxStar_Q hrun
  have hxk1_Q : x (k + 1) ∈ Q := hrun.1 (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, le_rfl⟩)
  have htel := weighted_bregman_telescope_m_neg_one_le hk γ
    (V := fun i ↦ bregmanDivergence ψ xStar (x i))
    (bregmanDiv_nonneg_of_sc hψ hσ.le hxStar_Q hxk1_Q (hdiff _ hxk1_Q))
  have h0eq : (-1 : ℝ) + 1 = 0 := by ring
  rw [adaptiveStoppingCriterion_def, adaptive_stopping_rhs_split σ ε (-1) g x df dg k hσ hL_pos]
    at hstop
  simp only [h0eq, neg_zero, Real.rpow_zero, mul_one, one_mul] at htel hsum_step hstop
  have hJ_gap := adaptive_many_nonproductive_gap_ge (m := -1) (df := df) (dg := dg) hσ hg_xStar
    (fun j hj ↦ (hrun.2.2 j hj).1) (fun j hj ↦ (hrun.2.2 j hj).2.2.1)
  have hI_ne : I.Nonempty := by
    by_contra hI_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hI_emp
    have hJ_eq : J = Finset.Icc 1 k := by
      have hu := manyProductiveSteps_union_manyNonproductiveSteps g ε x k
      change I ∪ J = Finset.Icc 1 k at hu
      rwa [hI_emp, Finset.empty_union] at hu
    have hJ_ne : J.Nonempty := hJ_eq ▸ Finset.nonempty_Icc.mpr hk
    have hJ_gt := adaptive_many_nonproductive_gap_gt (m := -1) (df := df) (dg := dg) hσ hg_xStar
      hJ_ne (fun j hj ↦ (hrun.2.2 j hj).1) (fun j hj ↦ (hrun.2.2 j hj).2.2.1)
    change ∑ i ∈ I, _ + ∑ j ∈ J, _ ≤ _ at hsum_step
    change _ ≤ ε * ∑ i ∈ I, _ + ε * ∑ j ∈ J, _ at hstop
    rw [hI_emp, Finset.sum_empty, zero_add] at hsum_step
    rw [hI_emp, Finset.sum_empty, mul_zero, zero_add] at hstop
    linarith
  obtain ⟨hw_pos, hxHat_Q, hgs, hjensen⟩ :=
    adaptive_finalize_outputs (m := -1) xStar hσ hψ.1 hf_conv hg_conv hrun hI_ne
  refine ⟨hI_ne, hxHat_Q, ?_, hgs, fun hJ_ne ↦ ?_⟩
  · have hmul_le : (∑ i ∈ I, (γ i) ^ (-(-1 : ℝ))) * (f xHat - f xStar) ≤
        (∑ i ∈ I, (γ i) ^ (-(-1 : ℝ))) * ε := by
      have hrhs : ε * ∑ i ∈ I, (γ i) ^ (-(-1 : ℝ)) =
          (∑ i ∈ I, (γ i) ^ (-(-1 : ℝ))) * ε := mul_comm _ _
      linarith
    exact le_of_mul_le_mul_left hmul_le hw_pos
  · have hJ_gt := adaptive_many_nonproductive_gap_gt (m := -1) (df := df) (dg := dg) hσ hg_xStar
      hJ_ne (fun j hj ↦ (hrun.2.2 j hj).1) (fun j hj ↦ (hrun.2.2 j hj).2.2.1)
    have hmul_lt : (∑ i ∈ I, (γ i) ^ (-(-1 : ℝ))) * (f xHat - f xStar) <
        (∑ i ∈ I, (γ i) ^ (-(-1 : ℝ))) * ε := by
      have hrhs : ε * ∑ i ∈ I, (γ i) ^ (-(-1 : ℝ)) =
          (∑ i ∈ I, (γ i) ^ (-(-1 : ℝ))) * ε := mul_comm _ _
      linarith
    exact lt_of_mul_lt_mul_left hmul_lt hw_pos.le

private lemma adaptive_telescope_bound {p : ℕ} {Q : Set E} {ψ f : E → ℝ} {g : Fin p → E → ℝ}
    {σ θ1 M ε m : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {k : ℕ}
    {xStar : E} (hk : 1 ≤ k) (hm : -1 ≤ m) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) (hxStar_Q : xStar ∈ Q)
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k)
    (hdf_norm : ∀ i ∈ manyProductiveSteps g ε x k, ‖df i‖ ≤ M)
    (hdg_norm : ∀ j ∈ manyNonproductiveSteps g ε x k, ‖dg j‖ ≤ M)
    (hγ_anti : ∀ i₁ ∈ Finset.Icc 1 k, ∀ i₂ ∈ Finset.Icc 1 k,
      i₁ ≤ i₂ → adaptiveStepSize σ g ε x df dg i₂ ≤ adaptiveStepSize σ g ε x df dg i₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1) :
    ∑ i ∈ Finset.Icc 1 k,
      (adaptiveStepSize σ g ε x df dg i) ^ (-(m + 1)) *
        (bregmanDivergence ψ xStar (x i) - bregmanDivergence ψ xStar (x (i + 1))) ≤
      θ1 * (M * Real.sqrt (k : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) := by
  set γ := adaptiveStepSize σ g ε x df dg
  have hL_pos := adaptiveGradNorm_pos_of_run hrun
  have hγ_pos : ∀ i ∈ Finset.Icc 1 k, 0 < γ i := fun i hi ↦
    adaptiveStepSize_pos_of_pos hσ (Finset.mem_Icc.mp hi).1 (hL_pos i hi)
  have hxk1_Q : x (k + 1) ∈ Q := hrun.1 (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, le_rfl⟩)
  have htel := weighted_bregman_telescope_le hk (V := fun i ↦ bregmanDivergence ψ xStar (x i))
    hγ_pos hγ_anti hm
    (bregmanDiv_nonneg_of_sc hψ hσ.le hxStar_Q hxk1_Q (hdiff _ hxk1_Q))
    fun i hi ↦ hbreg_dom (x i) (hrun.1 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩))
  have hx1_Q : x 1 ∈ Q := hrun.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hV1_nn : 0 ≤ bregmanDivergence ψ xStar (x 1) :=
    bregmanDiv_nonneg_of_sc hψ hσ.le hxStar_Q hx1_Q (hdiff _ hx1_Q)
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  have hLk_le : adaptiveGradNorm g ε x df dg k ≤ M := by
    rcases Finset.mem_union.mp ((manyProductiveSteps_union_manyNonproductiveSteps g ε x k).symm ▸
        hk_mem) with hkI | hkJ
    · rw [adaptiveGradNorm_of_mem_manyProductiveSteps df dg hkI]; exact hdf_norm k hkI
    · rw [adaptiveGradNorm_of_mem_manyNonproductiveSteps df dg hkJ]; exact hdg_norm k hkJ
  have hLk_nn : 0 ≤ adaptiveGradNorm g ε x df dg k := (hL_pos k hk_mem).le
  have hM_nn : 0 ≤ M := hLk_nn.trans hLk_le
  have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hγk_rpow : (γ k) ^ (-(m + 1)) ≤
      (M * Real.sqrt (k : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) := by
    dsimp only [γ]
    rw [adaptiveStepSize_def, adaptiveStepSize_rpow_neg hσ (hL_pos k hk_mem) hk (m + 1)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLk_le (Real.sqrt_nonneg _)) h2σ_pos.le
  have hθ1_nn : 0 ≤ θ1 := hV1_nn.trans hθ1
  have hmul_le : (γ k) ^ (-(m + 1)) * bregmanDivergence ψ xStar (x 1) ≤
      θ1 * (M * Real.sqrt (k : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) := by
    calc
      (γ k) ^ (-(m + 1)) * bregmanDivergence ψ xStar (x 1)
          ≤ (γ k) ^ (-(m + 1)) * θ1 :=
        mul_le_mul_of_nonneg_left hθ1 (Real.rpow_nonneg (hγ_pos k hk_mem).le _)
      _ = θ1 * (γ k) ^ (-(m + 1)) := mul_comm _ _
      _ ≤ θ1 * (M * Real.sqrt (k : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hγk_rpow hθ1_nn
  exact htel.trans hmul_le

/-- **Repaired convergence theorem for adaptive many-constraint mirror descent (`-1 ≤ m`)**:
when the realized adaptive step-size sequence `adaptiveStepSize σ g ε x df dg` is non-increasing
on `Icc 1 k`, the dual subgradient norms are bounded by `M`, the Bregman domination condition holds,
`bregmanDivergence ψ xStar (x 1) ≤ θ1`, and `adaptiveStoppingCriterion` holds at iteration
`k ≥ 1`, `manyProductiveSteps` is nonempty, `xHat ∈ Q` satisfies `f xHat - f xStar ≤ ε` and
`∀ s, g s xHat ≤ ε`, and strict `< ε` holds whenever `manyNonproductiveSteps` is nonempty. -/
theorem theorem_alg4_of_anti {p : ℕ} {Q : Set E} {ψ f : E → ℝ} {g : Fin p → E → ℝ}
    {σ θ1 M ε m : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {k : ℕ}
    {xStar : E} (hk : 1 ≤ k) (hm : -1 ≤ m) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) (hf_conv : ConvexOn ℝ Q f)
    (hg_conv : ∀ s : Fin p, ConvexOn ℝ Q (g s)) (hxStar : xStar ∈ feasibleSet Q g)
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k)
    (hdf_norm : ∀ i ∈ manyProductiveSteps g ε x k, ‖df i‖ ≤ M)
    (hdg_norm : ∀ j ∈ manyNonproductiveSteps g ε x k, ‖dg j‖ ≤ M)
    (hγ_anti : ∀ i₁ ∈ Finset.Icc 1 k, ∀ i₂ ∈ Finset.Icc 1 k,
      i₁ ≤ i₂ → adaptiveStepSize σ g ε x df dg i₂ ≤ adaptiveStepSize σ g ε x df dg i₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hstop : adaptiveStoppingCriterion σ θ1 M ε m g x df dg k) :
    let xHat := adaptiveManyConstrAvg σ g ε m x df k
    (manyProductiveSteps g ε x k).Nonempty ∧ xHat ∈ Q ∧ f xHat - f xStar ≤ ε ∧
      (∀ s : Fin p, g s xHat ≤ ε) ∧
      ((manyNonproductiveSteps g ε x k).Nonempty → f xHat - f xStar < ε) := by
  set I := manyProductiveSteps g ε x k
  set J := manyNonproductiveSteps g ε x k
  set γ := adaptiveStepSize σ g ε x df dg
  set xHat := adaptiveManyConstrAvg σ g ε m x df k
  obtain ⟨hxStar_Q, hg_xStar⟩ := mem_feasibleSet_iff.mp hxStar
  have hL_pos := adaptiveGradNorm_pos_of_run hrun
  have hsum_step := adaptive_many_weighted_sum_le (m := m) hψ hσ hdiff hxStar_Q hrun
  have htel := adaptive_telescope_bound hk hm hψ hσ hdiff hxStar_Q hrun hdf_norm hdg_norm
    hγ_anti hbreg_dom hθ1
  rw [adaptiveStoppingCriterion_def,
    adaptive_stopping_rhs_split σ ε m g x df dg k hσ hL_pos] at hstop
  have hJ_gap := adaptive_many_nonproductive_gap_ge (m := m) (df := df) (dg := dg) hσ hg_xStar
    (fun j hj ↦ (hrun.2.2 j hj).1) (fun j hj ↦ (hrun.2.2 j hj).2.2.1)
  have hI_ne : I.Nonempty := by
    by_contra hI_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hI_emp
    have hJ_eq : J = Finset.Icc 1 k := by
      have hu := manyProductiveSteps_union_manyNonproductiveSteps g ε x k
      change I ∪ J = Finset.Icc 1 k at hu
      rwa [hI_emp, Finset.empty_union] at hu
    have hJ_ne : J.Nonempty := hJ_eq ▸ Finset.nonempty_Icc.mpr hk
    have hJ_gt := adaptive_many_nonproductive_gap_gt (m := m) (df := df) (dg := dg) hσ hg_xStar
      hJ_ne (fun j hj ↦ (hrun.2.2 j hj).1) (fun j hj ↦ (hrun.2.2 j hj).2.2.1)
    change ∑ i ∈ I, _ + ∑ j ∈ J, _ ≤ _ at hsum_step
    change _ ≤ ε * ∑ i ∈ I, _ + ε * ∑ j ∈ J, _ at hstop
    rw [hI_emp, Finset.sum_empty, zero_add] at hsum_step
    rw [hI_emp, Finset.sum_empty, mul_zero, zero_add] at hstop
    linarith
  obtain ⟨hw_pos, hxHat_Q, hgs, hjensen⟩ :=
    adaptive_finalize_outputs (m := m) xStar hσ hψ.1 hf_conv hg_conv hrun hI_ne
  refine ⟨hI_ne, hxHat_Q, ?_, hgs, fun hJ_ne ↦ ?_⟩
  · have hmul_le : (∑ i ∈ I, (γ i) ^ (-m)) * (f xHat - f xStar) ≤
        (∑ i ∈ I, (γ i) ^ (-m)) * ε := by
      have hrhs : ε * ∑ i ∈ I, (γ i) ^ (-m) = (∑ i ∈ I, (γ i) ^ (-m)) * ε := mul_comm _ _
      linarith
    exact le_of_mul_le_mul_left hmul_le hw_pos
  · have hJ_gt := adaptive_many_nonproductive_gap_gt (m := m) (df := df) (dg := dg) hσ hg_xStar
      hJ_ne (fun j hj ↦ (hrun.2.2 j hj).1) (fun j hj ↦ (hrun.2.2 j hj).2.2.1)
    have hmul_lt : (∑ i ∈ I, (γ i) ^ (-m)) * (f xHat - f xStar) <
        (∑ i ∈ I, (γ i) ^ (-m)) * ε := by
      have hrhs : ε * ∑ i ∈ I, (γ i) ^ (-m) = (∑ i ∈ I, (γ i) ^ (-m)) * ε := mul_comm _ _
      linarith
    exact lt_of_mul_lt_mul_left hmul_lt hw_pos.le

/-- **Strict `< ε` variant of `theorem_alg4_of_anti`** when the online stopping inequality holds
strictly (`LHS < RHS`), yielding `f xHat - f xStar < ε` regardless of whether `J` is empty. -/
theorem theorem_alg4_strict_of_anti_of_lt {p : ℕ} {Q : Set E} {ψ f : E → ℝ}
    {g : Fin p → E → ℝ} {σ θ1 M ε m : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E}
    {x : ℕ → E} {k : ℕ} {xStar : E} (hk : 1 ≤ k) (hm : -1 ≤ m) (hψ : StrongConvexOn Q σ ψ)
    (hσ : 0 < σ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) (hf_conv : ConvexOn ℝ Q f)
    (hg_conv : ∀ s : Fin p, ConvexOn ℝ Q (g s)) (hxStar : xStar ∈ feasibleSet Q g)
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k)
    (hdf_norm : ∀ i ∈ manyProductiveSteps g ε x k, ‖df i‖ ≤ M)
    (hdg_norm : ∀ j ∈ manyNonproductiveSteps g ε x k, ‖dg j‖ ≤ M)
    (hγ_anti : ∀ i₁ ∈ Finset.Icc 1 k, ∀ i₂ ∈ Finset.Icc 1 k,
      i₁ ≤ i₂ → adaptiveStepSize σ g ε x df dg i₂ ≤ adaptiveStepSize σ g ε x df dg i₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hstop_lt :
      θ1 * (M * Real.sqrt (k : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) +
          (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
            ((∑ i ∈ manyProductiveSteps g ε x k,
                (Real.sqrt (i : ℝ)) ^ (m - 1) * ‖df i‖ ^ (m + 1)) +
              (∑ j ∈ manyNonproductiveSteps g ε x k,
                (Real.sqrt (j : ℝ)) ^ (m - 1) * ‖dg j‖ ^ (m + 1))) <
        ε * ∑ i ∈ Finset.Icc 1 k,
          (adaptiveGradNorm g ε x df dg i * Real.sqrt (i : ℝ) / Real.sqrt (2 * σ)) ^ m) :
    let xHat := adaptiveManyConstrAvg σ g ε m x df k
    (manyProductiveSteps g ε x k).Nonempty ∧ xHat ∈ Q ∧ f xHat - f xStar < ε ∧
      ∀ s : Fin p, g s xHat ≤ ε := by
  have hstop : adaptiveStoppingCriterion σ θ1 M ε m g x df dg k := hstop_lt.le
  obtain ⟨hI_ne, hxHat_Q, -, hgs, -⟩ := theorem_alg4_of_anti hk hm hψ hσ hdiff hf_conv hg_conv
    hxStar hrun hdf_norm hdg_norm hγ_anti hbreg_dom hθ1 hstop
  obtain ⟨hxStar_Q, hg_xStar⟩ := mem_feasibleSet_iff.mp hxStar
  have hL_pos := adaptiveGradNorm_pos_of_run hrun
  have hsum_step := adaptive_many_weighted_sum_le (m := m) hψ hσ hdiff hxStar_Q hrun
  have htel := adaptive_telescope_bound hk hm hψ hσ hdiff hxStar_Q hrun hdf_norm hdg_norm
    hγ_anti hbreg_dom hθ1
  have hJ_gap := adaptive_many_nonproductive_gap_ge (m := m) (df := df) (dg := dg) hσ hg_xStar
    (fun j hj ↦ (hrun.2.2 j hj).1) (fun j hj ↦ (hrun.2.2 j hj).2.2.1)
  rw [adaptive_stopping_rhs_split σ ε m g x df dg k hσ hL_pos] at hstop_lt
  obtain ⟨hw_pos, -, -, hjensen⟩ :=
    adaptive_finalize_outputs (m := m) xStar hσ hψ.1 hf_conv hg_conv hrun hI_ne
  refine ⟨hI_ne, hxHat_Q, ?_, hgs⟩
  have hmul_lt : (∑ i ∈ manyProductiveSteps g ε x k,
        (adaptiveStepSize σ g ε x df dg i) ^ (-m)) *
      (f (adaptiveManyConstrAvg σ g ε m x df k) - f xStar) <
      (∑ i ∈ manyProductiveSteps g ε x k,
        (adaptiveStepSize σ g ε x df dg i) ^ (-m)) * ε := by
    have hrhs : ε * ∑ i ∈ manyProductiveSteps g ε x k, (adaptiveStepSize σ g ε x df dg i) ^ (-m) =
        (∑ i ∈ manyProductiveSteps g ε x k, (adaptiveStepSize σ g ε x df dg i) ^ (-m)) * ε :=
      mul_comm _ _
    linarith
  exact lt_of_mul_lt_mul_left hmul_lt hw_pos.le

private lemma adaptive_grad_sums_le_M {p : ℕ} {g : Fin p → E → ℝ} {σ M ε m θ1 : ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ}
    (hm : 1 ≤ m) (hσ : 0 < σ) (hM : 0 < M)
    (hdf_norm : ∀ i ∈ manyProductiveSteps g ε x N, ‖df i‖ ≤ M)
    (hdg_norm : ∀ j ∈ manyNonproductiveSteps g ε x N, ‖dg j‖ ≤ M) :
    θ1 * (M * Real.sqrt (N : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) +
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
          ((∑ i ∈ manyProductiveSteps g ε x N,
              (Real.sqrt (i : ℝ)) ^ (m - 1) * ‖df i‖ ^ (m + 1)) +
            (∑ j ∈ manyNonproductiveSteps g ε x N,
              (Real.sqrt (j : ℝ)) ^ (m - 1) * ‖dg j‖ ^ (m + 1))) ≤
      (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
        ((1 + θ1) * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) := by
  set I := manyProductiveSteps g ε x N
  set J := manyNonproductiveSteps g ε x N
  have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hm1_nn : 0 ≤ m + 1 := by linarith
  have hI_le : ∑ i ∈ I, (Real.sqrt (i : ℝ)) ^ (m - 1) * ‖df i‖ ^ (m + 1) ≤
      ∑ i ∈ I, (Real.sqrt (i : ℝ)) ^ (m - 1) * M ^ (m + 1) :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hdf_norm i hi) hm1_nn)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hJ_le : ∑ j ∈ J, (Real.sqrt (j : ℝ)) ^ (m - 1) * ‖dg j‖ ^ (m + 1) ≤
      ∑ j ∈ J, (Real.sqrt (j : ℝ)) ^ (m - 1) * M ^ (m + 1) :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hdg_norm j hj) hm1_nn)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hpart : (∑ i ∈ I, (Real.sqrt (i : ℝ)) ^ (m - 1) * M ^ (m + 1)) +
        (∑ j ∈ J, (Real.sqrt (j : ℝ)) ^ (m - 1) * M ^ (m + 1)) =
      M ^ (m + 1) * ∑ i ∈ Finset.Icc 1 N, (Real.sqrt (i : ℝ)) ^ (m - 1) := by
    rw [sum_manyProductiveSteps_add_manyNonproductiveSteps g ε x N
      (fun i ↦ (Real.sqrt (i : ℝ)) ^ (m - 1) * M ^ (m + 1)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsum_sqrt := sum_sqrt_rpow_sub_one_le N hm
  have h2_le : (∑ i ∈ I, (Real.sqrt (i : ℝ)) ^ (m - 1) * ‖df i‖ ^ (m + 1)) +
        (∑ j ∈ J, (Real.sqrt (j : ℝ)) ^ (m - 1) * ‖dg j‖ ^ (m + 1)) ≤
      M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by
    calc
      _ ≤ (∑ i ∈ I, (Real.sqrt (i : ℝ)) ^ (m - 1) * M ^ (m + 1)) +
            (∑ j ∈ J, (Real.sqrt (j : ℝ)) ^ (m - 1) * M ^ (m + 1)) := add_le_add hI_le hJ_le
      _ = M ^ (m + 1) * ∑ i ∈ Finset.Icc 1 N, (Real.sqrt (i : ℝ)) ^ (m - 1) := hpart
      _ ≤ M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hsum_sqrt (Real.rpow_nonneg hM.le _)
  have hθ_eq : (M * Real.sqrt (N : ℝ) / Real.sqrt (2 * σ)) ^ (m + 1) =
      (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) := by
    rw [Real.div_rpow (by positivity) h2σ_pos.le,
      Real.mul_rpow hM.le (Real.sqrt_nonneg _), Real.rpow_neg h2σ_pos.le, div_eq_mul_inv]
    ring
  rw [hθ_eq]
  have hmul := mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg h2σ_pos.le (-(m + 1)))
  linarith

/-- **Exact intermediate `m ≥ 1` bound for adaptive many-constraint mirror descent** without
replacing `‖df i‖` by `M` in the averaging denominator: under non-increasing `adaptiveStepSize`,
`‖df i‖ ≤ M`, `‖dg j‖ ≤ M`, `(3.3)`, `0 ≤ ε`, and `manyProductiveSteps.Nonempty`,
`f xHat - f xStar ≤ (√(2 * σ))⁻¹ * (θ1 * M^(m+1) * (√N)^(m+1) + M^(m+1) * (√N)^(m+1)) /
  (∑ i ∈ I, (‖df i‖ * √i) ^ m)`. -/
theorem remark_alg4_intermediate_le {p : ℕ} {Q : Set E} {ψ f : E → ℝ} {g : Fin p → E → ℝ}
    {σ θ1 M ε m : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ}
    {xStar : E} (hN : 1 ≤ N) (hm : 1 ≤ m) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hM : 0 < M) (hε : 0 ≤ ε) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ∀ s : Fin p, ConvexOn ℝ Q (g s))
    (hxStar : xStar ∈ feasibleSet Q g)
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x N)
    (hdf_norm : ∀ i ∈ manyProductiveSteps g ε x N, ‖df i‖ ≤ M)
    (hdg_norm : ∀ j ∈ manyNonproductiveSteps g ε x N, ‖dg j‖ ≤ M)
    (hγ_anti : ∀ i₁ ∈ Finset.Icc 1 N, ∀ i₂ ∈ Finset.Icc 1 N,
      i₁ ≤ i₂ → adaptiveStepSize σ g ε x df dg i₂ ≤ adaptiveStepSize σ g ε x df dg i₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hI_ne : (manyProductiveSteps g ε x N).Nonempty) :
    let I := manyProductiveSteps g ε x N
    let xHat := adaptiveManyConstrAvg σ g ε m x df N
    xHat ∈ Q ∧ (∀ s : Fin p, g s xHat ≤ ε) ∧
      f xHat - f xStar ≤
        (Real.sqrt (2 * σ)) ^ (-1 : ℝ) *
            (θ1 * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) +
              M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) /
          (∑ i ∈ I, (‖df i‖ * Real.sqrt (i : ℝ)) ^ m) := by
  set I := manyProductiveSteps g ε x N
  set J := manyNonproductiveSteps g ε x N
  set γ := adaptiveStepSize σ g ε x df dg
  obtain ⟨hxStar_Q, hg_xStar⟩ := mem_feasibleSet_iff.mp hxStar
  have hm_ge : -1 ≤ m := by linarith
  have hsum_step := adaptive_many_weighted_sum_le (m := m) hψ hσ hdiff hxStar_Q hrun
  have htel := adaptive_telescope_bound hN hm_ge hψ hσ hdiff hxStar_Q hrun hdf_norm hdg_norm
    hγ_anti hbreg_dom hθ1
  have hJ_gap := adaptive_many_nonproductive_gap_ge (m := m) (df := df) (dg := dg) hσ hg_xStar
    (fun j hj ↦ (hrun.2.2 j hj).1) (fun j hj ↦ (hrun.2.2 j hj).2.2.1)
  have hJ_nn : 0 ≤ ε * ∑ j ∈ J, (γ j) ^ (-m) :=
    mul_nonneg hε (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (adaptiveStepSize_pos_of_pos hσ
      (Finset.mem_Icc.mp (mem_manyNonproductiveSteps_iff.mp hj).1).1
      ((adaptiveGradNorm_of_mem_manyNonproductiveSteps df dg hj).symm ▸ (hrun.2.2 j hj).2.2.1)).le
      _)
  have hgrad_le := adaptive_grad_sums_le_M (θ1 := θ1) hm hσ hM hdf_norm hdg_norm
  obtain ⟨hw_pos, hxHat_Q, hgs, hjensen⟩ :=
    adaptive_finalize_outputs (m := m) xStar hσ hψ.1 hf_conv hg_conv hrun hI_ne
  have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hw_eq : ∑ i ∈ I, (γ i) ^ (-m) =
      (Real.sqrt (2 * σ)) ^ (-m) * ∑ i ∈ I, (‖df i‖ * Real.sqrt (i : ℝ)) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (mem_manyProductiveSteps_iff.mp hi).1).1
    change (adaptiveStepSize σ g ε x df dg i) ^ (-m) =
      (Real.sqrt (2 * σ)) ^ (-m) * (‖df i‖ * Real.sqrt (i : ℝ)) ^ m
    rw [adaptiveStepSize_of_mem_manyProductiveSteps σ df dg hi,
      adaptiveStepSize_rpow_neg hσ (hrun.2.1 i hi).2.1 hi1 m,
      Real.div_rpow (by positivity) h2σ_pos.le, Real.rpow_neg h2σ_pos.le, div_eq_mul_inv, mul_comm]
  have hden_pos : 0 < ∑ i ∈ I, (‖df i‖ * Real.sqrt (i : ℝ)) ^ m :=
    Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (mul_pos (hrun.2.1 i hi).2.1
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp
        (mem_manyProductiveSteps_iff.mp hi).1).1))) _) hI_ne
  refine ⟨hxHat_Q, hgs, ?_⟩
  have hprod_le : (∑ i ∈ I, (γ i) ^ (-m)) *
        (f (adaptiveManyConstrAvg σ g ε m x df N) - f xStar) ≤
      (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
        (θ1 * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) +
          M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) := by
    have h1 : (∑ i ∈ I, (γ i) ^ (-m)) *
          (f (adaptiveManyConstrAvg σ g ε m x df N) - f xStar) ≤
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
          ((1 + θ1) * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) := by
      change (∑ i ∈ I, (γ i) ^ (-m)) * (f (adaptiveManyConstrAvg σ g ε m x df N) - f xStar) ≤
        ∑ i ∈ I, (γ i) ^ (-m) * (f (x i) - f xStar) at hjensen
      change ∑ i ∈ I, (γ i) ^ (-m) * (f (x i) - f xStar) +
          ∑ j ∈ J, (γ j) ^ (-m) * (g (qIdx j) (x j) - g (qIdx j) xStar) ≤ _ at hsum_step
      change ε * ∑ j ∈ J, (γ j) ^ (-m) ≤
        ∑ j ∈ J, (γ j) ^ (-m) * (g (qIdx j) (x j) - g (qIdx j) xStar) at hJ_gap
      linarith
    exact h1.trans_eq (by ring)
  rw [hw_eq] at hprod_le
  rw [le_div_iff₀ hden_pos]
  have hrpow_split : (Real.sqrt (2 * σ)) ^ (-(m + 1)) =
      (Real.sqrt (2 * σ)) ^ (-m) * (Real.sqrt (2 * σ)) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add h2σ_pos]; congr 1; ring
  have hprod_rew : (Real.sqrt (2 * σ)) ^ (-m) *
        ((f (adaptiveManyConstrAvg σ g ε m x df N) - f xStar) *
          ∑ i ∈ I, (‖df i‖ * Real.sqrt (i : ℝ)) ^ m) ≤
      (Real.sqrt (2 * σ)) ^ (-m) *
        ((Real.sqrt (2 * σ)) ^ (-1 : ℝ) *
          (θ1 * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) +
            M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1))) := by
    calc
      (Real.sqrt (2 * σ)) ^ (-m) *
          ((f (adaptiveManyConstrAvg σ g ε m x df N) - f xStar) *
            ∑ i ∈ I, (‖df i‖ * Real.sqrt (i : ℝ)) ^ m)
          = ((Real.sqrt (2 * σ)) ^ (-m) * ∑ i ∈ I, (‖df i‖ * Real.sqrt (i : ℝ)) ^ m) *
              (f (adaptiveManyConstrAvg σ g ε m x df N) - f xStar) := by ring
      _ ≤ (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
            (θ1 * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) +
              M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) := hprod_le
      _ = (Real.sqrt (2 * σ)) ^ (-m) *
            ((Real.sqrt (2 * σ)) ^ (-1 : ℝ) *
              (θ1 * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) +
                M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1))) := by
          rw [hrpow_split, mul_assoc]
  exact le_of_mul_le_mul_left hprod_rew (Real.rpow_pos_of_pos h2σ_pos (-m))

/-- **Iteration complexity for `m ≥ 1` with positive gradient-norm lower bound**: if
`0 < Lmin ≤ adaptiveGradNorm g ε x df dg i ≤ M` on `Icc 1 N`, `adaptiveStepSize` is non-increasing,
`(3.3)` holds, and
`((m + 2) ^ 2 / 4) * ((M ^ (m + 1) / Lmin ^ m) ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) ≤ N`,
then `manyProductiveSteps` is nonempty and `f xHat - f xStar < ε`, `∀ s, g s xHat ≤ ε`. -/
theorem remark_alg4_m_ge_one_of_lower_bound {p : ℕ} {Q : Set E} {ψ f : E → ℝ}
    {g : Fin p → E → ℝ} {σ θ1 Lmin M ε m : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E}
    {x : ℕ → E} {N : ℕ} {xStar : E} (hN : 1 ≤ N) (hm : 1 ≤ m) (hψ : StrongConvexOn Q σ ψ)
    (hσ : 0 < σ) (hLmin : 0 < Lmin) (hM : 0 < M) (hε : 0 < ε) (hθ1_pos : 0 < θ1)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) (hf_conv : ConvexOn ℝ Q f)
    (hg_conv : ∀ s : Fin p, ConvexOn ℝ Q (g s)) (hxStar : xStar ∈ feasibleSet Q g)
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x N)
    (hL_lb : ∀ i ∈ Finset.Icc 1 N, Lmin ≤ adaptiveGradNorm g ε x df dg i)
    (hdf_norm : ∀ i ∈ manyProductiveSteps g ε x N, ‖df i‖ ≤ M)
    (hdg_norm : ∀ j ∈ manyNonproductiveSteps g ε x N, ‖dg j‖ ≤ M)
    (hγ_anti : ∀ i₁ ∈ Finset.Icc 1 N, ∀ i₂ ∈ Finset.Icc 1 N,
      i₁ ≤ i₂ → adaptiveStepSize σ g ε x df dg i₂ ≤ adaptiveStepSize σ g ε x df dg i₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hN_bound : ((m + 2) ^ 2 / 4) *
      ((M ^ (m + 1) / Lmin ^ m) ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) ≤ (N : ℝ)) :
    let xHat := adaptiveManyConstrAvg σ g ε m x df N
    (manyProductiveSteps g ε x N).Nonempty ∧ xHat ∈ Q ∧ f xHat - f xStar < ε ∧
      ∀ s : Fin p, g s xHat ≤ ε := by
  have hm_ge : -1 ≤ m := by linarith
  have hm_pos : 0 < m := by linarith
  have hm2_pos : 0 < m + 2 := by linarith
  have h1θ_pos : 0 < 1 + θ1 := by linarith [hθ1_pos]
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hlhs_le := adaptive_grad_sums_le_M (θ1 := θ1) hm hσ hM hdf_norm hdg_norm
  have hrhs_ge :
      ε * (Lmin / Real.sqrt (2 * σ)) ^ m * ∑ i ∈ Finset.Icc 1 N, (Real.sqrt (i : ℝ)) ^ m ≤
        ε * ∑ i ∈ Finset.Icc 1 N,
          (adaptiveGradNorm g ε x df dg i * Real.sqrt (i : ℝ) / Real.sqrt (2 * σ)) ^ m := by
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) hε.le
    rw [← Real.mul_rpow (div_nonneg hLmin.le hsqrt2σ_pos.le) (Real.sqrt_nonneg _),
      div_mul_eq_mul_div]
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hL_lb i hi) (Real.sqrt_nonneg _))
        hsqrt2σ_pos.le)
      hm_pos.le
  set K : ℝ := M ^ (m + 1) / Lmin ^ m
  have hLmin_pow_pos : 0 < Lmin ^ m := Real.rpow_pos_of_pos hLmin m
  have hK_pos : 0 < K := div_pos (Real.rpow_pos_of_pos hM (m + 1)) hLmin_pow_pos
  set B : ℝ := (m + 2) * K * (1 + θ1) / (2 * Real.sqrt (2 * σ) * ε)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_sq : B ^ 2 = ((m + 2) ^ 2 / 4) * (K ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) := by
    dsimp only [B]
    have hε_ne : ε ≠ 0 := hε.ne'
    have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
    field_simp
    rw [Real.sq_sqrt h2σ_pos.le]; ring
  have hB_le : B ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_le_sqrt (hB_sq ▸ hN_bound)
  have hmid :
      (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
          ((1 + θ1) * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) <
        ε * (Lmin / Real.sqrt (2 * σ)) ^ m * ∑ i ∈ Finset.Icc 1 N, (Real.sqrt (i : ℝ)) ^ m := by
    have hkey : K * (1 + θ1) / Real.sqrt (2 * σ) ≤ ε * (2 * Real.sqrt (N : ℝ) / (m + 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hB_le (by positivity : 0 ≤ 2 * ε / (m + 2))
      have hBeq : B * (2 * ε / (m + 2)) = K * (1 + θ1) / Real.sqrt (2 * σ) := by
        dsimp only [B]
        have hε_ne : ε ≠ 0 := hε.ne'
        have hm2_ne : m + 2 ≠ 0 := hm2_pos.ne'
        have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
        field_simp
      rw [hBeq] at h1
      calc
        K * (1 + θ1) / Real.sqrt (2 * σ) ≤ Real.sqrt (N : ℝ) * (2 * ε / (m + 2)) := h1
        _ = ε * (2 * Real.sqrt (N : ℝ) / (m + 2)) := by ring
    have hfac_pos : 0 < (Lmin / Real.sqrt (2 * σ)) ^ m * (Real.sqrt (N : ℝ)) ^ (m + 1) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos hLmin hsqrt2σ_pos) m)
        (Real.rpow_pos_of_pos hsqrtN_pos (m + 1))
    have h1_le :
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
            ((1 + θ1) * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) ≤
          ε * (Lmin / Real.sqrt (2 * σ)) ^ m * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) := by
      have hlhs_rew :
          (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
              ((1 + θ1) * M ^ (m + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) =
            ((Lmin / Real.sqrt (2 * σ)) ^ m * (Real.sqrt (N : ℝ)) ^ (m + 1)) *
              (K * (1 + θ1) / Real.sqrt (2 * σ)) := by
        dsimp only [K]
        rw [Real.div_rpow hLmin.le hsqrt2σ_pos.le,
          show (Real.sqrt (2 * σ)) ^ (-(m + 1)) =
            ((Real.sqrt (2 * σ)) ^ m)⁻¹ * (Real.sqrt (2 * σ))⁻¹ by
          rw [← Real.rpow_neg hsqrt2σ_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hsqrt2σ_pos]
          congr 1; ring]
        have hLm_ne : Lmin ^ m ≠ 0 := hLmin_pow_pos.ne'
        have hs_ne : (Real.sqrt (2 * σ)) ^ m ≠ 0 := (Real.rpow_pos_of_pos hsqrt2σ_pos m).ne'
        field_simp
      have hN_split : (Real.sqrt (N : ℝ)) ^ (m + 2) =
          (Real.sqrt (N : ℝ)) ^ (m + 1) * Real.sqrt (N : ℝ) := by
        rw [show m + 2 = (m + 1) + 1 by ring, Real.rpow_add hsqrtN_pos, Real.rpow_one]
      have hrhs_rew :
          ((Lmin / Real.sqrt (2 * σ)) ^ m * (Real.sqrt (N : ℝ)) ^ (m + 1)) *
              (ε * (2 * Real.sqrt (N : ℝ) / (m + 2))) =
            ε * (Lmin / Real.sqrt (2 * σ)) ^ m *
              (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) := by
        rw [hN_split]; ring
      rw [hlhs_rew, ← hrhs_rew]
      exact mul_le_mul_of_nonneg_left hkey hfac_pos.le
    have h2_lt :
        ε * (Lmin / Real.sqrt (2 * σ)) ^ m * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) <
          ε * (Lmin / Real.sqrt (2 * σ)) ^ m * ∑ i ∈ Finset.Icc 1 N, (Real.sqrt (i : ℝ)) ^ m :=
      mul_lt_mul_of_pos_left (two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow hN hm_pos)
        (mul_pos hε (Real.rpow_pos_of_pos (div_pos hLmin hsqrt2σ_pos) m))
    exact h1_le.trans_lt h2_lt
  exact theorem_alg4_strict_of_anti_of_lt hN hm_ge hψ hσ hdiff hf_conv hg_conv hxStar hrun
    hdf_norm hdg_norm hγ_anti hbreg_dom hθ1 (hlhs_le.trans_lt (hmid.trans_le hrhs_ge))

/-- **Constant-norm `m ≥ 1` complexity guarantee for `adaptiveManyConstrRun`**: when
`adaptiveGradNorm g ε x df dg i = M` across `Icc 1 N` (`0 < M`), the adaptive step sizes reduce
to `canonicalStepSize σ M` (hence are automatically non-increasing) and horizon
`((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) ≤ N` guarantees
`(manyProductiveSteps g ε x N).Nonempty`, `xHat ∈ Q`, `f xHat - f xStar < ε`, and
`∀ s, g s xHat ≤ ε`. -/
theorem remark_alg4_m_ge_one {p : ℕ} {Q : Set E} {ψ f : E → ℝ} {g : Fin p → E → ℝ}
    {σ θ1 M ε m : ℝ} {qIdx : ℕ → Fin p} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ}
    {xStar : E} (hN : 1 ≤ N) (hm : 1 ≤ m) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hM : 0 < M) (hε : 0 < ε) (hθ1_pos : 0 < θ1)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) (hf_conv : ConvexOn ℝ Q f)
    (hg_conv : ∀ s : Fin p, ConvexOn ℝ Q (g s)) (hxStar : xStar ∈ feasibleSet Q g)
    (hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x N)
    (hL_eq : ∀ i ∈ Finset.Icc 1 N, adaptiveGradNorm g ε x df dg i = M)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hN_bound : ((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) ≤ (N : ℝ)) :
    let xHat := adaptiveManyConstrAvg σ g ε m x df N
    (manyProductiveSteps g ε x N).Nonempty ∧ xHat ∈ Q ∧ f xHat - f xStar < ε ∧
      ∀ s : Fin p, g s xHat ≤ ε := by
  have hγ_anti : ∀ i₁ ∈ Finset.Icc 1 N, ∀ i₂ ∈ Finset.Icc 1 N,
      i₁ ≤ i₂ → adaptiveStepSize σ g ε x df dg i₂ ≤ adaptiveStepSize σ g ε x df dg i₁ := by
    intro i₁ hi₁ i₂ hi₂ hle
    rw [adaptiveStepSize_def, adaptiveStepSize_def, hL_eq i₁ hi₁, hL_eq i₂ hi₂]
    exact canonicalStepSize_anti σ hM (Finset.mem_Icc.mp hi₁).1 hle
  have hdf_norm : ∀ i ∈ manyProductiveSteps g ε x N, ‖df i‖ ≤ M := fun i hi ↦ by
    rw [← adaptiveGradNorm_of_mem_manyProductiveSteps df dg hi,
      hL_eq i (mem_manyProductiveSteps_iff.mp hi).1]
  have hdg_norm : ∀ j ∈ manyNonproductiveSteps g ε x N, ‖dg j‖ ≤ M := fun j hj ↦ by
    rw [← adaptiveGradNorm_of_mem_manyNonproductiveSteps df dg hj,
      hL_eq j (mem_manyNonproductiveSteps_iff.mp hj).1]
  have hN_rew : ((m + 2) ^ 2 / 4) *
      ((M ^ (m + 1) / M ^ m) ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) ≤ (N : ℝ) := by
    have hpow : M ^ (m + 1) / M ^ m = M := by
      rw [Real.rpow_add hM, Real.rpow_one, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hM m).ne']
    rwa [hpow]
  exact remark_alg4_m_ge_one_of_lower_bound hN hm hψ hσ hM hM hε hθ1_pos hdiff hf_conv hg_conv
    hxStar hrun (fun i hi ↦ (hL_eq i hi).ge) hdf_norm hdg_norm hγ_anti hbreg_dom hθ1 hN_rew

end TheoremAlg4AndRemark

end Papers.arxiv_2401_04754
