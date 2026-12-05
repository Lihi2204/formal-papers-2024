module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Macedo, "Advanced Algebraic
   Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with Generalized
   Capacity Constraints", arXiv:2411.07257 (v1), https://arxiv.org/abs/2411.07257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07257/README.md.
-/

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2411_07257.ConstraintMatrix
public import Papers.arxiv_2411_07257.Defs
public import Papers.arxiv_2411_07257.FullQP

import Mathlib.Topology.Bases
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Alternating Minimization Algorithm and Convergence Analysis

Formalization of the iterative algorithm and convergence theory for Roger Macêdo, *Advanced
Algebraic Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with Generalized
Capacity Constraints* (`arXiv:2411.07257v1`), proved under standard Lean axioms.

## Main declarations

- `isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet`,
  `unique_isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet`: any simplified-problem minimizer
  satisfying the box bounds `0 ≤ u_{ij} ≤ 1` solves the full box-constrained quadratic subproblem
  (uniquely when all squared distances are positive).
- `IsLiteralAlg1Step`, `exists_isLiteralAlg1Step`,
  `isRepairedStep_of_isLiteralAlg1Step_of_isBoxMembership`: specification of the literal branching
  update step (using the simplified solver whenever all distances are positive) and its agreement
  with the full box-constrained update whenever box bounds hold.
- `IsRepairedAMSeq`, `isRepairedAMSeq_of_isLiteralAlg1Step`, `exists_isRepairedAMSeq`: repaired
  alternating minimization sequence solving the full box-constrained quadratic subproblem at every
  membership update, with constructive existence from any initial centroid tuple.
- `fuzzyObj_step_le_left`, `fuzzyObj_step_le_right`, `fuzzyObj_succ_le`,
  `antitone_fuzzyObj_repairedAM`, `tendsto_fuzzyObj_repairedAM`, `fuzzyObj_general_step_le`:
  monotonic decrease and convergence of the objective values along alternating minimization.
- `continuous_fuzzyObj_two`, `centroidHullSet`, `isCompact_centroidHullSet`,
  `iterate_mem_compact_repairedAM`, `exists_tendsto_subseq_repairedAM`: continuity of the
  quadratic objective, compactness of the iterate domain, and existence of convergent
  subsequences.
- `mem_feasibleSet_of_tendsto_subseq_repairedAM`,
  `isMinOn_quadObj_of_tendsto_subseq_repairedAM`,
  `isMinOn_centroid_of_tendsto_subseq_repairedAM`,
  `eq_centroidUpdate_of_tendsto_subseq_repairedAM`,
  `isJointStationary_of_tendsto_subseq_repairedAM`,
  `isJointStationary_of_mapClusterPt_repairedAM`,
  `exists_mapClusterPt_repairedAM`,
  `exists_limit_point_isJointStationary`: every limit point of the repaired alternating
  minimization sequence is a joint KKT stationary point, and at least one limit point exists.

## Source correspondence

Anchored to `algebric_fuzzy__5_.tex` (`arXiv:2411.07257v1`):
- Section 3.5.2, Algorithm 1: `IsLiteralAlg1Step`,
  `IsRepairedAMSeq`, `isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet`,
  `exists_isRepairedAMSeq`.
- Section 4.1, Theorem 4.1 (Monotonic Decrease): `fuzzyObj_step_le_left`,
  `fuzzyObj_step_le_right`, `fuzzyObj_succ_le`, `antitone_fuzzyObj_repairedAM`,
  `tendsto_fuzzyObj_repairedAM`, `fuzzyObj_general_step_le`.
- Section 4.2, Theorem 4.2 (Convergence to a Stationary Point): `continuous_fuzzyObj_two`,
  `isCompact_centroidHullSet`, `exists_tendsto_subseq_repairedAM`,
  `isJointStationary_of_tendsto_subseq_repairedAM`,
  `isJointStationary_of_mapClusterPt_repairedAM`,
  `exists_limit_point_isJointStationary`.

## Formalization Notes

In `algebric_fuzzy__5_.tex` (Algorithm 1, lines 353–373, and Theorems 4.1–4.2, lines 381–418),
solving the box-unconstrained simplified problem whenever `d_{ij} > 0` can produce infeasible
negative memberships, causing strict objective increase upon branch switching and infeasible
limit points. Here `IsRepairedAMSeq` enforces box feasibility at every iteration (accepting the
simplified minimizer precisely when `IsBoxMembership` holds); compiling counterexamples to literal
Algorithm 1 appear in `README.md#formalization-notes` and `Errata.lean`.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2411_07257

/-! ### Bridge Between Simplified and Box-Constrained Subproblems -/

section SimplifiedBridge

variable {g n : ℕ}

/-- A minimizer of the quadratic membership objective over the simplified affine feasible set
that also satisfies the box constraints `0 ≤ u_{ij} ≤ 1` is a global minimizer of the full
box-constrained quadratic subproblem. -/
theorem isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet
    {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ}
    (hmem : U ∈ simplifiedFeasibleSet z μ)
    (hmin : IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U)
    (hbox : IsBoxMembership U) :
    U ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) U := by
  refine ⟨mem_feasibleSet_iff.mpr
      (isFeasible_iff.mpr ⟨mem_simplifiedFeasibleSet_iff.mp hmem, hbox⟩),
    fun V hV ↦ hmin (feasibleSet_subset_simplifiedFeasibleSet z μ hV)⟩

/-- When all squared distances are strictly positive, any box-feasible minimizer of the
simplified subproblem is the unique global minimizer of the full box-constrained quadratic
subproblem. -/
theorem unique_isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet
    {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2)
    (hmem : U ∈ simplifiedFeasibleSet z μ)
    (hmin : IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U)
    (hbox : IsBoxMembership U) :
    (U ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) U) ∧
      ∀ V, V ∈ feasibleSet z μ ∧ IsMinOn (quadObj d) (feasibleSet z μ) V → V = U := by
  have hopt := isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet hmem hmin hbox
  exact ⟨hopt, fun V hV ↦ eq_of_isMinOn_quadObj_feasibleSet hd hV hopt⟩

end SimplifiedBridge

/-! ### Literal and Repaired Alternating Minimization Sequences -/

section AlgorithmDefs

variable {g n d : ℕ}

/-- Single quadratic-fuzzifier iteration step of the literal branching algorithm: when all
point-to-centroid distances are strictly positive it solves the simplified equality-constrained
problem without box constraints; otherwise it solves the full box-constrained quadratic problem;
in either case it updates the centroids via the weighted centroid formula. -/
def IsLiteralAlg1Step (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) (c_prev : Fin g → EuclideanSpace ℝ (Fin d))
    (U_next : Matrix (Fin g) (Fin n) ℝ)
    (c_next : Fin g → EuclideanSpace ℝ (Fin d)) : Prop :=
  ((∀ i j, 0 < distMat x c_prev i j) →
    U_next ∈ simplifiedFeasibleSet z μ ∧
      IsMinOn (quadObj (distMat x c_prev)) (simplifiedFeasibleSet z μ) U_next) ∧
  (¬ (∀ i j, 0 < distMat x c_prev i j) →
    U_next ∈ feasibleSet z μ ∧
      IsMinOn (quadObj (distMat x c_prev)) (feasibleSet z μ) U_next) ∧
  c_next = centroidUpdate x 2 U_next

lemma isLiteralAlg1Step_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) (c_prev : Fin g → EuclideanSpace ℝ (Fin d))
    (U_next : Matrix (Fin g) (Fin n) ℝ)
    (c_next : Fin g → EuclideanSpace ℝ (Fin d)) :
    IsLiteralAlg1Step x z μ c_prev U_next c_next =
      (((∀ i j, 0 < distMat x c_prev i j) →
          U_next ∈ simplifiedFeasibleSet z μ ∧
            IsMinOn (quadObj (distMat x c_prev)) (simplifiedFeasibleSet z μ) U_next) ∧
        (¬ (∀ i j, 0 < distMat x c_prev i j) →
          U_next ∈ feasibleSet z μ ∧
            IsMinOn (quadObj (distMat x c_prev)) (feasibleSet z μ) U_next) ∧
        c_next = centroidUpdate x 2 U_next) := by rfl

@[simp]
lemma isLiteralAlg1Step_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} {z : Fin n → ℝ}
    {μ : Fin g → ℝ} {c_prev : Fin g → EuclideanSpace ℝ (Fin d)}
    {U_next : Matrix (Fin g) (Fin n) ℝ}
    {c_next : Fin g → EuclideanSpace ℝ (Fin d)} :
    IsLiteralAlg1Step x z μ c_prev U_next c_next ↔
      ((∀ i j, 0 < distMat x c_prev i j) →
        U_next ∈ simplifiedFeasibleSet z μ ∧
          IsMinOn (quadObj (distMat x c_prev)) (simplifiedFeasibleSet z μ) U_next) ∧
      (¬ (∀ i j, 0 < distMat x c_prev i j) →
        U_next ∈ feasibleSet z μ ∧
          IsMinOn (quadObj (distMat x c_prev)) (feasibleSet z μ) U_next) ∧
      c_next = centroidUpdate x 2 U_next := by rfl

/-- Under `0 < g`, positive capacities, and total capacity balance, every centroid tuple admits
at least one literal branching iteration step. -/
theorem exists_isLiteralAlg1Step [NeZero g] (x : Fin n → EuclideanSpace ℝ (Fin d))
    (z : Fin n → ℝ) (μ : Fin g → ℝ) (hμ : ∀ i, 0 < μ i)
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j)
    (c_prev : Fin g → EuclideanSpace ℝ (Fin d)) :
    ∃ U_next c_next, IsLiteralAlg1Step x z μ c_prev U_next c_next := by
  by_cases hpos : ∀ i j, 0 < distMat x c_prev i j
  · have hsq : ∀ i j, 0 < (distMat x c_prev i j) ^ 2 := fun i j ↦ sq_pos_of_pos (hpos i j)
    obtain ⟨U_next, hU_next, _⟩ :=
      existsUnique_isMinOn_quadObj_simplifiedFeasibleSet hsq hμ hbal
    exact ⟨U_next, centroidUpdate x 2 U_next,
      isLiteralAlg1Step_iff.mpr ⟨fun _ ↦ hU_next, fun h ↦ absurd hpos h, rfl⟩⟩
  · obtain ⟨U_next, hmem, hmin⟩ :=
      exists_isMinOn_quadObj_feasibleSet (distMat x c_prev) hμ hbal
    exact ⟨U_next, centroidUpdate x 2 U_next,
      isLiteralAlg1Step_iff.mpr ⟨fun h ↦ absurd h hpos, fun _ ↦ ⟨hmem, hmin⟩, rfl⟩⟩

/-- Whenever a literal branching step produces a box-feasible membership matrix `0 ≤ u_{ij} ≤ 1`,
it solves the full box-constrained quadratic membership subproblem. -/
theorem isRepairedStep_of_isLiteralAlg1Step_of_isBoxMembership
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {c_prev : Fin g → EuclideanSpace ℝ (Fin d)} {U_next : Matrix (Fin g) (Fin n) ℝ}
    {c_next : Fin g → EuclideanSpace ℝ (Fin d)}
    (hstep : IsLiteralAlg1Step x z μ c_prev U_next c_next)
    (hbox : IsBoxMembership U_next) :
    (U_next ∈ feasibleSet z μ ∧
      IsMinOn (quadObj (distMat x c_prev)) (feasibleSet z μ) U_next) ∧
    c_next = centroidUpdate x 2 U_next := by
  rw [isLiteralAlg1Step_iff] at hstep
  refine ⟨?_, hstep.2.2⟩
  by_cases hpos : ∀ i j, 0 < distMat x c_prev i j
  · obtain ⟨hmem, hmin⟩ := hstep.1 hpos
    exact isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet hmem hmin hbox
  · exact hstep.2.1 hpos

/-- Repaired alternating minimization sequence for the quadratic fuzzy clustering problem:
starting from a feasible membership `U 0` and initial centroids `c 0`, each step solves the full
box-constrained quadratic membership subproblem at `c k` to produce `U (k + 1)` and updates
`c (k + 1)` via the weighted centroid formula. -/
def IsRepairedAMSeq (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) (U : ℕ → Matrix (Fin g) (Fin n) ℝ)
    (c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)) : Prop :=
  U 0 ∈ feasibleSet z μ ∧
  (∀ k, U (k + 1) ∈ feasibleSet z μ ∧
    IsMinOn (quadObj (distMat x (c k))) (feasibleSet z μ) (U (k + 1))) ∧
  (∀ k, c (k + 1) = centroidUpdate x 2 (U (k + 1)))

lemma isRepairedAMSeq_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) (U : ℕ → Matrix (Fin g) (Fin n) ℝ)
    (c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)) :
    IsRepairedAMSeq x z μ U c =
      (U 0 ∈ feasibleSet z μ ∧
        (∀ k, U (k + 1) ∈ feasibleSet z μ ∧
          IsMinOn (quadObj (distMat x (c k))) (feasibleSet z μ) (U (k + 1))) ∧
        (∀ k, c (k + 1) = centroidUpdate x 2 (U (k + 1)))) := by rfl

@[simp]
lemma isRepairedAMSeq_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} {z : Fin n → ℝ}
    {μ : Fin g → ℝ} {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)} :
    IsRepairedAMSeq x z μ U c ↔
      U 0 ∈ feasibleSet z μ ∧
      (∀ k, U (k + 1) ∈ feasibleSet z μ ∧
        IsMinOn (quadObj (distMat x (c k))) (feasibleSet z μ) (U (k + 1))) ∧
      (∀ k, c (k + 1) = centroidUpdate x 2 (U (k + 1))) := by rfl

/-- Every membership iterate of a repaired alternating minimization sequence lies in the full
feasible polytope. -/
theorem IsRepairedAMSeq.mem_feasibleSet {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ} {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hseq : IsRepairedAMSeq x z μ U c) (k : ℕ) :
    U k ∈ feasibleSet z μ := by
  rw [isRepairedAMSeq_iff] at hseq
  cases k with
  | zero => exact hseq.1
  | succ m => exact (hseq.2.1 m).1

/-- Any sequence of literal branching steps whose membership iterates all satisfy the box
constraints `0 ≤ u_{ij} ≤ 1` forms a repaired alternating minimization sequence. -/
theorem isRepairedAMSeq_of_isLiteralAlg1Step {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ} {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hU₀ : U 0 ∈ feasibleSet z μ)
    (hstep : ∀ k, IsLiteralAlg1Step x z μ (c k) (U (k + 1)) (c (k + 1)))
    (hbox : ∀ k, IsBoxMembership (U (k + 1))) :
    IsRepairedAMSeq x z μ U c := by
  rw [isRepairedAMSeq_iff]
  refine ⟨hU₀, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact (isRepairedStep_of_isLiteralAlg1Step_of_isBoxMembership (hstep k) (hbox k)).1
  · exact (isRepairedStep_of_isLiteralAlg1Step_of_isBoxMembership (hstep k) (hbox k)).2

/-- Under `0 < g`, strictly positive capacities, and total capacity balance, a repaired
alternating minimization sequence exists starting from any initial centroid tuple `c₀`. -/
theorem exists_isRepairedAMSeq [NeZero g] (x : Fin n → EuclideanSpace ℝ (Fin d))
    (z : Fin n → ℝ) (μ : Fin g → ℝ) (hμ : ∀ i, 0 < μ i)
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j)
    (c₀ : Fin g → EuclideanSpace ℝ (Fin d)) :
    ∃ U c, c 0 = c₀ ∧ IsRepairedAMSeq x z μ U c := by
  classical
  let pickU : (Fin g → EuclideanSpace ℝ (Fin d)) → Matrix (Fin g) (Fin n) ℝ :=
    fun c ↦ Classical.choose (exists_isMinOn_quadObj_feasibleSet (distMat x c) hμ hbal)
  have hpick : ∀ c, pickU c ∈ feasibleSet z μ ∧
      IsMinOn (quadObj (distMat x c)) (feasibleSet z μ) (pickU c) :=
    fun c ↦ Classical.choose_spec (exists_isMinOn_quadObj_feasibleSet (distMat x c) hμ hbal)
  let pair : ℕ → Matrix (Fin g) (Fin n) ℝ × (Fin g → EuclideanSpace ℝ (Fin d)) :=
    Nat.rec (pickU c₀, c₀) fun _ prev ↦
      (pickU prev.2, centroidUpdate x 2 (pickU prev.2))
  refine ⟨fun k ↦ (pair k).1, fun k ↦ (pair k).2, rfl, ?_⟩
  rw [isRepairedAMSeq_iff]
  exact ⟨(hpick c₀).1, fun k ↦ hpick (pair k).2, fun _ ↦ rfl⟩

end AlgorithmDefs

/-! ### Monotonic Decrease of the Objective Function -/

section MonotonicDecrease

variable {g n d : ℕ}

/-- Membership-update descent: updating `U k` to `U (k + 1)` at fixed centroids `c k` does not
increase the quadratic fuzzy clustering objective. -/
theorem fuzzyObj_step_le_left {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hseq : IsRepairedAMSeq x z μ U c) (k : ℕ) :
    fuzzyObj x 2 (U (k + 1)) (c k) ≤ fuzzyObj x 2 (U k) (c k) := by
  rw [fuzzyObj_two, fuzzyObj_two]
  exact ((isRepairedAMSeq_iff.mp hseq).2.1 k).2 (hseq.mem_feasibleSet k)

/-- Centroid-update descent: updating `c k` to `c (k + 1)` at fixed memberships `U (k + 1)` does
not increase the quadratic fuzzy clustering objective. -/
theorem fuzzyObj_step_le_right {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) (k : ℕ) :
    fuzzyObj x 2 (U (k + 1)) (c (k + 1)) ≤ fuzzyObj x 2 (U (k + 1)) (c k) := by
  have hfeas : IsFeasible z μ (U (k + 1)) :=
    mem_feasibleSet_iff.mp ((isRepairedAMSeq_iff.mp hseq).2.1 k).1
  have hden : ∀ i : Fin g, 0 < ∑ j : Fin n, (U (k + 1) i j) ^ (2 : ℝ) :=
    sum_rpow_pos_of_isFeasible (2 : ℝ) hμ hfeas
  rw [(isRepairedAMSeq_iff.mp hseq).2.2 k]
  exact isMinOn_centroidUpdate x 2 (U (k + 1)) hden (Set.mem_univ (c k))

/-- Single-iteration monotonic decrease of the quadratic fuzzy clustering objective along a
repaired alternating minimization sequence. -/
theorem fuzzyObj_succ_le {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) (k : ℕ) :
    fuzzyObj x 2 (U (k + 1)) (c (k + 1)) ≤ fuzzyObj x 2 (U k) (c k) :=
  (fuzzyObj_step_le_right hμ hseq k).trans (fuzzyObj_step_le_left hseq k)

/-- The sequence of quadratic fuzzy clustering objective values along a repaired alternating
minimization sequence is antitone. -/
theorem antitone_fuzzyObj_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) :
    Antitone (fun k ↦ fuzzyObj x 2 (U k) (c k)) :=
  antitone_nat_of_succ_le (fuzzyObj_succ_le hμ hseq)

/-- Because the objective values are antitone and bounded below by zero, they converge to a
finite non-negative limit `Jstar`. -/
theorem tendsto_fuzzyObj_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) :
    ∃ Jstar : ℝ, 0 ≤ Jstar ∧
      Filter.Tendsto (fun k ↦ fuzzyObj x 2 (U k) (c k)) Filter.atTop (𝓝 Jstar) := by
  have hanti : Antitone (fun k ↦ fuzzyObj x 2 (U k) (c k)) :=
    antitone_fuzzyObj_repairedAM hμ hseq
  have hnonneg : ∀ k, 0 ≤ fuzzyObj x 2 (U k) (c k) := fun k ↦ by
    rw [fuzzyObj_two]
    exact quadObj_nonneg _ _
  have hbdd : BddBelow (Set.range fun k ↦ fuzzyObj x 2 (U k) (c k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  exact ⟨⨅ k, fuzzyObj x 2 (U k) (c k), le_ciInf hnonneg, tendsto_atTop_ciInf hanti hbdd⟩

/-- General-fuzzifier single-step monotonic decrease: for any real fuzzifier `m`, minimizing
`fuzzyObj x m · c_prev` over `feasibleSet z μ` and then applying `centroidUpdate x m` produces
a two-stage descent `J_m(U_next, c_next) ≤ J_m(U_next, c_prev) ≤ J_m(U_prev, c_prev)`. -/
theorem fuzzyObj_general_step_le {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ} {m : ℝ}
    {U_prev U_next : Matrix (Fin g) (Fin n) ℝ}
    {c_prev c_next : Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i)
    (hU_prev : U_prev ∈ feasibleSet z μ)
    (hU_next : U_next ∈ feasibleSet z μ)
    (hmin : IsMinOn (fun U ↦ fuzzyObj x m U c_prev) (feasibleSet z μ) U_next)
    (hc_next : c_next = centroidUpdate x m U_next) :
    fuzzyObj x m U_next c_next ≤ fuzzyObj x m U_next c_prev ∧
      fuzzyObj x m U_next c_prev ≤ fuzzyObj x m U_prev c_prev := by
  have hden : ∀ i : Fin g, 0 < ∑ j : Fin n, (U_next i j) ^ m :=
    sum_rpow_pos_of_isFeasible m hμ (mem_feasibleSet_iff.mp hU_next)
  refine ⟨?_, hmin hU_prev⟩
  rw [hc_next]
  exact isMinOn_centroidUpdate x m U_next hden (Set.mem_univ c_prev)

end MonotonicDecrease

/-! ### Continuity, Compactness, and Convergence to Stationary Points -/

section ConvergenceToStationary

variable {g n d : ℕ}

/-- Joint continuity of the quadratic fuzzy clustering objective `(U, c) ↦ fuzzyObj x 2 U c`. -/
theorem continuous_fuzzyObj_two (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous
      (fun p : Matrix (Fin g) (Fin n) ℝ × (Fin g → EuclideanSpace ℝ (Fin d)) ↦
        fuzzyObj x 2 p.1 p.2) := by
  have heq :
      (fun p : Matrix (Fin g) (Fin n) ℝ × (Fin g → EuclideanSpace ℝ (Fin d)) ↦
        fuzzyObj x 2 p.1 p.2) =
      fun p ↦ ∑ i : Fin g, ∑ j : Fin n, (flattenMat p.1 (i, j)) ^ 2 * ‖x j - p.2 i‖ ^ 2 := by
    ext p
    simp only [fuzzyObj_two, quadObj_def, distMat_apply, flattenMat_apply]
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  refine Continuous.mul ?_ ?_
  · exact ((continuous_apply (i, j)).comp (continuous_flattenMat.comp continuous_fst)).pow 2
  · exact ((continuous_const.sub ((continuous_apply i).comp continuous_snd)).norm).pow 2

/-- Product of `g` copies of the convex hull of the data points `x`, containing every updated
centroid tuple. -/
def centroidHullSet (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : ℕ) :
    Set (Fin g → EuclideanSpace ℝ (Fin d)) :=
  Set.pi Set.univ fun _ ↦ convexHull ℝ (Set.range x)

lemma centroidHullSet_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : ℕ) :
    centroidHullSet x g = Set.pi Set.univ fun _ ↦ convexHull ℝ (Set.range x) := by rfl

@[simp]
lemma mem_centroidHullSet_iff {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {c : Fin g → EuclideanSpace ℝ (Fin d)} :
    c ∈ centroidHullSet x g ↔ ∀ i : Fin g, c i ∈ convexHull ℝ (Set.range x) := by
  simp [centroidHullSet_def]

/-- The product convex hull `centroidHullSet x g` is compact because the data set `Set.range x`
is finite in finite-dimensional Euclidean space. -/
theorem isCompact_centroidHullSet (x : Fin n → EuclideanSpace ℝ (Fin d)) (g : ℕ) :
    IsCompact (centroidHullSet x g) := by
  rw [centroidHullSet_def]
  exact isCompact_univ_pi fun _ ↦ (Set.finite_range x).isCompact_convexHull ℝ

/-- Every iterate `(U k, c k)` with `k ≥ 1` of a repaired alternating minimization sequence lies
in the compact product set `feasibleSet z μ ×ˢ centroidHullSet x g`. -/
theorem iterate_mem_compact_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) {k : ℕ} (hk : 1 ≤ k) :
    (U k, c k) ∈ feasibleSet z μ ×ˢ centroidHullSet x g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hU_mem : U (m + 1) ∈ feasibleSet z μ := ((isRepairedAMSeq_iff.mp hseq).2.1 m).1
  have hU_feas : IsFeasible z μ (U (m + 1)) := mem_feasibleSet_iff.mp hU_mem
  have hU_box : IsBoxMembership (U (m + 1)) := (isFeasible_iff.mp hU_feas).2
  have hw_nonneg : ∀ i j, 0 ≤ (U (m + 1) i j) ^ (2 : ℝ) :=
    fun i j ↦ Real.rpow_nonneg (isBoxMembership_iff.mp hU_box i j).1 2
  have hden : ∀ i : Fin g, 0 < ∑ j : Fin n, (U (m + 1) i j) ^ (2 : ℝ) :=
    sum_rpow_pos_of_isFeasible (2 : ℝ) hμ hU_feas
  refine ⟨hU_mem, mem_centroidHullSet_iff.mpr fun i ↦ ?_⟩
  rw [(isRepairedAMSeq_iff.mp hseq).2.2 m]
  exact centroidUpdate_mem_convexHull x 2 (U (m + 1)) hw_nonneg hden i

/-- Every repaired alternating minimization sequence admits a convergent subsequence. -/
theorem exists_tendsto_subseq_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) :
    ∃ (Ustar : Matrix (Fin g) (Fin n) ℝ) (cstar : Fin g → EuclideanSpace ℝ (Fin d))
      (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ (U (φ k), c (φ k))) Filter.atTop (𝓝 (Ustar, cstar)) := by
  have : FirstCountableTopology (Matrix (Fin g) (Fin n) ℝ) :=
    flattenHomeomorph.isInducing.firstCountableTopology
  have hK : IsCompact (feasibleSet z μ ×ˢ centroidHullSet x g) :=
    (isCompact_feasibleSet z μ).prod (isCompact_centroidHullSet x g)
  have hmem : ∀ k, (U (k + 1), c (k + 1)) ∈ feasibleSet z μ ×ˢ centroidHullSet x g :=
    fun k ↦ iterate_mem_compact_repairedAM hμ hseq (Nat.succ_le_succ (Nat.zero_le k))
  obtain ⟨⟨Ustar, cstar⟩, _, ψ, hψ, htend⟩ := hK.tendsto_subseq hmem
  exact ⟨Ustar, cstar, fun k ↦ ψ k + 1, fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) 1, htend⟩

/-- The membership component of any subsequential limit of a repaired alternating minimization
sequence lies in `feasibleSet z μ`. -/
theorem mem_feasibleSet_of_tendsto_subseq_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    {Ustar : Matrix (Fin g) (Fin n) ℝ} {cstar : Fin g → EuclideanSpace ℝ (Fin d)}
    {φ : ℕ → ℕ}
    (hseq : IsRepairedAMSeq x z μ U c)
    (htend : Filter.Tendsto (fun k ↦ (U (φ k), c (φ k))) Filter.atTop (𝓝 (Ustar, cstar))) :
    Ustar ∈ feasibleSet z μ := by
  have htendU : Filter.Tendsto (fun k ↦ U (φ k)) Filter.atTop (𝓝 Ustar) :=
    (continuous_fst.tendsto _).comp htend
  exact (isClosed_feasibleSet z μ).mem_of_tendsto htendU
    (Filter.Eventually.of_forall fun k ↦ hseq.mem_feasibleSet (φ k))

/-- At any subsequential limit `(Ustar, cstar)` of a repaired alternating minimization sequence,
`Ustar` globally minimizes `quadObj (distMat x cstar)` over `feasibleSet z μ`. -/
theorem isMinOn_quadObj_of_tendsto_subseq_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    {Ustar : Matrix (Fin g) (Fin n) ℝ} {cstar : Fin g → EuclideanSpace ℝ (Fin d)}
    {φ : ℕ → ℕ}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun k ↦ (U (φ k), c (φ k))) Filter.atTop (𝓝 (Ustar, cstar))) :
    IsMinOn (quadObj (distMat x cstar)) (feasibleSet z μ) Ustar := by
  obtain ⟨Jstar, _, htendJ⟩ := tendsto_fuzzyObj_repairedAM hμ hseq
  have htendJ_sub :
      Filter.Tendsto (fun k ↦ fuzzyObj x 2 (U (φ k)) (c (φ k))) Filter.atTop (𝓝 Jstar) :=
    htendJ.comp hφ.tendsto_atTop
  have htendJ_cont :
      Filter.Tendsto (fun k ↦ fuzzyObj x 2 (U (φ k)) (c (φ k))) Filter.atTop
        (𝓝 (fuzzyObj x 2 Ustar cstar)) :=
    ((continuous_fuzzyObj_two x).tendsto (Ustar, cstar)).comp htend
  have hJeq : Jstar = fuzzyObj x 2 Ustar cstar := tendsto_nhds_unique htendJ_sub htendJ_cont
  have htendJ_succ :
      Filter.Tendsto (fun k ↦ fuzzyObj x 2 (U (φ k + 1)) (c (φ k + 1))) Filter.atTop
        (𝓝 (fuzzyObj x 2 Ustar cstar)) := by
    rw [← hJeq]
    exact htendJ.comp ((Filter.tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
  have htendC : Filter.Tendsto (fun k ↦ c (φ k)) Filter.atTop (𝓝 cstar) :=
    (continuous_snd.tendsto _).comp htend
  intro U' hU'
  change quadObj (distMat x cstar) Ustar ≤ quadObj (distMat x cstar) U'
  rw [← fuzzyObj_two, ← fuzzyObj_two]
  have hle : ∀ k, fuzzyObj x 2 (U (φ k + 1)) (c (φ k + 1)) ≤ fuzzyObj x 2 U' (c (φ k)) := by
    intro k
    have h1 : fuzzyObj x 2 (U (φ k + 1)) (c (φ k + 1)) ≤ fuzzyObj x 2 (U (φ k + 1)) (c (φ k)) :=
      fuzzyObj_step_le_right hμ hseq (φ k)
    have h2 : fuzzyObj x 2 (U (φ k + 1)) (c (φ k)) ≤ fuzzyObj x 2 U' (c (φ k)) := by
      rw [fuzzyObj_two, fuzzyObj_two]
      exact ((isRepairedAMSeq_iff.mp hseq).2.1 (φ k)).2 hU'
    exact h1.trans h2
  have htend_rhs :
      Filter.Tendsto (fun k ↦ fuzzyObj x 2 U' (c (φ k))) Filter.atTop
        (𝓝 (fuzzyObj x 2 U' cstar)) := by
    have hcont : Continuous (fun c' ↦ fuzzyObj x 2 U' c') :=
      (continuous_fuzzyObj_two x).comp (continuous_const.prodMk continuous_id)
    exact (hcont.tendsto cstar).comp htendC
  exact le_of_tendsto_of_tendsto' htendJ_succ htend_rhs hle

/-- At any subsequential limit `(Ustar, cstar)` of a repaired alternating minimization sequence,
`cstar` globally minimizes `c' ↦ fuzzyObj x 2 Ustar c'`. -/
theorem isMinOn_centroid_of_tendsto_subseq_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    {Ustar : Matrix (Fin g) (Fin n) ℝ} {cstar : Fin g → EuclideanSpace ℝ (Fin d)}
    {φ : ℕ → ℕ}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun k ↦ (U (φ k), c (φ k))) Filter.atTop (𝓝 (Ustar, cstar))) :
    IsMinOn (fun c' ↦ fuzzyObj x 2 Ustar c') Set.univ cstar := by
  have htendU : Filter.Tendsto (fun k ↦ U (φ k)) Filter.atTop (𝓝 Ustar) :=
    (continuous_fst.tendsto _).comp htend
  have htend_lhs :
      Filter.Tendsto (fun k ↦ fuzzyObj x 2 (U (φ k)) (c (φ k))) Filter.atTop
        (𝓝 (fuzzyObj x 2 Ustar cstar)) :=
    ((continuous_fuzzyObj_two x).tendsto (Ustar, cstar)).comp htend
  intro c' _
  change fuzzyObj x 2 Ustar cstar ≤ fuzzyObj x 2 Ustar c'
  have htend_rhs :
      Filter.Tendsto (fun k ↦ fuzzyObj x 2 (U (φ k)) c') Filter.atTop
        (𝓝 (fuzzyObj x 2 Ustar c')) := by
    have hcont : Continuous (fun U' ↦ fuzzyObj x 2 U' c') :=
      (continuous_fuzzyObj_two x).comp (continuous_id.prodMk continuous_const)
    exact (hcont.tendsto Ustar).comp htendU
  have hev :
      ∀ᶠ k in Filter.atTop,
        fuzzyObj x 2 (U (φ k)) (c (φ k)) ≤ fuzzyObj x 2 (U (φ k)) c' := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hge : 1 ≤ φ k := hk.trans (hφ.id_le k)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
    have hfeas : IsFeasible z μ (U (φ k)) := mem_feasibleSet_iff.mp (hseq.mem_feasibleSet (φ k))
    have hden : ∀ i : Fin g, 0 < ∑ j : Fin n, (U (φ k) i j) ^ (2 : ℝ) :=
      sum_rpow_pos_of_isFeasible (2 : ℝ) hμ hfeas
    have hc_eq : c (φ k) = centroidUpdate x 2 (U (φ k)) := by
      rw [hm]
      exact (isRepairedAMSeq_iff.mp hseq).2.2 m
    rw [hc_eq]
    exact isMinOn_centroidUpdate x 2 (U (φ k)) hden (Set.mem_univ c')
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev

/-- At any subsequential limit `(Ustar, cstar)` of a repaired alternating minimization sequence,
`cstar` equals the weighted centroid update `centroidUpdate x 2 Ustar`. -/
theorem eq_centroidUpdate_of_tendsto_subseq_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    {Ustar : Matrix (Fin g) (Fin n) ℝ} {cstar : Fin g → EuclideanSpace ℝ (Fin d)}
    {φ : ℕ → ℕ}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun k ↦ (U (φ k), c (φ k))) Filter.atTop (𝓝 (Ustar, cstar))) :
    cstar = centroidUpdate x 2 Ustar := by
  have hmem := mem_feasibleSet_of_tendsto_subseq_repairedAM hseq htend
  have hminC := isMinOn_centroid_of_tendsto_subseq_repairedAM hμ hseq hφ htend
  have hden : ∀ i : Fin g, 0 < ∑ j : Fin n, (Ustar i j) ^ (2 : ℝ) :=
    sum_rpow_pos_of_isFeasible (2 : ℝ) hμ (mem_feasibleSet_iff.mp hmem)
  exact eq_centroidUpdate_of_isMin x 2 Ustar hden hminC

/-- Every subsequential limit `(Ustar, cstar)` of a repaired alternating minimization sequence is
a joint KKT stationary point of the quadratic fuzzy clustering problem. -/
theorem isJointStationary_of_tendsto_subseq_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    {Ustar : Matrix (Fin g) (Fin n) ℝ} {cstar : Fin g → EuclideanSpace ℝ (Fin d)}
    {φ : ℕ → ℕ}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) (hφ : StrictMono φ)
    (htend : Filter.Tendsto (fun k ↦ (U (φ k), c (φ k))) Filter.atTop (𝓝 (Ustar, cstar))) :
    IsJointStationary x z μ Ustar cstar := by
  rw [isJointStationary_iff_blockMin x z μ hμ]
  exact ⟨⟨mem_feasibleSet_of_tendsto_subseq_repairedAM hseq htend,
      isMinOn_quadObj_of_tendsto_subseq_repairedAM hμ hseq hφ htend⟩,
    isMinOn_centroid_of_tendsto_subseq_repairedAM hμ hseq hφ htend⟩

/-- Every cluster point (limit point) of a repaired alternating minimization sequence is a joint
KKT stationary point of the quadratic fuzzy clustering problem. -/
theorem isJointStationary_of_mapClusterPt_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    {Ustar : Matrix (Fin g) (Fin n) ℝ} {cstar : Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c)
    (hcp : MapClusterPt (Ustar, cstar) Filter.atTop (fun k ↦ (U k, c k))) :
    IsJointStationary x z μ Ustar cstar := by
  have : FirstCountableTopology (Matrix (Fin g) (Fin n) ℝ) :=
    flattenHomeomorph.isInducing.firstCountableTopology
  obtain ⟨φ, hφ, htend⟩ := hcp.tendsto_subseq
  exact isJointStationary_of_tendsto_subseq_repairedAM hμ hseq hφ htend

/-- Every repaired alternating minimization sequence has at least one cluster point, and that
cluster point is a joint KKT stationary point. -/
theorem exists_mapClusterPt_repairedAM {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : ℕ → Matrix (Fin g) (Fin n) ℝ}
    {c : ℕ → Fin g → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hseq : IsRepairedAMSeq x z μ U c) :
    ∃ Ustar cstar, MapClusterPt (Ustar, cstar) Filter.atTop (fun k ↦ (U k, c k)) ∧
      IsJointStationary x z μ Ustar cstar := by
  obtain ⟨Ustar, cstar, φ, hφ, htend⟩ := exists_tendsto_subseq_repairedAM hμ hseq
  have hcp : MapClusterPt (Ustar, cstar) Filter.atTop (fun k ↦ (U k, c k)) := by
    have hsub : MapClusterPt (Ustar, cstar) Filter.atTop ((fun k ↦ (U k, c k)) ∘ φ) :=
      htend.mapClusterPt
    rw [mapClusterPt_comp] at hsub
    exact hsub.mono hφ.tendsto_atTop
  exact ⟨Ustar, cstar, hcp, isJointStationary_of_tendsto_subseq_repairedAM hμ hseq hφ htend⟩

/-- Combined existence and global subsequential convergence theorem: under `0 < g`, strictly
positive capacities, and total capacity balance, starting from any initial centroid tuple `c₀`
there exists a repaired alternating minimization sequence which admits at least one limit point,
and every limit point of the sequence is a joint KKT stationary point. -/
theorem exists_limit_point_isJointStationary [NeZero g]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (hμ : ∀ i, 0 < μ i) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j)
    (c₀ : Fin g → EuclideanSpace ℝ (Fin d)) :
    ∃ U c, c 0 = c₀ ∧ IsRepairedAMSeq x z μ U c ∧
      (∃ Ustar cstar, MapClusterPt (Ustar, cstar) Filter.atTop (fun k ↦ (U k, c k)) ∧
        IsJointStationary x z μ Ustar cstar) ∧
      (∀ Ustar cstar, MapClusterPt (Ustar, cstar) Filter.atTop (fun k ↦ (U k, c k)) →
        IsJointStationary x z μ Ustar cstar) := by
  obtain ⟨U, c, hc₀, hseq⟩ := exists_isRepairedAMSeq x z μ hμ hbal c₀
  exact ⟨U, c, hc₀, hseq, exists_mapClusterPt_repairedAM hμ hseq,
    fun _ _ hcp ↦ isJointStationary_of_mapClusterPt_repairedAM hμ hseq hcp⟩

end ConvergenceToStationary

end Papers.arxiv_2411_07257
