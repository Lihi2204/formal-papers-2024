module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Benvenuti, Brendan Bialy, Miriam
   Dennis, Matthew Hale, "Guaranteed Feasibility in Differentially Private Linearly Constrained
   Convex Optimization", arXiv:2409.08364 (v1), https://arxiv.org/abs/2409.08364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TruncatedLaplace
public import PaperLib.Optimization.Convex.HoffmanConstant
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Problem Setup, Standing Assumptions, and Preliminary Lemmas

Formalization of Section 2 (`ACC/LCSS/2-Prelims.tex`) and the four cited preliminary lemmas
(`lem:arbitrary`, `lem:t_lap_mech`, `lem:parallel-comp`, `lem:perturbation`) of Benvenuti, Bialy,
Dennis, and Hale, *Guaranteed Feasibility in Differentially Private Linearly Constrained Convex
Optimization* (`arXiv:2409.08364v1`).

## Main declarations

- `Papers.«arxiv-2409.08364».halfspaceRegion`,
  `Papers.«arxiv-2409.08364».primalFeasibleSet`,
  `Papers.«arxiv-2409.08364».IsMaximizerOn`,
  `Papers.«arxiv-2409.08364».primalOptimalSet`: feasible sets and optimizers of Problem `(P)`.
- `Papers.«arxiv-2409.08364».IsBoundedMatrixFamily`,
  `Papers.«arxiv-2409.08364».supremumMatrix`,
  `Papers.«arxiv-2409.08364».HasNonemptyInteriorFeasible`,
  `Papers.«arxiv-2409.08364».HasCommonHalfspaceFeasible`,
  `Papers.«arxiv-2409.08364».HasCommonPrimalFeasible`,
  `Papers.«arxiv-2409.08364».IsLipschitzConcaveOn`,
  `Papers.«arxiv-2409.08364».interior_halfspacePolyhedron_eq_empty_of_opposite_row`,
  `Papers.«arxiv-2409.08364».equality_perturbation_infeasible`: Assumptions 1–4, the entrywise
  supremum matrix `\bar{A}`, and Remark 1 (equality constraints give empty interior).
- `Papers.«arxiv-2409.08364».vecAdjacent`,
  `Papers.«arxiv-2409.08364».matrixAdjacent`,
  `Papers.«arxiv-2409.08364».IsVecDP`,
  `Papers.«arxiv-2409.08364».IsMatDP`: Definitions 1–2 (coordinatewise `\ell_1`-bounded adjacency
  and `(\varepsilon, \delta)`-differential privacy).
- `Papers.«arxiv-2409.08364».postProcessing_dp`,
  `Papers.«arxiv-2409.08364».truncatedLaplaceMechanism_dp`,
  `Papers.«arxiv-2409.08364».parallelComposition_dp`,
  `Papers.«arxiv-2409.08364».hoffmanPerturbationBound`: Lemmas 1–4.

## Source correspondence

- `ACC/LCSS/2-Prelims.tex`:
  - `\eqref{opt:primal}`: `halfspaceRegion`, `primalFeasibleSet`, `IsMaximizerOn`,
    `primalOptimalSet`.
  - `\label{ass:bounded}`: `IsBoundedMatrixFamily`, `isBoundedMatrixFamily_iff_isBounded`.
  - `\label{ass:measure}`: `HasNonemptyInteriorFeasible`.
  - `\label{rem:equality}`: `interior_halfspacePolyhedron_eq_empty_of_opposite_row`,
    `equality_perturbation_infeasible`.
  - `\label{def:adj2}`: `vecAdjacent`, `vecAdjacent_iff_paper`, `matrixAdjacent`.
  - `\label{def:dp}`: `IsVecDP`, `IsMatDP`.
  - `\label{lem:arbitrary}`: `postProcessing_dp`, `postProcessing_vecDP`.
- `ACC/LCSS/3-Private_Constraints.tex`:
  - `\label{lem:t_lap_mech}`: `truncatedLaplaceMechanism_dp`.
  - `\label{lem:parallel-comp}`: `parallelComposition_dp`.
  - `\label{ass:feast}`: `HasCommonHalfspaceFeasible`, `HasCommonPrimalFeasible`.
- `ACC/LCSS/4-Accuracy.tex`:
  - `\label{ass:lips}`: `IsLipschitzConcaveOn`.
  - `\label{eq:abar}`, `\label{eq:feas_set}`: `supremumMatrix`, `halfspaceRegion`.
  - `\label{lem:perturbation}`: `hoffmanPerturbationBound`.

## Formalization notes

- Lemma 2 (`\label{lem:t_lap_mech}`) states `\sigma \ge k / \varepsilon` while fixing `s` to the
  `\sigma = k / \varepsilon` calibration; `truncatedLaplaceMechanism_dp` states the sound exact
  scale `\sigma = k / \varepsilon` (see `Counterexamples.lean` and `README.md#formalization-notes`).
- Assumption 3 (`\label{ass:feast}`) omits `x \ge 0` from the common feasible intersection; both
  the literal `HasCommonHalfspaceFeasible` and the repaired `HasCommonPrimalFeasible` are defined.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory LinearProgramming Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2409_08364

/-! ### Problem `(P)` feasible regions and optimality -/

section ProblemP

/-- The half-space feasible region `F(A) = {x : A *ᵥ x ≤ b}` (`\eqref{eq:feas_set}`). -/
def halfspaceRegion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  A.halfspacePolyhedron b

/-- Unfolding formula for `halfspaceRegion`. -/
lemma halfspaceRegion_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    halfspaceRegion A b = A.halfspacePolyhedron b :=
  rfl

/-- Membership characterization for `halfspaceRegion`. -/
@[simp, grind =]
lemma mem_halfspaceRegion_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    x ∈ halfspaceRegion A b ↔ A *ᵥ x ≤ b :=
  Iff.rfl

/-- The feasible set `{x : A *ᵥ x ≤ b ∧ ∀ j, 0 ≤ x j}` of Problem `(P)` (`\eqref{opt:primal}`). -/
def primalFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b ∧ ∀ j, 0 ≤ x j}

/-- Unfolding formula for `primalFeasibleSet`. -/
lemma primalFeasibleSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    primalFeasibleSet A b = {x | A *ᵥ x ≤ b ∧ ∀ j, 0 ≤ x j} :=
  rfl

/-- Membership characterization for `primalFeasibleSet`. -/
@[simp, grind =]
lemma mem_primalFeasibleSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : Fin n → ℝ} :
    x ∈ primalFeasibleSet A b ↔ A *ᵥ x ≤ b ∧ ∀ j, 0 ≤ x j :=
  Iff.rfl

/-- Every primal-feasible point belongs to the half-space region `F(A)`. -/
lemma primalFeasibleSet_subset_halfspaceRegion {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    primalFeasibleSet A b ⊆ halfspaceRegion A b :=
  fun _ hx ↦ hx.1

/-- `primalFeasibleSet A b` equals `A.halfspacePolyhedron b ∩ {x | ∀ j, 0 ≤ x j}`. -/
lemma primalFeasibleSet_eq_inter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    primalFeasibleSet A b = A.halfspacePolyhedron b ∩ {x | ∀ j, 0 ≤ x j} :=
  rfl

/-- `primalFeasibleSet A b` is convex. -/
theorem convex_primalFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (primalFeasibleSet A b) := by
  rw [primalFeasibleSet_eq_inter]
  refine (A.convex_halfspacePolyhedron b).inter ?_
  intro x hx y hy a b0 ha hb hab j
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- `primalFeasibleSet A b` is closed. -/
theorem isClosed_primalFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (primalFeasibleSet A b) := by
  rw [primalFeasibleSet_eq_inter]
  refine (A.isClosed_halfspacePolyhedron b).inter ?_
  have hnonneg : {x : Fin n → ℝ | ∀ j, 0 ≤ x j} = ⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j} := by
    ext x
    simp
  rw [hnonneg]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)

/-- Entrywise tightening of the constraint matrix shrinks `primalFeasibleSet`: if
`A₁ i j ≤ A₂ i j` for all `i, j`, then `primalFeasibleSet A₂ b ⊆ primalFeasibleSet A₁ b`. -/
theorem primalFeasibleSet_anti {m n : ℕ} {A₁ A₂ : Matrix (Fin m) (Fin n) ℝ}
    (hle : ∀ i j, A₁ i j ≤ A₂ i j) (b : Fin m → ℝ) :
    primalFeasibleSet A₂ b ⊆ primalFeasibleSet A₁ b := by
  intro x hx
  refine ⟨fun i ↦ ?_, hx.2⟩
  refine le_trans ?_ (hx.1 i)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (hx.2 j)

/-- A point `x` maximizes `g` over `S` when `x ∈ S` and `g y ≤ g x` for all `y ∈ S`. -/
def IsMaximizerOn {E : Type*} (S : Set E) (g : E → ℝ) (x : E) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, g y ≤ g x

/-- Unfolding formula for `IsMaximizerOn`. -/
lemma isMaximizerOn_def {E : Type*} (S : Set E) (g : E → ℝ) (x : E) :
    IsMaximizerOn S g x = (x ∈ S ∧ ∀ y ∈ S, g y ≤ g x) :=
  rfl

/-- Characterization of `IsMaximizerOn`. -/
@[simp, grind =]
lemma isMaximizerOn_iff {E : Type*} {S : Set E} {g : E → ℝ} {x : E} :
    IsMaximizerOn S g x ↔ x ∈ S ∧ ∀ y ∈ S, g y ≤ g x :=
  Iff.rfl

/-- The set of optimal solutions to Problem `(P)` with matrix `A`, RHS `b`, and objective `g`. -/
def primalOptimalSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (g : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | IsMaximizerOn (primalFeasibleSet A b) g x}

/-- Unfolding formula for `primalOptimalSet`. -/
lemma primalOptimalSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (g : (Fin n → ℝ) → ℝ) :
    primalOptimalSet A b g = {x | IsMaximizerOn (primalFeasibleSet A b) g x} :=
  rfl

/-- Characterization of `primalOptimalSet`. -/
@[simp, grind =]
lemma mem_primalOptimalSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    x ∈ primalOptimalSet A b g ↔ IsMaximizerOn (primalFeasibleSet A b) g x :=
  Iff.rfl

end ProblemP

/-! ### Standing Assumptions 1–4 and the entrywise supremum matrix `\bar{A}` -/

section Assumptions

/-- **Assumption 1 (`ass:bounded`).** A family `𝒜` of `m × n` matrices is bounded when its entries
are uniformly bounded across `𝒜`. -/
def IsBoundedMatrixFamily {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)) : Prop :=
  ∃ C : ℝ, ∀ A ∈ 𝒜, ∀ i j, |A i j| ≤ C

/-- Unfolding formula for `IsBoundedMatrixFamily`. -/
lemma isBoundedMatrixFamily_def {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)) :
    IsBoundedMatrixFamily 𝒜 = (∃ C : ℝ, ∀ A ∈ 𝒜, ∀ i j, |A i j| ≤ C) :=
  rfl

/-- Characterization of `IsBoundedMatrixFamily`. -/
@[simp, grind =]
lemma isBoundedMatrixFamily_iff {m n : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} :
    IsBoundedMatrixFamily 𝒜 ↔ ∃ C : ℝ, ∀ A ∈ 𝒜, ∀ i j, |A i j| ≤ C :=
  Iff.rfl

/-- Bridge to Mathlib's `Bornology.IsBounded` under the elementwise matrix norm. -/
theorem isBoundedMatrixFamily_iff_isBounded {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)) :
    IsBoundedMatrixFamily 𝒜 ↔
      @Bornology.IsBounded _ (@PseudoMetricSpace.toBornology _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _
          Matrix.seminormedAddCommGroup)) 𝒜 := by
  let _ : SeminormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) := Matrix.seminormedAddCommGroup
  rw [isBoundedMatrixFamily_iff,
    Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin m) (Fin n) ℝ)]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, fun A hA ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (le_max_right C 0)]
    intro i j
    rw [Real.norm_eq_abs]
    exact (hC A hA i j).trans (le_max_left C 0)
  · rintro ⟨R, hR⟩
    refine ⟨max R 0, fun A hA i j ↦ ?_⟩
    have hA_ball := hR hA
    rw [Metric.mem_closedBall, dist_zero_right] at hA_ball
    have hle : |A i j| ≤ ‖A‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A (i := i) (j := j)
    exact (hle.trans hA_ball).trans (le_max_left R 0)

/-- Each coordinate entry image `{A i j | A ∈ 𝒜}` of a bounded matrix family is bounded above. -/
lemma bddAbove_entry_of_isBoundedMatrixFamily {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜) (i : Fin m)
    (j : Fin n) : BddAbove ((fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) '' 𝒜) := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact (le_abs_self _).trans (hC A hA i j)

/-- The entrywise supremum matrix `\bar{A}_{i,j} = \sup_{A \in 𝒜} A_{i,j}` (`\eqref{eq:abar}`). -/
def supremumMatrix {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ sSup ((fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) '' 𝒜)

/-- Unfolding formula for `supremumMatrix`. -/
lemma supremumMatrix_def {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)) :
    supremumMatrix 𝒜 =
      Matrix.of fun i j ↦ sSup ((fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) '' 𝒜) :=
  rfl

/-- Evaluation formula for `supremumMatrix` at `(i, j)`. -/
@[simp, grind =]
lemma supremumMatrix_apply {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    (i : Fin m) (j : Fin n) :
    supremumMatrix 𝒜 i j = sSup ((fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) '' 𝒜) :=
  rfl

/-- Every matrix `A ∈ 𝒜` in a bounded family is entrywise bounded above by `supremumMatrix 𝒜`. -/
theorem entry_le_supremumMatrix {m n : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)}
    (hbdd : IsBoundedMatrixFamily 𝒜) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜)
    (i : Fin m) (j : Fin n) : A i j ≤ supremumMatrix 𝒜 i j := by
  rw [supremumMatrix_apply]
  exact le_csSup (bddAbove_entry_of_isBoundedMatrixFamily hbdd i j) ⟨A, hA, rfl⟩

/-- **Assumption 2 (`ass:measure`).** Every constraint matrix `A ∈ 𝒜` produces a half-space
region `{x : A *ᵥ x ≤ b}` with nonempty interior. -/
def HasNonemptyInteriorFeasible {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    (b : Fin m → ℝ) : Prop :=
  ∀ A ∈ 𝒜, (interior (A.halfspacePolyhedron b)).Nonempty

/-- Unfolding formula for `HasNonemptyInteriorFeasible`. -/
lemma hasNonemptyInteriorFeasible_def {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    (b : Fin m → ℝ) :
    HasNonemptyInteriorFeasible 𝒜 b =
      (∀ A ∈ 𝒜, (interior (A.halfspacePolyhedron b)).Nonempty) :=
  rfl

/-- **Assumption 3 (`ass:feast`, literal statement).** The intersection of half-space regions
`\bigcap_{A \in 𝒜} {x : A *ᵥ x ≤ b}` is nonempty. -/
def HasCommonHalfspaceFeasible {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    (b : Fin m → ℝ) : Prop :=
  (⋂ A ∈ 𝒜, A.halfspacePolyhedron b).Nonempty

/-- Unfolding formula for `HasCommonHalfspaceFeasible`. -/
lemma hasCommonHalfspaceFeasible_def {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    (b : Fin m → ℝ) :
    HasCommonHalfspaceFeasible 𝒜 b = (⋂ A ∈ 𝒜, A.halfspacePolyhedron b).Nonempty :=
  rfl

/-- **Assumption 3 (repaired for Problem `(P)`).** There exists a common non-negative vector `x ≥ 0`
satisfying `A *ᵥ x ≤ b` for all `A ∈ 𝒜`. -/
def HasCommonPrimalFeasible {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    (b : Fin m → ℝ) : Prop :=
  (⋂ A ∈ 𝒜, primalFeasibleSet A b).Nonempty

/-- Unfolding formula for `HasCommonPrimalFeasible`. -/
lemma hasCommonPrimalFeasible_def {m n : ℕ} (𝒜 : Set (Matrix (Fin m) (Fin n) ℝ))
    (b : Fin m → ℝ) :
    HasCommonPrimalFeasible 𝒜 b = (⋂ A ∈ 𝒜, primalFeasibleSet A b).Nonempty :=
  rfl

/-- Characterization of `HasCommonPrimalFeasible` in terms of an explicit common vector `x`. -/
lemma hasCommonPrimalFeasible_iff {m n : ℕ} {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)}
    {b : Fin m → ℝ} :
    HasCommonPrimalFeasible 𝒜 b ↔ ∃ x : Fin n → ℝ, ∀ A ∈ 𝒜, x ∈ primalFeasibleSet A b := by
  simp [hasCommonPrimalFeasible_def, Set.Nonempty, Set.mem_iInter]

/-- **Assumption 4 (`ass:lips`) and concavity in Problem `(P)`.** The objective
`g : (Fin n → ℝ) → ℝ` is `L`-Lipschitz with respect to the Euclidean (`ℓ²`) norm and concave on
`ℝ^n`. -/
def IsLipschitzConcaveOn {n : ℕ} (L : ℝ≥0) (g : (Fin n → ℝ) → ℝ) : Prop :=
  LipschitzWith L (fun x : EuclideanSpace ℝ (Fin n) ↦ g x.ofLp) ∧ ConcaveOn ℝ Set.univ g

/-- Unfolding formula for `IsLipschitzConcaveOn`. -/
lemma isLipschitzConcaveOn_def {n : ℕ} (L : ℝ≥0) (g : (Fin n → ℝ) → ℝ) :
    IsLipschitzConcaveOn L g =
      (LipschitzWith L (fun x : EuclideanSpace ℝ (Fin n) ↦ g x.ofLp) ∧ ConcaveOn ℝ Set.univ g) :=
  rfl

/-- Characterization of `IsLipschitzConcaveOn`. -/
@[simp, grind =]
lemma isLipschitzConcaveOn_iff {n : ℕ} {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} :
    IsLipschitzConcaveOn L g ↔
      LipschitzWith L (fun x : EuclideanSpace ℝ (Fin n) ↦ g x.ofLp) ∧ ConcaveOn ℝ Set.univ g :=
  Iff.rfl

/-- Euclidean Lipschitz difference bound `|g x - g y| ≤ L * √(∑ j, (x j - y j) ^ 2)`. -/
theorem abs_sub_le_of_isLipschitzConcaveOn {n : ℕ} {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ}
    (hg : IsLipschitzConcaveOn L g) (x y : Fin n → ℝ) :
    |g x - g y| ≤ (L : ℝ) * Real.sqrt (∑ j : Fin n, (x j - y j) ^ 2) := by
  have hdist := (lipschitzWith_iff_dist_le_mul.mp hg.1)
    ((WithLp.equiv 2 (Fin n → ℝ)).symm x) ((WithLp.equiv 2 (Fin n → ℝ)).symm y)
  have heq_lhs :
      dist (g ((WithLp.equiv 2 (Fin n → ℝ)).symm x).ofLp)
        (g ((WithLp.equiv 2 (Fin n → ℝ)).symm y).ofLp) = |g x - g y| := by
    rw [Real.dist_eq]
    rfl
  have heq_rhs :
      dist ((WithLp.equiv 2 (Fin n → ℝ)).symm x) ((WithLp.equiv 2 (Fin n → ℝ)).symm y) =
        Real.sqrt (∑ j : Fin n, (x j - y j) ^ 2) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  rwa [heq_lhs, heq_rhs] at hdist

/-- **Remark 1 (`rem:equality`, empty interior).** If two constraints encode an equality
`c ⬝ᵥ x = d` via `c ⬝ᵥ x ≤ d` and `(-c) ⬝ᵥ x ≤ -d` for a nonzero vector `c ≠ 0`, then
`A.halfspacePolyhedron b` has empty interior. -/
theorem interior_halfspacePolyhedron_eq_empty_of_opposite_row {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {i₁ i₂ : Fin m} {c : Fin n → ℝ} {d : ℝ}
    (hc : c ≠ 0) (hA₁ : A i₁ = c) (hA₂ : A i₂ = -c) (hb₁ : b i₁ = d) (hb₂ : b i₂ = -d) :
    interior (A.halfspacePolyhedron b) = ∅ := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx_mem : x ∈ A.halfspacePolyhedron b := interior_subset hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨r, hr, hball⟩ := hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, c j₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hc (funext hno)
  let sgn : ℝ := if 0 < c j₀ then 1 else -1
  let y : Fin n → ℝ := Function.update x j₀ (x j₀ + (r / 2) * sgn)
  have hy_dist : dist y x < r := by
    rw [dist_pi_lt_iff hr]
    intro j
    by_cases hj : j = j₀
    · subst hj
      dsimp only [y]
      rw [Function.update_self, Real.dist_eq,
        show x j + (r / 2) * sgn - x j = (r / 2) * sgn by ring,
        abs_mul, abs_of_pos (half_pos hr)]
      have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      rw [hsgn, mul_one]
      linarith
    · dsimp only [y]
      rw [Function.update_of_ne hj, dist_self]
      exact hr
  have hy_mem : y ∈ A.halfspacePolyhedron b := hball hy_dist
  have h1 : (A *ᵥ x) i₁ ≤ b i₁ := (Matrix.mem_halfspacePolyhedron_iff.mp hx_mem) i₁
  have h2 : (A *ᵥ x) i₂ ≤ b i₂ := (Matrix.mem_halfspacePolyhedron_iff.mp hx_mem) i₂
  have hy1 : (A *ᵥ y) i₁ ≤ b i₁ := (Matrix.mem_halfspacePolyhedron_iff.mp hy_mem) i₁
  have hx_eq : c ⬝ᵥ x = d := by
    have hdot1 : c ⬝ᵥ x ≤ d := by
      change A i₁ ⬝ᵥ x ≤ b i₁ at h1
      rwa [hA₁, hb₁] at h1
    have hdot2 : (-c) ⬝ᵥ x ≤ -d := by
      change A i₂ ⬝ᵥ x ≤ b i₂ at h2
      rwa [hA₂, hb₂] at h2
    rw [neg_dotProduct] at hdot2
    linarith
  have hy_dot : (A *ᵥ y) i₁ = c ⬝ᵥ x + (r / 2) * |c j₀| := by
    change A i₁ ⬝ᵥ y = c ⬝ᵥ x + (r / 2) * |c j₀|
    rw [hA₁]
    simp only [dotProduct]
    have hsplit : ∑ j : Fin n, c j * y j =
        (∑ j : Fin n, c j * x j) + c j₀ * ((r / 2) * sgn) := by
      dsimp only [y]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ c j * x j) (Finset.mem_univ j₀)]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, c j * Function.update x j₀ (x j₀ + r / 2 * sgn) j =
          ∑ j ∈ Finset.univ.erase j₀, c j * x j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self]
      ring
    rw [hsplit]
    have hprod : c j₀ * sgn = |c j₀| := by
      dsimp [sgn]
      split_ifs with hpos
      · rw [mul_one, abs_of_pos hpos]
      · rw [mul_neg_one, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hj₀)]
    nlinarith [hprod]
  rw [hy_dot, hx_eq, hb₁] at hy1
  have hpos : 0 < (r / 2) * |c j₀| := mul_pos (half_pos hr) (abs_pos.mpr hj₀)
  linarith

/-- **Remark 1 (`rem:equality`, perturbation infeasibility).**
For the equality constraint `x_0 = 1` written as `x_0 ≤ 1` and `-x_0 ≤ -1`, the feasible set has
empty interior and every strict entrywise tightening `∀ i j, A i j < A' i j` makes the nonnegative
feasible region `primalFeasibleSet A' b` empty. -/
theorem equality_perturbation_infeasible :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    interior (A.halfspacePolyhedron b) = ∅ ∧
      ∀ A' : Matrix (Fin 2) (Fin 1) ℝ, (∀ i j, A i j < A' i j) →
        primalFeasibleSet A' b = ∅ := by
  intro A b
  refine ⟨?_, fun A' hlt ↦ ?_⟩
  · refine interior_halfspacePolyhedron_eq_empty_of_opposite_row
      (i₁ := 0) (i₂ := 1) (c := fun _ ↦ (1 : ℝ)) (d := 1)
      (fun h ↦ by have := congrFun h 0; norm_num at this) ?_ ?_ rfl rfl
    · ext j; simp [A]
    · ext j; simp [A]
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_primalFeasibleSet_iff] at hx
    have hx0 : 0 ≤ x 0 := hx.2 0
    have hrow0 : A' 0 0 * x 0 ≤ 1 := by
      simpa [Matrix.mulVec, dotProduct, b] using hx.1 0
    have hrow1 : A' 1 0 * x 0 ≤ -1 := by
      simpa [Matrix.mulVec, dotProduct, b] using hx.1 1
    have hlt0 : 1 < A' 0 0 := hlt 0 0
    have hlt1 : -1 < A' 1 0 := hlt 1 0
    have hx1 : 1 ≤ x 0 := by nlinarith
    have hxpos : 0 < x 0 := by linarith
    nlinarith

end Assumptions

/-! ### Definitions 1–2 and Lemmas 1–4 -/

section PrivacyAndPreliminaries

/-- **Definition 1 (`def:adj2`).** Two vectors `v, w : Fin n → ℝ` are `k`-adjacent when they agree
outside at most one coordinate `j` and differ by at most `k` in `\ell_1`. -/
def vecAdjacent {n : ℕ} (k : ℝ) (v w : Fin n → ℝ) : Prop :=
  CoordinateAdj k v w

/-- Unfolding formula for `vecAdjacent`. -/
lemma vecAdjacent_def {n : ℕ} (k : ℝ) (v w : Fin n → ℝ) :
    vecAdjacent k v w = CoordinateAdj k v w :=
  rfl

/-- Exact paper formulation of Definition 1 using `\sum i, |v i - w i| ≤ k`. -/
lemma vecAdjacent_iff_paper {n : ℕ} (k : ℝ) (v w : Fin n → ℝ) :
    vecAdjacent k v w ↔
      ∃ j : Fin n, (∀ i : Fin n, i ≠ j → v i = w i) ∧ ∑ i : Fin n, |v i - w i| ≤ k :=
  coordinateAdj_iff_sum_abs_le k v w

/-- Entrywise matrix `k`-adjacency: two `m × n` matrices agree outside at most one row `i₀`
and satisfy `vecAdjacent k` on row `i₀` (equivalently, differ in at most one entry `(i₀, j₀)` by
at most `k`). -/
def matrixAdjacent {m n : ℕ} (k : ℝ) (A A' : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ i₀ : Fin m, (∀ i : Fin m, i ≠ i₀ → A i = A' i) ∧ vecAdjacent k (A i₀) (A' i₀)

/-- Unfolding formula for `matrixAdjacent`. -/
lemma matrixAdjacent_def {m n : ℕ} (k : ℝ) (A A' : Matrix (Fin m) (Fin n) ℝ) :
    matrixAdjacent k A A' =
      (∃ i₀ : Fin m, (∀ i : Fin m, i ≠ i₀ → A i = A' i) ∧ vecAdjacent k (A i₀) (A' i₀)) :=
  rfl

/-- Characterization of `matrixAdjacent` in terms of a single differing coordinate `(i₀, j₀)`. -/
lemma matrixAdjacent_iff_entry {m n : ℕ} (k : ℝ) (A A' : Matrix (Fin m) (Fin n) ℝ) :
    matrixAdjacent k A A' ↔
      ∃ i₀ : Fin m, ∃ j₀ : Fin n,
        (∀ i j, (i, j) ≠ (i₀, j₀) → A i j = A' i j) ∧ |A i₀ j₀ - A' i₀ j₀| ≤ k := by
  constructor
  · rintro ⟨i₀, hrow, j₀, hcol, hle⟩
    refine ⟨i₀, j₀, fun i j hij ↦ ?_, hle⟩
    by_cases hi : i = i₀
    · subst hi
      exact hcol j (fun hj ↦ hij (congrArg (i, ·) hj))
    · exact congrFun (hrow i hi) j
  · rintro ⟨i₀, j₀, hent, hle⟩
    refine ⟨i₀, fun i hi ↦ ?_, j₀, fun j hj ↦ ?_, hle⟩
    · ext j
      exact hent i j (fun hpair ↦ hi (Prod.ext_iff.mp hpair).1)
    · exact hent i₀ j (fun hpair ↦ hj (Prod.ext_iff.mp hpair).2)

/-- Symmetry of `matrixAdjacent`. -/
lemma matrixAdjacent_symm {m n : ℕ} {k : ℝ} {A A' : Matrix (Fin m) (Fin n) ℝ}
    (h : matrixAdjacent k A A') : matrixAdjacent k A' A := by
  rcases h with ⟨i₀, hrow, hadj⟩
  exact ⟨i₀, fun i hi ↦ (hrow i hi).symm, hadj.symm⟩

/-- **Definition 2 (`def:dp`, vector mechanisms).** A randomized map
`M : (Fin n → ℝ) → Measure Θ` is `(\varepsilon, \delta)`-differentially private with respect to
`vecAdjacent k` when adjacent inputs yield `(\varepsilon, \delta)`-indistinguishable
distributions. -/
def IsVecDP {n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : (Fin n → ℝ) → Measure Θ) (k ε δ : ℝ) : Prop :=
  ∀ v w : Fin n → ℝ, vecAdjacent k v w → IsApproxIndistinguishable ε δ (M v) (M w)

/-- Unfolding formula for `IsVecDP`. -/
lemma isVecDP_def {n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : (Fin n → ℝ) → Measure Θ) (k ε δ : ℝ) :
    IsVecDP M k ε δ =
      (∀ v w : Fin n → ℝ, vecAdjacent k v w → IsApproxIndistinguishable ε δ (M v) (M w)) :=
  rfl

/-- **Definition 2 (`def:dp`, matrix mechanisms).** A randomized map
`M : Matrix (Fin m) (Fin n) ℝ → Measure Θ` is `(\varepsilon, \delta)`-differentially private with
respect to `matrixAdjacent k`. -/
def IsMatDP {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : Matrix (Fin m) (Fin n) ℝ → Measure Θ) (k ε δ : ℝ) : Prop :=
  ∀ A A' : Matrix (Fin m) (Fin n) ℝ,
    matrixAdjacent k A A' → IsApproxIndistinguishable ε δ (M A) (M A')

/-- Unfolding formula for `IsMatDP`. -/
lemma isMatDP_def {m n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : Matrix (Fin m) (Fin n) ℝ → Measure Θ) (k ε δ : ℝ) :
    IsMatDP M k ε δ =
      (∀ A A' : Matrix (Fin m) (Fin n) ℝ,
        matrixAdjacent k A A' → IsApproxIndistinguishable ε δ (M A) (M A')) :=
  rfl

/-- **Lemma 1 (`lem:arbitrary`, general post-processing).** Post-processing by any measurable map
`h : Θ₁ → Θ₂` preserves `(\varepsilon, \delta)`-differential privacy for arbitrary input
adjacency. -/
theorem postProcessing_dp {D Θ₁ Θ₂ : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    (Adj : D → D → Prop) {M : D → Measure Θ₁} {ε δ : ℝ}
    (hDP : ∀ x x' : D, Adj x x' → IsApproxIndistinguishable ε δ (M x) (M x'))
    {h : Θ₁ → Θ₂} (hh : Measurable h) :
    ∀ x x' : D, Adj x x' → IsApproxIndistinguishable ε δ ((M x).map h) ((M x').map h) :=
  fun x x' hadj ↦ (hDP x x' hadj).map hh

/-- **Lemma 1 (`lem:arbitrary`, vector specialization).** Measurable post-processing preserves
`IsVecDP`. -/
theorem postProcessing_vecDP {n : ℕ} {Θ₁ Θ₂ : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    {M : (Fin n → ℝ) → Measure Θ₁} {k ε δ : ℝ} (hDP : IsVecDP M k ε δ)
    {h : Θ₁ → Θ₂} (hh : Measurable h) :
    IsVecDP (fun v ↦ (M v).map h) k ε δ :=
  fun v w hadj ↦ (hDP v w hadj).map hh

/-- **Lemma 1 (`lem:arbitrary`, matrix specialization).** Measurable post-processing preserves
`IsMatDP`. -/
theorem postProcessing_matDP {m n : ℕ} {Θ₁ Θ₂ : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    {M : Matrix (Fin m) (Fin n) ℝ → Measure Θ₁} {k ε δ : ℝ} (hDP : IsMatDP M k ε δ)
    {h : Θ₁ → Θ₂} (hh : Measurable h) :
    IsMatDP (fun A ↦ (M A).map h) k ε δ :=
  fun A A' hadj ↦ (hDP A A' hadj).map hh

/-- **Lemma 2 (`lem:t_lap_mech`, repaired exact scale `\sigma = k / \varepsilon`).**
For `\varepsilon > 0`, `\delta \in (0, 1/2]`, `k > 0`, `m ≥ 1`, scale `\sigma = k / \varepsilon`,
and truncation radius `s = (k / \varepsilon) * \log (m * (e^\varepsilon - 1) / \delta + 1)`, adding
independent `\mathcal{L}_T(\sigma, [-s, s])` noise to each coordinate of `v : Fin m → ℝ` is
`(\varepsilon, \delta)`-differentially private (in fact `(\varepsilon, \delta / (2m))`-DP) under
`vecAdjacent k`. -/
theorem truncatedLaplaceMechanism_dp {m : ℕ} (hm : 1 ≤ m) {k ε δ : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let σ : ℝ := k / ε
    let s : ℝ := (k / ε) * Real.log ((m : ℝ) * (Real.exp ε - 1) / δ + 1)
    IsVecDP
      (fun v : Fin m → ℝ ↦ truncatedLaplacePiMeasure v (fun _ ↦ σ) (fun _ ↦ s)) k ε δ := by
  intro σ s v w hadj
  have hδ_le1 : δ ≤ 1 := hδ1.trans (by norm_num)
  have hm_real : (Fintype.card (Fin m) : ℝ) ≤ (m : ℝ) := by simp
  have h := isApproxIndistinguishable_truncatedLaplacePiMeasure_of_card_le
    hε hδ0 hδ_le1 hk hm_real hadj
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hβ : δ / (2 * (m : ℝ)) ≤ δ :=
    div_le_self hδ0.le (by linarith)
  exact h.mono le_rfl hβ

/-- **Lemma 3 (`lem:parallel-comp`, disjoint-block parallel composition).**
If a database vector `v : ∀ i, D i` is partitioned into disjoint blocks and each block mechanism
`M i : D i → Measure (X i)` is probability-measure-valued and `(\varepsilon, \delta)`-private
under block adjacency `Adj i`, then releasing the joint product `Measure.pi (fun i ↦ M i (v i))`
is `(\varepsilon, \delta)`-differentially private when at most one block changes adjacently. -/
theorem parallelComposition_dp {ι : Type*} [Fintype ι] {D X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (Adj : ∀ i : ι, D i → D i → Prop)
    (M : ∀ i : ι, D i → Measure (X i)) [∀ i d, IsProbabilityMeasure (M i d)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hDP : ∀ i d d', Adj i d d' → IsApproxIndistinguishable ε δ (M i d) (M i d'))
    {v w : ∀ i, D i}
    (hadj : ∃ i₀ : ι, (∀ i, i ≠ i₀ → v i = w i) ∧ Adj i₀ (v i₀) (w i₀)) :
    IsApproxIndistinguishable ε δ (Measure.pi fun i ↦ M i (v i))
      (Measure.pi fun i ↦ M i (w i)) :=
  isApproxIndistinguishable_pi_of_disjoint Adj M hε hδ hDP hadj

/-- **Lemma 4 (`lem:perturbation`, Hoffman perturbation bound).**
Given `A : Matrix (Fin m) (Fin n) ℝ`, `b : Fin m → ℝ` with nonempty `halfspaceRegion A b`,
and `\hat{x} : Fin n → ℝ` satisfying `\hat{A} *ᵥ \hat{x} ≤ \hat{b}`, there exists
`x ∈ halfspaceRegion A b` such that
`‖x - \hat{x}‖_2 ≤ H_{2,2}(A) * ‖[(A - \hat{A}) *ᵥ \hat{x} - (b - \hat{b})]^+‖_2`. -/
theorem hoffmanPerturbationBound {m n : ℕ} (A Ahat : Matrix (Fin m) (Fin n) ℝ)
    (b bhat : Fin m → ℝ) (hne : (halfspaceRegion A b).Nonempty)
    {xHat : Fin n → ℝ} (hxHat : Ahat *ᵥ xHat ≤ bhat) :
    ∃ x ∈ halfspaceRegion A b,
      Real.sqrt (∑ j : Fin n, (x j - xHat j) ^ 2) ≤
        hoffmanConstant A *
          Real.sqrt (∑ i : Fin m, (max 0 (((A - Ahat) *ᵥ xHat) i - (b i - bhat i))) ^ 2) :=
  hoffman_perturbation_bound A Ahat b bhat hne hxHat

end PrivacyAndPreliminaries

end Papers.arxiv_2409_08364
