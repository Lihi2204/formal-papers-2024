module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl,
"Extreme points of general transportation polytopes", arXiv:2404.16791 (v1),
https://arxiv.org/abs/2404.16791v1. Original paper copyright (c) 2024 Patrice Koehl,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPermMatrix
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology

/-!
# General Transportation Polytopes: Definitions, Convexity, and `{0, 1}` Extreme Points

Core definitions and foundational convexity, compactness, finiteness, and `{0, 1}`-extremality
properties for general interval-bounded transportation polytopes and their fixed-total-sum slices,
formalizing the definitions and preliminary lemmas of Patrice Koehl,
*"Extreme points of general transportation polytopes"* (`arXiv:2404.16791v1`).

## Main declarations

* Optimal transport & assignment formulations: `Matrix.transportCost`,
  `Matrix.IsMongeKantorovichPlan`, `Matrix.isMongeKantorovichPlan_one_iff_mem_doublyStochastic`,
  `Matrix.IsBalancedAssignmentMatrix`, `Matrix.isBalancedAssignmentMatrix_iff_mem_permMatrix`.
* Row, column, and grand sums: `Matrix.rowSumVec`, `Matrix.colSumVec`, `Matrix.entrySum`,
  `Matrix.sum_rowSumVec_eq_entrySum`, `Matrix.sum_colSumVec_eq_entrySum`,
  `Matrix.rowSumVec_transpose`, `Matrix.colSumVec_transpose`, `Matrix.entrySum_transpose`,
  `Matrix.continuous_rowSumVec_apply`, `Matrix.continuous_colSumVec_apply`,
  `Matrix.continuous_entrySum`.
* General and exact transportation polytopes & `{0, 1}` subsets: `Matrix.transportationPolytope`,
  `Matrix.transportationPolytopeFixedSum`, `Matrix.binaryTransportationMatrices`,
  `Matrix.binaryTransportationMatricesFixedSum`, `Matrix.exactTransportationPolytope`,
  `Matrix.exactTransportationPolytopeFixedSum`, `Matrix.binaryExactTransportationMatrices`,
  `Matrix.binaryExactTransportationMatricesFixedSum`,
  `Matrix.sum_rMin_le_and_le_sum_rMax_of_mem_transportationPolytopeFixedSum`,
  `Matrix.sum_cMin_le_and_le_sum_cMax_of_mem_transportationPolytopeFixedSum`,
  `Matrix.nonneg_of_mem_transportationPolytopeFixedSum`.
* Fractional and mutable predicates: `Matrix.IsFractionalEntry`, `Matrix.IsFractionalRow`,
  `Matrix.IsFractionalCol`, `Matrix.IsMutableRow`, `Matrix.IsMutableCol`,
  `Matrix.isFractionalEntry_iff_ne_zero_and_ne_one`,
  `Matrix.not_isZeroOneValued_iff_exists_isFractionalEntry`.
* Convexity, compactness, finiteness, `{0, 1}`-extremality, and Krein–Milman finite hull:
  `Matrix.convex_transportationPolytope`, `Matrix.isCompact_transportationPolytope`,
  `Matrix.finite_setOf_isZeroOneValued`, `Matrix.finite_binaryTransportationMatrices`,
  `Matrix.mem_extremePoints_transportationPolytope_of_mem_binary`,
  `Matrix.convex_transportationPolytopeFixedSum`, `Matrix.isCompact_transportationPolytopeFixedSum`,
  `Matrix.finite_binaryTransportationMatricesFixedSum`,
  `Matrix.mem_extremePoints_transportationPolytopeFixedSum_of_mem_binary`,
  `Matrix.eq_convexHull_of_isCompact_convex_extremePoints_eq`.

## Source correspondence

Corresponds to `arXiv:2404.16791v1` (`polytopes.tex`):
* Section 1, `\label{eqn:energy}`, `\label{eqn:constraintsOT}`, `\label{eqn:constraintsA}` —
  `Matrix.transportCost`, `Matrix.IsMongeKantorovichPlan`,
  `Matrix.isMongeKantorovichPlan_one_iff_mem_doublyStochastic`,
  `Matrix.IsBalancedAssignmentMatrix`, `Matrix.isBalancedAssignmentMatrix_iff_mem_permMatrix`.
* Section 1, Definition 1 and `\label{eqn:constraintsG}` — `Matrix.rowSumVec`, `Matrix.colSumVec`,
  `Matrix.entrySum`, `Matrix.transportationPolytope`, `Matrix.transportationPolytopeFixedSum`,
  `Matrix.binaryTransportationMatrices`, `Matrix.binaryTransportationMatricesFixedSum`.
* Section 3 (special case $R_{\min} = R_{\max} = R$, $C_{\min} = C_{\max} = C$) —
  `Matrix.exactTransportationPolytope`, `Matrix.exactTransportationPolytopeFixedSum`,
  `Matrix.binaryExactTransportationMatrices`, `Matrix.binaryExactTransportationMatricesFixedSum`.
* Sections 2, 4, and 5 (fractional entries/lines and mutable rows/columns; Section 5 grand-sum
  necessary bounds) — `Matrix.IsFractionalEntry`, `Matrix.IsFractionalRow`,
  `Matrix.IsFractionalCol`, `Matrix.IsMutableRow`, `Matrix.IsMutableCol`,
  `Matrix.sum_rMin_le_and_le_sum_rMax_of_mem_transportationPolytopeFixedSum`,
  `Matrix.sum_cMin_le_and_le_sum_cMax_of_mem_transportationPolytopeFixedSum`,
  `Matrix.nonneg_of_mem_transportationPolytopeFixedSum`.
* Section 4, `\label{lem:lem2}` and `\label{lem:lem3}` — `Matrix.convex_transportationPolytope`,
  `Matrix.mem_extremePoints_transportationPolytope_of_mem_binary`.
* Section 5, `\label{lem:lem5}` and `\label{lem:lem6}` —
  `Matrix.convex_transportationPolytopeFixedSum`,
  `Matrix.mem_extremePoints_transportationPolytopeFixedSum_of_mem_binary`.

* Note on Section 5 (opening paragraph): the informal remark writes $0 < k \le \sum_{i=1}^n R(i)$
  and $k \le \sum_{j=1}^n C(j)$ (with upper summation index $n$ instead of $m$, and strict $0 < k$
  excluding the zero-matrix case $k = 0$); the exact necessary conditions on an arbitrary inhabited
  fixed-sum polytope are $0 \le k$, $\sum_i r_{\min}(i) \le k \le \sum_i r_{\max}(i)$, and
  $\sum_j c_{\min}(j) \le k \le \sum_j c_{\max}(j)$.
-/

@[expose] public section

namespace Papers.arxiv_2404_16791

open Matrix

/-! ### 1. Optimal transport and assignment formulations -/

section OptimalTransport

section Rectangular
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- Total linear transport cost $\sum_i \sum_j T(i, j)\, G(i, j)$ pairing cost matrix `T` with
transportation plan `G`. -/
def transportCost (T G : Matrix μ ν ℝ) : ℝ :=
  ∑ i, ∑ j, T i j * G i j

lemma transportCost_def (T G : Matrix μ ν ℝ) :
    transportCost T G = ∑ i, ∑ j, T i j * G i j :=
  rfl

@[simp]
lemma transportCost_zero_left (G : Matrix μ ν ℝ) :
    transportCost 0 G = 0 := by
  simp [transportCost_def]

@[simp]
lemma transportCost_zero_right (T : Matrix μ ν ℝ) :
    transportCost T 0 = 0 := by
  simp [transportCost_def]

@[simp]
lemma transportCost_add_left (T₁ T₂ G : Matrix μ ν ℝ) :
    transportCost (T₁ + T₂) G = transportCost T₁ G + transportCost T₂ G := by
  simp [transportCost_def, add_mul, Finset.sum_add_distrib]

@[simp]
lemma transportCost_add_right (T G₁ G₂ : Matrix μ ν ℝ) :
    transportCost T (G₁ + G₂) = transportCost T G₁ + transportCost T G₂ := by
  simp [transportCost_def, mul_add, Finset.sum_add_distrib]

@[simp]
lemma transportCost_smul_left (c : ℝ) (T G : Matrix μ ν ℝ) :
    transportCost (c • T) G = c * transportCost T G := by
  simp [transportCost_def, mul_assoc, Finset.mul_sum]

@[simp]
lemma transportCost_smul_right (c : ℝ) (T G : Matrix μ ν ℝ) :
    transportCost T (c • G) = c * transportCost T G := by
  simp [transportCost_def, mul_left_comm, Finset.mul_sum]

/-- A real matrix `G` is a Monge–Kantorovich transportation plan between marginals `m₁` and `m₂`
if its entries are nonnegative, its row sums equal `m₁`, and its column sums equal `m₂`. -/
def IsMongeKantorovichPlan (m₁ : μ → ℝ) (m₂ : ν → ℝ) (G : Matrix μ ν ℝ) : Prop :=
  (∀ i j, 0 ≤ G i j) ∧ (∀ i, ∑ j, G i j = m₁ i) ∧ (∀ j, ∑ i, G i j = m₂ j)

lemma isMongeKantorovichPlan_def (m₁ : μ → ℝ) (m₂ : ν → ℝ) (G : Matrix μ ν ℝ) :
    IsMongeKantorovichPlan m₁ m₂ G ↔
      (∀ i j, 0 ≤ G i j) ∧ (∀ i, ∑ j, G i j = m₁ i) ∧ (∀ j, ∑ i, G i j = m₂ j) :=
  Iff.rfl

@[simp, grind =]
lemma isMongeKantorovichPlan_iff {m₁ : μ → ℝ} {m₂ : ν → ℝ} {G : Matrix μ ν ℝ} :
    IsMongeKantorovichPlan m₁ m₂ G ↔
      (∀ i j, 0 ≤ G i j) ∧ (∀ i, ∑ j, G i j = m₁ i) ∧ (∀ j, ∑ i, G i j = m₂ j) :=
  Iff.rfl

end Rectangular

section Square
variable {ι : Type*} [Fintype ι]

/-- On a square finite index type, Monge–Kantorovich plans with unit marginals are precisely the
doubly stochastic matrices. -/
theorem isMongeKantorovichPlan_one_iff_mem_doublyStochastic [DecidableEq ι] {G : Matrix ι ι ℝ} :
    IsMongeKantorovichPlan 1 1 G ↔ G ∈ doublyStochastic ℝ ι := by
  rw [isMongeKantorovichPlan_iff, mem_doublyStochastic_iff_sum]
  simp only [Pi.one_apply]

/-- A square real matrix `A` is a balanced assignment matrix if it is `{0, 1}`-valued and every
row sum and column sum equals `1`. -/
def IsBalancedAssignmentMatrix (A : Matrix ι ι ℝ) : Prop :=
  A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

lemma isBalancedAssignmentMatrix_def (A : Matrix ι ι ℝ) :
    IsBalancedAssignmentMatrix A ↔
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) :=
  Iff.rfl

@[simp, grind =]
lemma isBalancedAssignmentMatrix_iff {A : Matrix ι ι ℝ} :
    IsBalancedAssignmentMatrix A ↔
      A.IsZeroOneValued ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1) :=
  Iff.rfl

private lemma sum_eq_one_iff_existsUnique_eq_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    ∑ x, f x = 1 ↔ ∃! x, f x = 1 := by
  classical
  refine ⟨fun hsum ↦ ?_, fun ⟨x₀, hx₀, huniq⟩ ↦ ?_⟩
  · have hex : ∃ x, f x = 1 := by
      by_contra hno
      push Not at hno
      have hzero : ∀ x, f x = 0 := fun x ↦ (hf x).resolve_right (hno x)
      simp [hzero] at hsum
    obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
    by_contra hne
    have hnonneg : ∀ x ∈ Finset.univ.erase x₀, 0 ≤ f x := by
      intro x _
      rcases hf x with h0 | h1 <;> linarith
    have herase : ∑ x ∈ Finset.univ.erase x₀, f x = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₀)
      linarith
    have hy0 : f y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp herase y
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
    linarith
  · rw [Finset.sum_eq_single x₀]
    · exact hx₀
    · intro y _ hyne
      exact (hf y).resolve_right fun hy1 ↦ hyne (huniq y hy1)
    · exact fun hmem ↦ absurd (Finset.mem_univ x₀) hmem

/-- A square real matrix is a balanced assignment matrix if and only if it belongs to the set of
permutation matrices `{σ.permMatrix ℝ | σ : Equiv.Perm ι}`. -/
theorem isBalancedAssignmentMatrix_iff_mem_permMatrix [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsBalancedAssignmentMatrix A ↔ A ∈ {σ.permMatrix ℝ | σ : Equiv.Perm ι} := by
  rw [isBalancedAssignmentMatrix_iff, Set.mem_ofPred_eq]
  have hperm : (∃ σ : Equiv.Perm ι, σ.permMatrix ℝ = A) ↔ A.IsPermutationMatrix := by
    simp only [isPermutationMatrix_def, eq_comm]
  rw [hperm, isPermutationMatrix_iff_isZeroOneValued_and_existsUnique]
  refine and_congr_right fun h01 ↦ ?_
  have h01' := isZeroOneValued_iff.mp h01
  exact and_congr
    (forall_congr' fun i ↦ sum_eq_one_iff_existsUnique_eq_one (h01' i))
    (forall_congr' fun j ↦ sum_eq_one_iff_existsUnique_eq_one (fun i ↦ h01' i j))

end Square

end OptimalTransport

/-! ### 2. Row, column, and grand sums -/

section Sums

section RowSum
variable {μ ν : Type*} [Fintype ν]

/-- Row-sum vector $RA(i) = \sum_j A(i, j)$ of a real matrix `A`. -/
def rowSumVec (A : Matrix μ ν ℝ) : μ → ℝ :=
  fun i ↦ ∑ j, A i j

lemma rowSumVec_def (A : Matrix μ ν ℝ) :
    rowSumVec A = fun i ↦ ∑ j, A i j :=
  rfl

@[simp, grind =]
lemma rowSumVec_apply (A : Matrix μ ν ℝ) (i : μ) :
    rowSumVec A i = ∑ j, A i j :=
  rfl

@[simp]
lemma rowSumVec_zero : rowSumVec (0 : Matrix μ ν ℝ) = 0 := by
  ext i
  simp

@[simp]
lemma rowSumVec_add (A B : Matrix μ ν ℝ) :
    rowSumVec (A + B) = rowSumVec A + rowSumVec B := by
  ext i
  simp [Finset.sum_add_distrib]

@[simp]
lemma rowSumVec_sub (A B : Matrix μ ν ℝ) :
    rowSumVec (A - B) = rowSumVec A - rowSumVec B := by
  ext i
  simp [Finset.sum_sub_distrib]

@[simp]
lemma rowSumVec_neg (A : Matrix μ ν ℝ) :
    rowSumVec (-A) = -rowSumVec A := by
  ext i
  simp

@[simp]
lemma rowSumVec_smul (c : ℝ) (A : Matrix μ ν ℝ) :
    rowSumVec (c • A) = c • rowSumVec A := by
  ext i
  simp [Finset.mul_sum]

/-- Evaluating the `i`-th row sum is continuous on `Matrix μ ν ℝ`. -/
@[continuity]
theorem continuous_rowSumVec_apply (i : μ) :
    Continuous (fun A : Matrix μ ν ℝ ↦ rowSumVec A i) :=
  continuous_finsetSum Finset.univ fun j _ ↦ continuous_id.matrix_elem i j

end RowSum

section ColSum
variable {μ ν : Type*} [Fintype μ]

/-- Column-sum vector $CA(j) = \sum_i A(i, j)$ of a real matrix `A`. -/
def colSumVec (A : Matrix μ ν ℝ) : ν → ℝ :=
  fun j ↦ ∑ i, A i j

lemma colSumVec_def (A : Matrix μ ν ℝ) :
    colSumVec A = fun j ↦ ∑ i, A i j :=
  rfl

@[simp, grind =]
lemma colSumVec_apply (A : Matrix μ ν ℝ) (j : ν) :
    colSumVec A j = ∑ i, A i j :=
  rfl

@[simp]
lemma colSumVec_zero : colSumVec (0 : Matrix μ ν ℝ) = 0 := by
  ext j
  simp

@[simp]
lemma colSumVec_add (A B : Matrix μ ν ℝ) :
    colSumVec (A + B) = colSumVec A + colSumVec B := by
  ext j
  simp [Finset.sum_add_distrib]

@[simp]
lemma colSumVec_sub (A B : Matrix μ ν ℝ) :
    colSumVec (A - B) = colSumVec A - colSumVec B := by
  ext j
  simp [Finset.sum_sub_distrib]

@[simp]
lemma colSumVec_neg (A : Matrix μ ν ℝ) :
    colSumVec (-A) = -colSumVec A := by
  ext j
  simp

@[simp]
lemma colSumVec_smul (c : ℝ) (A : Matrix μ ν ℝ) :
    colSumVec (c • A) = c • colSumVec A := by
  ext j
  simp [Finset.mul_sum]

/-- Evaluating the `j`-th column sum is continuous on `Matrix μ ν ℝ`. -/
@[continuity]
theorem continuous_colSumVec_apply (j : ν) :
    Continuous (fun A : Matrix μ ν ℝ ↦ colSumVec A j) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_id.matrix_elem i j

/-- The row-sum vector of the transpose `Aᵀ` equals the column-sum vector of `A`. -/
@[simp]
theorem rowSumVec_transpose (A : Matrix μ ν ℝ) :
    rowSumVec Aᵀ = colSumVec A :=
  rfl

end ColSum

/-- The column-sum vector of the transpose `Aᵀ` equals the row-sum vector of `A`. -/
@[simp]
theorem colSumVec_transpose {μ ν : Type*} [Fintype ν] (A : Matrix μ ν ℝ) :
    colSumVec Aᵀ = rowSumVec A :=
  rfl

section EntrySum
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- Grand sum $\sigma(A) = \sum_i \sum_j A(i, j)$ of all entries of a real matrix `A`. -/
def entrySum (A : Matrix μ ν ℝ) : ℝ :=
  ∑ i, ∑ j, A i j

lemma entrySum_def (A : Matrix μ ν ℝ) :
    entrySum A = ∑ i, ∑ j, A i j :=
  rfl

@[simp]
lemma entrySum_zero : entrySum (0 : Matrix μ ν ℝ) = 0 := by
  simp [entrySum_def]

@[simp]
lemma entrySum_add (A B : Matrix μ ν ℝ) :
    entrySum (A + B) = entrySum A + entrySum B := by
  simp [entrySum_def, Finset.sum_add_distrib]

@[simp]
lemma entrySum_sub (A B : Matrix μ ν ℝ) :
    entrySum (A - B) = entrySum A - entrySum B := by
  simp [entrySum_def, Finset.sum_sub_distrib]

@[simp]
lemma entrySum_neg (A : Matrix μ ν ℝ) :
    entrySum (-A) = -entrySum A := by
  simp [entrySum_def]

@[simp]
lemma entrySum_smul (c : ℝ) (A : Matrix μ ν ℝ) :
    entrySum (c • A) = c * entrySum A := by
  simp [entrySum_def, Finset.mul_sum]

/-- Summing all coordinates of `rowSumVec A` yields `entrySum A`. -/
theorem sum_rowSumVec_eq_entrySum (A : Matrix μ ν ℝ) :
    ∑ i, rowSumVec A i = entrySum A :=
  rfl

/-- Summing all coordinates of `colSumVec A` yields `entrySum A`. -/
theorem sum_colSumVec_eq_entrySum (A : Matrix μ ν ℝ) :
    ∑ j, colSumVec A j = entrySum A :=
  Finset.sum_comm

/-- Transposing a matrix preserves its grand entry sum. -/
@[simp]
theorem entrySum_transpose (A : Matrix μ ν ℝ) :
    entrySum Aᵀ = entrySum A :=
  Finset.sum_comm

/-- The grand entry sum functional `entrySum` is continuous on `Matrix μ ν ℝ`. -/
@[continuity]
theorem continuous_entrySum :
    Continuous (entrySum (μ := μ) (ν := ν)) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_rowSumVec_apply i

end EntrySum

end Sums

/-! ### 3. General and exact transportation polytopes and `{0, 1}` subsets -/

section Polytopes

private lemma isZeroOneValued_transpose_iff {μ ν R : Type*} [Zero R] [One R] {A : Matrix μ ν R} :
    Aᵀ.IsZeroOneValued ↔ A.IsZeroOneValued := by
  rw [isZeroOneValued_iff, isZeroOneValued_iff]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- General interval-bounded transportation polytope $\mathcal{U}(R_{\min}^{\max}, C_{\min}^{\max})$
of `[0, 1]`-valued real matrices whose row sums lie in `[rMin i, rMax i]` and whose column sums
lie in `[cMin j, cMax j]`. -/
def transportationPolytope (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) : Set (Matrix μ ν ℝ) :=
  {A | (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) ∧
    (∀ i, (rMin i : ℝ) ≤ rowSumVec A i ∧ rowSumVec A i ≤ (rMax i : ℝ)) ∧
    (∀ j, (cMin j : ℝ) ≤ colSumVec A j ∧ colSumVec A j ≤ (cMax j : ℝ))}

lemma transportationPolytope_def (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    transportationPolytope rMin rMax cMin cMax =
      {A | (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) ∧
        (∀ i, (rMin i : ℝ) ≤ rowSumVec A i ∧ rowSumVec A i ≤ (rMax i : ℝ)) ∧
        (∀ j, (cMin j : ℝ) ≤ colSumVec A j ∧ colSumVec A j ≤ (cMax j : ℝ))} :=
  rfl

@[simp, grind =]
lemma mem_transportationPolytope_iff {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    A ∈ transportationPolytope rMin rMax cMin cMax ↔
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) ∧
        (∀ i, (rMin i : ℝ) ≤ rowSumVec A i ∧ rowSumVec A i ≤ (rMax i : ℝ)) ∧
        (∀ j, (cMin j : ℝ) ≤ colSumVec A j ∧ colSumVec A j ≤ (cMax j : ℝ)) :=
  Iff.rfl

/-- Fixed-sum transportation polytope $\mathcal{U}^k(R_{\min}^{\max}, C_{\min}^{\max})$ consisting
of matrices in `transportationPolytope rMin rMax cMin cMax` with grand entry sum `k`. -/
def transportationPolytopeFixedSum (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    Set (Matrix μ ν ℝ) :=
  {A ∈ transportationPolytope rMin rMax cMin cMax | entrySum A = (k : ℝ)}

lemma transportationPolytopeFixedSum_def (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    transportationPolytopeFixedSum k rMin rMax cMin cMax =
      {A ∈ transportationPolytope rMin rMax cMin cMax | entrySum A = (k : ℝ)} :=
  rfl

@[simp, grind =]
lemma mem_transportationPolytopeFixedSum_iff {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax ↔
      A ∈ transportationPolytope rMin rMax cMin cMax ∧ entrySum A = (k : ℝ) :=
  Iff.rfl

/-- Set $\mathcal{P}(R_{\min}^{\max}, C_{\min}^{\max})$ of `{0, 1}`-valued matrices in
`transportationPolytope rMin rMax cMin cMax`. -/
def binaryTransportationMatrices (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) : Set (Matrix μ ν ℝ) :=
  {A ∈ transportationPolytope rMin rMax cMin cMax | A.IsZeroOneValued}

lemma binaryTransportationMatrices_def (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    binaryTransportationMatrices rMin rMax cMin cMax =
      {A ∈ transportationPolytope rMin rMax cMin cMax | A.IsZeroOneValued} :=
  rfl

@[simp, grind =]
lemma mem_binaryTransportationMatrices_iff {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    A ∈ binaryTransportationMatrices rMin rMax cMin cMax ↔
      A ∈ transportationPolytope rMin rMax cMin cMax ∧ A.IsZeroOneValued :=
  Iff.rfl

/-- Set $\mathcal{P}^k(R_{\min}^{\max}, C_{\min}^{\max})$ of `{0, 1}`-valued matrices in
`transportationPolytopeFixedSum k rMin rMax cMin cMax`. -/
def binaryTransportationMatricesFixedSum (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    Set (Matrix μ ν ℝ) :=
  {A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax | A.IsZeroOneValued}

lemma binaryTransportationMatricesFixedSum_def (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    binaryTransportationMatricesFixedSum k rMin rMax cMin cMax =
      {A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax | A.IsZeroOneValued} :=
  rfl

@[simp, grind =]
lemma mem_binaryTransportationMatricesFixedSum_iff {k : ℤ} {rMin rMax : μ → ℤ}
    {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ} :
    A ∈ binaryTransportationMatricesFixedSum k rMin rMax cMin cMax ↔
      A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax ∧ A.IsZeroOneValued :=
  Iff.rfl

/-- Exact-marginals `[0, 1]`-bounded transportation polytope $\mathcal{U}(R, C)$ where row sums
equal `R` and column sums equal `C`. -/
def exactTransportationPolytope (R : μ → ℤ) (C : ν → ℤ) : Set (Matrix μ ν ℝ) :=
  transportationPolytope R R C C

lemma exactTransportationPolytope_def (R : μ → ℤ) (C : ν → ℤ) :
    exactTransportationPolytope R C = transportationPolytope R R C C :=
  rfl

@[simp, grind =]
lemma mem_exactTransportationPolytope_iff {R : μ → ℤ} {C : ν → ℤ} {A : Matrix μ ν ℝ} :
    A ∈ exactTransportationPolytope R C ↔
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) ∧
        (∀ i, rowSumVec A i = (R i : ℝ)) ∧
        (∀ j, colSumVec A j = (C j : ℝ)) := by
  simp only [exactTransportationPolytope_def, mem_transportationPolytope_iff]
  refine and_congr_right fun _ ↦ and_congr
    (forall_congr' fun i ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩)
    (forall_congr' fun j ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩)

/-- Fixed-sum exact transportation polytope $\mathcal{U}^k(R, C)$. -/
def exactTransportationPolytopeFixedSum (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) : Set (Matrix μ ν ℝ) :=
  transportationPolytopeFixedSum k R R C C

lemma exactTransportationPolytopeFixedSum_def (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    exactTransportationPolytopeFixedSum k R C = transportationPolytopeFixedSum k R R C C :=
  rfl

@[simp, grind =]
lemma mem_exactTransportationPolytopeFixedSum_iff {k : ℤ} {R : μ → ℤ} {C : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    A ∈ exactTransportationPolytopeFixedSum k R C ↔
      A ∈ exactTransportationPolytope R C ∧ entrySum A = (k : ℝ) :=
  Iff.rfl

/-- Set $\mathcal{P}(R, C)$ of `{0, 1}`-valued matrices in `exactTransportationPolytope R C`. -/
def binaryExactTransportationMatrices (R : μ → ℤ) (C : ν → ℤ) : Set (Matrix μ ν ℝ) :=
  binaryTransportationMatrices R R C C

lemma binaryExactTransportationMatrices_def (R : μ → ℤ) (C : ν → ℤ) :
    binaryExactTransportationMatrices R C = binaryTransportationMatrices R R C C :=
  rfl

@[simp, grind =]
lemma mem_binaryExactTransportationMatrices_iff {R : μ → ℤ} {C : ν → ℤ} {A : Matrix μ ν ℝ} :
    A ∈ binaryExactTransportationMatrices R C ↔
      A ∈ exactTransportationPolytope R C ∧ A.IsZeroOneValued :=
  Iff.rfl

/-- Set $\mathcal{P}^k(R, C)$ of `{0, 1}`-valued matrices in
`exactTransportationPolytopeFixedSum k R C`. -/
def binaryExactTransportationMatricesFixedSum (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    Set (Matrix μ ν ℝ) :=
  binaryTransportationMatricesFixedSum k R R C C

lemma binaryExactTransportationMatricesFixedSum_def (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    binaryExactTransportationMatricesFixedSum k R C =
      binaryTransportationMatricesFixedSum k R R C C :=
  rfl

@[simp, grind =]
lemma mem_binaryExactTransportationMatricesFixedSum_iff {k : ℤ} {R : μ → ℤ} {C : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    A ∈ binaryExactTransportationMatricesFixedSum k R C ↔
      A ∈ exactTransportationPolytopeFixedSum k R C ∧ A.IsZeroOneValued :=
  Iff.rfl

/-- Every matrix in `transportationPolytopeFixedSum k rMin rMax cMin cMax` lies in
`transportationPolytope rMin rMax cMin cMax`. -/
theorem transportationPolytopeFixedSum_subset_transportationPolytope
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    transportationPolytopeFixedSum k rMin rMax cMin cMax ⊆
      transportationPolytope rMin rMax cMin cMax :=
  fun _ hA ↦ hA.1

/-- Every `{0, 1}` transportation matrix lies in the corresponding transportation polytope. -/
theorem binaryTransportationMatrices_subset_transportationPolytope
    (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    binaryTransportationMatrices rMin rMax cMin cMax ⊆
      transportationPolytope rMin rMax cMin cMax :=
  fun _ hA ↦ hA.1

/-- Every fixed-sum `{0, 1}` transportation matrix lies in the fixed-sum transportation
polytope. -/
theorem binaryTransportationMatricesFixedSum_subset_transportationPolytopeFixedSum
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    binaryTransportationMatricesFixedSum k rMin rMax cMin cMax ⊆
      transportationPolytopeFixedSum k rMin rMax cMin cMax :=
  fun _ hA ↦ hA.1

/-- Every fixed-sum `{0, 1}` transportation matrix lies in `binaryTransportationMatrices`. -/
theorem binaryTransportationMatricesFixedSum_subset_binaryTransportationMatrices
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    binaryTransportationMatricesFixedSum k rMin rMax cMin cMax ⊆
      binaryTransportationMatrices rMin rMax cMin cMax :=
  fun _ hA ↦ ⟨hA.1.1, hA.2⟩

/-- Every matrix in `exactTransportationPolytopeFixedSum k R C` lies in
`exactTransportationPolytope R C`. -/
theorem exactTransportationPolytopeFixedSum_subset_exactTransportationPolytope
    (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    exactTransportationPolytopeFixedSum k R C ⊆ exactTransportationPolytope R C :=
  fun _ hA ↦ hA.1

/-- Every matrix in `binaryExactTransportationMatrices R C` lies in
`exactTransportationPolytope R C`. -/
theorem binaryExactTransportationMatrices_subset_exactTransportationPolytope
    (R : μ → ℤ) (C : ν → ℤ) :
    binaryExactTransportationMatrices R C ⊆ exactTransportationPolytope R C :=
  fun _ hA ↦ hA.1

/-- Every matrix in `binaryExactTransportationMatricesFixedSum k R C` lies in
`exactTransportationPolytopeFixedSum k R C`. -/
theorem binaryExactTransportationMatricesFixedSum_subset_fixedSum
    (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    binaryExactTransportationMatricesFixedSum k R C ⊆
      exactTransportationPolytopeFixedSum k R C :=
  fun _ hA ↦ hA.1

/-- Every matrix in `binaryExactTransportationMatricesFixedSum k R C` lies in
`binaryExactTransportationMatrices R C`. -/
theorem binaryExactTransportationMatricesFixedSum_subset_binaryExact
    (k : ℤ) (R : μ → ℤ) (C : ν → ℤ) :
    binaryExactTransportationMatricesFixedSum k R C ⊆ binaryExactTransportationMatrices R C :=
  fun _ hA ↦ ⟨hA.1.1, hA.2⟩

/-- Transposition swaps row and column bounds in `transportationPolytope`. -/
theorem transpose_mem_transportationPolytope_iff {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    Aᵀ ∈ transportationPolytope cMin cMax rMin rMax ↔
      A ∈ transportationPolytope rMin rMax cMin cMax := by
  simp only [mem_transportationPolytope_iff, transpose_apply, rowSumVec_apply, colSumVec_apply]
  exact ⟨fun ⟨h01, hC, hR⟩ ↦ ⟨fun i j ↦ h01 j i, hR, hC⟩,
    fun ⟨h01, hR, hC⟩ ↦ ⟨fun j i ↦ h01 i j, hC, hR⟩⟩

/-- Transposition swaps row and column bounds in `transportationPolytopeFixedSum`. -/
theorem transpose_mem_transportationPolytopeFixedSum_iff {k : ℤ} {rMin rMax : μ → ℤ}
    {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ} :
    Aᵀ ∈ transportationPolytopeFixedSum k cMin cMax rMin rMax ↔
      A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax := by
  rw [mem_transportationPolytopeFixedSum_iff, mem_transportationPolytopeFixedSum_iff,
    transpose_mem_transportationPolytope_iff, entrySum_transpose]

/-- Transposition swaps row and column bounds in `binaryTransportationMatrices`. -/
theorem transpose_mem_binaryTransportationMatrices_iff {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    Aᵀ ∈ binaryTransportationMatrices cMin cMax rMin rMax ↔
      A ∈ binaryTransportationMatrices rMin rMax cMin cMax := by
  rw [mem_binaryTransportationMatrices_iff, mem_binaryTransportationMatrices_iff,
    transpose_mem_transportationPolytope_iff, isZeroOneValued_transpose_iff]

/-- Transposition swaps row and column bounds in `binaryTransportationMatricesFixedSum`. -/
theorem transpose_mem_binaryTransportationMatricesFixedSum_iff {k : ℤ} {rMin rMax : μ → ℤ}
    {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ} :
    Aᵀ ∈ binaryTransportationMatricesFixedSum k cMin cMax rMin rMax ↔
      A ∈ binaryTransportationMatricesFixedSum k rMin rMax cMin cMax := by
  rw [mem_binaryTransportationMatricesFixedSum_iff, mem_binaryTransportationMatricesFixedSum_iff,
    transpose_mem_transportationPolytopeFixedSum_iff, isZeroOneValued_transpose_iff]

/-- Transposition swaps row and column marginals in `exactTransportationPolytope`. -/
theorem transpose_mem_exactTransportationPolytope_iff {R : μ → ℤ} {C : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    Aᵀ ∈ exactTransportationPolytope C R ↔ A ∈ exactTransportationPolytope R C :=
  transpose_mem_transportationPolytope_iff

/-- Transposition swaps row and column marginals in `exactTransportationPolytopeFixedSum`. -/
theorem transpose_mem_exactTransportationPolytopeFixedSum_iff {k : ℤ} {R : μ → ℤ} {C : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    Aᵀ ∈ exactTransportationPolytopeFixedSum k C R ↔
      A ∈ exactTransportationPolytopeFixedSum k R C :=
  transpose_mem_transportationPolytopeFixedSum_iff

/-- Transposition swaps row and column marginals in `binaryExactTransportationMatrices`. -/
theorem transpose_mem_binaryExactTransportationMatrices_iff {R : μ → ℤ} {C : ν → ℤ}
    {A : Matrix μ ν ℝ} :
    Aᵀ ∈ binaryExactTransportationMatrices C R ↔ A ∈ binaryExactTransportationMatrices R C :=
  transpose_mem_binaryTransportationMatrices_iff

/-- Transposition swaps row and column marginals in
`binaryExactTransportationMatricesFixedSum`. -/
theorem transpose_mem_binaryExactTransportationMatricesFixedSum_iff {k : ℤ} {R : μ → ℤ}
    {C : ν → ℤ} {A : Matrix μ ν ℝ} :
    Aᵀ ∈ binaryExactTransportationMatricesFixedSum k C R ↔
      A ∈ binaryExactTransportationMatricesFixedSum k R C :=
  transpose_mem_binaryTransportationMatricesFixedSum_iff

/-- Membership in `transportationPolytopeFixedSum k rMin rMax cMin cMax` forces `k` to lie between
the total minimum row sum `∑ i, rMin i` and total maximum row sum `∑ i, rMax i`. -/
theorem sum_rMin_le_and_le_sum_rMax_of_mem_transportationPolytopeFixedSum
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax) :
    ∑ i, rMin i ≤ k ∧ k ≤ ∑ i, rMax i := by
  obtain ⟨⟨_, hR, _⟩, hsum⟩ := hA
  have hlo : ((∑ i, rMin i : ℤ) : ℝ) ≤ (k : ℝ) := by
    rw [Int.cast_sum, ← hsum, ← sum_rowSumVec_eq_entrySum]
    exact Finset.sum_le_sum fun i _ ↦ (hR i).1
  have hhi : (k : ℝ) ≤ ((∑ i, rMax i : ℤ) : ℝ) := by
    rw [Int.cast_sum, ← hsum, ← sum_rowSumVec_eq_entrySum]
    exact Finset.sum_le_sum fun i _ ↦ (hR i).2
  exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩

/-- Membership in `transportationPolytopeFixedSum k rMin rMax cMin cMax` forces `k` to lie between
the total minimum column sum `∑ j, cMin j` and total maximum column sum `∑ j, cMax j`. -/
theorem sum_cMin_le_and_le_sum_cMax_of_mem_transportationPolytopeFixedSum
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax) :
    ∑ j, cMin j ≤ k ∧ k ≤ ∑ j, cMax j :=
  sum_rMin_le_and_le_sum_rMax_of_mem_transportationPolytopeFixedSum
    (transpose_mem_transportationPolytopeFixedSum_iff.mpr hA)

/-- Membership in `transportationPolytopeFixedSum k rMin rMax cMin cMax` forces `0 ≤ k`. -/
theorem nonneg_of_mem_transportationPolytopeFixedSum
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytopeFixedSum k rMin rMax cMin cMax) :
    0 ≤ k := by
  obtain ⟨⟨h01, _, _⟩, hsum⟩ := hA
  have h0 : (0 : ℝ) ≤ (k : ℝ) := by
    rw [← hsum, entrySum_def]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (h01 i j).1
  exact Int.cast_nonneg_iff.mp h0

end Polytopes

/-! ### 4. Fractional and mutable predicates -/

section FractionalAndMutable

section Fractional
variable {μ ν : Type*}

/-- Entry `(i, j)` of a real matrix `A` is fractional if `0 < A i j` and `A i j < 1`. -/
def IsFractionalEntry (A : Matrix μ ν ℝ) (i : μ) (j : ν) : Prop :=
  0 < A i j ∧ A i j < 1

lemma isFractionalEntry_def (A : Matrix μ ν ℝ) (i : μ) (j : ν) :
    IsFractionalEntry A i j ↔ 0 < A i j ∧ A i j < 1 :=
  Iff.rfl

@[simp, grind =]
lemma isFractionalEntry_iff {A : Matrix μ ν ℝ} {i : μ} {j : ν} :
    IsFractionalEntry A i j ↔ 0 < A i j ∧ A i j < 1 :=
  Iff.rfl

/-- Row `i` of a real matrix `A` is fractional if it contains at least one fractional entry. -/
def IsFractionalRow (A : Matrix μ ν ℝ) (i : μ) : Prop :=
  ∃ j, IsFractionalEntry A i j

lemma isFractionalRow_def (A : Matrix μ ν ℝ) (i : μ) :
    IsFractionalRow A i ↔ ∃ j, IsFractionalEntry A i j :=
  Iff.rfl

@[simp, grind =]
lemma isFractionalRow_iff {A : Matrix μ ν ℝ} {i : μ} :
    IsFractionalRow A i ↔ ∃ j, IsFractionalEntry A i j :=
  Iff.rfl

/-- Column `j` of a real matrix `A` is fractional if it contains at least one fractional entry. -/
def IsFractionalCol (A : Matrix μ ν ℝ) (j : ν) : Prop :=
  ∃ i, IsFractionalEntry A i j

lemma isFractionalCol_def (A : Matrix μ ν ℝ) (j : ν) :
    IsFractionalCol A j ↔ ∃ i, IsFractionalEntry A i j :=
  Iff.rfl

@[simp, grind =]
lemma isFractionalCol_iff {A : Matrix μ ν ℝ} {j : ν} :
    IsFractionalCol A j ↔ ∃ i, IsFractionalEntry A i j :=
  Iff.rfl

/-- For an entry bounded in `[0, 1]`, being fractional is equivalent to being neither `0` nor
`1`. -/
theorem isFractionalEntry_iff_ne_zero_and_ne_one {A : Matrix μ ν ℝ} {i : μ} {j : ν}
    (hA : 0 ≤ A i j ∧ A i j ≤ 1) :
    IsFractionalEntry A i j ↔ A i j ≠ 0 ∧ A i j ≠ 1 := by
  rw [isFractionalEntry_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.ne', h1.ne⟩,
    fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne hA.1 h0.symm, lt_of_le_of_ne hA.2 h1⟩⟩

/-- A `[0, 1]`-bounded real matrix fails to be `{0, 1}`-valued if and only if it possesses at
least one fractional entry. -/
theorem not_isZeroOneValued_iff_exists_isFractionalEntry {A : Matrix μ ν ℝ}
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) :
    ¬ A.IsZeroOneValued ↔ ∃ i j, IsFractionalEntry A i j := by
  rw [isZeroOneValued_iff]
  push Not
  exact exists_congr fun i ↦ exists_congr fun j ↦
    (isFractionalEntry_iff_ne_zero_and_ne_one (hA i j)).symm

end Fractional

section MutableRow
variable {μ ν : Type*} [Fintype ν]

/-- Row `i` of `A` is mutable with respect to integer bounds `rMin`, `rMax` if its row sum lies
strictly between `rMin i` and `rMax i`. -/
def IsMutableRow (rMin rMax : μ → ℤ) (A : Matrix μ ν ℝ) (i : μ) : Prop :=
  (rMin i : ℝ) < rowSumVec A i ∧ rowSumVec A i < (rMax i : ℝ)

lemma isMutableRow_def (rMin rMax : μ → ℤ) (A : Matrix μ ν ℝ) (i : μ) :
    IsMutableRow rMin rMax A i ↔ (rMin i : ℝ) < rowSumVec A i ∧ rowSumVec A i < (rMax i : ℝ) :=
  Iff.rfl

@[simp, grind =]
lemma isMutableRow_iff {rMin rMax : μ → ℤ} {A : Matrix μ ν ℝ} {i : μ} :
    IsMutableRow rMin rMax A i ↔ (rMin i : ℝ) < rowSumVec A i ∧ rowSumVec A i < (rMax i : ℝ) :=
  Iff.rfl

end MutableRow

section MutableCol
variable {μ ν : Type*} [Fintype μ]

/-- Column `j` of `A` is mutable with respect to integer bounds `cMin`, `cMax` if its column sum
lies strictly between `cMin j` and `cMax j`. -/
def IsMutableCol (cMin cMax : ν → ℤ) (A : Matrix μ ν ℝ) (j : ν) : Prop :=
  (cMin j : ℝ) < colSumVec A j ∧ colSumVec A j < (cMax j : ℝ)

lemma isMutableCol_def (cMin cMax : ν → ℤ) (A : Matrix μ ν ℝ) (j : ν) :
    IsMutableCol cMin cMax A j ↔ (cMin j : ℝ) < colSumVec A j ∧ colSumVec A j < (cMax j : ℝ) :=
  Iff.rfl

@[simp, grind =]
lemma isMutableCol_iff {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ} {j : ν} :
    IsMutableCol cMin cMax A j ↔ (cMin j : ℝ) < colSumVec A j ∧ colSumVec A j < (cMax j : ℝ) :=
  Iff.rfl

end MutableCol

end FractionalAndMutable

/-! ### 5. Convexity, compactness, finiteness, `{0, 1}`-extremality, and Krein–Milman hull -/

section ConvexityAndExtremality

section FiniteZeroOne
variable {μ ν : Type*} [Finite μ] [Finite ν]

/-- On finite row and column index types, the set of `{0, 1}`-valued real matrices is finite. -/
theorem finite_setOf_isZeroOneValued : {A : Matrix μ ν ℝ | A.IsZeroOneValued}.Finite := by
  classical
  let f : (μ → ν → Bool) → Matrix μ ν ℝ := fun b ↦ Matrix.of fun i j ↦ if b i j then 1 else 0
  refine (Set.finite_range f).subset fun A hA ↦ ?_
  refine ⟨fun i j ↦ decide (A i j = 1), ?_⟩
  ext i j
  change (if decide (A i j = 1) = true then (1 : ℝ) else 0) = A i j
  by_cases h1 : A i j = 1
  · simp [h1]
  · have h0 : A i j = 0 := (isZeroOneValued_iff.mp hA i j).resolve_right h1
    simp [h0]

end FiniteZeroOne

section PolytopeProperties
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- The general transportation polytope `transportationPolytope rMin rMax cMin cMax` is convex. -/
theorem convex_transportationPolytope (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    Convex ℝ (transportationPolytope rMin rMax cMin cMax) := by
  intro A hA B hB a b ha hb hab
  rw [mem_transportationPolytope_iff] at hA hB ⊢
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Set.mem_Icc] using
      convex_Icc (0 : ℝ) 1 (hA.1 i j) (hB.1 i j) ha hb hab
  · simpa only [rowSumVec_add, rowSumVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Set.mem_Icc] using convex_Icc (rMin i : ℝ) (rMax i : ℝ) (hA.2.1 i) (hB.2.1 i) ha hb hab
  · simpa only [colSumVec_add, colSumVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Set.mem_Icc] using convex_Icc (cMin j : ℝ) (cMax j : ℝ) (hA.2.2 j) (hB.2.2 j) ha hb hab

/-- The general transportation polytope `transportationPolytope rMin rMax cMin cMax` is compact. -/
theorem isCompact_transportationPolytope (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    IsCompact (transportationPolytope rMin rMax cMin cMax) := by
  have hcube : IsCompact ((Set.Icc (0 : ℝ) 1).matrix : Set (Matrix μ ν ℝ)) := isCompact_Icc.matrix
  have hclosed : IsClosed (transportationPolytope rMin rMax cMin cMax) := by
    have hEq : transportationPolytope rMin rMax cMin cMax =
        ((Set.Icc (0 : ℝ) 1).matrix) ∩
          ((⋂ i, (fun A : Matrix μ ν ℝ ↦ rowSumVec A i) ⁻¹' Set.Icc (rMin i : ℝ) (rMax i : ℝ)) ∩
            (⋂ j, (fun A : Matrix μ ν ℝ ↦ colSumVec A j) ⁻¹'
              Set.Icc (cMin j : ℝ) (cMax j : ℝ))) := by
      ext A
      simp [Set.mem_matrix, Set.mem_Icc]
    rw [hEq]
    exact hcube.isClosed.inter
      ((isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_rowSumVec_apply i)).inter
        (isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_colSumVec_apply j)))
  exact hcube.of_isClosed_subset hclosed fun A hA i j ↦ hA.1 i j

/-- The set `binaryTransportationMatrices rMin rMax cMin cMax` of `{0, 1}` transportation matrices
is finite. -/
theorem finite_binaryTransportationMatrices (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    (binaryTransportationMatrices rMin rMax cMin cMax).Finite :=
  finite_setOf_isZeroOneValued.subset fun _ hA ↦ hA.2

/-- Every `{0, 1}` matrix in `binaryTransportationMatrices rMin rMax cMin cMax` is an extreme
point of `transportationPolytope rMin rMax cMin cMax`. -/
theorem mem_extremePoints_transportationPolytope_of_mem_binary
    {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ binaryTransportationMatrices rMin rMax cMin cMax) :
    A ∈ (transportationPolytope rMin rMax cMin cMax).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hA.1, fun E hE F hF hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  ext i j
  have hij : a * E i j + b * F i j = A i j := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix μ ν ℝ ↦ M i j) hcomb
  have hEij := hE.1 i j
  have hFij := hF.1 i j
  rcases isZeroOneValued_iff.mp hA.2 i j with h0 | h1
  · rw [h0] at hij ⊢
    nlinarith
  · rw [h1] at hij ⊢
    nlinarith

/-- The fixed-sum transportation polytope `transportationPolytopeFixedSum k rMin rMax cMin cMax`
is convex. -/
theorem convex_transportationPolytopeFixedSum
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    Convex ℝ (transportationPolytopeFixedSum k rMin rMax cMin cMax) := by
  intro A hA B hB a b ha hb hab
  refine ⟨convex_transportationPolytope rMin rMax cMin cMax hA.1 hB.1 ha hb hab, ?_⟩
  rw [entrySum_add, entrySum_smul, entrySum_smul, hA.2, hB.2, ← add_mul, hab, one_mul]

/-- The fixed-sum transportation polytope `transportationPolytopeFixedSum k rMin rMax cMin cMax`
is compact. -/
theorem isCompact_transportationPolytopeFixedSum
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    IsCompact (transportationPolytopeFixedSum k rMin rMax cMin cMax) :=
  (isCompact_transportationPolytope rMin rMax cMin cMax).inter_right
    (isClosed_eq continuous_entrySum continuous_const)

/-- The set `binaryTransportationMatricesFixedSum k rMin rMax cMin cMax` of `{0, 1}` fixed-sum
transportation matrices is finite. -/
theorem finite_binaryTransportationMatricesFixedSum
    (k : ℤ) (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    (binaryTransportationMatricesFixedSum k rMin rMax cMin cMax).Finite :=
  (finite_binaryTransportationMatrices rMin rMax cMin cMax).subset
    (binaryTransportationMatricesFixedSum_subset_binaryTransportationMatrices k rMin rMax cMin cMax)

/-- Every `{0, 1}` matrix in `binaryTransportationMatricesFixedSum k rMin rMax cMin cMax` is an
extreme point of `transportationPolytopeFixedSum k rMin rMax cMin cMax`. -/
theorem mem_extremePoints_transportationPolytopeFixedSum_of_mem_binary
    {k : ℤ} {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hA : A ∈ binaryTransportationMatricesFixedSum k rMin rMax cMin cMax) :
    A ∈ (transportationPolytopeFixedSum k rMin rMax cMin cMax).extremePoints ℝ :=
  inter_extremePoints_subset_extremePoints_of_subset
    (transportationPolytopeFixedSum_subset_transportationPolytope k rMin rMax cMin cMax)
    ⟨hA.1, mem_extremePoints_transportationPolytope_of_mem_binary ⟨hA.1.1, hA.2⟩⟩

end PolytopeProperties

/-- Any compact convex set `K` of real matrices whose extreme points form a finite set `P` equals
the convex hull `convexHull ℝ P`. -/
theorem eq_convexHull_of_isCompact_convex_extremePoints_eq {μ ν : Type*}
    {K P : Set (Matrix μ ν ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hP_fin : P.Finite) (hExt : K.extremePoints ℝ = P) :
    K = convexHull ℝ P := by
  have hLC : LocallyConvexSpace ℝ (Matrix μ ν ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (μ → ν → ℝ))
  calc
    K = closure (convexHull ℝ (K.extremePoints ℝ)) :=
      (closure_convexHull_extremePoints hK_comp hK_conv).symm
    _ = closure (convexHull ℝ P) := by rw [hExt]
    _ = convexHull ℝ P := (hP_fin.isCompact_convexHull ℝ).isClosed.closure_eq

end ConvexityAndExtremality

end Papers.arxiv_2404_16791
