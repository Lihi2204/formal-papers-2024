module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muchen Ju, Junjie Ni, Kaixin Wang, Yihan
   Xiao, "Arborescences of Random Covering Graphs", arXiv:2412.12633,
   https://arxiv.org/abs/2412.12633. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12633.Background
public import Papers.arxiv_2412_12633.RandomMatrix

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The Santa Hat Permutation-Voltage Digraph, Derived 3-Fold Cover, and 6 × 6 Voltage Laplacian

This module formalizes the three-vertex, five-edge permutation-voltage digraph $\Gamma$, its
derived $3$-fold covering digraph $\tilde{\Gamma}$, its explicit $6 \times 6$ voltage Laplacian
matrix $\mathcal{L}$, and its arborescence and random-voltage determinant formulas from Muchen Ju,
Junjie Ni, Kaixin Wang, and Yihan Xiao, *"Arborescences of Random Covering Graphs"*
(`arXiv:2412.12633`), under standard Lean axioms.

## Main declarations

- **Base permutation-voltage digraph $\Gamma$**:
  `santaHatGraph`, `santaHatWeight`, `santaHatVoltage`, `degreeMatrix_santaHat`,
  `adjacencyMatrix_santaHat`, `laplacianMatrix_santaHat`.
- **Derived $3$-fold covering digraph $\tilde{\Gamma}$**:
  `isKFoldCover_santaHat`, `derivedGraph_santaHat_black`, `derivedGraph_santaHat_red`,
  `derivedGraph_santaHat_green`, `derivedGraph_santaHat_blue`, `derivedGraph_santaHat_purple`,
  `derivedGraph_santaHat_isSelfLoop_iff`.
- **$6 \times 6$ voltage Laplacian matrix and determinant**:
  `santaHatBasisEquiv`, `santaHatExpectedMatrix`, `voltageDegreeMatrix_santaHat_submatrix`,
  `voltageAdjMatrix_santaHat_submatrix`, `voltageLaplacianMatrix_santaHat_submatrix`,
  `det_santaHatExpectedMatrix`, `det_voltageLaplacianMatrix_santaHat`.
- **Base arborescence sums and expected random-voltage determinant**:
  `isInArborescence_santaHat_zero_iff`, `isInArborescence_santaHat_one_iff`,
  `isInArborescence_santaHat_two_iff`, `arborescenceWeightSum_santaHat_zero`,
  `arborescenceWeightSum_santaHat_one`, `arborescenceWeightSum_santaHat_two`,
  `det_voltageDegreeMatrix_santaHat`, `sum_det_voltageLaplacianMatrix_santaHat`,
  `integral_det_voltageLaplacianMatrix_santaHat`,
  `integral_det_voltageLaplacianMatrix_santaHat_of_iIndepFun`,
  `integral_det_voltageLaplacianMatrix_santaHat_eval`,
  `one_third_integral_det_voltageLaplacianMatrix_santaHat_eval`.

## Source correspondence

- **Section 3, Example 3.5 & Figure 1 (`main.tex` lines 265–269,
  `covering_graph_by_Sylvester/Santa_hat.tex`)**:
  `santaHatGraph`, `santaHatWeight`, `santaHatVoltage`, `degreeMatrix_santaHat`,
  `adjacencyMatrix_santaHat`, `laplacianMatrix_santaHat`.
- **Section 3, Example 3.5 & Figure 2 (`main.tex` lines 265–269,
  `covering_graph_by_Sylvester/Santa_hat_covering.tex`)**:
  `isKFoldCover_santaHat`, `derivedGraph_santaHat_black`, `derivedGraph_santaHat_red`,
  `derivedGraph_santaHat_green`, `derivedGraph_santaHat_blue`, `derivedGraph_santaHat_purple`,
  `derivedGraph_santaHat_isSelfLoop_iff`.
- **Section 3, Example 3.8 (`main.tex` lines 320–330)**:
  `santaHatBasisEquiv`, `santaHatExpectedMatrix`, `voltageDegreeMatrix_santaHat_submatrix`,
  `voltageAdjMatrix_santaHat_submatrix`, `voltageLaplacianMatrix_santaHat_submatrix`,
  `det_santaHatExpectedMatrix`, `det_voltageLaplacianMatrix_santaHat`.
- **Section 2 & Theorem 1.1 specialized to $\Gamma$ (`main.tex` lines 159–165, 209–215)**:
  `arborescenceWeightSum_santaHat_zero`, `arborescenceWeightSum_santaHat_one`,
  `arborescenceWeightSum_santaHat_two`, `integral_det_voltageLaplacianMatrix_santaHat`,
  `integral_det_voltageLaplacianMatrix_santaHat_of_iIndepFun`,
  `integral_det_voltageLaplacianMatrix_santaHat_eval`,
  `one_third_integral_det_voltageLaplacianMatrix_santaHat_eval`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2412_12633

/-! ### 1. Base Permutation-Voltage Digraph $\Gamma$ -/

section BaseGraph

/-- Three-vertex, five-edge directed multigraph $\Gamma$ on `Fin 3` (`0, 1, 2` representing
vertices $1, 2, 3$) with edges `0 : 0 → 0` ($a$), `1 : 0 → 1` ($b$), `2 : 1 → 2` ($c$),
`3 : 2 → 0` ($d$), and `4 : 2 → 1` ($e$). -/
def santaHatGraph : DirectedMultigraph (Fin 3) (Fin 5) where
  src := ![0, 0, 1, 2, 2]
  tgt := ![0, 1, 2, 0, 1]

/-- Definitional expansion of `santaHatGraph`. -/
theorem santaHatGraph_def :
    santaHatGraph = { src := ![0, 0, 1, 2, 2], tgt := ![0, 1, 2, 0, 1] } := rfl

/-- Source vertex of edge `0` ($a$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_src_zero : santaHatGraph.src 0 = 0 := rfl

/-- Source vertex of edge `1` ($b$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_src_one : santaHatGraph.src 1 = 0 := rfl

/-- Source vertex of edge `2` ($c$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_src_two : santaHatGraph.src 2 = 1 := rfl

/-- Source vertex of edge `3` ($d$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_src_three : santaHatGraph.src 3 = 2 := rfl

/-- Source vertex of edge `4` ($e$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_src_four : santaHatGraph.src 4 = 2 := rfl

/-- Target vertex of edge `0` ($a$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_tgt_zero : santaHatGraph.tgt 0 = 0 := rfl

/-- Target vertex of edge `1` ($b$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_tgt_one : santaHatGraph.tgt 1 = 1 := rfl

/-- Target vertex of edge `2` ($c$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_tgt_two : santaHatGraph.tgt 2 = 2 := rfl

/-- Target vertex of edge `3` ($d$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_tgt_three : santaHatGraph.tgt 3 = 0 := rfl

/-- Target vertex of edge `4` ($e$) in `santaHatGraph`. -/
@[simp, grind =] theorem santaHatGraph_tgt_four : santaHatGraph.tgt 4 = 1 := rfl

/-- Outgoing edge finset at vertex `0` ($1$) in `santaHatGraph`. -/
@[simp, grind =]
theorem outEdges_santaHatGraph_zero : santaHatGraph.outEdges 0 = {0, 1} := by
  ext e; rw [DirectedMultigraph.mem_outEdges]; fin_cases e <;> decide

/-- Outgoing edge finset at vertex `1` ($2$) in `santaHatGraph`. -/
@[simp, grind =]
theorem outEdges_santaHatGraph_one : santaHatGraph.outEdges 1 = {2} := by
  ext e; rw [DirectedMultigraph.mem_outEdges]; fin_cases e <;> decide

/-- Outgoing edge finset at vertex `2` ($3$) in `santaHatGraph`. -/
@[simp, grind =]
theorem outEdges_santaHatGraph_two : santaHatGraph.outEdges 2 = {3, 4} := by
  ext e; rw [DirectedMultigraph.mem_outEdges]; fin_cases e <;> decide

/-- Incoming edge finset at vertex `0` ($1$) in `santaHatGraph`. -/
@[simp, grind =]
theorem inEdges_santaHatGraph_zero : santaHatGraph.inEdges 0 = {0, 3} := by
  ext e; rw [DirectedMultigraph.mem_inEdges]; fin_cases e <;> decide

/-- Incoming edge finset at vertex `1` ($2$) in `santaHatGraph`. -/
@[simp, grind =]
theorem inEdges_santaHatGraph_one : santaHatGraph.inEdges 1 = {1, 4} := by
  ext e; rw [DirectedMultigraph.mem_inEdges]; fin_cases e <;> decide

/-- Incoming edge finset at vertex `2` ($3$) in `santaHatGraph`. -/
@[simp, grind =]
theorem inEdges_santaHatGraph_two : santaHatGraph.inEdges 2 = {2} := by
  ext e; rw [DirectedMultigraph.mem_inEdges]; fin_cases e <;> decide

/-- Edge-weight vector `![a, b, c, d, e]` on the five edges `Fin 5` of `santaHatGraph`. -/
def santaHatWeight {R : Type*} (a b c d e : R) : Fin 5 → R :=
  ![a, b, c, d, e]

/-- Definitional expansion of `santaHatWeight`. -/
theorem santaHatWeight_def {R : Type*} (a b c d e : R) :
    santaHatWeight a b c d e = ![a, b, c, d, e] := rfl

/-- Weight of edge `0` in `santaHatWeight a b c d e`. -/
@[simp, grind =]
theorem santaHatWeight_zero {R : Type*} (a b c d e : R) : santaHatWeight a b c d e 0 = a := rfl

/-- Weight of edge `1` in `santaHatWeight a b c d e`. -/
@[simp, grind =]
theorem santaHatWeight_one {R : Type*} (a b c d e : R) : santaHatWeight a b c d e 1 = b := rfl

/-- Weight of edge `2` in `santaHatWeight a b c d e`. -/
@[simp, grind =]
theorem santaHatWeight_two {R : Type*} (a b c d e : R) : santaHatWeight a b c d e 2 = c := rfl

/-- Weight of edge `3` in `santaHatWeight a b c d e`. -/
@[simp, grind =]
theorem santaHatWeight_three {R : Type*} (a b c d e : R) : santaHatWeight a b c d e 3 = d := rfl

/-- Weight of edge `4` in `santaHatWeight a b c d e`. -/
@[simp, grind =]
theorem santaHatWeight_four {R : Type*} (a b c d e : R) : santaHatWeight a b c d e 4 = e := rfl

/-- Permutation-voltage assignment `Fin 5 → Equiv.Perm (Fin 3)` on `santaHatGraph` with one-line
voltages $321$ (`Equiv.swap 0 2`) on edge `0`, $231$ (`Equiv.swap 0 2 * Equiv.swap 0 1`, mapping
`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`) on edge `1`, $123$ (`1`) on edges `2` and `3`, and $132$
(`Equiv.swap 1 2`) on edge `4`. -/
def santaHatVoltage : Fin 5 → Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1, 1, 1, Equiv.swap 1 2]

/-- Definitional expansion of `santaHatVoltage`. -/
theorem santaHatVoltage_def :
    santaHatVoltage =
      ![Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1, 1, 1, Equiv.swap 1 2] := rfl

/-- Permutation voltage of edge `0` ($a$), equal to `Equiv.swap 0 2` ($321$). -/
theorem santaHatVoltage_zero_eq : santaHatVoltage 0 = Equiv.swap 0 2 := rfl

/-- Permutation voltage of edge `1` ($b$), equal to `Equiv.swap 0 2 * Equiv.swap 0 1` ($231$). -/
theorem santaHatVoltage_one_eq : santaHatVoltage 1 = Equiv.swap 0 2 * Equiv.swap 0 1 := rfl

/-- Permutation voltage of edge `2` ($c$), equal to `1` ($123$). -/
theorem santaHatVoltage_two_eq : santaHatVoltage 2 = 1 := rfl

/-- Permutation voltage of edge `3` ($d$), equal to `1` ($123$). -/
theorem santaHatVoltage_three_eq : santaHatVoltage 3 = 1 := rfl

/-- Permutation voltage of edge `4` ($e$), equal to `Equiv.swap 1 2` ($132$). -/
theorem santaHatVoltage_four_eq : santaHatVoltage 4 = Equiv.swap 1 2 := rfl

/-- Evaluation of `santaHatVoltage 0` at sheet `0` (`0 ↦ 2`). -/
@[simp, grind =] theorem santaHatVoltage_zero_zero : santaHatVoltage 0 0 = 2 := by decide

/-- Evaluation of `santaHatVoltage 0` at sheet `1` (`1 ↦ 1`). -/
@[simp, grind =] theorem santaHatVoltage_zero_one : santaHatVoltage 0 1 = 1 := by decide

/-- Evaluation of `santaHatVoltage 0` at sheet `2` (`2 ↦ 0`). -/
@[simp, grind =] theorem santaHatVoltage_zero_two : santaHatVoltage 0 2 = 0 := by decide

/-- Evaluation of `santaHatVoltage 1` at sheet `0` (`0 ↦ 1`). -/
@[simp, grind =] theorem santaHatVoltage_one_zero : santaHatVoltage 1 0 = 1 := by decide

/-- Evaluation of `santaHatVoltage 1` at sheet `1` (`1 ↦ 2`). -/
@[simp, grind =] theorem santaHatVoltage_one_one : santaHatVoltage 1 1 = 2 := by decide

/-- Evaluation of `santaHatVoltage 1` at sheet `2` (`2 ↦ 0`). -/
@[simp, grind =] theorem santaHatVoltage_one_two : santaHatVoltage 1 2 = 0 := by decide

/-- Evaluation of `santaHatVoltage 2` at any sheet `x` (`x ↦ x`). -/
@[simp, grind =] theorem santaHatVoltage_two_apply (x : Fin 3) : santaHatVoltage 2 x = x := rfl

/-- Evaluation of `santaHatVoltage 3` at any sheet `x` (`x ↦ x`). -/
@[simp, grind =] theorem santaHatVoltage_three_apply (x : Fin 3) : santaHatVoltage 3 x = x := rfl

/-- Evaluation of `santaHatVoltage 4` at sheet `0` (`0 ↦ 0`). -/
@[simp, grind =] theorem santaHatVoltage_four_zero : santaHatVoltage 4 0 = 0 := by decide

/-- Evaluation of `santaHatVoltage 4` at sheet `1` (`1 ↦ 2`). -/
@[simp, grind =] theorem santaHatVoltage_four_one : santaHatVoltage 4 1 = 2 := by decide

/-- Evaluation of `santaHatVoltage 4` at sheet `2` (`2 ↦ 1`). -/
@[simp, grind =] theorem santaHatVoltage_four_two : santaHatVoltage 4 2 = 1 := by decide

/-- Explicit $3 \times 3$ outgoing degree matrix of `santaHatGraph` with weights `a, b, c, d, e`. -/
theorem degreeMatrix_santaHat {R : Type*} [AddCommMonoid R] (a b c d e : R) :
    degreeMatrix santaHatGraph (santaHatWeight a b c d e) =
      Matrix.of ![![a + b, 0, 0], ![0, c, 0], ![0, 0, d + e]] := by
  ext i j
  rw [degreeMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit $3 \times 3$ directed adjacency matrix of `santaHatGraph` with weights
`a, b, c, d, e`. -/
theorem adjacencyMatrix_santaHat {R : Type*} [AddCommMonoid R] (a b c d e : R) :
    adjacencyMatrix santaHatGraph (santaHatWeight a b c d e) =
      Matrix.of ![![a, b, 0], ![0, 0, c], ![d, e, 0]] := by
  ext i j
  rw [adjacencyMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [Finset.filter_insert, Finset.filter_singleton]

/-- Explicit $3 \times 3$ outgoing Laplacian matrix of `santaHatGraph` with weights `a, b, c, d, e`,
showing cancellation of the self-loop weight `a` at vertex `0`. -/
theorem laplacianMatrix_santaHat {R : Type*} [AddCommGroup R] (a b c d e : R) :
    laplacianMatrix santaHatGraph (santaHatWeight a b c d e) =
      Matrix.of ![![b, -b, 0], ![0, c, -c], ![-d, -e, d + e]] := by
  rw [laplacianMatrix_def, degreeMatrix_santaHat, adjacencyMatrix_santaHat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end BaseGraph

/-! ### 2. Derived $3$-Fold Covering Digraph $\tilde{\Gamma}$ -/

section DerivedCover

/-- The derived covering digraph `(derivedGraph santaHatGraph santaHatVoltage,
derivedWeight (santaHatWeight a b c d e))` with projection
`derivedProj santaHatGraph santaHatVoltage` is a $3$-fold cover of
`(santaHatGraph, santaHatWeight a b c d e)`. -/
theorem isKFoldCover_santaHat {R : Type*} (a b c d e : R) :
    IsKFoldCover (derivedGraph santaHatGraph santaHatVoltage)
      (derivedWeight (santaHatWeight a b c d e))
      santaHatGraph (santaHatWeight a b c d e)
      (derivedProj santaHatGraph santaHatVoltage) 3 :=
  isKFoldCover_derivedGraph santaHatGraph (santaHatWeight a b c d e) 3 santaHatVoltage

/-- Complete endpoint and weight verification of the three lifted edges in fiber `0` (weight `a`,
black color class): `(0, 0) → (0, 2)` ($1^1 \to 1^3$), `(0, 1) → (0, 1)` (self-loop at $1^2$), and
`(0, 2) → (0, 0)` ($1^3 \to 1^1$). -/
theorem derivedGraph_santaHat_black {R : Type*} (a b c d e : R) :
    let G' := derivedGraph santaHatGraph santaHatVoltage
    let wt' : Fin 5 × Fin 3 → R := derivedWeight (santaHatWeight a b c d e)
    (G'.src (0, 0) = (0, 0) ∧ G'.tgt (0, 0) = (0, 2) ∧ wt' (0, 0) = a) ∧
    (G'.src (0, 1) = (0, 1) ∧ G'.tgt (0, 1) = (0, 1) ∧ wt' (0, 1) = a) ∧
    (G'.src (0, 2) = (0, 2) ∧ G'.tgt (0, 2) = (0, 0) ∧ wt' (0, 2) = a) := by
  simp

/-- Complete endpoint and weight verification of the three lifted edges in fiber `1` (weight `b`,
red color class): `(0, 0) → (1, 1)` ($1^1 \to 2^2$), `(0, 1) → (1, 2)` ($1^2 \to 2^3$), and
`(0, 2) → (1, 0)` ($1^3 \to 2^1$). -/
theorem derivedGraph_santaHat_red {R : Type*} (a b c d e : R) :
    let G' := derivedGraph santaHatGraph santaHatVoltage
    let wt' : Fin 5 × Fin 3 → R := derivedWeight (santaHatWeight a b c d e)
    (G'.src (1, 0) = (0, 0) ∧ G'.tgt (1, 0) = (1, 1) ∧ wt' (1, 0) = b) ∧
    (G'.src (1, 1) = (0, 1) ∧ G'.tgt (1, 1) = (1, 2) ∧ wt' (1, 1) = b) ∧
    (G'.src (1, 2) = (0, 2) ∧ G'.tgt (1, 2) = (1, 0) ∧ wt' (1, 2) = b) := by
  simp

/-- Complete endpoint and weight verification of the three lifted edges in fiber `2` (weight `c`,
green color class): `(1, 0) → (2, 0)` ($2^1 \to 3^1$), `(1, 1) → (2, 1)` ($2^2 \to 3^2$), and
`(1, 2) → (2, 2)` ($2^3 \to 3^3$). -/
theorem derivedGraph_santaHat_green {R : Type*} (a b c d e : R) :
    let G' := derivedGraph santaHatGraph santaHatVoltage
    let wt' : Fin 5 × Fin 3 → R := derivedWeight (santaHatWeight a b c d e)
    (G'.src (2, 0) = (1, 0) ∧ G'.tgt (2, 0) = (2, 0) ∧ wt' (2, 0) = c) ∧
    (G'.src (2, 1) = (1, 1) ∧ G'.tgt (2, 1) = (2, 1) ∧ wt' (2, 1) = c) ∧
    (G'.src (2, 2) = (1, 2) ∧ G'.tgt (2, 2) = (2, 2) ∧ wt' (2, 2) = c) := by
  simp

/-- Complete endpoint and weight verification of the three lifted edges in fiber `3` (weight `d`,
blue color class): `(2, 0) → (0, 0)` ($3^1 \to 1^1$), `(2, 1) → (0, 1)` ($3^2 \to 1^2$), and
`(2, 2) → (0, 2)` ($3^3 \to 1^3$). -/
theorem derivedGraph_santaHat_blue {R : Type*} (a b c d e : R) :
    let G' := derivedGraph santaHatGraph santaHatVoltage
    let wt' : Fin 5 × Fin 3 → R := derivedWeight (santaHatWeight a b c d e)
    (G'.src (3, 0) = (2, 0) ∧ G'.tgt (3, 0) = (0, 0) ∧ wt' (3, 0) = d) ∧
    (G'.src (3, 1) = (2, 1) ∧ G'.tgt (3, 1) = (0, 1) ∧ wt' (3, 1) = d) ∧
    (G'.src (3, 2) = (2, 2) ∧ G'.tgt (3, 2) = (0, 2) ∧ wt' (3, 2) = d) := by
  simp

/-- Complete endpoint and weight verification of the three lifted edges in fiber `4` (weight `e`,
purple color class): `(2, 0) → (1, 0)` ($3^1 \to 2^1$), `(2, 1) → (1, 2)` ($3^2 \to 2^3$), and
`(2, 2) → (1, 1)` ($3^3 \to 2^2$). -/
theorem derivedGraph_santaHat_purple {R : Type*} (a b c d e : R) :
    let G' := derivedGraph santaHatGraph santaHatVoltage
    let wt' : Fin 5 × Fin 3 → R := derivedWeight (santaHatWeight a b c d e)
    (G'.src (4, 0) = (2, 0) ∧ G'.tgt (4, 0) = (1, 0) ∧ wt' (4, 0) = e) ∧
    (G'.src (4, 1) = (2, 1) ∧ G'.tgt (4, 1) = (1, 2) ∧ wt' (4, 1) = e) ∧
    (G'.src (4, 2) = (2, 2) ∧ G'.tgt (4, 2) = (1, 1) ∧ wt' (4, 2) = e) := by
  simp

/-- Among all $15$ lifted edges of `derivedGraph santaHatGraph santaHatVoltage`, `(0, 1)` (the lift
of loop $a$ at vertex $1^2$) is the unique self-loop. -/
theorem derivedGraph_santaHat_isSelfLoop_iff (p : Fin 5 × Fin 3) :
    (derivedGraph santaHatGraph santaHatVoltage).src p =
      (derivedGraph santaHatGraph santaHatVoltage).tgt p ↔ p = (0, 1) := by
  rcases p with ⟨e, s⟩
  rw [derivedGraph_src, derivedGraph_tgt]
  fin_cases e <;> fin_cases s <;> simp

end DerivedCover

/-! ### 3. Explicit $6 \times 6$ Voltage Laplacian Matrix and Determinant -/

section VoltageLaplacianSixBySix

private theorem nonZeroSheet3_eq_sheetTwo_or_sheetThree (s : NonZeroSheet 3) :
    s = sheetTwo ∨ s = sheetThree := by
  rcases s with ⟨t, ht⟩
  fin_cases t
  · exact absurd rfl ht
  · exact Or.inl (Subtype.ext sheetTwo_val.symm)
  · exact Or.inr (Subtype.ext sheetThree_val.symm)

/-- Ordered basis equivalence `Fin 6 ≃ VoltageIndex (Fin 3) 3` enumerating the six non-base-sheet
covering vertices in the order $(1^2, 1^3, 2^2, 2^3, 3^2, 3^3)$, i.e.
`0 ↦ (0, sheetTwo)`, `1 ↦ (0, sheetThree)`, `2 ↦ (1, sheetTwo)`, `3 ↦ (1, sheetThree)`,
`4 ↦ (2, sheetTwo)`, `5 ↦ (2, sheetThree)`. -/
def santaHatBasisEquiv : Fin 6 ≃ VoltageIndex (Fin 3) 3 where
  toFun := ![
    (0, sheetTwo), (0, sheetThree),
    (1, sheetTwo), (1, sheetThree),
    (2, sheetTwo), (2, sheetThree)]
  invFun p :=
    match p.1 with
    | 0 => if p.2 = sheetTwo then 0 else 1
    | 1 => if p.2 = sheetTwo then 2 else 3
    | 2 => if p.2 = sheetTwo then 4 else 5
  left_inv := by
    intro i
    fin_cases i <;> simp [sheetTwo_ne_sheetThree.symm]
  right_inv := by
    rintro ⟨v, s⟩
    rcases nonZeroSheet3_eq_sheetTwo_or_sheetThree s with rfl | rfl <;>
      fin_cases v <;> simp [sheetTwo_ne_sheetThree.symm]

/-- Definitional expansion of `santaHatBasisEquiv` on forward values. -/
theorem santaHatBasisEquiv_def :
    (santaHatBasisEquiv : Fin 6 → VoltageIndex (Fin 3) 3) =
      ![(0, sheetTwo), (0, sheetThree), (1, sheetTwo), (1, sheetThree),
        (2, sheetTwo), (2, sheetThree)] := rfl

/-- Evaluation of `santaHatBasisEquiv` at `0` ($1^2$). -/
@[simp, grind =] theorem santaHatBasisEquiv_zero : santaHatBasisEquiv 0 = (0, sheetTwo) := rfl

/-- Evaluation of `santaHatBasisEquiv` at `1` ($1^3$). -/
@[simp, grind =] theorem santaHatBasisEquiv_one : santaHatBasisEquiv 1 = (0, sheetThree) := rfl

/-- Evaluation of `santaHatBasisEquiv` at `2` ($2^2$). -/
@[simp, grind =] theorem santaHatBasisEquiv_two : santaHatBasisEquiv 2 = (1, sheetTwo) := rfl

/-- Evaluation of `santaHatBasisEquiv` at `3` ($2^3$). -/
@[simp, grind =] theorem santaHatBasisEquiv_three : santaHatBasisEquiv 3 = (1, sheetThree) := rfl

/-- Evaluation of `santaHatBasisEquiv` at `4` ($3^2$). -/
@[simp, grind =] theorem santaHatBasisEquiv_four : santaHatBasisEquiv 4 = (2, sheetTwo) := rfl

/-- Evaluation of `santaHatBasisEquiv` at `5` ($3^3$). -/
@[simp, grind =] theorem santaHatBasisEquiv_five : santaHatBasisEquiv 5 = (2, sheetThree) := rfl

/-- Inverse evaluation of `santaHatBasisEquiv` at `(0, sheetTwo)`. -/
@[simp, grind =]
theorem santaHatBasisEquiv_symm_zero_two : santaHatBasisEquiv.symm (0, sheetTwo) = 0 :=
  santaHatBasisEquiv.symm_apply_eq.mpr rfl

/-- Inverse evaluation of `santaHatBasisEquiv` at `(0, sheetThree)`. -/
@[simp, grind =]
theorem santaHatBasisEquiv_symm_zero_three : santaHatBasisEquiv.symm (0, sheetThree) = 1 :=
  santaHatBasisEquiv.symm_apply_eq.mpr rfl

/-- Inverse evaluation of `santaHatBasisEquiv` at `(1, sheetTwo)`. -/
@[simp, grind =]
theorem santaHatBasisEquiv_symm_one_two : santaHatBasisEquiv.symm (1, sheetTwo) = 2 :=
  santaHatBasisEquiv.symm_apply_eq.mpr rfl

/-- Inverse evaluation of `santaHatBasisEquiv` at `(1, sheetThree)`. -/
@[simp, grind =]
theorem santaHatBasisEquiv_symm_one_three : santaHatBasisEquiv.symm (1, sheetThree) = 3 :=
  santaHatBasisEquiv.symm_apply_eq.mpr rfl

/-- Inverse evaluation of `santaHatBasisEquiv` at `(2, sheetTwo)`. -/
@[simp, grind =]
theorem santaHatBasisEquiv_symm_two_two : santaHatBasisEquiv.symm (2, sheetTwo) = 4 :=
  santaHatBasisEquiv.symm_apply_eq.mpr rfl

/-- Inverse evaluation of `santaHatBasisEquiv` at `(2, sheetThree)`. -/
@[simp, grind =]
theorem santaHatBasisEquiv_symm_two_three : santaHatBasisEquiv.symm (2, sheetThree) = 5 :=
  santaHatBasisEquiv.symm_apply_eq.mpr rfl

/-- Explicit $6 \times 6$ voltage Laplacian matrix of `santaHatGraph` with weights `a, b, c, d, e`
and voltages `santaHatVoltage` with respect to the ordered basis
$(1^2, 1^3, 2^2, 2^3, 3^2, 3^3)$. -/
def santaHatExpectedMatrix {R : Type*} [CommRing R] (a b c d e : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of ![
    ![b, 0, 0, -b, 0, 0],
    ![a, 2 * a + b, b, b, 0, 0],
    ![0, 0, c, 0, -c, 0],
    ![0, 0, 0, c, 0, -c],
    ![-d, 0, 0, -e, d + e, 0],
    ![0, -d, -e, 0, 0, d + e]]

/-- Definitional expansion of `santaHatExpectedMatrix`. -/
theorem santaHatExpectedMatrix_def {R : Type*} [CommRing R] (a b c d e : R) :
    santaHatExpectedMatrix a b c d e =
      Matrix.of ![
        ![b, 0, 0, -b, 0, 0],
        ![a, 2 * a + b, b, b, 0, 0],
        ![0, 0, c, 0, -c, 0],
        ![0, 0, 0, c, 0, -c],
        ![-d, 0, 0, -e, d + e, 0],
        ![0, -d, -e, 0, 0, d + e]] := rfl

/-- Explicit $6 \times 6$ voltage degree matrix $D$ of `santaHatGraph` in the basis
`santaHatBasisEquiv`. -/
theorem voltageDegreeMatrix_santaHat_submatrix {R : Type*} [AddCommMonoid R] (a b c d e : R) :
    (voltageDegreeMatrix santaHatGraph (santaHatWeight a b c d e) 3).submatrix
      santaHatBasisEquiv santaHatBasisEquiv =
      Matrix.of ![
        ![a + b, 0, 0, 0, 0, 0],
        ![0, a + b, 0, 0, 0, 0],
        ![0, 0, c, 0, 0, 0],
        ![0, 0, 0, c, 0, 0],
        ![0, 0, 0, 0, d + e, 0],
        ![0, 0, 0, 0, 0, d + e]] := by
  ext i j
  rw [Matrix.submatrix_apply, voltageDegreeMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sheetTwo_ne_sheetThree, sheetTwo_ne_sheetThree.symm]

/-- Explicit $6 \times 6$ voltage adjacency matrix $\mathcal{A}$ of `santaHatGraph` in the basis
`santaHatBasisEquiv`. -/
theorem voltageAdjMatrix_santaHat_submatrix {R : Type*} [CommRing R] (a b c d e : R) :
    (voltageAdjMatrix santaHatGraph (santaHatWeight a b c d e) santaHatVoltage).submatrix
      santaHatBasisEquiv santaHatBasisEquiv =
      Matrix.of ![
        ![a, 0, 0, b, 0, 0],
        ![-a, -a, -b, -b, 0, 0],
        ![0, 0, 0, 0, c, 0],
        ![0, 0, 0, 0, 0, c],
        ![d, 0, 0, e, 0, 0],
        ![0, d, e, 0, 0, 0]] := by
  ext i j
  rw [Matrix.submatrix_apply, voltageAdjMatrix_apply_eq_sum_outEdges]
  fin_cases i <;> fin_cases j <;> simp

/-- Reindexing `voltageLaplacianMatrix santaHatGraph (santaHatWeight a b c d e) santaHatVoltage`
along `santaHatBasisEquiv` yields `santaHatExpectedMatrix a b c d e`. -/
theorem voltageLaplacianMatrix_santaHat_submatrix {R : Type*} [CommRing R] (a b c d e : R) :
    (voltageLaplacianMatrix santaHatGraph (santaHatWeight a b c d e) santaHatVoltage).submatrix
      santaHatBasisEquiv santaHatBasisEquiv =
      santaHatExpectedMatrix a b c d e := by
  ext i j
  have hD := congr_fun₂ (voltageDegreeMatrix_santaHat_submatrix a b c d e) i j
  have hA := congr_fun₂ (voltageAdjMatrix_santaHat_submatrix a b c d e) i j
  rw [Matrix.submatrix_apply, voltageLaplacianMatrix_apply]
  rw [Matrix.submatrix_apply] at hD hA
  rw [hD, hA, santaHatExpectedMatrix_def]
  (fin_cases i <;> fin_cases j <;> simp); ring

private def santaHatColElim {R : Type*} [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0],
    ![0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

private theorem det_santaHatColElim {R : Type*} [CommRing R] :
    (santaHatColElim (R := R)).det = 1 := by
  have htri : (santaHatColElim (R := R)).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [Fin.prod_univ_six, santaHatColElim]

private def santaHatRowSwapEquiv : Fin 6 ≃ Fin 6 where
  toFun := ![2, 3, 0, 1, 4, 5]
  invFun := ![2, 3, 0, 1, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def santaHatBlockEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6 :=
  finSumFinEquiv.trans santaHatRowSwapEquiv

private def santaHatUpperLeft {R : Type*} [Zero R] (c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![c, 0], ![0, c]]

private def santaHatLowerLeft {R : Type*} [Neg R] [Zero R] (b e : R) :
    Matrix (Fin 4) (Fin 2) R :=
  Matrix.of ![![0, -b], ![b, b], ![0, -e], ![-e, 0]]

private def santaHatReduced4 {R : Type*} [CommRing R] (a b d e : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![
    ![b, 0, 0, -b],
    ![a, 2 * a + b, b, b],
    ![-d, 0, d + e, -e],
    ![0, -d, -e, d + e]]

private theorem det_santaHatReduced4 {R : Type*} [CommRing R] (a b d e : R) :
    (santaHatReduced4 a b d e).det = 3 * (a + b) * b * d * (d + e) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, santaHatReduced4, Fin.succAbove]
  ring

/-- Closed-form polynomial determinant of `santaHatExpectedMatrix a b c d e` over any commutative
ring `R`: $\det(\mathcal{L}) = 3 (a + b) b c^2 d (d + e)$. -/
theorem det_santaHatExpectedMatrix {R : Type*} [CommRing R] (a b c d e : R) :
    (santaHatExpectedMatrix a b c d e).det = 3 * (a + b) * b * c ^ 2 * d * (d + e) := by
  have hblock : ((santaHatExpectedMatrix a b c d e * santaHatColElim).submatrix
      santaHatBlockEquiv santaHatBlockEquiv) =
      Matrix.fromBlocks (santaHatUpperLeft c) 0
        (santaHatLowerLeft b e) (santaHatReduced4 a b d e) := by
    ext (i | i) (j | j) <;>
      rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_six] <;>
      fin_cases i <;> fin_cases j <;>
      simp [santaHatExpectedMatrix, santaHatColElim, santaHatBlockEquiv,
        santaHatRowSwapEquiv, finSumFinEquiv, santaHatUpperLeft, santaHatLowerLeft,
        santaHatReduced4]
  have hdet_eq : (santaHatExpectedMatrix a b c d e).det =
      (santaHatUpperLeft c).det * (santaHatReduced4 a b d e).det := by
    calc (santaHatExpectedMatrix a b c d e).det
      _ = (santaHatExpectedMatrix a b c d e).det * (santaHatColElim (R := R)).det := by
          rw [det_santaHatColElim, mul_one]
      _ = (santaHatExpectedMatrix a b c d e * santaHatColElim).det := (Matrix.det_mul _ _).symm
      _ = ((santaHatExpectedMatrix a b c d e * santaHatColElim).submatrix
            santaHatBlockEquiv santaHatBlockEquiv).det :=
          (Matrix.det_submatrix_equiv_self santaHatBlockEquiv _).symm
      _ = (santaHatUpperLeft c).det * (santaHatReduced4 a b d e).det := by
          rw [hblock, Matrix.det_fromBlocks_zero₁₂]
  have hdet2 : (santaHatUpperLeft c).det = c * c := by
    rw [Matrix.det_fin_two]
    simp [santaHatUpperLeft]
  rw [hdet_eq, hdet2, det_santaHatReduced4]
  ring

/-- Closed-form polynomial determinant of
`voltageLaplacianMatrix santaHatGraph (santaHatWeight a b c d e) santaHatVoltage` over any
commutative ring `R`. -/
theorem det_voltageLaplacianMatrix_santaHat {R : Type*} [CommRing R] (a b c d e : R) :
    (voltageLaplacianMatrix santaHatGraph (santaHatWeight a b c d e) santaHatVoltage).det =
      3 * (a + b) * b * c ^ 2 * d * (d + e) := by
  rw [← Matrix.det_submatrix_equiv_self santaHatBasisEquiv,
    voltageLaplacianMatrix_santaHat_submatrix, det_santaHatExpectedMatrix]

end VoltageLaplacianSixBySix

/-! ### 4. Base Arborescence Sums and Random-Voltage Determinant Expectation -/

section ArborescencesAndExpectation

private theorem reachesIn_santaHat_subset_closed {T : Finset (Fin 5)} {S : Set (Fin 3)}
    (hclosed : ∀ e ∈ T, santaHatGraph.src e ∈ S → santaHatGraph.tgt e ∈ S) {u v : Fin 3}
    (hu : u ∈ S) (hreach : santaHatGraph.ReachesIn T u v) : v ∈ S := by
  rw [DirectedMultigraph.reachesIn_def] at hreach
  induction hreach with
  | refl => exact hu
  | @tail x y _ hxy ih =>
    rcases hxy with ⟨e, he, hs, ht⟩
    exact ht ▸ hclosed e he (hs ▸ ih)

private theorem santaHat_not_reaches_of_hn1 {T : Finset (Fin 5)} {r : Fin 3} (hr : r ≠ 0)
    (hn1 : (1 : Fin 5) ∉ T) (hreach : santaHatGraph.ReachesIn T 0 r) : False :=
  hr <| reachesIn_santaHat_subset_closed (S := {0})
    (fun e he hs ↦ by
      fin_cases e <;> first | exact rfl | exact absurd he hn1 | exact absurd hs (by decide))
    rfl hreach

/-- Exact characterization of the `0`-rooted (vertex $1$) in-arborescences of `santaHatGraph`: the
unique `0`-rooted in-arborescence is `{2, 3}` ($2 \xrightarrow{c} 3 \xrightarrow{d} 1$). -/
theorem isInArborescence_santaHat_zero_iff (T : Finset (Fin 5)) :
    santaHatGraph.IsInArborescence 0 T ↔ T = {2, 3} := by
  rw [DirectedMultigraph.isInArborescence_def]
  refine ⟨fun ⟨h0, huniq, hreach⟩ ↦ ?_, ?_⟩
  · obtain ⟨e₁, ⟨he₁, hs₁⟩, -⟩ := huniq 1 (by decide)
    obtain ⟨e₂, ⟨he₂, hs₂⟩, hu₂⟩ := huniq 2 (by decide)
    have he₁_eq : e₁ = 2 := by fin_cases e₁ <;> first | rfl | exact absurd hs₁ (by decide)
    subst he₁_eq
    have he₂_cases : e₂ = 3 ∨ e₂ = 4 := by
      fin_cases e₂ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hs₂ (by decide)
    rcases he₂_cases with rfl | rfl
    · have hn4 : (4 : Fin 5) ∉ T := fun h4 ↦ absurd (hu₂ 4 ⟨h4, rfl⟩) (by decide)
      ext e; fin_cases e <;> first
        | exact iff_of_false (fun hm ↦ h0 _ hm rfl) (by decide)
        | simp [he₁, he₂, hn4]
    · have hn3 : (3 : Fin 5) ∉ T := fun h3 ↦ absurd (hu₂ 3 ⟨h3, rfl⟩) (by decide)
      exact absurd (reachesIn_santaHat_subset_closed (S := {1, 2})
        (fun e he hs ↦ by
          fin_cases e <;> first
            | exact Or.inl rfl | exact Or.inr rfl | exact absurd he hn3
            | exact absurd hs (by decide))
        (Or.inl rfl) (hreach 1)) (by decide)
  · rintro rfl
    refine ⟨by decide, by simp only [ExistsUnique]; decide, fun v ↦ ?_⟩
    have h2 := DirectedMultigraph.ReachesIn.single (G := santaHatGraph) (T := {2, 3})
      (e := 2) (by decide)
    have h3 := DirectedMultigraph.ReachesIn.single (G := santaHatGraph) (T := {2, 3})
      (e := 3) (by decide)
    fin_cases v <;> [exact DirectedMultigraph.ReachesIn.refl _ _ 0; exact h2.trans h3; exact h3]

/-- Exact characterization of the `1`-rooted (vertex $2$) in-arborescences of `santaHatGraph`:
there are precisely two, namely `{1, 3}` ($3 \xrightarrow{d} 1 \xrightarrow{b} 2$) and `{1, 4}`
($1 \xrightarrow{b} 2$ and $3 \xrightarrow{e} 2$). -/
theorem isInArborescence_santaHat_one_iff (T : Finset (Fin 5)) :
    santaHatGraph.IsInArborescence 1 T ↔ T = {1, 3} ∨ T = {1, 4} := by
  rw [DirectedMultigraph.isInArborescence_def]
  refine ⟨fun ⟨h1, huniq, hreach⟩ ↦ ?_, ?_⟩
  · obtain ⟨e₀, ⟨he₀, hs₀⟩, hu₀⟩ := huniq 0 (by decide)
    obtain ⟨e₂, ⟨he₂, hs₂⟩, hu₂⟩ := huniq 2 (by decide)
    have he₀_cases : e₀ = 0 ∨ e₀ = 1 := by
      fin_cases e₀ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hs₀ (by decide)
    rcases he₀_cases with rfl | rfl
    · exact (santaHat_not_reaches_of_hn1 (by decide)
        (fun hm ↦ absurd (hu₀ 1 ⟨hm, rfl⟩) (by decide)) (hreach 0)).elim
    · have hn0 : (0 : Fin 5) ∉ T := fun hm ↦ absurd (hu₀ 0 ⟨hm, rfl⟩) (by decide)
      have he₂_cases : e₂ = 3 ∨ e₂ = 4 := by
        fin_cases e₂ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hs₂ (by decide)
      rcases he₂_cases with rfl | rfl
      · have hn4 : (4 : Fin 5) ∉ T := fun hm ↦ absurd (hu₂ 4 ⟨hm, rfl⟩) (by decide)
        left; ext e; fin_cases e <;> first
          | exact iff_of_false (fun hm ↦ h1 2 hm rfl) (by decide)
          | simp [hn0, he₀, he₂, hn4]
      · have hn3 : (3 : Fin 5) ∉ T := fun hm ↦ absurd (hu₂ 3 ⟨hm, rfl⟩) (by decide)
        right; ext e; fin_cases e <;> first
          | exact iff_of_false (fun hm ↦ h1 2 hm rfl) (by decide)
          | simp [hn0, he₀, hn3, he₂]
  · rintro (rfl | rfl)
    · refine ⟨by decide, by simp only [ExistsUnique]; decide, fun v ↦ ?_⟩
      have h1 := DirectedMultigraph.ReachesIn.single (G := santaHatGraph) (T := {1, 3})
        (e := 1) (by decide)
      have h3 := DirectedMultigraph.ReachesIn.single (G := santaHatGraph) (T := {1, 3})
        (e := 3) (by decide)
      fin_cases v <;> [exact h1; exact DirectedMultigraph.ReachesIn.refl _ _ 1; exact h3.trans h1]
    · refine ⟨by decide, by simp only [ExistsUnique]; decide, fun v ↦ ?_⟩
      have h1 := DirectedMultigraph.ReachesIn.single (G := santaHatGraph) (T := {1, 4})
        (e := 1) (by decide)
      have h4 := DirectedMultigraph.ReachesIn.single (G := santaHatGraph) (T := {1, 4})
        (e := 4) (by decide)
      fin_cases v <;> [exact h1; exact DirectedMultigraph.ReachesIn.refl _ _ 1; exact h4]

/-- Exact characterization of the `2`-rooted (vertex $3$) in-arborescences of `santaHatGraph`: the
unique `2`-rooted in-arborescence is `{1, 2}` ($1 \xrightarrow{b} 2 \xrightarrow{c} 3$). -/
theorem isInArborescence_santaHat_two_iff (T : Finset (Fin 5)) :
    santaHatGraph.IsInArborescence 2 T ↔ T = {1, 2} := by
  rw [DirectedMultigraph.isInArborescence_def]
  refine ⟨fun ⟨h2, huniq, hreach⟩ ↦ ?_, ?_⟩
  · obtain ⟨e₀, ⟨he₀, hs₀⟩, hu₀⟩ := huniq 0 (by decide)
    obtain ⟨e₁, ⟨he₁, hs₁⟩, -⟩ := huniq 1 (by decide)
    have he₁_eq : e₁ = 2 := by fin_cases e₁ <;> first | rfl | exact absurd hs₁ (by decide)
    subst he₁_eq
    have he₀_cases : e₀ = 0 ∨ e₀ = 1 := by
      fin_cases e₀ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hs₀ (by decide)
    rcases he₀_cases with rfl | rfl
    · exact (santaHat_not_reaches_of_hn1 (by decide)
        (fun hm ↦ absurd (hu₀ 1 ⟨hm, rfl⟩) (by decide)) (hreach 0)).elim
    · have hn0 : (0 : Fin 5) ∉ T := fun hm ↦ absurd (hu₀ 0 ⟨hm, rfl⟩) (by decide)
      ext e; fin_cases e <;> first
        | exact iff_of_false (fun hm ↦ h2 _ hm rfl) (by decide)
        | simp [hn0, he₀, he₁]
  · rintro rfl
    refine ⟨by decide, by simp only [ExistsUnique]; decide, fun v ↦ ?_⟩
    have h1 := DirectedMultigraph.ReachesIn.single (G := santaHatGraph) (T := {1, 2})
      (e := 1) (by decide)
    have h2 := DirectedMultigraph.ReachesIn.single (G := santaHatGraph) (T := {1, 2})
      (e := 2) (by decide)
    fin_cases v <;> [exact h1.trans h2; exact h2; exact DirectedMultigraph.ReachesIn.refl _ _ 2]

private def fin2EquivNeFin3 (r : Fin 3) : Fin 2 ≃ {u : Fin 3 // u ≠ r} where
  toFun k := ⟨r.succAbove k, Fin.succAbove_ne r k⟩
  invFun u :=
    match r, u.1 with
    | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 0 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1
    | _, _ => 0
  left_inv := by intro k; fin_cases r <;> fin_cases k <;> decide
  right_inv := by
    rintro ⟨u, hu⟩
    revert hu
    fin_cases r <;> fin_cases u <;> decide

/-- Weighted sum of `0`-rooted (vertex $1$) in-arborescences of `santaHatGraph` over any
commutative ring `R`, equal to `c * d`. -/
theorem arborescenceWeightSum_santaHat_zero {R : Type*} [CommRing R] (a b c d e : R) :
    santaHatGraph.arborescenceWeightSum (santaHatWeight a b c d e) 0 = c * d := by
  rw [arborescenceWeightSum_eq_det_submatrix_laplacianMatrix,
    ← Matrix.det_submatrix_equiv_self (fin2EquivNeFin3 0)]
  change ((laplacianMatrix santaHatGraph (santaHatWeight a b c d e)).submatrix
    (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det = c * d
  rw [laplacianMatrix_santaHat, Matrix.det_fin_two]
  simp
  ring

/-- Weighted sum of `1`-rooted (vertex $2$) in-arborescences of `santaHatGraph` over any
commutative ring `R`, equal to `b * (d + e)` (summing `{1, 3}` of weight `b * d` and `{1, 4}` of
weight `b * e`). -/
theorem arborescenceWeightSum_santaHat_one {R : Type*} [CommRing R] (a b c d e : R) :
    santaHatGraph.arborescenceWeightSum (santaHatWeight a b c d e) 1 = b * (d + e) := by
  rw [arborescenceWeightSum_eq_det_submatrix_laplacianMatrix,
    ← Matrix.det_submatrix_equiv_self (fin2EquivNeFin3 1)]
  change ((laplacianMatrix santaHatGraph (santaHatWeight a b c d e)).submatrix
    (1 : Fin 3).succAbove (1 : Fin 3).succAbove).det = b * (d + e)
  rw [laplacianMatrix_santaHat, Matrix.det_fin_two]
  simp [Fin.succAbove]

/-- Weighted sum of `2`-rooted (vertex $3$) in-arborescences of `santaHatGraph` over any
commutative ring `R`, equal to `b * c`. -/
theorem arborescenceWeightSum_santaHat_two {R : Type*} [CommRing R] (a b c d e : R) :
    santaHatGraph.arborescenceWeightSum (santaHatWeight a b c d e) 2 = b * c := by
  rw [arborescenceWeightSum_eq_det_submatrix_laplacianMatrix,
    ← Matrix.det_submatrix_equiv_self (fin2EquivNeFin3 2)]
  change ((laplacianMatrix santaHatGraph (santaHatWeight a b c d e)).submatrix
    (2 : Fin 3).succAbove (2 : Fin 3).succAbove).det = b * c
  rw [laplacianMatrix_santaHat, Matrix.det_fin_two]
  simp [Fin.succAbove]

/-- Determinant of the deterministic $k$-sheeted voltage degree matrix $D$ of `santaHatGraph` over
any commutative ring `R`, equal to `((a + b) * c * (d + e)) ^ (k - 1)`. -/
theorem det_voltageDegreeMatrix_santaHat {R : Type*} [CommRing R] (a b c d e : R)
    (k : ℕ) [NeZero k] :
    (voltageDegreeMatrix santaHatGraph (santaHatWeight a b c d e) k).det =
      ((a + b) * c * (d + e)) ^ (k - 1) := by
  rw [det_voltageDegreeMatrix, Fin.prod_univ_three]
  simp only [outEdges_santaHatGraph_zero, outEdges_santaHatGraph_one, outEdges_santaHatGraph_two]
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h34 : (3 : Fin 5) ≠ 4 := by decide
  rw [Finset.sum_pair h01, Finset.sum_singleton, Finset.sum_pair h34,
    santaHatWeight_zero, santaHatWeight_one, santaHatWeight_two, santaHatWeight_three,
    santaHatWeight_four, mul_pow, mul_pow]

/-- Exact commutative-ring sum of $\det(\mathcal{L}(\nu))$ over all $k$-sheeted voltage assignments
`ν : Fin 5 → Equiv.Perm (Fin k)` on `santaHatGraph`. -/
theorem sum_det_voltageLaplacianMatrix_santaHat {R : Type*} [CommRing R] {k : ℕ} [NeZero k]
    (a b c d e : R) :
    ∑ ν : Fin 5 → Equiv.Perm (Fin k),
        (voltageLaplacianMatrix santaHatGraph (santaHatWeight a b c d e) ν).det =
      (k.factorial ^ 5 : R) * ((a + b) * c * (d + e)) ^ (k - 1) := by
  rw [sum_det_voltageLaplacianMatrix, Fintype.card_fin, det_voltageDegreeMatrix_santaHat]

/-- Under uniform random $k$-fold edge voltages on `Fin 5 → Equiv.Perm (Fin k)`, the expected
determinant of the voltage Laplacian on `santaHatGraph` equals
`((a + b) * c * (d + e)) ^ (k - 1)`. -/
theorem integral_det_voltageLaplacianMatrix_santaHat {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (a b c d e : ℝ) :
    ∫ ν, (voltageLaplacianMatrix santaHatGraph (santaHatWeight a b c d e) ν).det
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 5 → Equiv.Perm (Fin k))) =
      ((a + b) * c * (d + e)) ^ (k - 1) := by
  rw [integral_det_voltageLaplacianMatrix_uniformOn_eq_det, det_voltageDegreeMatrix_santaHat]

/-- On any probability space $(\Omega, P)$, if the five random edge voltages
`σ : Fin 5 → Ω → Equiv.Perm (Fin k)` on `santaHatGraph` are mutually independent and each has law
`Equiv.Perm.uniformMeasure (Fin k)`, then the expected determinant of the voltage Laplacian equals
`((a + b) * c * (d + e)) ^ (k - 1)`. -/
theorem integral_det_voltageLaplacianMatrix_santaHat_of_iIndepFun {Ω : Type*} {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (a b c d e : ℝ) (σ : Fin 5 → Ω → Equiv.Perm (Fin k))
    (hIndep : ProbabilityTheory.iIndepFun σ P)
    (hUnif : ∀ e, ProbabilityTheory.HasLaw (σ e) (Equiv.Perm.uniformMeasure (Fin k)) P) :
    ∫ ω, (voltageLaplacianMatrix santaHatGraph (santaHatWeight a b c d e) (fun e ↦ σ e ω)).det ∂P =
      ((a + b) * c * (d + e)) ^ (k - 1) := by
  rw [integral_det_voltageLaplacianMatrix_of_iIndepFun santaHatGraph (santaHatWeight a b c d e)
    σ hIndep hUnif, ← det_voltageDegreeMatrix, det_voltageDegreeMatrix_santaHat]

/-- Numerical benchmark for `santaHatGraph` at weights `(a, b, c, d, e) = (1, 2, 3, 5, 7)` and
$k = 3$ sheets: the expected voltage-Laplacian determinant equals
$((1 + 2) \cdot 3 \cdot (5 + 7))^2 = 108^2 = 11664$. -/
theorem integral_det_voltageLaplacianMatrix_santaHat_eval
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] :
    ∫ ν, (voltageLaplacianMatrix santaHatGraph (santaHatWeight (1 : ℝ) 2 3 5 7) ν).det
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 5 → Equiv.Perm (Fin 3))) =
      11664 := by
  rw [integral_det_voltageLaplacianMatrix_santaHat (k := 3) 1 2 3 5 7]
  norm_num

/-- Scaled expected covering arborescence ratio $(1 / 3) \mathbb{E}[\det(\mathcal{L})]$ on
`santaHatGraph` at weights `(a, b, c, d, e) = (1, 2, 3, 5, 7)` and $k = 3$ sheets, equal to
$(1 / 3) \cdot 11664 = 3888$. -/
theorem one_third_integral_det_voltageLaplacianMatrix_santaHat_eval
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] :
    (1 / 3 : ℝ) *
        ∫ ν, (voltageLaplacianMatrix santaHatGraph (santaHatWeight (1 : ℝ) 2 3 5 7) ν).det
          ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 5 → Equiv.Perm (Fin 3))) =
      3888 := by
  rw [integral_det_voltageLaplacianMatrix_santaHat_eval]
  norm_num

end ArborescencesAndExpectation

end Papers.arxiv_2412_12633

