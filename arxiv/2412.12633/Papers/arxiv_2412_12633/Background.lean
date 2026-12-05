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

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Graph-Theoretic Background, Covering Digraphs, and the Gross–Tucker Characterization

This module formalizes the directed-graph, matrix-tree, and covering-graph foundations of
Muchen Ju, Junjie Ni, Kaixin Wang, and Yihan Xiao, *"Arborescences of Random Covering Graphs"*
(`arXiv:2412.12633`), under standard Lean axioms, building on `DirectedMultigraph` and its
outgoing Laplacian theory from `PaperLib.Combinatorics.MatrixTree`.

## Main declarations

- **Weighted degree, adjacency, and Laplacian matrices**:
  `degreeMatrix`, `adjacencyMatrix`, `laplacianMatrix`, `laplacianMatrix_eq_outLaplacianMatrix`,
  `sum_row_laplacianMatrix`, `det_laplacianMatrix_eq_zero`.
- **Complete weighted digraph and `3 × 3` / minor examples**:
  `completeDigraph`, `degreeMatrix_completeDigraph_fin3`, `adjacencyMatrix_completeDigraph_fin3`,
  `laplacianMatrix_completeDigraph_fin3`, `arborescenceWeight`,
  `arborescenceWeightSum_eq_sum_arborescenceWeight`,
  `arborescenceWeightSum_eq_det_submatrix_laplacianMatrix`,
  `arborescenceWeightSum_completeDigraph_eq_det_submatrix`,
  `submatrix_succAbove_zero_laplacianMatrix_completeDigraph_fin3`,
  `det_submatrix_zero_laplacianMatrix_completeDigraph_fin3`,
  `isInArborescence_completeDigraph_fin3_zero_iff`,
  `arborescenceWeightSum_completeDigraph_fin3_zero`.
- **Monomial and choice-digraph expansion of deleted Laplacian minors**:
  `choiceDigraph`, `isAcyclicChoice_completeDigraph_iff_isInArborescence_choiceDigraph`,
  `monomial_sum_single_eq_prod_X`, `coeff_prod_X_det_submatrix_completeDigraph`.
- **Covering digraphs, disconnected coverings, derived permutation-voltage coverings, and
  Gross–Tucker**:
  `DigraphProj`, `IsKFoldCover`, `IsKFoldCover.card_outEdges_eq`, `IsKFoldCover.card_inEdges_eq`,
  `not_isInArborescence_of_not_connected`, `arborescenceWeightSum_eq_zero_of_not_connected`,
  `derivedGraph`, `derivedWeight`, `derivedProj`, `isKFoldCover_derivedGraph`,
  `WeightedDigraphIso`, `DigraphCoverIso`, `DigraphCoverIso.arborescenceWeightSum_eq`,
  `exists_derivedGraph_iso_of_isKFoldCover`.
- **Star-cardinality vs local-homeomorphism counterexample**:
  `errataBaseGraph`, `errataBaseWeight`, `errataCoverGraph`, `errataCoverWeight`, `errataProj`,
  `counterexample_card_stars_not_isKFoldCover`.

## Source correspondence

- **Section 2 (`main.tex` lines 169–229)**:
  - Definition 2.1: `degreeMatrix`, `adjacencyMatrix`, `laplacianMatrix`,
    `laplacianMatrix_eq_outLaplacianMatrix`.
  - Example 2.2: `completeDigraph`, `degreeMatrix_completeDigraph_fin3`,
    `adjacencyMatrix_completeDigraph_fin3`, `laplacianMatrix_completeDigraph_fin3`.
  - Singularity remark (line 198): `sum_row_laplacianMatrix`, `det_laplacianMatrix_eq_zero`.
  - Definition 2.3 & Theorem 2.4: `arborescenceWeight`,
    `arborescenceWeightSum_eq_sum_arborescenceWeight`,
    `arborescenceWeightSum_eq_det_submatrix_laplacianMatrix`,
    `arborescenceWeightSum_completeDigraph_eq_det_submatrix`.
  - Example 2.5 & Example 4.1: `submatrix_succAbove_zero_laplacianMatrix_completeDigraph_fin3`,
    `det_submatrix_zero_laplacianMatrix_completeDigraph_fin3`,
    `isInArborescence_completeDigraph_fin3_zero_iff`,
    `arborescenceWeightSum_completeDigraph_fin3_zero`.
- **Subsection 4.1 (`main.tex` lines 343–369)**:
  - Choice-digraph monomial coefficient formula: `choiceDigraph`,
    `isAcyclicChoice_completeDigraph_iff_isInArborescence_choiceDigraph`,
    `monomial_sum_single_eq_prod_X`, `coeff_prod_X_det_submatrix_completeDigraph`.
- **Section 3 (`main.tex` lines 239–263)**:
  - Definition 3.1: `DigraphProj`, `IsKFoldCover`, `IsKFoldCover.card_outEdges_eq`,
    `IsKFoldCover.card_inEdges_eq`.
  - Disconnected covering remark (line 249): `not_isInArborescence_of_not_connected`,
    `arborescenceWeightSum_eq_zero_of_not_connected`.
  - Definitions 3.2 & 3.3: `derivedGraph`, `derivedWeight`, `derivedProj`,
    `isKFoldCover_derivedGraph`.
  - Theorem 3.4 (Gross–Tucker): `DigraphCoverIso`, `exists_derivedGraph_iso_of_isKFoldCover`.

## Formalization Notes

- **Section 3, Definition 3.1(4) (`arXiv:2412.12633`, `main.tex` lines 244–245)**:
  Clause (4) states that local homeomorphism of a digraph projection `π : Γ̃ → Γ` is equivalent to
  `|E_s(ṽ)| = |E_s(π(ṽ))|` and `|E_t(ṽ)| = |E_t(π(ṽ))|` for all `ṽ ∈ Ṽ`. While local
  homeomorphism (bijectivity of `π` on each outgoing star and each incoming star) implies these
  cardinality equalities (`IsKFoldCover.card_outEdges_eq`, `IsKFoldCover.card_inEdges_eq`), the
  converse requires `π` to restrict bijectively (equivalently, injectively or surjectively) to each
  star: otherwise two distinct lifts of one base edge leaving `v` can leave the same lift `ṽ₁`
  while two lifts of another base edge leaving `v` both leave `ṽ₂`. The theorem
  `counterexample_card_stars_not_isKFoldCover` exhibits finite simple, loopless, strongly connected,
  positively weighted digraphs `errataBaseGraph` and `errataCoverGraph` with `2`-to-`1` vertex and
  edge fibers and equal out-star and in-star cardinalities at every vertex that are not isomorphic
  to any permutation-voltage derived covering and do not have root-lift-invariant arborescence
  sums. Accordingly, `IsKFoldCover` formalizes clause (4) directly via local star bijections
  `Set.BijOn`.
-/

@[expose] public section

open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2412_12633

/-! ### Degree, Adjacency, and Laplacian Matrices of Weighted Digraphs -/

section Matrices

variable {V E R : Type*}

/-- Weighted outgoing degree matrix of a directed multigraph `G`, defined as the diagonal matrix
whose `(v, v)`-entry is the sum of weights of edges leaving `v`. -/
def degreeMatrix [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (G : DirectedMultigraph V E) (wt : E → R) : Matrix V V R :=
  Matrix.diagonal fun v ↦ ∑ e ∈ G.outEdges v, wt e

/-- Definitional expansion of `degreeMatrix`. -/
theorem degreeMatrix_def [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (G : DirectedMultigraph V E) (wt : E → R) :
    degreeMatrix G wt = Matrix.diagonal fun v ↦ ∑ e ∈ G.outEdges v, wt e := rfl

/-- Diagonal entry of `degreeMatrix G wt` at vertex `v`. -/
@[simp, grind =]
theorem degreeMatrix_apply_same [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (G : DirectedMultigraph V E) (wt : E → R) (v : V) :
    degreeMatrix G wt v v = ∑ e ∈ G.outEdges v, wt e :=
  Matrix.diagonal_apply_eq _ v

/-- Off-diagonal entry of `degreeMatrix G wt` at distinct vertices `u ≠ v`. -/
@[simp, grind =]
theorem degreeMatrix_apply_ne [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (G : DirectedMultigraph V E) (wt : E → R) {u v : V} (h : u ≠ v) :
    degreeMatrix G wt u v = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- General entry formula for `degreeMatrix G wt`. -/
theorem degreeMatrix_apply [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (G : DirectedMultigraph V E) (wt : E → R) (u v : V) :
    degreeMatrix G wt u v = if u = v then ∑ e ∈ G.outEdges u, wt e else 0 := by
  by_cases huv : u = v <;> [subst huv; skip] <;> simp [*]

/-- Weighted directed adjacency matrix of a directed multigraph `G`, whose `(u, v)`-entry is the
sum of weights of edges from `u` to `v`. -/
def adjacencyMatrix [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (G : DirectedMultigraph V E) (wt : E → R) : Matrix V V R :=
  Matrix.of fun u v ↦ ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), wt e

/-- Definitional expansion of `adjacencyMatrix`. -/
theorem adjacencyMatrix_def [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (G : DirectedMultigraph V E) (wt : E → R) :
    adjacencyMatrix G wt =
      Matrix.of fun u v ↦ ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), wt e := rfl

/-- Entry of `adjacencyMatrix G wt` at `(u, v)`. -/
@[simp, grind =]
theorem adjacencyMatrix_apply [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (G : DirectedMultigraph V E) (wt : E → R) (u v : V) :
    adjacencyMatrix G wt u v = ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), wt e := rfl

/-- Weighted outgoing Laplacian matrix `D - A` of a directed multigraph `G`. -/
def laplacianMatrix [Fintype E] [DecidableEq V] [AddCommGroup R]
    (G : DirectedMultigraph V E) (wt : E → R) : Matrix V V R :=
  degreeMatrix G wt - adjacencyMatrix G wt

/-- Definitional expansion of `laplacianMatrix`. -/
theorem laplacianMatrix_def [Fintype E] [DecidableEq V] [AddCommGroup R]
    (G : DirectedMultigraph V E) (wt : E → R) :
    laplacianMatrix G wt = degreeMatrix G wt - adjacencyMatrix G wt := rfl

/-- Entry of `laplacianMatrix G wt` at `(u, v)`. -/
@[simp, grind =]
theorem laplacianMatrix_apply [Fintype E] [DecidableEq V] [AddCommGroup R]
    (G : DirectedMultigraph V E) (wt : E → R) (u v : V) :
    laplacianMatrix G wt u v = degreeMatrix G wt u v - adjacencyMatrix G wt u v := rfl

/-- Over any commutative ring, `laplacianMatrix G wt` agrees with
`DirectedMultigraph.outLaplacianMatrix G wt`. -/
theorem laplacianMatrix_eq_outLaplacianMatrix [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (wt : E → R) :
    laplacianMatrix G wt = G.outLaplacianMatrix wt := by
  ext u v
  rw [laplacianMatrix_apply, degreeMatrix_apply, adjacencyMatrix_apply,
    DirectedMultigraph.outLaplacianMatrix_apply]

/-- Every row of `laplacianMatrix G wt` sums to `0`. -/
theorem sum_row_laplacianMatrix [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup R]
    (G : DirectedMultigraph V E) (wt : E → R) (u : V) :
    ∑ v : V, laplacianMatrix G wt u v = 0 := by
  simp only [laplacianMatrix_apply, Finset.sum_sub_distrib]
  have hdeg : ∑ v : V, degreeMatrix G wt u v = ∑ e ∈ G.outEdges u, wt e := by
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ degreeMatrix_apply_ne G wt hvu.symm)
      (fun hu ↦ absurd (Finset.mem_univ u) hu), degreeMatrix_apply_same]
  have hadj : ∑ v : V, adjacencyMatrix G wt u v = ∑ e ∈ G.outEdges u, wt e := by
    simp only [adjacencyMatrix_apply]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hdeg, hadj, sub_self]

/-- On a nonempty finite vertex type, `laplacianMatrix G wt` has determinant `0`. -/
theorem det_laplacianMatrix_eq_zero [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    [Nonempty V] (G : DirectedMultigraph V E) (wt : E → R) :
    (laplacianMatrix G wt).det = 0 := by
  rw [laplacianMatrix_eq_outLaplacianMatrix]; exact G.det_outLaplacianMatrix_eq_zero wt

end Matrices

/-! ### Complete Weighted Digraph, Arborescence Weights, and Matrix-Tree Identities -/

section CompleteDigraphAndMatrixTree

/-- Complete directed graph on vertex type `V` with one directed edge `(u, v)` from `u` to `v` for
every ordered pair `(u, v) : V × V` (including loops `(u, u)`). -/
def completeDigraph (V : Type*) : DirectedMultigraph V (V × V) where
  src := Prod.fst
  tgt := Prod.snd

/-- Definitional expansion of `completeDigraph`. -/
theorem completeDigraph_def (V : Type*) :
    completeDigraph V = { src := Prod.fst, tgt := Prod.snd } := rfl

/-- Source vertex of `(u, v)` in `completeDigraph V`. -/
@[simp, grind =]
theorem completeDigraph_src {V : Type*} (e : V × V) : (completeDigraph V).src e = e.1 := rfl

/-- Target vertex of `(u, v)` in `completeDigraph V`. -/
@[simp, grind =]
theorem completeDigraph_tgt {V : Type*} (e : V × V) : (completeDigraph V).tgt e = e.2 := rfl

/-- Outgoing edge finset at `u` in `completeDigraph V`. -/
@[simp, grind =]
theorem outEdges_completeDigraph {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    (completeDigraph V).outEdges u =
      Finset.univ.map ⟨Prod.mk u, Prod.mk_right_injective u⟩ := by
  ext ⟨a, b⟩; simp [eq_comm]

/-- Entry formula for `degreeMatrix` on `completeDigraph V`. -/
@[simp 1100, grind =]
theorem degreeMatrix_completeDigraph_apply {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] (wt : V × V → R) (u v : V) :
    degreeMatrix (completeDigraph V) wt u v =
      if u = v then ∑ w : V, wt (u, w) else 0 := by
  rw [degreeMatrix_apply, outEdges_completeDigraph]; split_ifs <;> simp

/-- Entry formula for `adjacencyMatrix` on `completeDigraph V`. -/
@[simp 1100, grind =]
theorem adjacencyMatrix_completeDigraph_apply {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid R] (wt : V × V → R) (u v : V) :
    adjacencyMatrix (completeDigraph V) wt u v = wt (u, v) := by
  rw [adjacencyMatrix_apply, outEdges_completeDigraph]
  have hfilt : (Finset.univ.map ⟨Prod.mk u, Prod.mk_right_injective u⟩).filter
      (fun e : V × V ↦ (completeDigraph V).tgt e = v) = {(u, v)} := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [hfilt, Finset.sum_singleton]

/-- Entry formula for `laplacianMatrix` on `completeDigraph V`, showing cancellation of loop
weights on the diagonal and negated edge weights off the diagonal. -/
@[simp 1100, grind =]
theorem laplacianMatrix_completeDigraph_apply {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup R] (wt : V × V → R) (u v : V) :
    laplacianMatrix (completeDigraph V) wt u v =
      if u = v then ∑ w ∈ Finset.univ.erase u, wt (u, w) else -wt (u, v) := by
  rw [laplacianMatrix_apply, degreeMatrix_completeDigraph_apply,
    adjacencyMatrix_completeDigraph_apply]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), add_sub_cancel_left]
  · simp [huv]

/-- Explicit `3 × 3` outgoing degree matrix of `completeDigraph (Fin 3)` with weights `x i j`. -/
theorem degreeMatrix_completeDigraph_fin3 {R : Type*} [AddCommMonoid R]
    (x : Fin 3 → Fin 3 → R) :
    degreeMatrix (completeDigraph (Fin 3)) (Function.uncurry x) =
      Matrix.of ![
        ![x 0 0 + x 0 1 + x 0 2, 0, 0],
        ![0, x 1 0 + x 1 1 + x 1 2, 0],
        ![0, 0, x 2 0 + x 2 1 + x 2 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, add_assoc]

/-- Explicit `3 × 3` adjacency matrix of `completeDigraph (Fin 3)` with weights `x i j`. -/
theorem adjacencyMatrix_completeDigraph_fin3 {R : Type*} [AddCommMonoid R]
    (x : Fin 3 → Fin 3 → R) :
    adjacencyMatrix (completeDigraph (Fin 3)) (Function.uncurry x) =
      Matrix.of ![![x 0 0, x 0 1, x 0 2], ![x 1 0, x 1 1, x 1 2], ![x 2 0, x 2 1, x 2 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `3 × 3` outgoing Laplacian matrix of `completeDigraph (Fin 3)` with weights `x i j`,
showing cancellation of diagonal self-loop weights `x 0 0`, `x 1 1`, `x 2 2`. -/
theorem laplacianMatrix_completeDigraph_fin3 {R : Type*} [AddCommGroup R]
    (x : Fin 3 → Fin 3 → R) :
    laplacianMatrix (completeDigraph (Fin 3)) (Function.uncurry x) =
      Matrix.of ![
        ![x 0 1 + x 0 2, -x 0 1, -x 0 2],
        ![-x 1 0, x 1 0 + x 1 2, -x 1 2],
        ![-x 2 0, -x 2 1, x 2 0 + x 2 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> abel

/-- Weight of an edge subset (in particular, of an in-arborescence) `T`, defined as the product of
weights of its edges. -/
def arborescenceWeight {E R : Type*} [CommMonoid R] (wt : E → R) (T : Finset E) : R :=
  ∏ e ∈ T, wt e

/-- Definitional expansion of `arborescenceWeight`. -/
theorem arborescenceWeight_def {E R : Type*} [CommMonoid R] (wt : E → R) (T : Finset E) :
    arborescenceWeight wt T = ∏ e ∈ T, wt e := rfl

/-- The empty edge set has `arborescenceWeight` equal to `1`. -/
@[simp, grind =]
theorem arborescenceWeight_empty {E R : Type*} [CommMonoid R] (wt : E → R) :
    arborescenceWeight wt ∅ = 1 := Finset.prod_empty

/-- A singleton edge set `{e}` has `arborescenceWeight` equal to `wt e`. -/
@[simp, grind =]
theorem arborescenceWeight_singleton {E R : Type*} [CommMonoid R] (wt : E → R) (e : E) :
    arborescenceWeight wt {e} = wt e := Finset.prod_singleton wt e

/-- `DirectedMultigraph.arborescenceWeightSum G wt v` equals the sum of `arborescenceWeight wt T`
over all `v`-rooted in-arborescences `T` of `G`. -/
theorem arborescenceWeightSum_eq_sum_arborescenceWeight {V E R : Type*} [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (wt : E → R) (v : V) :
    G.arborescenceWeightSum wt v =
      ∑ T ∈ @Finset.filter _ (G.IsInArborescence v) (Classical.decPred _) Finset.univ,
        arborescenceWeight wt T := by
  rw [DirectedMultigraph.arborescenceWeightSum_def]; rfl

/-- Directed Matrix-Tree Theorem for `laplacianMatrix`: the weighted sum of `v`-rooted
in-arborescences of `G` equals the determinant of the `(v, v)`-deleted principal submatrix of
`laplacianMatrix G wt`. -/
theorem arborescenceWeightSum_eq_det_submatrix_laplacianMatrix {V E R : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (wt : E → R) (v : V) :
    G.arborescenceWeightSum wt v =
      ((laplacianMatrix G wt).submatrix (fun x : {u : V // u ≠ v} ↦ x.1)
        (fun x : {u : V // u ≠ v} ↦ x.1)).det := by
  rw [laplacianMatrix_eq_outLaplacianMatrix,
    DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum]

/-- Directed Matrix-Tree Theorem specialized to `completeDigraph (Fin n)` with edge weights
`x : Fin n → Fin n → R` and root `i : Fin n`. -/
theorem arborescenceWeightSum_completeDigraph_eq_det_submatrix {R : Type*} [CommRing R]
    (n : ℕ) (x : Fin n → Fin n → R) (i : Fin n) :
    (completeDigraph (Fin n)).arborescenceWeightSum (Function.uncurry x) i =
      ((laplacianMatrix (completeDigraph (Fin n)) (Function.uncurry x)).submatrix
        (fun u : {u : Fin n // u ≠ i} ↦ u.1) (fun u : {u : Fin n // u ≠ i} ↦ u.1)).det :=
  arborescenceWeightSum_eq_det_submatrix_laplacianMatrix
    (completeDigraph (Fin n)) (Function.uncurry x) i

/-- Explicit `2 × 2` deleted principal submatrix `L_0^0` of `completeDigraph (Fin 3)` obtained by
removing row `0` and column `0` via `(0 : Fin 3).succAbove`. -/
theorem submatrix_succAbove_zero_laplacianMatrix_completeDigraph_fin3 {R : Type*} [AddCommGroup R]
    (x : Fin 3 → Fin 3 → R) :
    (laplacianMatrix (completeDigraph (Fin 3)) (Function.uncurry x)).submatrix
      (0 : Fin 3).succAbove (0 : Fin 3).succAbove =
      Matrix.of ![![x 1 0 + x 1 2, -x 1 2], ![-x 2 1, x 2 0 + x 2 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]; abel

/-- Determinant of the `(0, 0)`-deleted principal minor of `laplacianMatrix` on
`completeDigraph (Fin 3)`, in both subtype-indexed and `Fin 2`-indexed forms. -/
theorem det_submatrix_zero_laplacianMatrix_completeDigraph_fin3 {R : Type*} [CommRing R]
    (x : Fin 3 → Fin 3 → R) :
    ((laplacianMatrix (completeDigraph (Fin 3)) (Function.uncurry x)).submatrix
      (fun u : {u : Fin 3 // u ≠ 0} ↦ u.1)
      (fun u : {u : Fin 3 // u ≠ 0} ↦ u.1)).det =
      x 1 0 * x 2 0 + x 1 2 * x 2 0 + x 1 0 * x 2 1 ∧
    ((laplacianMatrix (completeDigraph (Fin 3)) (Function.uncurry x)).submatrix
      (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
      x 1 0 * x 2 0 + x 1 2 * x 2 0 + x 1 0 * x 2 1 := by
  have hdet2 : ((laplacianMatrix (completeDigraph (Fin 3)) (Function.uncurry x)).submatrix
      (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
      x 1 0 * x 2 0 + x 1 2 * x 2 0 + x 1 0 * x 2 1 := by
    rw [submatrix_succAbove_zero_laplacianMatrix_completeDigraph_fin3, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let φ : Fin 2 ≃ {u : Fin 3 // u ≠ 0} :=
    { toFun := fun k ↦ ⟨(0 : Fin 3).succAbove k, Fin.succAbove_ne 0 k⟩
      invFun := fun u ↦ if u.1 = 1 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun ⟨u, hu⟩ ↦ by fin_cases u <;> [exact absurd rfl hu; rfl; rfl] }
  have hsub : (laplacianMatrix (completeDigraph (Fin 3)) (Function.uncurry x)).submatrix
      (0 : Fin 3).succAbove (0 : Fin 3).succAbove =
      ((laplacianMatrix (completeDigraph (Fin 3)) (Function.uncurry x)).submatrix
        (fun u : {u : Fin 3 // u ≠ 0} ↦ u.1)
        (fun u : {u : Fin 3 // u ≠ 0} ↦ u.1)).submatrix φ φ := rfl
  exact ⟨by rw [← hdet2, hsub, Matrix.det_submatrix_equiv_self φ], hdet2⟩

private theorem reachesIn_subset_closed {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E}
    {S : Set V} (hclosed : ∀ e ∈ T, G.src e ∈ S → G.tgt e ∈ S) {u v : V}
    (hu : u ∈ S) (hreach : G.ReachesIn T u v) : v ∈ S := by
  rw [DirectedMultigraph.reachesIn_def] at hreach
  induction hreach with
  | refl => exact hu
  | @tail b c _ hbc ih => rcases hbc with ⟨e, he, hs, ht⟩; exact ht ▸ hclosed e he (hs ▸ ih)

private theorem isInArborescence_pair_fin3_zero {a b : Fin 3}
    (h1 : (completeDigraph (Fin 3)).ReachesIn {(1, a), (2, b)} 1 0)
    (h2 : (completeDigraph (Fin 3)).ReachesIn {(1, a), (2, b)} 2 0) :
    (completeDigraph (Fin 3)).IsInArborescence 0 {(1, a), (2, b)} := by
  rw [DirectedMultigraph.isInArborescence_def]
  refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | he'
    · simp
    · rw [Finset.mem_singleton.mp he']; simp
  · fin_cases v
    · exact absurd rfl hv
    · refine ⟨(1, a), ⟨Finset.mem_insert_self _ _, rfl⟩, fun e ⟨he, hs⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · rfl
      · rw [Finset.mem_singleton.mp he'] at hs; simp at hs
    · refine ⟨(2, b), ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩,
        fun e ⟨he, hs⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · simp at hs
      · exact Finset.mem_singleton.mp he'
  · fin_cases v <;> [exact DirectedMultigraph.ReachesIn.refl _ _ 0; exact h1; exact h2]

private theorem not_reachesIn_pair_fin3 {a b u : Fin 3} (S : Set (Fin 3))
    (hu : u ∈ S) (h0 : (0 : Fin 3) ∉ S)
    (ha : (1 : Fin 3) ∈ S → a ∈ S) (hb : (2 : Fin 3) ∈ S → b ∈ S)
    (hr : (completeDigraph (Fin 3)).ReachesIn {(1, a), (2, b)} u 0) : False :=
  h0 <| reachesIn_subset_closed (G := completeDigraph (Fin 3)) (T := {(1, a), (2, b)})
    (fun e he hs ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact ha hs
      · rw [Finset.mem_singleton.mp he'] at hs ⊢; exact hb hs)
    hu hr

/-- Exact characterization of the `0`-rooted in-arborescences of `completeDigraph (Fin 3)`:
there are precisely three, namely `{(1, 0), (2, 0)}`, `{(1, 2), (2, 0)}`, and
`{(1, 0), (2, 1)}`. -/
theorem isInArborescence_completeDigraph_fin3_zero_iff (T : Finset (Fin 3 × Fin 3)) :
    (completeDigraph (Fin 3)).IsInArborescence 0 T ↔
      T = {(1, 0), (2, 0)} ∨ T = {(1, 2), (2, 0)} ∨ T = {(1, 0), (2, 1)} := by
  constructor
  · intro hT
    rw [DirectedMultigraph.isInArborescence_def] at hT
    obtain ⟨h0, huniq, hreach⟩ := hT
    obtain ⟨⟨u₁, a⟩, ⟨he₁, hs₁⟩, hu₁⟩ := huniq 1 (by decide)
    obtain ⟨⟨u₂, b⟩, ⟨he₂, hs₂⟩, hu₂⟩ := huniq 2 (by decide)
    change u₁ = 1 at hs₁; subst hs₁; change u₂ = 2 at hs₂; subst hs₂
    have hT_eq : T = {(1, a), (2, b)} := by
      ext ⟨u, w⟩; simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
      · have hne0 : u ≠ 0 := h0 (u, w) he
        fin_cases u
        · exact absurd rfl hne0
        · exact Or.inl (hu₁ (1, w) ⟨he, rfl⟩)
        · exact Or.inr (hu₂ (2, w) ⟨he, rfl⟩)
      · rcases h with h | h <;> [exact h.symm ▸ he₁; exact h.symm ▸ he₂]
    rw [hT_eq] at hreach ⊢
    fin_cases a <;> fin_cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact (not_reachesIn_pair_fin3 {2} rfl (by decide) (by simp) (by simp) (hreach 2)).elim
    · exact (not_reachesIn_pair_fin3 {1} rfl (by decide) (by simp) (by simp) (hreach 1)).elim
    · exact (not_reachesIn_pair_fin3 {1} rfl (by decide) (by simp) (by simp) (hreach 1)).elim
    · exact (not_reachesIn_pair_fin3 {1} rfl (by decide) (by simp) (by simp) (hreach 1)).elim
    · exact Or.inr (Or.inl rfl)
    · exact (not_reachesIn_pair_fin3 {1, 2} (by simp) (by simp) (by simp) (by simp)
        (hreach 1)).elim
    · exact (not_reachesIn_pair_fin3 {2} rfl (by decide) (by simp) (by simp) (hreach 2)).elim
  · rintro (rfl | rfl | rfl)
    · exact isInArborescence_pair_fin3_zero
        (DirectedMultigraph.ReachesIn.single (G := completeDigraph (Fin 3))
          (e := (1, 0)) (Finset.mem_insert_self _ _))
        (DirectedMultigraph.ReachesIn.single (G := completeDigraph (Fin 3))
          (e := (2, 0)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · have h20 := DirectedMultigraph.ReachesIn.single (G := completeDigraph (Fin 3))
        (T := {(1, 2), (2, 0)}) (e := (2, 0))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h12 := DirectedMultigraph.ReachesIn.single (G := completeDigraph (Fin 3))
        (T := {(1, 2), (2, 0)}) (e := (1, 2)) (Finset.mem_insert_self _ _)
      exact isInArborescence_pair_fin3_zero (h12.trans h20) h20
    · have h10 := DirectedMultigraph.ReachesIn.single (G := completeDigraph (Fin 3))
        (T := {(1, 0), (2, 1)}) (e := (1, 0)) (Finset.mem_insert_self _ _)
      have h21 := DirectedMultigraph.ReachesIn.single (G := completeDigraph (Fin 3))
        (T := {(1, 0), (2, 1)}) (e := (2, 1))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact isInArborescence_pair_fin3_zero h10 (h21.trans h10)

/-- Weighted sum of `0`-rooted in-arborescences of `completeDigraph (Fin 3)` with weights
`x : Fin 3 → Fin 3 → R`. -/
theorem arborescenceWeightSum_completeDigraph_fin3_zero {R : Type*} [CommRing R]
    (x : Fin 3 → Fin 3 → R) :
    (completeDigraph (Fin 3)).arborescenceWeightSum (Function.uncurry x) 0 =
      x 1 0 * x 2 0 + x 1 2 * x 2 0 + x 1 0 * x 2 1 := by
  rw [arborescenceWeightSum_completeDigraph_eq_det_submatrix,
    (det_submatrix_zero_laplacianMatrix_completeDigraph_fin3 x).1]

end CompleteDigraphAndMatrixTree

/-! ### Monomial / Choice-Digraph Expansion of Deleted Laplacian Minors -/

section MonomialExpansion

/-- Choice digraph associated to a root `r : V` and outgoing target choices
`j : {t : V // t ≠ r} → V`, having one edge `t → j t` for each `t ≠ r`. -/
def choiceDigraph {V : Type*} (r : V) (j : {t : V // t ≠ r} → V) :
    DirectedMultigraph V {t : V // t ≠ r} where
  src t := t.1
  tgt t := j t

/-- Definitional expansion of `choiceDigraph`. -/
theorem choiceDigraph_def {V : Type*} (r : V) (j : {t : V // t ≠ r} → V) :
    choiceDigraph r j = { src := Subtype.val, tgt := j } := rfl

/-- Source vertex in `choiceDigraph r j`. -/
@[simp, grind =]
theorem choiceDigraph_src {V : Type*} (r : V) (j : {t : V // t ≠ r} → V)
    (t : {t : V // t ≠ r}) : (choiceDigraph r j).src t = t.1 := rfl

/-- Target vertex in `choiceDigraph r j`. -/
@[simp, grind =]
theorem choiceDigraph_tgt {V : Type*} (r : V) (j : {t : V // t ≠ r} → V)
    (t : {t : V // t ≠ r}) : (choiceDigraph r j).tgt t = j t := rfl

/-- The outgoing choice `t ↦ (t.1, j t)` in `completeDigraph V` is acyclic rooted at `r` if and
only if `choiceDigraph r j` is itself an `r`-rooted in-arborescence on all its edges. -/
theorem isAcyclicChoice_completeDigraph_iff_isInArborescence_choiceDigraph
    {V : Type*} [Fintype V] [DecidableEq V] (r : V) (j : {t : V // t ≠ r} → V) :
    (completeDigraph V).IsAcyclicChoice r (fun t ↦ (t.1, j t)) ↔
      (choiceDigraph r j).IsInArborescence r Finset.univ := by
  rw [DirectedMultigraph.isAcyclicChoice_def, DirectedMultigraph.isInArborescence_def]
  have hrel : (fun x y : V ↦ ∃ hv : x ≠ r, (completeDigraph V).tgt (x, j ⟨x, hv⟩) = y) =
      (fun x y : V ↦ ∃ e ∈ (Finset.univ : Finset {t : V // t ≠ r}),
        (choiceDigraph r j).src e = x ∧ (choiceDigraph r j).tgt e = y) := by
    ext x y
    simp only [completeDigraph_tgt, Finset.mem_univ, choiceDigraph_src, choiceDigraph_tgt,
      true_and]
    exact ⟨fun ⟨hv, hy⟩ ↦ ⟨⟨x, hv⟩, rfl, hy⟩, fun ⟨⟨t, ht⟩, hs, hy⟩ ↦ ⟨hs ▸ ht, hs ▸ hy⟩⟩
  constructor
  · rintro ⟨-, hreach⟩
    refine ⟨fun t _ ↦ t.2, fun v hv ↦ ⟨⟨v, hv⟩, ⟨Finset.mem_univ _, rfl⟩,
      fun t ⟨_, hs⟩ ↦ Subtype.ext hs⟩, fun v ↦ ?_⟩
    rw [DirectedMultigraph.reachesIn_def, ← hrel]
    by_cases hv : v = r
    · subst hv; exact Relation.ReflTransGen.refl
    · exact hreach ⟨v, hv⟩
  · rintro ⟨-, -, hreach⟩
    refine ⟨fun _ ↦ rfl, fun v ↦ ?_⟩
    rw [hrel, ← DirectedMultigraph.reachesIn_def]; exact hreach v.1

/-- Product of the indeterminates `X (t.1, j t)` over `t ≠ r` equals the monomial with exponent
`∑ t, Finsupp.single (t.1, j t) 1`. -/
theorem monomial_sum_single_eq_prod_X {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (r : V) (j : {t : V // t ≠ r} → V) :
    MvPolynomial.monomial (∑ t : {t : V // t ≠ r}, Finsupp.single (t.1, j t) 1) (1 : R) =
      ∏ t : {t : V // t ≠ r}, MvPolynomial.X (t.1, j t) := by
  classical
  have h (S : Finset {t : V // t ≠ r}) :
      MvPolynomial.monomial (∑ t ∈ S, Finsupp.single (t.1, j t) 1) (1 : R) =
        ∏ t ∈ S, MvPolynomial.X (t.1, j t) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact h Finset.univ

private theorem sum_single_eq_iff {α : Type*} {T₁ T₂ : Finset α} :
    (∑ a ∈ T₁, Finsupp.single a (1 : ℕ)) = (∑ a ∈ T₂, Finsupp.single a (1 : ℕ)) ↔ T₁ = T₂ := by
  classical
  refine ⟨fun h ↦ Finset.ext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hx := congrArg (fun f : α →₀ ℕ ↦ f x) h
  have heval (S : Finset α) : (∑ a ∈ S, Finsupp.single a (1 : ℕ)) x = if x ∈ S then 1 else 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b S hb ih =>
      rw [Finset.sum_insert hb, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
      by_cases hbx : b = x <;> [subst hbx; skip] <;> simp_all [Ne.symm]
  rw [heval T₁, heval T₂] at hx
  by_cases h1 : x ∈ T₁ <;> by_cases h2 : x ∈ T₂ <;> simp_all

/-- Coefficient of the choice monomial `∏_{t ≠ r} X_{t, j(t)}` in the `(r, r)`-deleted principal
minor `det(L_r^r)` of `completeDigraph V`: it equals `1` if the choice `t ↦ (t, j(t))` is an
`r`-rooted acyclic choice (in-tree at `r`), and `0` otherwise. -/
theorem coeff_prod_X_det_submatrix_completeDigraph {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (r : V) (j : {t : V // t ≠ r} → V) :
    (((laplacianMatrix (completeDigraph V) (MvPolynomial.X (R := R))).submatrix
        (fun x : {t : V // t ≠ r} ↦ x.1) (fun x : {t : V // t ≠ r} ↦ x.1)).det).coeff
      (∑ t : {t : V // t ≠ r}, Finsupp.single (t.1, j t) 1) =
      @ite R ((completeDigraph V).IsAcyclicChoice r (fun t ↦ (t.1, j t)))
        (Classical.propDecidable _) 1 0 := by
  rw [← arborescenceWeightSum_eq_det_submatrix_laplacianMatrix,
    ← DirectedMultigraph.arborescencePoly_def, DirectedMultigraph.coeff_arborescencePoly_eq_ite]
  let φ : {t : V // t ≠ r} → V × V := fun t ↦ (t.1, j t)
  have hinj : Function.Injective φ := fun t₁ t₂ h ↦ Subtype.ext (congrArg Prod.fst h)
  let T₀ : Finset (V × V) := Finset.univ.image φ
  have hsum : (∑ t : {t : V // t ≠ r}, Finsupp.single (t.1, j t) 1) =
      ∑ e ∈ T₀, Finsupp.single e 1 :=
    (Finset.sum_image (f := fun e ↦ Finsupp.single e 1) (g := φ) (s := Finset.univ)
      (fun _ _ _ _ h ↦ hinj h)).symm
  have hex_iff : (∃ T : Finset (V × V),
      (completeDigraph V).IsInArborescence r T ∧
      (∑ t : {t : V // t ≠ r}, Finsupp.single (t.1, j t) 1) = ∑ e ∈ T, Finsupp.single e 1) ↔
      (completeDigraph V).IsAcyclicChoice r φ := by
    rw [hsum]
    constructor
    · rintro ⟨T, hT, hEq⟩
      have hTT₀ : T = T₀ := (sum_single_eq_iff.mp hEq).symm
      rw [hTT₀] at hT
      let ψ := (completeDigraph V).inArborescenceEquivAcyclicChoice r ⟨T₀, hT⟩
      have hψ_eq : ψ.1 = φ := by
        funext t
        have hmem : ψ.1 t ∈ T₀ :=
          DirectedMultigraph.inArborescenceEquivAcyclicChoice_apply_mem
            (completeDigraph V) r ⟨T₀, hT⟩ t
        have hsrc : (completeDigraph V).src (ψ.1 t) = t.1 :=
          DirectedMultigraph.inArborescenceEquivAcyclicChoice_apply_src
            (completeDigraph V) r ⟨T₀, hT⟩ t
        rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
        have hst : s = t := Subtype.ext (by rw [← hsrc, ← hs]; rfl)
        rw [← hs, hst]
      exact hψ_eq ▸ ψ.2
    · intro hφ
      let T' := ((completeDigraph V).inArborescenceEquivAcyclicChoice r).symm ⟨φ, hφ⟩
      have hT'_coe : T'.1 = T₀ :=
        DirectedMultigraph.inArborescenceEquivAcyclicChoice_symm_coe
          (completeDigraph V) r ⟨φ, hφ⟩
      exact ⟨T₀, hT'_coe ▸ T'.2, rfl⟩
  by_cases hφ : (completeDigraph V).IsAcyclicChoice r φ
  · have hex := hex_iff.mpr hφ; simp [φ, hφ, hex]
  · have hnex : ¬ ∃ T : Finset (V × V),
        (completeDigraph V).IsInArborescence r T ∧
        (∑ t : {t : V // t ≠ r}, Finsupp.single (t.1, j t) 1) = ∑ e ∈ T, Finsupp.single e 1 :=
      fun h ↦ hφ (hex_iff.mp h)
    simp [φ, hφ, hnex]

end MonomialExpansion

/-! ### Covering Digraphs, Derived Permutation-Voltage Graphs, and Gross–Tucker -/

section CoveringGraphs

/-- A projection (morphism) of directed multigraphs `π : Γ' → Γ`, mapping vertices to vertices and
edges to edges compatibly with source and target maps. -/
@[ext]
structure DigraphProj {W F V E : Type*} (Γ' : DirectedMultigraph W F)
    (Γ : DirectedMultigraph V E) where
  /-- Vertex projection map. -/
  mapV : W → V
  /-- Edge projection map. -/
  mapE : F → E
  /-- Compatibility with edge sources. -/
  map_src : ∀ e' : F, Γ.src (mapE e') = mapV (Γ'.src e')
  /-- Compatibility with edge targets. -/
  map_tgt : ∀ e' : F, Γ.tgt (mapE e') = mapV (Γ'.tgt e')

attribute [simp, grind =] DigraphProj.map_src DigraphProj.map_tgt

/-- Identity projection on a directed multigraph `Γ`. -/
def DigraphProj.id {V E : Type*} (Γ : DirectedMultigraph V E) : DigraphProj Γ Γ where
  mapV v := v; mapE e := e
  map_src := by intro _; rfl
  map_tgt := by intro _; rfl

/-- Vertex map of `DigraphProj.id`. -/
@[simp, grind =] theorem DigraphProj.id_mapV {V E : Type*} (Γ : DirectedMultigraph V E) (v : V) :
    (DigraphProj.id Γ).mapV v = v := rfl

/-- Edge map of `DigraphProj.id`. -/
@[simp, grind =] theorem DigraphProj.id_mapE {V E : Type*} (Γ : DirectedMultigraph V E) (e : E) :
    (DigraphProj.id Γ).mapE e = e := rfl

/-- Composition of directed multigraph projections `π₂ ∘ π₁`. -/
def DigraphProj.comp {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}
    {Γ₁ : DirectedMultigraph V₁ E₁} {Γ₂ : DirectedMultigraph V₂ E₂} {Γ₃ : DirectedMultigraph V₃ E₃}
    (π₂ : DigraphProj Γ₂ Γ₃) (π₁ : DigraphProj Γ₁ Γ₂) : DigraphProj Γ₁ Γ₃ where
  mapV := π₂.mapV ∘ π₁.mapV; mapE := π₂.mapE ∘ π₁.mapE
  map_src := by intro e; simp
  map_tgt := by intro e; simp

/-- Vertex map of `DigraphProj.comp`. -/
@[simp, grind =] theorem DigraphProj.comp_mapV {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}
    {Γ₁ : DirectedMultigraph V₁ E₁} {Γ₂ : DirectedMultigraph V₂ E₂} {Γ₃ : DirectedMultigraph V₃ E₃}
    (π₂ : DigraphProj Γ₂ Γ₃) (π₁ : DigraphProj Γ₁ Γ₂) (v : V₁) :
    (π₂.comp π₁).mapV v = π₂.mapV (π₁.mapV v) := rfl

/-- Edge map of `DigraphProj.comp`. -/
@[simp, grind =] theorem DigraphProj.comp_mapE {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}
    {Γ₁ : DirectedMultigraph V₁ E₁} {Γ₂ : DirectedMultigraph V₂ E₂} {Γ₃ : DirectedMultigraph V₃ E₃}
    (π₂ : DigraphProj Γ₂ Γ₃) (π₁ : DigraphProj Γ₁ Γ₂) (e : E₁) :
    (π₂.comp π₁).mapE e = π₂.mapE (π₁.mapE e) := rfl

/-- Right identity law for `DigraphProj.comp`. -/
@[simp] theorem DigraphProj.comp_id {W F V E : Type*}
    {Γ' : DirectedMultigraph W F} {Γ : DirectedMultigraph V E} (π : DigraphProj Γ' Γ) :
    π.comp (DigraphProj.id Γ') = π := by ext <;> rfl

/-- Left identity law for `DigraphProj.comp`. -/
@[simp] theorem DigraphProj.id_comp {W F V E : Type*}
    {Γ' : DirectedMultigraph W F} {Γ : DirectedMultigraph V E} (π : DigraphProj Γ' Γ) :
    (DigraphProj.id Γ).comp π = π := by ext <;> rfl

/-- Associativity of `DigraphProj.comp`. -/
theorem DigraphProj.comp_assoc {V₁ E₁ V₂ E₂ V₃ E₃ V₄ E₄ : Type*}
    {Γ₁ : DirectedMultigraph V₁ E₁} {Γ₂ : DirectedMultigraph V₂ E₂}
    {Γ₃ : DirectedMultigraph V₃ E₃} {Γ₄ : DirectedMultigraph V₄ E₄}
    (π₃ : DigraphProj Γ₃ Γ₄) (π₂ : DigraphProj Γ₂ Γ₃) (π₁ : DigraphProj Γ₁ Γ₂) :
    (π₃.comp π₂).comp π₁ = π₃.comp (π₂.comp π₁) := by ext <;> rfl

/-- A weighted directed multigraph `(Γ', wt')` with projection `π : DigraphProj Γ' Γ` is a `k`-fold
covering graph of `(Γ, wt)` if every vertex fiber and every edge fiber has cardinality `k`, edge
weights are preserved under `π`, and `π.mapE` restricts to bijections on both outgoing and incoming
stars at every covering vertex `v'`. -/
def IsKFoldCover {V E W F R : Type*} [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (Γ' : DirectedMultigraph W F) (wt' : F → R) (Γ : DirectedMultigraph V E) (wt : E → R)
    (π : DigraphProj Γ' Γ) (k : ℕ) : Prop :=
  (∀ v : V, (Finset.univ.filter fun v' : W ↦ π.mapV v' = v).card = k) ∧
  (∀ e : E, (Finset.univ.filter fun e' : F ↦ π.mapE e' = e).card = k) ∧
  (∀ e' : F, wt' e' = wt (π.mapE e')) ∧
  ∀ v' : W,
    Set.BijOn π.mapE (Γ'.outEdges v' : Set F) (Γ.outEdges (π.mapV v') : Set E) ∧
    Set.BijOn π.mapE (Γ'.inEdges v' : Set F) (Γ.inEdges (π.mapV v') : Set E)

/-- Definitional expansion of `IsKFoldCover`. -/
theorem isKFoldCover_def {V E W F R : Type*} [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (Γ' : DirectedMultigraph W F) (wt' : F → R) (Γ : DirectedMultigraph V E) (wt : E → R)
    (π : DigraphProj Γ' Γ) (k : ℕ) :
    IsKFoldCover Γ' wt' Γ wt π k ↔
      (∀ v : V, (Finset.univ.filter fun v' : W ↦ π.mapV v' = v).card = k) ∧
      (∀ e : E, (Finset.univ.filter fun e' : F ↦ π.mapE e' = e).card = k) ∧
      (∀ e' : F, wt' e' = wt (π.mapE e')) ∧
      ∀ v' : W,
        Set.BijOn π.mapE (Γ'.outEdges v' : Set F) (Γ.outEdges (π.mapV v') : Set E) ∧
        Set.BijOn π.mapE (Γ'.inEdges v' : Set F) (Γ.inEdges (π.mapV v') : Set E) := Iff.rfl

/-- Logical characterization of `IsKFoldCover`. -/
@[simp, grind =] theorem isKFoldCover_iff {V E W F R : Type*} [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (Γ' : DirectedMultigraph W F) (wt' : F → R) (Γ : DirectedMultigraph V E) (wt : E → R)
    (π : DigraphProj Γ' Γ) (k : ℕ) :
    IsKFoldCover Γ' wt' Γ wt π k ↔
      (∀ v : V, (Finset.univ.filter fun v' : W ↦ π.mapV v' = v).card = k) ∧
      (∀ e : E, (Finset.univ.filter fun e' : F ↦ π.mapE e' = e).card = k) ∧
      (∀ e' : F, wt' e' = wt (π.mapE e')) ∧
      ∀ v' : W,
        Set.BijOn π.mapE (Γ'.outEdges v' : Set F) (Γ.outEdges (π.mapV v') : Set E) ∧
        Set.BijOn π.mapE (Γ'.inEdges v' : Set F) (Γ.inEdges (π.mapV v') : Set E) := Iff.rfl

/-- Local homeomorphism in a `k`-fold cover preserves outgoing star cardinalities. -/
theorem IsKFoldCover.card_outEdges_eq {V E W F R : Type*} [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {Γ' : DirectedMultigraph W F} {wt' : F → R} {Γ : DirectedMultigraph V E} {wt : E → R}
    {π : DigraphProj Γ' Γ} {k : ℕ} (h : IsKFoldCover Γ' wt' Γ wt π k) (v' : W) :
    (Γ'.outEdges v').card = (Γ.outEdges (π.mapV v')).card := by
  obtain ⟨hmaps, hinj, hsurj⟩ := (h.2.2.2 v').1
  exact Finset.card_bij (fun e' _ ↦ π.mapE e') (fun e' he' ↦ hmaps he')
    (fun e₁ he₁ e₂ he₂ heq ↦ hinj he₁ he₂ heq)
    (fun e he ↦ by obtain ⟨e', he', rfl⟩ := hsurj he; exact ⟨e', he', rfl⟩)

/-- Local homeomorphism in a `k`-fold cover preserves incoming star cardinalities. -/
theorem IsKFoldCover.card_inEdges_eq {V E W F R : Type*} [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {Γ' : DirectedMultigraph W F} {wt' : F → R} {Γ : DirectedMultigraph V E} {wt : E → R}
    {π : DigraphProj Γ' Γ} {k : ℕ} (h : IsKFoldCover Γ' wt' Γ wt π k) (v' : W) :
    (Γ'.inEdges v').card = (Γ.inEdges (π.mapV v')).card := by
  obtain ⟨hmaps, hinj, hsurj⟩ := (h.2.2.2 v').2
  exact Finset.card_bij (fun e' _ ↦ π.mapE e') (fun e' he' ↦ hmaps he')
    (fun e₁ he₁ e₂ he₂ heq ↦ hinj he₁ he₂ heq)
    (fun e he ↦ by obtain ⟨e', he', rfl⟩ := hsurj he; exact ⟨e', he', rfl⟩)

/-- In a `k`-fold cover, the weighted outgoing degree at `v'` equals the weighted outgoing degree
at its base vertex `π.mapV v'`. -/
theorem IsKFoldCover.sum_outEdges_wt_eq {V E W F R : Type*} [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W] [AddCommMonoid R]
    {Γ' : DirectedMultigraph W F} {wt' : F → R} {Γ : DirectedMultigraph V E} {wt : E → R}
    {π : DigraphProj Γ' Γ} {k : ℕ} (h : IsKFoldCover Γ' wt' Γ wt π k) (v' : W) :
    ∑ e' ∈ Γ'.outEdges v', wt' e' = ∑ e ∈ Γ.outEdges (π.mapV v'), wt e := by
  obtain ⟨hmaps, hinj, hsurj⟩ := (h.2.2.2 v').1
  exact Finset.sum_bij (fun e' _ ↦ π.mapE e') (fun e' he' ↦ hmaps he')
    (fun e₁ he₁ e₂ he₂ heq ↦ hinj he₁ he₂ heq)
    (fun e he ↦ by obtain ⟨e', he', rfl⟩ := hsurj he; exact ⟨e', he', rfl⟩)
    (fun e' _ ↦ h.2.2.1 e')

/-- A directed multigraph whose underlying undirected multigraph is disconnected admits no rooted
in-arborescences. -/
theorem not_isInArborescence_of_not_connected {W F : Type*} {Γ' : DirectedMultigraph W F}
    (hnc : ¬ Γ'.toGraph.Connected) (v' : W) (T : Finset F) :
    ¬ Γ'.IsInArborescence v' T := by
  intro hT
  have hTree : (Γ'.restrictGraph T).IsTree :=
    ((Γ'.isInArborescence_iff_isTree_and_outdeg v' T).mp hT).1
  have hle : Γ'.restrictGraph T ≤ Γ'.toGraph :=
    { vertexSet_mono := by rw [Γ'.restrictGraph_vertexSet, Γ'.toGraph_vertexSet]
      isLink_mono := fun e x y h ↦
        (Γ'.toGraph_isLink e x y).mpr ((Γ'.restrictGraph_isLink T e x y).mp h).2 }
  have hconn : Γ'.toGraph.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have hveq : V(Γ'.restrictGraph T) = V(Γ'.toGraph) := by
      rw [Γ'.restrictGraph_vertexSet, Γ'.toGraph_vertexSet]
    rw [← hveq]
    exact ⟨hTree.nonempty, fun x y hx hy ↦ (hTree.connected.reachable hx hy).mono hle⟩
  exact hnc hconn

/-- On a directed multigraph whose underlying undirected multigraph is disconnected, the weighted
arborescence sum `arborescenceWeightSum` vanishes at every root. -/
theorem arborescenceWeightSum_eq_zero_of_not_connected {W F R : Type*} [Fintype F] [CommRing R]
    {Γ' : DirectedMultigraph W F} (hnc : ¬ Γ'.toGraph.Connected) (wt' : F → R) (v' : W) :
    Γ'.arborescenceWeightSum wt' v' = 0 := by
  classical
  rw [DirectedMultigraph.arborescenceWeightSum_def]
  exact Finset.sum_eq_zero fun T hT ↦
    absurd (Finset.mem_filter.mp hT).2 (not_isInArborescence_of_not_connected hnc v' T)

/-- Derived `k`-fold covering digraph associated to a base digraph `Γ` and permutation-voltage
assignment `ν : E → Equiv.Perm (Fin k)`, with vertex type `V × Fin k` and edge `(e, x)` directed
from `(Γ.src e, x)` to `(Γ.tgt e, ν e x)`. -/
def derivedGraph {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) : DirectedMultigraph (V × Fin k) (E × Fin k) where
  src p := (Γ.src p.1, p.2); tgt p := (Γ.tgt p.1, ν p.1 p.2)

/-- Definitional expansion of `derivedGraph`. -/
theorem derivedGraph_def {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) :
    derivedGraph Γ ν =
      { src := fun p ↦ (Γ.src p.1, p.2), tgt := fun p ↦ (Γ.tgt p.1, ν p.1 p.2) } := rfl

/-- Source vertex of `(e, x)` in `derivedGraph Γ ν`. -/
@[simp, grind =] theorem derivedGraph_src {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) (p : E × Fin k) :
    (derivedGraph Γ ν).src p = (Γ.src p.1, p.2) := rfl

/-- Target vertex of `(e, x)` in `derivedGraph Γ ν`. -/
@[simp, grind =] theorem derivedGraph_tgt {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) (p : E × Fin k) :
    (derivedGraph Γ ν).tgt p = (Γ.tgt p.1, ν p.1 p.2) := rfl

/-- Edge weight function on `E × Fin k` lifted from base edge weights `wt : E → R`. -/
def derivedWeight {E R : Type*} {k : ℕ} (wt : E → R) : E × Fin k → R := fun p ↦ wt p.1

/-- Definitional expansion of `derivedWeight`. -/
theorem derivedWeight_def {E R : Type*} {k : ℕ} (wt : E → R) :
    (derivedWeight wt : E × Fin k → R) = fun p ↦ wt p.1 := rfl

/-- Evaluation of `derivedWeight` at `(e, x)`. -/
@[simp, grind =] theorem derivedWeight_apply {E R : Type*} {k : ℕ} (wt : E → R) (p : E × Fin k) :
    derivedWeight wt p = wt p.1 := rfl

/-- Canonical first-coordinate covering projection from `derivedGraph Γ ν` to `Γ`. -/
def derivedProj {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) : DigraphProj (derivedGraph Γ ν) Γ where
  mapV := Prod.fst; mapE := Prod.fst
  map_src := by intro _; rfl
  map_tgt := by intro _; rfl

/-- Definitional expansion of `derivedProj`. -/
theorem derivedProj_def {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) :
    derivedProj Γ ν =
      { mapV := Prod.fst, mapE := Prod.fst,
        map_src := by intro _; rfl, map_tgt := by intro _; rfl } := rfl

/-- Vertex map of `derivedProj`. -/
@[simp, grind =] theorem derivedProj_mapV {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) (p : V × Fin k) :
    (derivedProj Γ ν).mapV p = p.1 := rfl

/-- Edge map of `derivedProj`. -/
@[simp, grind =] theorem derivedProj_mapE {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) (p : E × Fin k) :
    (derivedProj Γ ν).mapE p = p.1 := rfl

/-- Every permutation-voltage derived covering graph `(derivedGraph Γ ν, derivedWeight wt)` with
canonical projection `derivedProj Γ ν` is a `k`-fold cover of `(Γ, wt)`. -/
theorem isKFoldCover_derivedGraph {V E R : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (Γ : DirectedMultigraph V E) (wt : E → R) (k : ℕ)
    (ν : E → Equiv.Perm (Fin k)) :
    IsKFoldCover (derivedGraph Γ ν) (derivedWeight wt) Γ wt (derivedProj Γ ν) k := by
  rw [isKFoldCover_def]
  refine ⟨fun v ↦ ?_, fun e ↦ ?_, fun _ ↦ rfl, fun ⟨v, x⟩ ↦ ⟨?_, ?_⟩⟩
  · have hmap : (Finset.univ.filter fun p : V × Fin k ↦ (derivedProj Γ ν).mapV p = v) =
        (Finset.univ : Finset (Fin k)).map ⟨Prod.mk v, Prod.mk_right_injective v⟩ := by
      ext ⟨u, y⟩; simp [eq_comm]
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hmap : (Finset.univ.filter fun p : E × Fin k ↦ (derivedProj Γ ν).mapE p = e) =
        (Finset.univ : Finset (Fin k)).map ⟨Prod.mk e, Prod.mk_right_injective e⟩ := by
      ext ⟨a, y⟩; simp [eq_comm]
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Finset.mem_coe, DirectedMultigraph.mem_outEdges, derivedGraph_src, Prod.ext_iff,
        derivedProj_mapE, derivedProj_mapV] at hp ⊢
      exact hp.1
    · simp only [Finset.mem_coe, DirectedMultigraph.mem_outEdges, derivedGraph_src, Prod.ext_iff,
        derivedProj_mapE] at hp₁ hp₂ heq
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
    · simp only [Finset.mem_coe, DirectedMultigraph.mem_outEdges, derivedProj_mapV] at he
      exact ⟨(e, x), by simp [he], rfl⟩
  · refine ⟨fun p hp ↦ ?_, fun ⟨e₁, y₁⟩ hp₁ ⟨e₂, y₂⟩ hp₂ heq ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Finset.mem_coe, DirectedMultigraph.mem_inEdges, derivedGraph_tgt, Prod.ext_iff,
        derivedProj_mapE, derivedProj_mapV] at hp ⊢
      exact hp.1
    · simp only [Finset.mem_coe, DirectedMultigraph.mem_inEdges, derivedGraph_tgt, Prod.ext_iff,
        derivedProj_mapE] at hp₁ hp₂ heq
      subst heq
      exact Prod.ext rfl ((ν e₁).injective (hp₁.2.trans hp₂.2.symm))
    · simp only [Finset.mem_coe, DirectedMultigraph.mem_inEdges, derivedProj_mapV] at he
      exact ⟨(e, (ν e).symm x), by simp [he], rfl⟩

/-- Weight-preserving isomorphism between two weighted directed multigraphs `(Γ₁, wt₁)` and
`(Γ₂, wt₂)`. -/
@[ext]
structure WeightedDigraphIso {V₁ E₁ V₂ E₂ R : Type*}
    (Γ₁ : DirectedMultigraph V₁ E₁) (wt₁ : E₁ → R)
    (Γ₂ : DirectedMultigraph V₂ E₂) (wt₂ : E₂ → R) where
  /-- Equivalence on vertices. -/
  equivV : V₁ ≃ V₂
  /-- Equivalence on edges. -/
  equivE : E₁ ≃ E₂
  /-- Commutation with source maps. -/
  map_src : ∀ e : E₁, Γ₂.src (equivE e) = equivV (Γ₁.src e)
  /-- Commutation with target maps. -/
  map_tgt : ∀ e : E₁, Γ₂.tgt (equivE e) = equivV (Γ₁.tgt e)
  /-- Preservation of edge weights. -/
  map_wt : ∀ e : E₁, wt₂ (equivE e) = wt₁ e

/-- Symmetric inverse of a weight-preserving digraph isomorphism. -/
def WeightedDigraphIso.symm {V₁ E₁ V₂ E₂ R : Type*}
    {Γ₁ : DirectedMultigraph V₁ E₁} {wt₁ : E₁ → R}
    {Γ₂ : DirectedMultigraph V₂ E₂} {wt₂ : E₂ → R}
    (iso : WeightedDigraphIso Γ₁ wt₁ Γ₂ wt₂) :
    WeightedDigraphIso Γ₂ wt₂ Γ₁ wt₁ where
  equivV := iso.equivV.symm
  equivE := iso.equivE.symm
  map_src := by
    intro e₂; apply iso.equivV.injective
    rw [iso.equivV.apply_symm_apply, ← iso.map_src, iso.equivE.apply_symm_apply]
  map_tgt := by
    intro e₂; apply iso.equivV.injective
    rw [iso.equivV.apply_symm_apply, ← iso.map_tgt, iso.equivE.apply_symm_apply]
  map_wt := by intro e₂; rw [← iso.map_wt (iso.equivE.symm e₂), iso.equivE.apply_symm_apply]

/-- Any weight-preserving digraph isomorphism preserves weighted outgoing degrees. -/
theorem WeightedDigraphIso.sum_outEdges_wt_eq {V₁ E₁ V₂ E₂ R : Type*}
    [Fintype E₁] [Fintype E₂] [DecidableEq V₁] [DecidableEq V₂] [AddCommMonoid R]
    {Γ₁ : DirectedMultigraph V₁ E₁} {wt₁ : E₁ → R}
    {Γ₂ : DirectedMultigraph V₂ E₂} {wt₂ : E₂ → R}
    (iso : WeightedDigraphIso Γ₁ wt₁ Γ₂ wt₂) (u : V₁) :
    ∑ e₂ ∈ Γ₂.outEdges (iso.equivV u), wt₂ e₂ = ∑ e₁ ∈ Γ₁.outEdges u, wt₁ e₁ := by
  refine (Finset.sum_bij (fun e₁ _ ↦ iso.equivE e₁)
    (fun e₁ he₁ ↦ ?_) (fun _ _ _ _ h ↦ iso.equivE.injective h) (fun e₂ he₂ ↦ ?_)
    (fun e₁ _ ↦ (iso.map_wt e₁).symm)).symm
  · simp only [DirectedMultigraph.mem_outEdges] at he₁ ⊢; rw [iso.map_src, he₁]
  · simp only [DirectedMultigraph.mem_outEdges] at he₂
    refine ⟨iso.equivE.symm e₂, ?_, iso.equivE.apply_symm_apply e₂⟩
    rw [DirectedMultigraph.mem_outEdges]
    apply iso.equivV.injective
    rw [← iso.map_src, iso.equivE.apply_symm_apply, he₂]

private theorem WeightedDigraphIso.isInArborescence_map {V₁ E₁ V₂ E₂ R : Type*}
    {Γ₁ : DirectedMultigraph V₁ E₁} {wt₁ : E₁ → R}
    {Γ₂ : DirectedMultigraph V₂ E₂} {wt₂ : E₂ → R}
    (iso : WeightedDigraphIso Γ₁ wt₁ Γ₂ wt₂) {v : V₁} {T : Finset E₁}
    (hT : Γ₁.IsInArborescence v T) :
    Γ₂.IsInArborescence (iso.equivV v) (T.map iso.equivE.toEmbedding) := by
  rw [DirectedMultigraph.isInArborescence_def] at hT ⊢
  obtain ⟨h0, huniq, hreach⟩ := hT
  refine ⟨fun e₂ he₂ hs₂ ↦ ?_, fun w hw ↦ ?_, fun w ↦ ?_⟩
  · rcases Finset.mem_map.mp he₂ with ⟨e₁, he₁, rfl⟩
    exact h0 e₁ he₁ (iso.equivV.injective (by rw [← iso.map_src]; exact hs₂))
  · have hv' : iso.equivV.symm w ≠ v := fun h ↦ hw (by rw [← h]; simp)
    obtain ⟨e₁, ⟨he₁, hs₁⟩, hu₁⟩ := huniq (iso.equivV.symm w) hv'
    refine ⟨iso.equivE e₁, ⟨Finset.mem_map_of_mem _ he₁, by rw [iso.map_src, hs₁]; simp⟩,
      fun e₂ ⟨he₂, hs₂⟩ ↦ ?_⟩
    rcases Finset.mem_map.mp he₂ with ⟨e₁', he₁', rfl⟩
    dsimp only [Equiv.coe_toEmbedding] at hs₂ ⊢
    congr 1
    exact hu₁ e₁' ⟨he₁', iso.equivV.injective (by rw [← iso.map_src, hs₂]; simp)⟩
  · have hr : ∀ {a b : V₁}, Γ₁.ReachesIn T a b →
        Γ₂.ReachesIn (T.map iso.equivE.toEmbedding) (iso.equivV a) (iso.equivV b) := by
      intro a b hab
      rw [DirectedMultigraph.reachesIn_def] at hab ⊢
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨e₁, he₁, hs₁, ht₁⟩
        exact ih.tail ⟨iso.equivE e₁, Finset.mem_map_of_mem _ he₁,
          by rw [iso.map_src, hs₁], by rw [iso.map_tgt, ht₁]⟩
    simpa using hr (hreach (iso.equivV.symm w))

/-- Any weight-preserving digraph isomorphism preserves `arborescenceWeightSum` at corresponding
roots. -/
theorem WeightedDigraphIso.arborescenceWeightSum_eq {V₁ E₁ V₂ E₂ R : Type*}
    [Fintype E₁] [Fintype E₂] [CommRing R]
    {Γ₁ : DirectedMultigraph V₁ E₁} {wt₁ : E₁ → R}
    {Γ₂ : DirectedMultigraph V₂ E₂} {wt₂ : E₂ → R}
    (iso : WeightedDigraphIso Γ₁ wt₁ Γ₂ wt₂) (v : V₁) :
    Γ₂.arborescenceWeightSum wt₂ (iso.equivV v) = Γ₁.arborescenceWeightSum wt₁ v := by
  classical
  rw [DirectedMultigraph.arborescenceWeightSum_def, DirectedMultigraph.arborescenceWeightSum_def]
  refine (Finset.sum_bij (fun T _ ↦ T.map iso.equivE.toEmbedding)
    (fun T hT ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      iso.isInArborescence_map (Finset.mem_filter.mp hT).2⟩)
    (fun T₁ _ T₂ _ hEq ↦ Finset.ext fun e₁ ↦ by
      simpa using Finset.ext_iff.mp hEq (iso.equivE e₁))
    (fun T₂ hT₂ ↦ ?_) (fun T _ ↦ ?_)).symm
  · let T₁ := T₂.map iso.equivE.symm.toEmbedding
    refine ⟨T₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext e₂; simp [T₁]⟩
    simpa [WeightedDigraphIso.symm, T₁] using
      iso.symm.isInArborescence_map (Finset.mem_filter.mp hT₂).2
  · rw [Finset.prod_map]; exact Finset.prod_congr rfl fun e₁ _ ↦ (iso.map_wt e₁).symm

/-- Bundled covering isomorphism between two weighted covering digraphs `(Γ₁, wt₁, π₁)` and
`(Γ₂, wt₂, π₂)` of a common base digraph `Γ`. -/
@[ext]
structure DigraphCoverIso {V E R W₁ F₁ W₂ F₂ : Type*} {Γ : DirectedMultigraph V E}
    (Γ₁ : DirectedMultigraph W₁ F₁) (wt₁ : F₁ → R) (π₁ : DigraphProj Γ₁ Γ)
    (Γ₂ : DirectedMultigraph W₂ F₂) (wt₂ : F₂ → R) (π₂ : DigraphProj Γ₂ Γ) where
  /-- Equivalence on covering vertices. -/
  equivV : W₁ ≃ W₂
  /-- Equivalence on covering edges. -/
  equivE : F₁ ≃ F₂
  /-- Commutation with covering source maps. -/
  map_src : ∀ e : F₁, Γ₂.src (equivE e) = equivV (Γ₁.src e)
  /-- Commutation with covering target maps. -/
  map_tgt : ∀ e : F₁, Γ₂.tgt (equivE e) = equivV (Γ₁.tgt e)
  /-- Preservation of covering edge weights. -/
  map_wt : ∀ e : F₁, wt₂ (equivE e) = wt₁ e
  /-- Compatibility with vertex projections to `Γ`. -/
  proj_mapV : ∀ v : W₁, π₂.mapV (equivV v) = π₁.mapV v
  /-- Compatibility with edge projections to `Γ`. -/
  proj_mapE : ∀ e : F₁, π₂.mapE (equivE e) = π₁.mapE e

/-- Underlying unprojected weight-preserving digraph isomorphism of a `DigraphCoverIso`. -/
def DigraphCoverIso.toWeightedDigraphIso {V E R W₁ F₁ W₂ F₂ : Type*} {Γ : DirectedMultigraph V E}
    {Γ₁ : DirectedMultigraph W₁ F₁} {wt₁ : F₁ → R} {π₁ : DigraphProj Γ₁ Γ}
    {Γ₂ : DirectedMultigraph W₂ F₂} {wt₂ : F₂ → R} {π₂ : DigraphProj Γ₂ Γ}
    (iso : DigraphCoverIso Γ₁ wt₁ π₁ Γ₂ wt₂ π₂) : WeightedDigraphIso Γ₁ wt₁ Γ₂ wt₂ :=
  ⟨iso.equivV, iso.equivE, iso.map_src, iso.map_tgt, iso.map_wt⟩

/-- Reflexive covering isomorphism. -/
def DigraphCoverIso.refl {V E R W F : Type*} {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) (π : DigraphProj Γ' Γ) :
    DigraphCoverIso Γ' wt' π Γ' wt' π where
  equivV := Equiv.refl W
  equivE := Equiv.refl F
  map_src := by intro _; rfl
  map_tgt := by intro _; rfl
  map_wt := by intro _; rfl
  proj_mapV := by intro _; rfl
  proj_mapE := by intro _; rfl

/-- Symmetric inverse of a covering isomorphism. -/
def DigraphCoverIso.symm {V E R W₁ F₁ W₂ F₂ : Type*} {Γ : DirectedMultigraph V E}
    {Γ₁ : DirectedMultigraph W₁ F₁} {wt₁ : F₁ → R} {π₁ : DigraphProj Γ₁ Γ}
    {Γ₂ : DirectedMultigraph W₂ F₂} {wt₂ : F₂ → R} {π₂ : DigraphProj Γ₂ Γ}
    (iso : DigraphCoverIso Γ₁ wt₁ π₁ Γ₂ wt₂ π₂) :
    DigraphCoverIso Γ₂ wt₂ π₂ Γ₁ wt₁ π₁ where
  equivV := iso.equivV.symm
  equivE := iso.equivE.symm
  map_src := iso.toWeightedDigraphIso.symm.map_src
  map_tgt := iso.toWeightedDigraphIso.symm.map_tgt
  map_wt := iso.toWeightedDigraphIso.symm.map_wt
  proj_mapV := by intro v₂; rw [← iso.proj_mapV (iso.equivV.symm v₂), iso.equivV.apply_symm_apply]
  proj_mapE := by intro e₂; rw [← iso.proj_mapE (iso.equivE.symm e₂), iso.equivE.apply_symm_apply]

/-- Transitive composition of covering isomorphisms. -/
def DigraphCoverIso.trans {V E R W₁ F₁ W₂ F₂ W₃ F₃ : Type*} {Γ : DirectedMultigraph V E}
    {Γ₁ : DirectedMultigraph W₁ F₁} {wt₁ : F₁ → R} {π₁ : DigraphProj Γ₁ Γ}
    {Γ₂ : DirectedMultigraph W₂ F₂} {wt₂ : F₂ → R} {π₂ : DigraphProj Γ₂ Γ}
    {Γ₃ : DirectedMultigraph W₃ F₃} {wt₃ : F₃ → R} {π₃ : DigraphProj Γ₃ Γ}
    (iso₁ : DigraphCoverIso Γ₁ wt₁ π₁ Γ₂ wt₂ π₂)
    (iso₂ : DigraphCoverIso Γ₂ wt₂ π₂ Γ₃ wt₃ π₃) :
    DigraphCoverIso Γ₁ wt₁ π₁ Γ₃ wt₃ π₃ where
  equivV := iso₁.equivV.trans iso₂.equivV
  equivE := iso₁.equivE.trans iso₂.equivE
  map_src := by intro e; simp [iso₂.map_src, iso₁.map_src]
  map_tgt := by intro e; simp [iso₂.map_tgt, iso₁.map_tgt]
  map_wt := by intro e; simp [iso₂.map_wt, iso₁.map_wt]
  proj_mapV := by intro v; simp [iso₂.proj_mapV, iso₁.proj_mapV]
  proj_mapE := by intro e; simp [iso₂.proj_mapE, iso₁.proj_mapE]

/-- Any covering isomorphism preserves `arborescenceWeightSum` at corresponding vertices. -/
theorem DigraphCoverIso.arborescenceWeightSum_eq {V E R W₁ F₁ W₂ F₂ : Type*}
    [Fintype F₁] [Fintype F₂] [CommRing R] {Γ : DirectedMultigraph V E}
    {Γ₁ : DirectedMultigraph W₁ F₁} {wt₁ : F₁ → R} {π₁ : DigraphProj Γ₁ Γ}
    {Γ₂ : DirectedMultigraph W₂ F₂} {wt₂ : F₂ → R} {π₂ : DigraphProj Γ₂ Γ}
    (iso : DigraphCoverIso Γ₁ wt₁ π₁ Γ₂ wt₂ π₂) (v : W₁) :
    Γ₂.arborescenceWeightSum wt₂ (iso.equivV v) = Γ₁.arborescenceWeightSum wt₁ v :=
  iso.toWeightedDigraphIso.arborescenceWeightSum_eq v

/-- **Gross–Tucker Theorem** for weighted directed multigraph coverings: every `k`-fold cover
`(Γ', wt', π)` of `(Γ, wt)` is isomorphic as a weighted covering digraph to a permutation-voltage
derived covering graph `(derivedGraph Γ ν, derivedWeight wt, derivedProj Γ ν)` for some voltage
assignment `ν : E → Equiv.Perm (Fin k)`. -/
theorem exists_derivedGraph_iso_of_isKFoldCover {V E W F R : Type*}
    [Fintype E] [Fintype W] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq W]
    {Γ' : DirectedMultigraph W F} {wt' : F → R} {Γ : DirectedMultigraph V E} {wt : E → R}
    {π : DigraphProj Γ' Γ} {k : ℕ} (hcov : IsKFoldCover Γ' wt' Γ wt π k) :
    ∃ ν : E → Equiv.Perm (Fin k),
      Nonempty (DigraphCoverIso Γ' wt' π
        (derivedGraph Γ ν) (derivedWeight wt) (derivedProj Γ ν)) := by
  classical
  have hcard_fiber (v : V) : Fintype.card {v' : W // π.mapV v' = v} = k := by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun v' : W ↦ π.mapV v' = v) (fun _ ↦ by simp)]
    exact hcov.1 v
  let φV : ∀ v : V, {v' : W // π.mapV v' = v} ≃ Fin k :=
    fun v ↦ Fintype.equivFinOfCardEq (hcard_fiber v)
  have hφV_eq (u : W) (v : V) (hu : π.mapV u = v) :
      (π.mapV u, φV (π.mapV u) ⟨u, rfl⟩) = (v, φV v ⟨u, hu⟩) := by subst hu; rfl
  let equivV : W ≃ V × Fin k :=
    { toFun := fun v' ↦ (π.mapV v', φV (π.mapV v') ⟨v', rfl⟩)
      invFun := fun p ↦ ((φV p.1).symm p.2).1
      left_inv := fun v' ↦ by simp
      right_inv := fun ⟨v, x⟩ ↦
        (hφV_eq ((φV v).symm x).1 v ((φV v).symm x).2).trans
          (Prod.ext rfl ((φV v).apply_symm_apply x)) }
  have hequivV_fst (v' : W) : (equivV v').1 = π.mapV v' := rfl
  have hsymm_mapV (v : V) (x : Fin k) : π.mapV (equivV.symm (v, x)) = v := by
    change (equivV (equivV.symm (v, x))).1 = v; rw [equivV.apply_symm_apply]
  have hex_lift (e : E) (x : Fin k) :
      ∃ e' : F, e' ∈ Γ'.outEdges (equivV.symm (Γ.src e, x)) ∧ π.mapE e' = e :=
    (hcov.2.2.2 (equivV.symm (Γ.src e, x))).1.2.2
      (by rw [Finset.mem_coe, DirectedMultigraph.mem_outEdges, hsymm_mapV])
  let liftE : E → Fin k → F := fun e x ↦ Classical.choose (hex_lift e x)
  have hlift_mem (e : E) (x : Fin k) := (Classical.choose_spec (hex_lift e x)).1
  have hlift_src (e : E) (x : Fin k) := (Γ'.mem_outEdges _ _).mp (hlift_mem e x)
  have hlift_mapE (e : E) (x : Fin k) := (Classical.choose_spec (hex_lift e x)).2
  have hlift_uniq (e : E) (x : Fin k) (e' : F)
      (hs : Γ'.src e' = equivV.symm (Γ.src e, x)) (hm : π.mapE e' = e) : e' = liftE e x :=
    (hcov.2.2.2 (equivV.symm (Γ.src e, x))).1.2.1
      ((Γ'.mem_outEdges _ _).mpr hs) (hlift_mem e x) (hm.trans (hlift_mapE e x).symm)
  have hlift_tgt_fst (e : E) (x : Fin k) : (equivV (Γ'.tgt (liftE e x))).1 = Γ.tgt e := by
    rw [hequivV_fst, ← π.map_tgt, hlift_mapE]
  let ν_fun : E → Fin k → Fin k := fun e x ↦ (equivV (Γ'.tgt (liftE e x))).2
  have hinj_ν (e : E) : Function.Injective (ν_fun e) := by
    intro x₁ x₂ hEq
    have hw : Γ'.tgt (liftE e x₁) = Γ'.tgt (liftE e x₂) := equivV.injective
      (Prod.ext ((hlift_tgt_fst e x₁).trans (hlift_tgt_fst e x₂).symm) hEq)
    let w' := Γ'.tgt (liftE e x₂)
    have he_eq : liftE e x₁ = liftE e x₂ :=
      (hcov.2.2.2 w').2.2.1 ((Γ'.mem_inEdges w' _).mpr hw) ((Γ'.mem_inEdges w' _).mpr rfl)
        ((hlift_mapE e x₁).trans (hlift_mapE e x₂).symm)
    have hsrc_eq : (Γ.src e, x₁) = (Γ.src e, x₂) := by
      calc (Γ.src e, x₁) = equivV (Γ'.src (liftE e x₁)) := by rw [hlift_src]; simp
        _ = equivV (Γ'.src (liftE e x₂)) := by rw [he_eq]
        _ = (Γ.src e, x₂) := by rw [hlift_src]; simp
    exact congrArg Prod.snd hsrc_eq
  let ν : E → Equiv.Perm (Fin k) :=
    fun e ↦ Equiv.ofBijective (ν_fun e) (Finite.injective_iff_bijective.mp (hinj_ν e))
  let equivE : F ≃ E × Fin k :=
    { toFun := fun e' ↦ (π.mapE e', (equivV (Γ'.src e')).2)
      invFun := fun p ↦ liftE p.1 p.2
      left_inv := fun e' ↦ (hlift_uniq (π.mapE e') (equivV (Γ'.src e')).2 e'
        (equivV.injective (by rw [equivV.apply_symm_apply]; exact Prod.ext (π.map_src e').symm rfl))
        rfl).symm
      right_inv := fun ⟨e, x⟩ ↦ Prod.ext (hlift_mapE e x)
        (by dsimp only; rw [hlift_src, equivV.apply_symm_apply]) }
  refine ⟨ν, ⟨{
    equivV := equivV, equivE := equivE
    map_src := fun e' ↦ Prod.ext (π.map_src e') rfl
    map_tgt := fun e' ↦ by
      have he' : e' = liftE (π.mapE e') (equivV (Γ'.src e')).2 := (equivE.left_inv e').symm
      refine Prod.ext (π.map_tgt e') ?_
      change ν_fun (π.mapE e') (equivV (Γ'.src e')).2 = (equivV (Γ'.tgt e')).2
      dsimp only [ν_fun]; rw [← he']
    map_wt := fun e' ↦ (hcov.2.2.1 e').symm
    proj_mapV := fun _ ↦ rfl, proj_mapE := fun _ ↦ rfl }⟩⟩

end CoveringGraphs

/-! ### Counterexample: Equal Star Cardinalities Do Not Imply `k`-Fold Covering -/

section ErrataCounterexample

/-- Base directed graph on `Fin 3` with `4` edges (`0 → 1`, `0 → 2`, `1 → 0`, `2 → 0`) for the
star-cardinality vs local-homeomorphism counterexample. -/
def errataBaseGraph : DirectedMultigraph (Fin 3) (Fin 4) where
  src := ![0, 0, 1, 2]
  tgt := ![1, 2, 0, 0]

/-- Strictly positive integer edge weights `(1, 2, 1, 1)` on `errataBaseGraph`. -/
def errataBaseWeight : Fin 4 → ℤ := ![1, 2, 1, 1]

/-- Candidate covering directed graph on `Fin 3 × Fin 2` with `8` edges `Fin 4 × Fin 2`, where
both lifts of `0 → 1` leave `(0, 0)` and both lifts of `0 → 2` leave `(0, 1)`. -/
def errataCoverGraph : DirectedMultigraph (Fin 3 × Fin 2) (Fin 4 × Fin 2) where
  src p := match p.1 with | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, p.2) | 3 => (2, p.2)
  tgt p := match p.1 with | 0 => (1, p.2) | 1 => (2, p.2) | 2 => (0, p.2) | 3 => (0, p.2)

/-- Edge weights on `errataCoverGraph` inherited from `errataBaseWeight` along `Prod.fst`. -/
def errataCoverWeight : Fin 4 × Fin 2 → ℤ := fun p ↦ errataBaseWeight p.1

/-- First-coordinate digraph projection from `errataCoverGraph` to `errataBaseGraph`. -/
def errataProj : DigraphProj errataCoverGraph errataBaseGraph where
  mapV := Prod.fst
  mapE := Prod.fst
  map_src := by rintro ⟨e, _⟩; fin_cases e <;> rfl
  map_tgt := by rintro ⟨e, _⟩; fin_cases e <;> rfl

private theorem errataBase_reaches_all (u w : Fin 3) :
    errataBaseGraph.ReachesIn Finset.univ u w := by
  have step (e : Fin 4) := DirectedMultigraph.ReachesIn.single (G := errataBaseGraph)
    (Finset.mem_univ e)
  have hu0 : errataBaseGraph.ReachesIn Finset.univ u 0 := by
    fin_cases u <;> [exact DirectedMultigraph.ReachesIn.refl _ _ 0; exact step 2; exact step 3]
  have h0w : errataBaseGraph.ReachesIn Finset.univ 0 w := by
    fin_cases w <;> [exact DirectedMultigraph.ReachesIn.refl _ _ 0; exact step 0; exact step 1]
  exact hu0.trans h0w

private theorem errataCover_reaches_all (u w : Fin 3 × Fin 2) :
    errataCoverGraph.ReachesIn Finset.univ u w := by
  have step (e : Fin 4 × Fin 2) := DirectedMultigraph.ReachesIn.single (G := errataCoverGraph)
    (Finset.mem_univ e)
  have h_01_00 := (step (1, 0)).trans (step (3, 0))
  have h_00_01 := (step (0, 1)).trans (step (2, 1))
  have hu : errataCoverGraph.ReachesIn Finset.univ u (0, 0) := by
    rcases u with ⟨i, s⟩; fin_cases i <;> fin_cases s <;>
      [exact DirectedMultigraph.ReachesIn.refl _ _ (0, 0); exact h_01_00; exact step (2, 0);
       exact (step (2, 1)).trans h_01_00; exact step (3, 0); exact (step (3, 1)).trans h_01_00]
  have hw : errataCoverGraph.ReachesIn Finset.univ (0, 0) w := by
    rcases w with ⟨i, s⟩; fin_cases i <;> fin_cases s <;>
      [exact DirectedMultigraph.ReachesIn.refl _ _ (0, 0); exact h_00_01; exact step (0, 0);
       exact step (0, 1); exact h_00_01.trans (step (1, 0)); exact h_00_01.trans (step (1, 1))]
  exact hu.trans hw

private theorem arborescenceWeightSum_eq_prod_of_unique {V E R : Type*} [Fintype E] [CommRing R]
    {G : DirectedMultigraph V E} {r : V} {T₀ : Finset E} (wt : E → R)
    (hT₀ : G.IsInArborescence r T₀) (huniq : ∀ T : Finset E, G.IsInArborescence r T → T = T₀) :
    G.arborescenceWeightSum wt r = ∏ e ∈ T₀, wt e := by
  classical
  rw [DirectedMultigraph.arborescenceWeightSum_def, Finset.sum_eq_single T₀]
  · intro T hT hne; exact absurd (huniq T (Finset.mem_filter.mp hT).2) hne
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩) hnot

private theorem errataBase_arborescenceWeightSum_zero :
    errataBaseGraph.arborescenceWeightSum errataBaseWeight 0 = 1 := by
  have hT₀ : errataBaseGraph.IsInArborescence 0 ({2, 3} : Finset (Fin 4)) := by
    rw [DirectedMultigraph.isInArborescence_def]
    refine ⟨fun e he ↦ by fin_cases e <;> first | decide | exact absurd he (by decide),
      fun v hv ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> [exact absurd rfl hv;
        exact ⟨2, ⟨by decide, rfl⟩,
          fun e ⟨_, hs⟩ ↦ by fin_cases e <;> first | rfl | exact absurd hs (by decide)⟩;
        exact ⟨3, ⟨by decide, rfl⟩,
          fun e ⟨_, hs⟩ ↦ by fin_cases e <;> first | rfl | exact absurd hs (by decide)⟩]
    · fin_cases v <;> [exact DirectedMultigraph.ReachesIn.refl _ _ 0;
        exact DirectedMultigraph.ReachesIn.single (G := errataBaseGraph) (e := 2) (by decide);
        exact DirectedMultigraph.ReachesIn.single (G := errataBaseGraph) (e := 3) (by decide)]
  rw [arborescenceWeightSum_eq_prod_of_unique errataBaseWeight hT₀]
  · rw [Finset.prod_pair (by decide)]; rfl
  · intro T hT
    rw [DirectedMultigraph.isInArborescence_def] at hT
    obtain ⟨h0, huniq, -⟩ := hT
    obtain ⟨e₁, ⟨he₁, hs₁⟩, -⟩ := huniq 1 (by decide)
    obtain ⟨e₂, ⟨he₂, hs₂⟩, -⟩ := huniq 2 (by decide)
    have he₁_eq : e₁ = 2 := by fin_cases e₁ <;> first | rfl | exact absurd hs₁ (by decide)
    have he₂_eq : e₂ = 3 := by fin_cases e₂ <;> first | rfl | exact absurd hs₂ (by decide)
    subst he₁_eq he₂_eq; ext e; fin_cases e
    · exact iff_of_false (fun he ↦ h0 0 he rfl) (by decide)
    · exact iff_of_false (fun he ↦ h0 1 he rfl) (by decide)
    · simp [he₁]
    · simp [he₂]

private theorem errataCover_unique_src_of_ge_two {i : Fin 3} (hi : i ≠ 0) (s : Fin 2)
    (e : Fin 4 × Fin 2) (hs : errataCoverGraph.src e = (i, s)) :
    e = (if i = 1 then 2 else 3, s) := by
  rcases e with ⟨a, b⟩
  fin_cases i <;> [exact absurd rfl hi; skip; skip] <;>
    fin_cases s <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hs (by decide)

private theorem errataCover_arborescenceWeightSum_00 :
    errataCoverGraph.arborescenceWeightSum errataCoverWeight (0, 0) = 2 := by
  let T₀ : Finset (Fin 4 × Fin 2) := {(1, 0), (2, 0), (2, 1), (3, 0), (3, 1)}
  have hT₀ : errataCoverGraph.IsInArborescence (0, 0) T₀ := by
    rw [DirectedMultigraph.isInArborescence_def]
    refine ⟨fun ⟨i, s⟩ he ↦ by fin_cases i <;> fin_cases s <;>
        first | exact absurd he (by decide) | decide,
      fun ⟨i, s⟩ hv ↦ ?_, fun ⟨i, s⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases s <;>
        [exact absurd rfl hv;
         exact ⟨(1, 0), ⟨by decide, rfl⟩, fun ⟨a, b⟩ ⟨he, hs⟩ ↦ by
           fin_cases a <;> fin_cases b <;>
             first | rfl | exact absurd he (by decide) | exact absurd hs (by decide)⟩;
         exact ⟨(2, 0), ⟨by decide, rfl⟩,
           fun e ⟨_, hs⟩ ↦ errataCover_unique_src_of_ge_two (by decide) 0 e hs⟩;
         exact ⟨(2, 1), ⟨by decide, rfl⟩,
           fun e ⟨_, hs⟩ ↦ errataCover_unique_src_of_ge_two (by decide) 1 e hs⟩;
         exact ⟨(3, 0), ⟨by decide, rfl⟩,
           fun e ⟨_, hs⟩ ↦ errataCover_unique_src_of_ge_two (by decide) 0 e hs⟩;
         exact ⟨(3, 1), ⟨by decide, rfl⟩,
           fun e ⟨_, hs⟩ ↦ errataCover_unique_src_of_ge_two (by decide) 1 e hs⟩]
    · have mk (e : Fin 4 × Fin 2) (he : e ∈ T₀) :=
        DirectedMultigraph.ReachesIn.single (G := errataCoverGraph) he
      fin_cases i <;> fin_cases s <;>
        [exact DirectedMultigraph.ReachesIn.refl _ _ (0, 0);
         exact (mk (1, 0) (by decide)).trans (mk (3, 0) (by decide));
         exact mk (2, 0) (by decide);
         exact (mk (2, 1) (by decide)).trans
           ((mk (1, 0) (by decide)).trans (mk (3, 0) (by decide)));
         exact mk (3, 0) (by decide);
         exact (mk (3, 1) (by decide)).trans
           ((mk (1, 0) (by decide)).trans (mk (3, 0) (by decide)))]
  rw [arborescenceWeightSum_eq_prod_of_unique errataCoverWeight hT₀]
  · simp [T₀, errataCoverWeight, errataBaseWeight]
  · intro T hT
    rw [DirectedMultigraph.isInArborescence_def] at hT
    obtain ⟨h0, huniq, hreach⟩ := hT
    have hforced (i : Fin 3) (hi : i ≠ 0) (s : Fin 2) :
        (if i = 1 then (2 : Fin 4) else 3, s) ∈ T := by
      obtain ⟨e, ⟨he, hs⟩, -⟩ := huniq (i, s) (fun h ↦ hi (congrArg Prod.fst h))
      exact errataCover_unique_src_of_ge_two hi s e hs ▸ he
    have h20 : (2, 0) ∈ T := hforced 1 (by decide) 0
    have h21 : (2, 1) ∈ T := hforced 1 (by decide) 1
    have h30 : (3, 0) ∈ T := hforced 2 (by decide) 0
    have h31 : (3, 1) ∈ T := hforced 2 (by decide) 1
    obtain ⟨⟨a₀, b₀⟩, ⟨he₀₁, hs₀₁⟩, hu₀₁⟩ := huniq (0, 1) (by decide)
    have ha₀ : a₀ = 1 := by
      fin_cases a₀ <;> fin_cases b₀ <;> first | rfl | exact absurd hs₀₁ (by decide)
    subst ha₀
    fin_cases b₀
    · have hn11 : (1, 1) ∉ T := fun h11 ↦ absurd (hu₀₁ (1, 1) ⟨h11, rfl⟩) (by decide)
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        [exact iff_of_false (fun hm ↦ h0 (0, 0) hm rfl) (by decide);
         exact iff_of_false (fun hm ↦ h0 (0, 1) hm rfl) (by decide);
         simpa [T₀] using he₀₁; simp [T₀, hn11];
         simp [T₀, h20]; simp [T₀, h21]; simp [T₀, h30]; simp [T₀, h31]]
    · exfalso
      have hn10 : (1, 0) ∉ T := fun h10 ↦ absurd (hu₀₁ (1, 0) ⟨h10, rfl⟩) (by decide)
      have hmem : (0, 0) ∈ ({(0, 1), (2, 1)} : Set (Fin 3 × Fin 2)) :=
        reachesIn_subset_closed (G := errataCoverGraph) (T := T) (S := {(0, 1), (2, 1)})
          (fun ⟨a, b⟩ he hs ↦ by
            fin_cases a <;> fin_cases b <;>
              [exact absurd hs (by decide); exact absurd hs (by decide);
               exact absurd (by simpa using he) hn10; exact Or.inr rfl;
               exact absurd hs (by decide); exact absurd hs (by decide);
               exact absurd hs (by decide); exact Or.inl rfl])
          (Or.inl rfl) (hreach (0, 1))
      exact absurd hmem (by decide)

private theorem errataCover_arborescenceWeightSum_01 :
    errataCoverGraph.arborescenceWeightSum errataCoverWeight (0, 1) = 1 := by
  let T₁ : Finset (Fin 4 × Fin 2) := {(0, 1), (2, 0), (2, 1), (3, 0), (3, 1)}
  have hT₁ : errataCoverGraph.IsInArborescence (0, 1) T₁ := by
    rw [DirectedMultigraph.isInArborescence_def]
    refine ⟨fun ⟨i, s⟩ he ↦ by fin_cases i <;> fin_cases s <;>
        first | exact absurd he (by decide) | decide,
      fun ⟨i, s⟩ hv ↦ ?_, fun ⟨i, s⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases s <;>
        [exact ⟨(0, 1), ⟨by decide, rfl⟩, fun ⟨a, b⟩ ⟨he, hs⟩ ↦ by
           fin_cases a <;> fin_cases b <;>
             first | rfl | exact absurd he (by decide) | exact absurd hs (by decide)⟩;
         exact absurd rfl hv;
         exact ⟨(2, 0), ⟨by decide, rfl⟩,
           fun e ⟨_, hs⟩ ↦ errataCover_unique_src_of_ge_two (by decide) 0 e hs⟩;
         exact ⟨(2, 1), ⟨by decide, rfl⟩,
           fun e ⟨_, hs⟩ ↦ errataCover_unique_src_of_ge_two (by decide) 1 e hs⟩;
         exact ⟨(3, 0), ⟨by decide, rfl⟩,
           fun e ⟨_, hs⟩ ↦ errataCover_unique_src_of_ge_two (by decide) 0 e hs⟩;
         exact ⟨(3, 1), ⟨by decide, rfl⟩,
           fun e ⟨_, hs⟩ ↦ errataCover_unique_src_of_ge_two (by decide) 1 e hs⟩]
    · have mk (e : Fin 4 × Fin 2) (he : e ∈ T₁) :=
        DirectedMultigraph.ReachesIn.single (G := errataCoverGraph) he
      fin_cases i <;> fin_cases s <;>
        [exact (mk (0, 1) (by decide)).trans (mk (2, 1) (by decide));
         exact DirectedMultigraph.ReachesIn.refl _ _ (0, 1);
         exact (mk (2, 0) (by decide)).trans
           ((mk (0, 1) (by decide)).trans (mk (2, 1) (by decide)));
         exact mk (2, 1) (by decide);
         exact (mk (3, 0) (by decide)).trans
           ((mk (0, 1) (by decide)).trans (mk (2, 1) (by decide)));
         exact mk (3, 1) (by decide)]
  rw [arborescenceWeightSum_eq_prod_of_unique errataCoverWeight hT₁]
  · simp [T₁, errataCoverWeight, errataBaseWeight]
  · intro T hT
    rw [DirectedMultigraph.isInArborescence_def] at hT
    obtain ⟨h0, huniq, hreach⟩ := hT
    have hforced (i : Fin 3) (hi : i ≠ 0) (s : Fin 2) :
        (if i = 1 then (2 : Fin 4) else 3, s) ∈ T := by
      obtain ⟨e, ⟨he, hs⟩, -⟩ := huniq (i, s) (fun h ↦ hi (congrArg Prod.fst h))
      exact errataCover_unique_src_of_ge_two hi s e hs ▸ he
    have h20 : (2, 0) ∈ T := hforced 1 (by decide) 0
    have h21 : (2, 1) ∈ T := hforced 1 (by decide) 1
    have h30 : (3, 0) ∈ T := hforced 2 (by decide) 0
    have h31 : (3, 1) ∈ T := hforced 2 (by decide) 1
    obtain ⟨⟨a₀, b₀⟩, ⟨he₀₀, hs₀₀⟩, hu₀₀⟩ := huniq (0, 0) (by decide)
    have ha₀ : a₀ = 0 := by
      fin_cases a₀ <;> fin_cases b₀ <;> first | rfl | exact absurd hs₀₀ (by decide)
    subst ha₀
    fin_cases b₀
    · exfalso
      have hn01 : (0, 1) ∉ T := fun h01 ↦ absurd (hu₀₀ (0, 1) ⟨h01, rfl⟩) (by decide)
      have hmem : (0, 1) ∈ ({(0, 0), (1, 0)} : Set (Fin 3 × Fin 2)) :=
        reachesIn_subset_closed (G := errataCoverGraph) (T := T) (S := {(0, 0), (1, 0)})
          (fun ⟨a, b⟩ he hs ↦ by
            fin_cases a <;> fin_cases b <;>
              [exact Or.inr rfl; exact absurd (by simpa using he) hn01;
               exact absurd hs (by decide); exact absurd hs (by decide);
               exact Or.inl rfl; exact absurd hs (by decide);
               exact absurd hs (by decide); exact absurd hs (by decide)])
          (Or.inl rfl) (hreach (0, 0))
      exact absurd hmem (by decide)
    · have hn00 : (0, 0) ∉ T := fun h00 ↦ absurd (hu₀₀ (0, 0) ⟨h00, rfl⟩) (by decide)
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
        [simp [T₁, hn00]; simpa [T₁] using he₀₀;
         exact iff_of_false (fun hm ↦ h0 (1, 0) hm rfl) (by decide);
         exact iff_of_false (fun hm ↦ h0 (1, 1) hm rfl) (by decide);
         simp [T₁, h20]; simp [T₁, h21]; simp [T₁, h30]; simp [T₁, h31]]

/-- Complete disproof of the star-cardinality converse for directed covering graphs:
`errataBaseGraph` and `errataCoverGraph` are finite, loopless, simple, strongly connected,
strictly positively weighted digraphs whose projection `errataProj` has `2`-element vertex and edge
fibers, preserves weights, and preserves all outgoing and incoming star cardinalities, yet:
- `errataProj` is not a `2`-fold cover (`¬ IsKFoldCover`);
- `errataCoverGraph` is not isomorphic as a weighted digraph to `derivedGraph errataBaseGraph ν`
  for any permutation-voltage assignment `ν : Fin 4 → Equiv.Perm (Fin 2)`; and
- the weighted arborescence sums over the two lifts `(0, 0)` and `(0, 1)` of `0` are `2` and `1`
  (with base sum `1`), so the covering arborescence ratio is not invariant across lifts of `0`. -/
theorem counterexample_card_stars_not_isKFoldCover :
    (errataBaseGraph.IsLoopless ∧
      Function.Injective (fun e ↦ (errataBaseGraph.src e, errataBaseGraph.tgt e)) ∧
      (∀ u w, errataBaseGraph.ReachesIn Finset.univ u w) ∧
      (∀ e, 0 < errataBaseWeight e)) ∧
    (errataCoverGraph.IsLoopless ∧
      Function.Injective (fun e ↦ (errataCoverGraph.src e, errataCoverGraph.tgt e)) ∧
      (∀ u w, errataCoverGraph.ReachesIn Finset.univ u w) ∧
      (∀ e', 0 < errataCoverWeight e')) ∧
    ((∀ v : Fin 3, (Finset.univ.filter fun v' ↦ errataProj.mapV v' = v).card = 2) ∧
      (∀ e : Fin 4, (Finset.univ.filter fun e' ↦ errataProj.mapE e' = e).card = 2) ∧
      (∀ e', errataCoverWeight e' = errataBaseWeight (errataProj.mapE e')) ∧
      (∀ v', (errataCoverGraph.outEdges v').card =
        (errataBaseGraph.outEdges (errataProj.mapV v')).card) ∧
      (∀ v', (errataCoverGraph.inEdges v').card =
        (errataBaseGraph.inEdges (errataProj.mapV v')).card)) ∧
    ¬ IsKFoldCover errataCoverGraph errataCoverWeight
        errataBaseGraph errataBaseWeight errataProj 2 ∧
    (¬ ∃ ν : Fin 4 → Equiv.Perm (Fin 2),
      Nonempty (WeightedDigraphIso errataCoverGraph errataCoverWeight
        (derivedGraph errataBaseGraph ν) (derivedWeight errataBaseWeight))) ∧
    (errataBaseGraph.arborescenceWeightSum errataBaseWeight 0 = 1 ∧
      errataCoverGraph.arborescenceWeightSum errataCoverWeight (0, 0) = 2 ∧
      errataCoverGraph.arborescenceWeightSum errataCoverWeight (0, 1) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, errataBase_reaches_all, fun e ↦ by fin_cases e <;> decide⟩
    · rw [DirectedMultigraph.isLoopless_def]; intro e; fin_cases e <;> decide
    · intro e₁ e₂ h; fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd h (by decide)
  · refine ⟨?_, ?_, errataCover_reaches_all,
      fun ⟨e, _⟩ ↦ by dsimp [errataCoverWeight]; fin_cases e <;> decide⟩
    · rw [DirectedMultigraph.isLoopless_def]
      rintro ⟨e, s⟩; fin_cases e <;> fin_cases s <;> decide
    · rintro ⟨e₁, s₁⟩ ⟨e₂, s₂⟩ h
      fin_cases e₁ <;> fin_cases s₁ <;> fin_cases e₂ <;> fin_cases s₂ <;>
        first | rfl | exact absurd h (by decide)
  · refine ⟨fun v ↦ by fin_cases v <;> decide, fun e ↦ by fin_cases e <;> decide, fun _ ↦ rfl,
      fun ⟨v, s⟩ ↦ ?_, fun ⟨v, s⟩ ↦ ?_⟩
    · rw [DirectedMultigraph.outEdges_def, DirectedMultigraph.outEdges_def]
      fin_cases v <;> fin_cases s <;> decide
    · rw [DirectedMultigraph.inEdges_def, DirectedMultigraph.inEdges_def]
      fin_cases v <;> fin_cases s <;> decide
  · intro hcov
    have hinj := (hcov.2.2.2 (0, 0)).1.2.1
    have h00 : ((0 : Fin 4), (0 : Fin 2)) ∈ (errataCoverGraph.outEdges (0, 0) : Set _) := by
      rw [Finset.mem_coe, DirectedMultigraph.mem_outEdges]; rfl
    have h01 : ((0 : Fin 4), (1 : Fin 2)) ∈ (errataCoverGraph.outEdges (0, 0) : Set _) := by
      rw [Finset.mem_coe, DirectedMultigraph.mem_outEdges]; rfl
    exact absurd (hinj h00 h01 rfl) (by decide)
  · rintro ⟨ν, ⟨iso⟩⟩
    have hsum_iso := iso.sum_outEdges_wt_eq (0, 0)
    have hcov_deg : ∑ e₁ ∈ errataCoverGraph.outEdges (0, 0), errataCoverWeight e₁ = 2 := by
      rw [DirectedMultigraph.outEdges_def]; decide
    have hder := isKFoldCover_derivedGraph errataBaseGraph errataBaseWeight 2 ν
    have hder_deg : ∑ e₂ ∈ (derivedGraph errataBaseGraph ν).outEdges (iso.equivV (0, 0)),
        derivedWeight errataBaseWeight e₂ =
        ∑ e ∈ errataBaseGraph.outEdges ((iso.equivV (0, 0)).1), errataBaseWeight e :=
      hder.sum_outEdges_wt_eq (iso.equivV (0, 0))
    rw [hcov_deg, hder_deg, DirectedMultigraph.outEdges_def] at hsum_iso
    generalize (iso.equivV (0, 0)).1 = u at hsum_iso
    fin_cases u <;> revert hsum_iso <;> decide
  · exact ⟨errataBase_arborescenceWeightSum_zero,
      errataCover_arborescenceWeightSum_00,
      errataCover_arborescenceWeightSum_01⟩

end ErrataCounterexample

end Papers.arxiv_2412_12633
