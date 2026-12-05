module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Graph.TreePacking
public import PaperLib.Combinatorics.LatticePolytope.ZonotopeEhrhart
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.Simple

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Cographic Tocyclotopes and Ehrhart Polynomials

Formalization of the network-matrix, cographic-matroid, and Ehrhart-polynomial results of Section 2
(*Tocyclotopes and the Flow Space*) of Eleon Bach, Matthias Beck, and Sophie Rehberg,
*Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v1`, lines 457–515) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_15227.stanley_zonotope_ehrhart`,
  `Papers.arxiv_2409_15227.stanley_zonotope_ehrhart_distinct`,
  `ehrCount_zonotope_reindex`: Stanley's zonotope Ehrhart theorem and coordinate-reindexing
  invariance on `Matrix.zonotope`.
- `Papers.arxiv_2409_15227.networkMatrix`, `Papers.arxiv_2409_15227.networkExtendedMatrix`,
  `Papers.arxiv_2409_15227.cographicMatrix`, `Papers.arxiv_2409_15227.cographicMatrixOnEdges`,
  `Papers.arxiv_2409_15227.cographicTocyclotope`: the integer network matrix $W = T_0^{-1} R_0$,
  extended network matrix $[W \mid I]$, cographic representation matrix
  $\mathbf{A}_G^\triangle = [\mathbf{I} \mid -\mathbf{W}^T]$, and cographic tocyclotope
  $\mathcal{Z}(\mathbf{A}_G^\triangle)$.
- `Papers.arxiv_2409_15227.isTotallyUnimodular_cographicMatrix`,
  `Papers.arxiv_2409_15227.linearIndependent_cols_cographicMatrix_iff`,
  `Papers.arxiv_2409_15227.cographicMatrix_minorGcd_eq_one`,
  `Papers.arxiv_2409_15227.cographicMatrixOnEdges_unimodular_equiv`: total unimodularity of
  $\mathbf{A}_G^\triangle$, cographic column independence via spanning-set complements, unit minor
  gcds, and unimodular equivalence across spanning trees and roots (lines 480–482).
- `Papers.arxiv_2409_15227.ehrCount_cographicTocyclotope`,
  `Papers.arxiv_2409_15227.ehrCount_cographicTocyclotope_eq_of_spanningTree`,
  `Papers.arxiv_2409_15227.spanningComplementOfCard`,
  `Papers.arxiv_2409_15227.spanningSetsOfCard`,
  `forestSubsetsOfCard`: Ehrhart polynomial of the cographic tocyclotope, spanning-tree
  invariance, and combinatorial edge-subset
  enumerators.

## Formalization Notes

In `\label{thm:cographicehrhart}` (`arXiv:2409.15227v1`, line 505), the prose states that $d_k$
equals the number of forests of size $m - k$ in $G^\Delta$; by cographic–graphic matroid duality,
the dual forest size is $k$ rather than $m - k$ (as witnessed on $K_4 \cong K_4^\Delta$ at $k = 1$
in `CographicFlowSpace.lean` and proved for $3$-polytopes in `SteinitzDuality.lean`).
-/

public section

open Set Matrix
open scoped Graph Matrix

namespace Papers.arxiv_2409_15227

/-! ### 1. Stanley's Zonotope Theorem and Reindexing Invariance -/

section StanleyTheorem

/-- Coordinate reindexing preserves the Ehrhart count of a matrix zonotope. -/
theorem ehrCount_zonotope_reindex {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']
    (eRow : ι ≃ ι') (eCol : κ ≃ κ') (A : Matrix ι κ ℤ) (t : ℕ) :
    LatticePolytope.ehrCount (Matrix.zonotope (A.map Int.cast)) t =
      LatticePolytope.ehrCount (Matrix.zonotope ((A.reindex eRow eCol).map Int.cast)) t := by
  rw [← LatticePolytope.ehrCount_reindexPolytope eRow (Matrix.zonotope (A.map Int.cast)) t]
  congr 1; ext y; simp only [LatticePolytope.mem_reindexPolytope, Matrix.mem_zonotope_iff]
  refine ⟨fun ⟨c, hc, hmul⟩ ↦ ⟨c ∘ eCol.symm, fun j ↦ hc (eCol.symm j), funext fun i' ↦ ?_⟩,
    fun ⟨c', hc', hmul⟩ ↦ ⟨c' ∘ eCol, fun j ↦ hc' (eCol j), funext fun i ↦ ?_⟩⟩
  · have hi' := congrFun hmul (eRow.symm i')
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply] at hi' ⊢
    rwa [Fintype.sum_equiv eCol.symm _ (fun j ↦ (A (eRow.symm i') j : ℝ) * c j) fun _ ↦ rfl]
  · have hi := congrFun hmul (eRow i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply] at hi ⊢
    rwa [Fintype.sum_equiv eCol _ (fun j' ↦ (A i (eCol.symm j') : ℝ) * c' j') fun j ↦ by simp]

/-- **Stanley's Zonotope Theorem**: the Ehrhart lattice-point count of
the zonotope generated by the columns of an integer matrix $A$ equals
$\sum_F \gcd(A_F) t^{|F|}$ summed over linearly independent column subsets $F$, and agrees with
evaluating `A.zonotopeEhrPoly` at $t$. -/
theorem stanley_zonotope_ehrhart {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (t : ℕ) :
    LatticePolytope.ehrCount (Matrix.zonotope (A.map Int.cast)) t =
        ∑ F ∈ A.indepColSubsets, A.submatrixMinorGcd F * t ^ F.card ∧
      A.zonotopeEhrPoly.eval (t : ℝ) =
        (LatticePolytope.ehrCount (Matrix.zonotope (A.map Int.cast)) t : ℝ) :=
  ⟨LatticePolytope.ehrCount_zonotope_eq_sum A t, Matrix.eval_zonotopeEhrPoly A t⟩

/-- Column-set formulation of Stanley's zonotope theorem when the columns of $A$ are distinct. -/
theorem stanley_zonotope_ehrhart_distinct {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (hcol : Function.Injective A.col) (t : ℕ) :
    LatticePolytope.ehrCount (Matrix.zonotope (A.map Int.cast)) t =
      ∑ T ∈ @Finset.filter (Finset (Fin n → ℤ))
        (fun T : Finset (Fin n → ℤ) ↦
          LinearIndependent ℝ (fun v : T ↦ (fun i : Fin n ↦ (v.1 i : ℝ))))
        (fun _ ↦ Classical.propDecidable _) (Finset.univ.image A.col).powerset,
        Matrix.colSetMinorGcd T * t ^ T.card :=
  LatticePolytope.ehrCount_zonotope_eq_sum_image A hcol t

/-- Every linearly independent column subset of a totally unimodular integer matrix has
`submatrixMinorGcd` equal to `1`. -/
theorem submatrixMinorGcd_eq_one_of_isTotallyUnimodular {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℤ} (hTU : A.IsTotallyUnimodular) {F : Finset (Fin m)}
    (hF : F ∈ A.indepColSubsets) : A.submatrixMinorGcd F = 1 := by
  rw [Matrix.mem_indepColSubsets_iff] at hF
  have hpos := A.submatrixMinorGcd_pos_of_linearIndependent hF
  rw [Matrix.submatrixMinorGcd_def] at hpos ⊢
  let M : Matrix F (Fin n) ℤ := (A.submatrix id (Subtype.val : F → Fin m))ᵀ
  obtain ⟨e, he⟩ : ∃ e : F ↪ Fin n, (M.submatrix id e).det ≠ 0 := by
    by_contra! hall; exact (Int.natAbs_ne_zero.mp hpos.ne') (Matrix.minorGcd_eq_zero_iff.mpr hall)
  have hdet_tu : (M.submatrix id e).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
    have hsub : (M.submatrix id e)ᵀ = A.submatrix e (Subtype.val : F → Fin m) := by ext i j; rfl
    rw [← Matrix.det_transpose, hsub]
    exact (Matrix.isTotallyUnimodular_iff_fintype A).mp hTU F e Subtype.val
  have hdvd : M.minorGcd.natAbs ∣ 1 := by
    have h0 := Int.natAbs_dvd_natAbs.mpr (M.minorGcd_dvd e)
    rcases hdet_tu with ⟨s, hs⟩
    cases s with
    | zero => exact (he hs.symm).elim
    | _ => rw [← hs] at h0; simpa using h0
  exact Nat.eq_one_of_dvd_one hdvd

end StanleyTheorem

/-! ### 2. Spanning Trees, Network Matrices, and Cographic Representations -/

section NetworkAndCographic

/-- Edges of `Graph.ofSimpleGraph G` lying in a spanning tree `T`. -/
abbrev TreeEdge {V : Type*} (G : SimpleGraph V) (T : G.SpanningTree) : Type _ :=
  {e : E(Graph.ofSimpleGraph G) // e.1 ∈ T.toSimpleGraph.edgeSet}

/-- Edges of `Graph.ofSimpleGraph G` outside a spanning tree `T` (the chords / co-tree edges). -/
abbrev NonTreeEdge {V : Type*} (G : SimpleGraph V) (T : G.SpanningTree) : Type _ :=
  {e : E(Graph.ofSimpleGraph G) // e.1 ∉ T.toSimpleGraph.edgeSet}

/-- Equivalence between non-root vertices of `V` and non-root vertices of `Graph.ofSimpleGraph G`.
-/
def nonRootEquiv {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    {v : V // v ≠ v₀} ≃ {v : V(Graph.ofSimpleGraph G) // v ≠ ⟨v₀, Set.mem_univ v₀⟩} where
  toFun v := ⟨⟨v.1, Set.mem_univ v.1⟩, fun h ↦ v.2 (congrArg Subtype.val h)⟩
  invFun v := ⟨v.1.1, fun h ↦ v.2 (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Graph.ofSimpleGraph T.toSimpleGraph` is a tree in `TauCeti` when `T` is a spanning tree. -/
theorem isTree_ofSimpleGraph_of_spanningTree {V : Type*} {G : SimpleGraph V}
    (T : G.SpanningTree) : (Graph.ofSimpleGraph T.toSimpleGraph).IsTree := by
  rw [Graph.isTree_def]
  exact ⟨Graph.connected_iff_toSimpleGraph_connected.mpr
    ((Graph.toSimpleGraphOfSimpleGraphIso T.toSimpleGraph).connected_iff.mpr T.isTree.connected),
    Graph.isForest_ofSimpleGraph_iff.mpr T.isTree.isAcyclic⟩

/-- Canonical bijection between spanning-tree edges of `G` and edges of
`Graph.ofSimpleGraph T.toSimpleGraph`. -/
def treeEdgeEquiv {V : Type*} (G : SimpleGraph V) (T : G.SpanningTree) :
    TreeEdge G T ≃ E(Graph.ofSimpleGraph T.toSimpleGraph) where
  toFun e := ⟨e.1.1, e.2⟩
  invFun e := ⟨⟨e.1, SimpleGraph.edgeSet_mono T.le e.2⟩, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partition equivalence decomposing `E(Graph.ofSimpleGraph G)` into non-tree chords and
spanning-tree edges. -/
noncomputable def edgePartitionEquiv {V : Type*} (G : SimpleGraph V) (T : G.SpanningTree) :
    NonTreeEdge G T ⊕ TreeEdge G T ≃ E(Graph.ofSimpleGraph G) := by
  classical
  exact { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun e ↦ if h : e.1 ∈ T.toSimpleGraph.edgeSet then .inr ⟨e, h⟩ else .inl ⟨e, h⟩
          left_inv := fun x ↦ by rcases x with r | t <;> [simp [r.2]; simp [t.2]]
          right_inv := fun e ↦ by by_cases h : e.1 ∈ T.toSimpleGraph.edgeSet <;> simp [h] }

/-- Cardinality-induced bijection between non-root vertices and spanning-tree edges. -/
noncomputable def treeVertexEquiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : G.SpanningTree) (v₀ : V) : {v : V // v ≠ v₀} ≃ TreeEdge G T := by
  classical
  let H := Graph.ofSimpleGraph T.toSimpleGraph
  let _ : Fintype V(H) := Fintype.ofFinite _; let _ : Fintype E(H) := Fintype.ofFinite _
  let _ : Fintype (TreeEdge G T) := Fintype.ofFinite _
  exact Fintype.equivOfCardEq (by
    rw [Fintype.card_congr (nonRootEquiv T.toSimpleGraph v₀),
      (isTree_ofSimpleGraph_of_spanningTree T).card_ne_root_eq_card_edgeSet ⟨v₀, Set.mem_univ v₀⟩,
      Fintype.card_congr (treeEdgeEquiv G T).symm])

/-- The number of spanning-tree edges is `|V| - 1`. -/
theorem card_treeEdge_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : G.SpanningTree) (v₀ : V) [Fintype (TreeEdge G T)] :
    Fintype.card (TreeEdge G T) = Fintype.card V - 1 := by
  classical
  rw [← Fintype.card_congr (treeVertexEquiv G T v₀), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- The number of non-tree chords is `|E| - |V| + 1`. -/
theorem card_nonTreeEdge_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : G.SpanningTree) (v₀ : V) [Fintype (NonTreeEdge G T)] :
    Fintype.card (NonTreeEdge G T) = G.edgeSet.ncard + 1 - Fintype.card V := by
  classical
  let _ : Fintype (TreeEdge G T) := Fintype.ofFinite _
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  have hpart := Fintype.card_congr (edgePartitionEquiv G T)
  rw [Fintype.card_sum, card_treeEdge_eq G T v₀] at hpart
  have hE : Fintype.card E(Graph.ofSimpleGraph G) = G.edgeSet.ncard := by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq G.edgeSet).symm
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

/-- The bond matroid of `Graph.ofSimpleGraph G` is regular. -/
theorem bondMatroid_isRegular_of_simpleGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).bondMatroid.IsRegular := by
  let _ : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  exact Matroid.bondMatroid_isRegular (Graph.ofSimpleGraph G)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `(V \ {v₀}) × T_E` submatrix of `o.incidenceMatrix ℤ` restricted to spanning-tree edges. -/
noncomputable def treeReducedIncidenceMatrix (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Matrix {v : V // v ≠ v₀} (TreeEdge G T) ℤ :=
  (o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℤ).submatrix (nonRootEquiv G v₀) Subtype.val

/-- The square `(V \ {v₀}) × (V \ {v₀})` tree submatrix `T₀` of `o.incidenceMatrix ℤ`. -/
noncomputable def treeSquareIncidenceMatrix (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ :=
  (treeReducedIncidenceMatrix G o T v₀).submatrix id (treeVertexEquiv G T v₀)

/-- The `(V \ {v₀}) × R` submatrix `R₀` of `o.incidenceMatrix ℤ` on non-tree edges. -/
noncomputable def nonTreeReducedIncidenceMatrix (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Matrix {v : V // v ≠ v₀} (NonTreeEdge G T) ℤ :=
  (o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℤ).submatrix (nonRootEquiv G v₀) Subtype.val

/-- The square reduced incidence submatrix `T₀` of any spanning tree has `|T₀.det| = 1`. -/
theorem abs_det_treeSquareIncidenceMatrix_eq_one (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    |(treeSquareIncidenceMatrix G o T v₀).det| = 1 := by
  let H := Graph.ofSimpleGraph T.toSimpleGraph; let _ : Fintype V(H) := Fintype.ofFinite _
  have hHT : H ≤ Graph.ofSimpleGraph G :=
    ⟨fun _ h ↦ h, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono T.le h.2⟩⟩
  let rootH : V(H) := ⟨v₀, Set.mem_univ v₀⟩
  let eV : {v : V(H) // v ≠ rootH} ≃ {v : V // v ≠ v₀} := (nonRootEquiv T.toSimpleGraph v₀).symm
  let eH := eV.trans ((treeVertexEquiv G T v₀).trans (treeEdgeEquiv G T))
  have htree := (o.restrict hHT).abs_det_reducedIncidenceMatrix_eq_one
    (isTree_ofSimpleGraph_of_spanningTree T) rootH eH
  have hsub : (((o.restrict hHT).reducedIncidenceMatrix rootH ℤ).submatrix id eH) =
      (treeSquareIncidenceMatrix G o T v₀).submatrix eV eV := by
    ext v w
    rw [Matrix.submatrix_apply, id_eq, Graph.Orientation.reducedIncidenceMatrix_restrict_apply,
      Graph.Orientation.reducedIncidenceMatrix_apply, Matrix.submatrix_apply,
      treeSquareIncidenceMatrix, Matrix.submatrix_apply, id_eq, treeReducedIncidenceMatrix,
      Matrix.submatrix_apply, Graph.Orientation.reducedIncidenceMatrix_apply]; congr 1
  rwa [hsub, Matrix.det_submatrix_equiv_self] at htree

/-- The spanning-tree reduced incidence submatrix `T₀` packaged as an integer unimodular matrix
in `GL {v : V // v ≠ v₀} ℤ`. -/
noncomputable def treeSquareIncidenceMatrixGL (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Matrix.GeneralLinearGroup {v : V // v ≠ v₀} ℤ :=
  Matrix.nonsingInvUnit (treeSquareIncidenceMatrix G o T v₀)
    (Int.isUnit_iff.mpr
      (abs_eq (zero_le_one' ℤ) |>.mp (abs_det_treeSquareIncidenceMatrix_eq_one G o T v₀)))

@[simp]
theorem coe_treeSquareIncidenceMatrixGL (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    (treeSquareIncidenceMatrixGL G o T v₀ : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ) =
      treeSquareIncidenceMatrix G o T v₀ := by rfl

private noncomputable def treeInvMatrix (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ :=
  ↑(treeSquareIncidenceMatrixGL G o T v₀)⁻¹

private lemma treeInv_mul_treeSquare (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    treeInvMatrix G o T v₀ * treeSquareIncidenceMatrix G o T v₀ = 1 := by
  change (↑(treeSquareIncidenceMatrixGL G o T v₀)⁻¹ :
      Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ) *
    (↑(treeSquareIncidenceMatrixGL G o T v₀) : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ) = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma treeSquare_mul_treeInv (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    treeSquareIncidenceMatrix G o T v₀ * treeInvMatrix G o T v₀ = 1 := by
  change (↑(treeSquareIncidenceMatrixGL G o T v₀) :
      Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ) *
    (↑(treeSquareIncidenceMatrixGL G o T v₀)⁻¹ : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ) = 1
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The integer network matrix $W = T_0^{-1} R_0$ associated with spanning tree `T` and root `v₀`.
-/
noncomputable def networkMatrix (G : SimpleGraph V) (o : (Graph.ofSimpleGraph G).Orientation)
    (T : G.SpanningTree) (v₀ : V) : Matrix {v : V // v ≠ v₀} (NonTreeEdge G T) ℤ :=
  (↑(treeSquareIncidenceMatrixGL G o T v₀)⁻¹ : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ) *
    nonTreeReducedIncidenceMatrix G o T v₀

/-- Definitional unfolding of `networkMatrix`. -/
theorem networkMatrix_def (G : SimpleGraph V) (o : (Graph.ofSimpleGraph G).Orientation)
    (T : G.SpanningTree) (v₀ : V) :
    networkMatrix G o T v₀ = (↑(treeSquareIncidenceMatrixGL G o T v₀)⁻¹ : Matrix _ _ ℤ) *
      nonTreeReducedIncidenceMatrix G o T v₀ := by rfl

/-- The full-row-rank integer network matrix $[W \mid I]$ obtained from `T₀⁻¹ * [R₀ | T₀]`. -/
noncomputable def networkExtendedMatrix (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Matrix {v : V // v ≠ v₀} (NonTreeEdge G T ⊕ TreeEdge G T) ℤ :=
  Matrix.fromCols (networkMatrix G o T v₀)
    ((1 : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ).submatrix id (treeVertexEquiv G T v₀).symm)

/-- Definitional unfolding of `networkExtendedMatrix`. -/
theorem networkExtendedMatrix_def (G : SimpleGraph V) (o : (Graph.ofSimpleGraph G).Orientation)
    (T : G.SpanningTree) (v₀ : V) :
    networkExtendedMatrix G o T v₀ = Matrix.fromCols (networkMatrix G o T v₀)
      ((1 : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} ℤ).submatrix
        id (treeVertexEquiv G T v₀).symm) := by rfl

/-- The cographic representation matrix $\mathbf{A}_G^\triangle = [\mathbf{I} \mid -\mathbf{W}^T]$
with rows indexed by non-tree chords `R` and columns indexed by `R ⊕ T_E`. -/
noncomputable def cographicMatrix (G : SimpleGraph V) (o : (Graph.ofSimpleGraph G).Orientation)
    (T : G.SpanningTree) (v₀ : V) :
    Matrix (NonTreeEdge G T) (NonTreeEdge G T ⊕ TreeEdge G T) ℤ :=
  Matrix.fromCols (1 : Matrix (NonTreeEdge G T) (NonTreeEdge G T) ℤ)
    ((-(networkMatrix G o T v₀)ᵀ).submatrix id (treeVertexEquiv G T v₀).symm)

/-- Definitional unfolding of `cographicMatrix`. -/
theorem cographicMatrix_def (G : SimpleGraph V) (o : (Graph.ofSimpleGraph G).Orientation)
    (T : G.SpanningTree) (v₀ : V) :
    cographicMatrix G o T v₀ = Matrix.fromCols (1 : Matrix (NonTreeEdge G T) (NonTreeEdge G T) ℤ)
      ((-(networkMatrix G o T v₀)ᵀ).submatrix id (treeVertexEquiv G T v₀).symm) := by rfl

/-- The cographic representation matrix with columns reindexed directly onto
`E(Graph.ofSimpleGraph G)`. -/
noncomputable def cographicMatrixOnEdges (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Matrix (NonTreeEdge G T) E(Graph.ofSimpleGraph G) ℤ :=
  (cographicMatrix G o T v₀).submatrix id (edgePartitionEquiv G T).symm

/-- Definitional unfolding of `cographicMatrixOnEdges`. -/
theorem cographicMatrixOnEdges_def (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    cographicMatrixOnEdges G o T v₀ =
      (cographicMatrix G o T v₀).submatrix id (edgePartitionEquiv G T).symm := by rfl

/-- The cographic tocyclotope $\mathcal{Z}(\mathbf{A}_G^\triangle)$ in $\mathbb{R}^R$. -/
noncomputable def cographicTocyclotope (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Set (NonTreeEdge G T → ℝ) :=
  let _ : Fintype (NonTreeEdge G T) := Fintype.ofFinite _
  let _ : Fintype (TreeEdge G T) := Fintype.ofFinite _
  Matrix.zonotope ((cographicMatrix G o T v₀).map Int.cast)

/-- Definitional unfolding of `cographicTocyclotope`. -/
theorem cographicTocyclotope_def (G : SimpleGraph V) (o : (Graph.ofSimpleGraph G).Orientation)
    (T : G.SpanningTree) (v₀ : V) :
    cographicTocyclotope G o T v₀ =
      let _ : Fintype (NonTreeEdge G T) := Fintype.ofFinite _
      let _ : Fintype (TreeEdge G T) := Fintype.ofFinite _
      Matrix.zonotope ((cographicMatrix G o T v₀).map Int.cast) := by rfl

/-- The oriented vertex--edge incidence matrix of a simple graph is totally unimodular. -/
theorem isTotallyUnimodular_incidenceMatrix {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) : (o.incidenceMatrix ℤ).IsTotallyUnimodular := by
  classical
  have hne (e : E(Graph.ofSimpleGraph G)) : o.tail e ≠ o.head e := fun h ↦ by
    have hl := (Graph.ofSimpleGraph_isLink G e.1 _ _).mp
      (Graph.isLink_self_iff.mpr ((o.tail_eq_head_iff_isLoopAt e).mp h))
    exact G.loopless.irrefl (o.tail e).1 (by simpa [hl.1] using hl.2)
  refine Matrix.isTotallyUnimodular_of_col_signed (fun w e ↦ ?_) (fun e w₁ w₂ h1 h2 ↦ ?_)
    (fun e w₁ w₂ h1 h2 ↦ ?_)
  · rw [o.incidenceMatrix_apply]
    by_cases ht : o.tail e = w <;> by_cases hh : o.head e = w
    · exact ((hne e) (ht.trans hh.symm)).elim
    · exact ⟨1, by simp [ht, hh]⟩
    · exact ⟨-1, by simp [ht, hh]⟩
    · exact ⟨0, by simp [ht, hh]⟩
  · rw [o.incidenceMatrix_apply] at h1 h2
    exact (by by_contra; split_ifs at h1 <;> omega : o.tail e = w₁).symm.trans
      (by by_contra; split_ifs at h2 <;> omega)
  · rw [o.incidenceMatrix_apply] at h1 h2
    exact (by by_contra; split_ifs at h1 <;> omega : o.head e = w₁).symm.trans
      (by by_contra; split_ifs at h2 <;> omega)

private noncomputable def rangeComplEquiv {α : Type*} {k : ℕ} (f : Fin k → α)
    (hf : f.Injective) : Fin k ⊕ {a : α // a ∉ Set.range f} ≃ α := by
  classical
  exact { toFun := Sum.elim f Subtype.val
          invFun := fun a ↦ if h : a ∈ Set.range f then .inl h.choose else .inr ⟨a, h⟩
          left_inv := fun x ↦ by
            rcases x with i | ⟨a, ha⟩
            · have hi : f i ∈ Set.range f := ⟨i, rfl⟩
              simp only [Sum.elim_inl, hi, ↓reduceDIte]
              exact congrArg Sum.inl (hf hi.choose_spec)
            · simp [ha]
          right_inv := fun a ↦ by
            by_cases h : a ∈ Set.range f <;> [simp [h, h.choose_spec]; simp [h]] }

/-- The integer network matrix $W = T_0^{-1} R_0$ is totally unimodular. -/
theorem isTotallyUnimodular_networkMatrix (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    (networkMatrix G o T v₀).IsTotallyUnimodular := by
  let V' := {v : V // v ≠ v₀}; let Uinv := treeInvMatrix G o T v₀
  let T₀ := treeSquareIncidenceMatrix G o T v₀; let R₀ := nonTreeReducedIncidenceMatrix G o T v₀
  let A₀ := Matrix.fromCols R₀ T₀
  have hA₀_tu : A₀.IsTotallyUnimodular := by
    have hred : (o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℤ).IsTotallyUnimodular :=
      o.reducedIncidenceMatrix_def ⟨v₀, Set.mem_univ v₀⟩ ℤ ▸
        (isTotallyUnimodular_incidenceMatrix G o).submatrix Subtype.val id
    have hsub : A₀ = (o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℤ).submatrix
        (nonRootEquiv G v₀) (Sum.elim Subtype.val fun v ↦ (treeVertexEquiv G T v₀ v).1) := by
      ext i (r | v) <;> rfl
    exact hsub ▸ hred.submatrix _ _
  intro k f g hf _; let eRow := rangeComplEquiv f hf
  let M : Matrix V' (Fin k ⊕ {v : V' // v ∉ Set.range f}) ℤ :=
    Matrix.fromCols (R₀.submatrix id g) (T₀.submatrix id Subtype.val)
  have hM_det : (M.submatrix eRow id).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
    have hM_sub : M = A₀.submatrix id (Sum.elim (Sum.inl ∘ g) (Sum.inr ∘ Subtype.val)) := by
      ext v (i | u) <;> rfl
    rw [hM_sub, Matrix.submatrix_submatrix]
    exact (Matrix.isTotallyUnimodular_iff_fintype A₀).mp hA₀_tu _ _ _
  have hinvT : Uinv * T₀ = 1 := treeInv_mul_treeSquare G o T v₀
  have hprod : (Uinv.submatrix eRow eRow) * (M.submatrix eRow id) =
      (Uinv * M).submatrix eRow id := by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv eRow _ _ fun _ ↦ rfl
  have hmulM : (Uinv * M).submatrix eRow id =
      Matrix.fromBlocks ((networkMatrix G o T v₀).submatrix f g) 0
        ((networkMatrix G o T v₀).submatrix Subtype.val g) 1 := by
    ext (i | u) (j | v)
    · rfl
    · have hsum := congrFun (congrFun hinvT (f i)) v.1
      rw [Matrix.one_apply_ne (fun h ↦ v.2 ⟨i, h⟩)] at hsum
      simpa [M, Matrix.submatrix_apply, Matrix.mul_apply, eRow, rangeComplEquiv] using hsum
    · rfl
    · have hsum := congrFun (congrFun hinvT u.1) v.1
      by_cases huv : u = v
      · subst huv
        simpa [M, Matrix.submatrix_apply, Matrix.mul_apply, eRow, rangeComplEquiv] using hsum
      · rw [Matrix.one_apply_ne (Subtype.coe_ne_coe.mpr huv)] at hsum
        simpa [M, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.one_apply_ne huv, eRow,
          rangeComplEquiv] using hsum
  have hdet_inv : Uinv.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
    have hu :=
      (Matrix.isUnit_iff_isUnit_det Uinv).mp (treeSquareIncidenceMatrixGL G o T v₀)⁻¹.isUnit
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · exact ⟨1, show ((1 : SignType) : ℤ) = Uinv.det from h1.symm⟩
    · exact ⟨-1, show ((-1 : SignType) : ℤ) = Uinv.det from h1.symm⟩
  have h1 := congrArg Matrix.det hmulM
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, ← hprod, Matrix.det_mul,
    Matrix.det_submatrix_equiv_self eRow] at h1
  change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
  rw [← h1]; exact mul_mem hdet_inv hM_det

/-- The cographic representation matrix $\mathbf{A}_G^\triangle = [\mathbf{I} \mid -\mathbf{W}^T]$
is totally unimodular. -/
theorem isTotallyUnimodular_cographicMatrix (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    (cographicMatrix G o T v₀).IsTotallyUnimodular :=
  (((isTotallyUnimodular_networkMatrix G o T v₀).transpose.neg).submatrix id
    (treeVertexEquiv G T v₀).symm).one_fromCols

private lemma matrix_map_intCast_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

private lemma networkExtendedMatrix_eq_mul (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    networkExtendedMatrix G o T v₀ =
      treeInvMatrix G o T v₀ * ((o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℤ).submatrix
        (nonRootEquiv G v₀) (edgePartitionEquiv G T)) := by
  have hinvT := treeInv_mul_treeSquare G o T v₀
  ext v (r | t)
  · simp [networkExtendedMatrix, networkMatrix_def, treeInvMatrix, Matrix.mul_apply,
      nonTreeReducedIncidenceMatrix, edgePartitionEquiv]
  · rw [networkExtendedMatrix_def, Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq]
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, edgePartitionEquiv,
      Equiv.coe_fn_mk, Sum.elim_inr, treeSquareIncidenceMatrix, treeReducedIncidenceMatrix,
      Equiv.apply_symm_apply] using
        (congrFun (congrFun hinvT v) ((treeVertexEquiv G T v₀).symm t)).symm

/-- Orthogonality between the network matrix $[W \mid I]$ and the cographic representation matrix
$\mathbf{A}_G^\triangle = [I \mid -W^T]$. -/
theorem networkMatrix_mul_cographicMatrix_transpose (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    [Fintype (NonTreeEdge G T)] [Fintype (TreeEdge G T)] :
    networkExtendedMatrix G o T v₀ * (cographicMatrix G o T v₀)ᵀ = 0 := by
  let eT := treeVertexEquiv G T v₀
  ext v r; rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply]
  have hL : ∑ x : NonTreeEdge G T, networkExtendedMatrix G o T v₀ v (Sum.inl x) *
      (cographicMatrix G o T v₀)ᵀ (Sum.inl x) r = networkMatrix G o T v₀ v r := by
    rw [Finset.sum_eq_single r
      (fun x _ hxr ↦ by simp [cographicMatrix, Matrix.one_apply_ne hxr.symm])
      (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
    simp [networkExtendedMatrix, cographicMatrix]
  have hR : ∑ t : TreeEdge G T, networkExtendedMatrix G o T v₀ v (Sum.inr t) *
      (cographicMatrix G o T v₀)ᵀ (Sum.inr t) r = -networkMatrix G o T v₀ v r := by
    rw [Finset.sum_eq_single (eT v)
      (fun t _ hte ↦ by
        rw [networkExtendedMatrix_def, Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply_ne (fun h ↦ hte (eT.eq_symm_apply.mp h).symm), zero_mul])
      (fun hv ↦ (hv (Finset.mem_univ (eT v))).elim),
      networkExtendedMatrix_def, Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq,
      eT.symm_apply_apply, Matrix.one_apply_eq, one_mul, Matrix.transpose_apply,
      cographicMatrix_def, Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq,
      eT.symm_apply_apply, Matrix.neg_apply, Matrix.transpose_apply]
  rw [hL, hR, add_neg_cancel]

private lemma real_tree_mul_inv (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    ((treeSquareIncidenceMatrix G o T v₀).map (Int.cast : ℤ → ℝ)) *
      ((treeInvMatrix G o T v₀).map (Int.cast : ℤ → ℝ)) = 1 := by
  rw [← matrix_map_intCast_mul, treeSquare_mul_treeInv]; ext i j; simp [Matrix.one_apply]

private lemma real_netExt_eq (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    ((networkExtendedMatrix G o T v₀).map (Int.cast : ℤ → ℝ)) =
      ((treeInvMatrix G o T v₀).map (Int.cast : ℤ → ℝ)) *
        ((o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℝ).submatrix
          (nonRootEquiv G v₀) (edgePartitionEquiv G T)) := by
  rw [networkExtendedMatrix_eq_mul, matrix_map_intCast_mul]; congr 1
  ext v c; simp [Graph.Orientation.reducedIncidenceMatrix_apply,
    ← o.map_incidenceMatrix (Int.castRingHom ℝ)]

private lemma realNetExt_transpose_mulVec_inr (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    (y : {v : V // v ≠ v₀} → ℝ) (t : TreeEdge G T) :
    (((networkExtendedMatrix G o T v₀).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ y) (Sum.inr t) =
      y ((treeVertexEquiv G T v₀).symm t) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((treeVertexEquiv G T v₀).symm t)
    (fun v _ hv ↦ by
      rw [Matrix.transpose_apply, Matrix.map_apply, networkExtendedMatrix_def,
        Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hv,
        Int.cast_zero, zero_mul])
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim),
    Matrix.transpose_apply, Matrix.map_apply, networkExtendedMatrix_def,
    Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq, Int.cast_one,
    one_mul]

private lemma ker_cographicMatrix_eq_range_transpose (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    [Fintype (NonTreeEdge G T)] [Fintype (TreeEdge G T)]
    (x : NonTreeEdge G T ⊕ TreeEdge G T → ℝ) :
    ((cographicMatrix G o T v₀).map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 ↔
      ∃ z : {v : V // v ≠ v₀} → ℝ,
        (((o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℝ).submatrix
          (nonRootEquiv G v₀) (edgePartitionEquiv G T))ᵀ) *ᵥ z = x := by
  let B_R := (networkExtendedMatrix G o T v₀).map (Int.cast : ℤ → ℝ)
  let A_R := (cographicMatrix G o T v₀).map (Int.cast : ℤ → ℝ)
  let A₀_R := (o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℝ).submatrix
    (nonRootEquiv G v₀) (edgePartitionEquiv G T)
  let U_R := (treeSquareIncidenceMatrix G o T v₀).map (Int.cast : ℤ → ℝ)
  let Uinv_R := (treeInvMatrix G o T v₀).map (Int.cast : ℤ → ℝ)
  have hUUinv : U_R * Uinv_R = 1 := real_tree_mul_inv G o T v₀
  have hB_eq : B_R = Uinv_R * A₀_R := real_netExt_eq G o T v₀
  have hAB : A_R * B_Rᵀ = 0 := by
    have h0 := congrArg (Matrix.map · (Int.cast : ℤ → ℝ))
      (networkMatrix_mul_cographicMatrix_transpose G o T v₀)
    rw [matrix_map_intCast_mul, Matrix.map_zero _ Int.cast_zero] at h0
    have ht : (cographicMatrix G o T v₀)ᵀ.map (Int.cast : ℤ → ℝ) = A_Rᵀ := rfl
    rw [ht] at h0; simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h0
  have hBx : A_R *ᵥ x = 0 ↔ ∃ y : {v : V // v ≠ v₀} → ℝ, B_Rᵀ *ᵥ y = x := by
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ by rw [Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec]⟩
    let eT := treeVertexEquiv G T v₀
    refine ⟨fun v ↦ x (Sum.inr (eT v)), funext fun c ↦ ?_⟩; rcases c with r | t
    · have hr := congrFun hx r
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hr
      have h1 : ∑ x₁ : NonTreeEdge G T, A_R r (Sum.inl x₁) * x (Sum.inl x₁) = x (Sum.inl r) := by
        rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [A_R, cographicMatrix, hr'.symm])
          (fun h ↦ (h (Finset.mem_univ r)).elim)]; simp [A_R, cographicMatrix]
      have h2 : ∑ t' : TreeEdge G T, A_R r (Sum.inr t') * x (Sum.inr t') =
          -(B_Rᵀ *ᵥ (fun v ↦ x (Sum.inr (eT v)))) (Sum.inl r) := by
        calc ∑ t' : TreeEdge G T, A_R r (Sum.inr t') * x (Sum.inr t')
            = ∑ t' : TreeEdge G T, -((B_Rᵀ (Sum.inl r) (eT.symm t')) * x (Sum.inr t')) :=
              Finset.sum_congr rfl fun _ _ ↦ by simp [A_R, B_R, cographicMatrix,
                networkExtendedMatrix, eT]
          _ = ∑ v' : {v : V // v ≠ v₀}, -(B_Rᵀ (Sum.inl r) v' * x (Sum.inr (eT v'))) :=
              Fintype.sum_equiv eT.symm _ _ fun _ ↦ by simp
          _ = -(B_Rᵀ *ᵥ (fun v ↦ x (Sum.inr (eT v)))) (Sum.inl r) := by
              rw [Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
      rw [h1, h2] at hr; exact (sub_eq_zero.mp hr).symm
    · simpa [eT] using realNetExt_transpose_mulVec_inr G o T v₀ (fun v ↦ x (Sum.inr (eT v))) t
  rw [hBx]; have hBt : B_Rᵀ = A₀_Rᵀ * Uinv_Rᵀ := by rw [hB_eq, Matrix.transpose_mul]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨Uinv_Rᵀ *ᵥ y, by rw [← hy, hBt, Matrix.mulVec_mulVec]⟩,
    fun ⟨z, hz⟩ ↦ ⟨U_Rᵀ *ᵥ z, by rw [hBt, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.transpose_mul, hUUinv, Matrix.transpose_one, Matrix.mul_one, hz]⟩⟩

private lemma reducedIncidence_transpose_mulVec_apply (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (v₀ : V) (z : {v : V // v ≠ v₀} → ℝ)
    (e : E(Graph.ofSimpleGraph G)) :
    (((o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℝ).submatrix
        (nonRootEquiv G v₀) id)ᵀ *ᵥ z) e =
      (if h : (o.tail e).1 = v₀ then 0 else z ⟨(o.tail e).1, h⟩) -
        (if h : (o.head e).1 = v₀ then 0 else z ⟨(o.head e).1, h⟩) := by
  classical
  let zExt : V(Graph.ofSimpleGraph G) → ℝ := fun v ↦ if h : v.1 = v₀ then 0 else z ⟨v.1, h⟩
  change _ = zExt (o.tail e) - zExt (o.head e)
  rw [← o.vecMul_incidenceMatrix_apply zExt e, ← Matrix.mulVec_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Graph.Orientation.reducedIncidenceMatrix_apply]
  rw [← Fintype.sum_equiv (nonRootEquiv G v₀).symm
    (fun v : {v : V(Graph.ofSimpleGraph G) // v ≠ ⟨v₀, Set.mem_univ v₀⟩} ↦
      o.incidenceMatrix ℝ v.1 e * zExt v.1)
    (fun v : {v : V // v ≠ v₀} ↦ o.incidenceMatrix ℝ (nonRootEquiv G v₀ v).1 e * z v)
    (fun v ↦ by
      simp only [zExt, show v.1.1 ≠ v₀ from fun h ↦ v.2 (Subtype.ext h), ↓reduceDIte]; rfl),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V(Graph.ofSimpleGraph G) ↦ v ≠ ⟨v₀, Set.mem_univ v₀⟩)]
  have hroot : ∑ v ∈ Finset.univ.filter (fun v : V(Graph.ofSimpleGraph G) ↦
      ¬ v ≠ ⟨v₀, Set.mem_univ v₀⟩), o.incidenceMatrix ℝ v e * zExt v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      simp [zExt, show v = ⟨v₀, Set.mem_univ v₀⟩ from not_not.mp (Finset.mem_filter.mp hv).2]
  rw [hroot, add_zero]
  exact (Finset.sum_subtype _ (fun _ ↦ by simp) (fun v ↦ o.incidenceMatrix ℝ v e * zExt v)).symm

/-- Kernel-support characterization of `LinearIndepOn` on columns of a real matrix. -/
theorem linearIndepOn_col_iff_mulVec_eq_zero {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (S : Set κ) :
    LinearIndepOn ℝ M.col S ↔ ∀ x : κ → ℝ, (∀ c ∉ S, x c = 0) → M *ᵥ x = 0 → x = 0 := by
  classical
  have hmul (x : κ → ℝ) (hx : ∀ c ∉ S, x c = 0) : (∑ c : S, x c.1 • M.col c.1) = M *ᵥ x := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_equiv (Equiv.subtypeEquivRight (fun c ↦ by simp))
      (fun c : S ↦ x c.1 * M.col c.1 i)
      (fun c : {c // c ∈ Finset.univ.filter (· ∈ S)} ↦ x c.1 * M i c.1) (fun _ ↦ rfl),
      Finset.sum_coe_sort (Finset.univ.filter (· ∈ S)) (fun c ↦ x c * M i c), Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ ↦ by by_cases hc : c ∈ S <;> simp [hc, mul_comm, hx]
  rw [LinearIndepOn, Fintype.linearIndependent_iff]
  refine ⟨fun h x hx hMx ↦ funext fun c ↦
    if hc : c ∈ S then h (fun d ↦ x d.1) ((hmul x hx).trans hMx) ⟨c, hc⟩ else hx c hc,
    fun h a ha c ↦ ?_⟩
  let x : κ → ℝ := fun d ↦ if hd : d ∈ S then a ⟨d, hd⟩ else 0
  have hx0 := h x (fun d hd ↦ by simp [x, hd])
    ((hmul x (fun d hd ↦ by simp [x, hd])).symm.trans (by simpa [x] using ha))
  simpa [x, c.2] using congrFun hx0 c.1

/-- **Cographic Independence Criterion**: a subset $S$ of columns of $\mathbf{A}_G^\triangle$ is
$\mathbb{R}$-linearly independent if and only if deleting the corresponding edges from $G$ leaves a
connected graph (i.e. the complement $E \setminus J$ is a spanning set of $G$). -/
theorem linearIndependent_cols_cographicMatrix_iff (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    (S : Set (NonTreeEdge G T ⊕ TreeEdge G T)) :
    let J : Set (Sym2 V) := (fun c ↦ (edgePartitionEquiv G T c).1) '' S
    LinearIndepOn ℝ ((cographicMatrix G o T v₀).map (Int.cast : ℤ → ℝ)).col S ↔
      (G.deleteEdges J).Connected := by
  classical
  let _ : Fintype (NonTreeEdge G T) := Fintype.ofFinite _
  let _ : Fintype (TreeEdge G T) := Fintype.ofFinite _
  let J : Set (Sym2 V) := (fun c ↦ (edgePartitionEquiv G T c).1) '' S
  let A_R := (cographicMatrix G o T v₀).map (Int.cast : ℤ → ℝ)
  let A₀_R := (o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℝ).submatrix
    (nonRootEquiv G v₀) (edgePartitionEquiv G T)
  let zExt (z : {v : V // v ≠ v₀} → ℝ) (v : V(Graph.ofSimpleGraph G)) : ℝ :=
    if h : v.1 = v₀ then 0 else z ⟨v.1, h⟩
  have htr_inj {z : {v : V // v ≠ v₀} → ℝ} (hz : A₀_Rᵀ *ᵥ z = 0) : z = 0 := by
    let U_R := (treeSquareIncidenceMatrix G o T v₀).map (Int.cast : ℤ → ℝ)
    let Uinv_R := (treeInvMatrix G o T v₀).map (Int.cast : ℤ → ℝ)
    have hUUinv := real_tree_mul_inv G o T v₀
    let y := U_Rᵀ *ᵥ z
    have hy : ((networkExtendedMatrix G o T v₀).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ y = 0 := by
      rw [real_netExt_eq, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hUUinv, Matrix.transpose_one, Matrix.mul_one, hz]
    have hy0 : y = 0 := funext fun v ↦ by
      have h1 := realNetExt_transpose_mulVec_inr G o T v₀ y (treeVertexEquiv G T v₀ v)
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm.trans (congrFun hy (Sum.inr (treeVertexEquiv G T v₀ v)))
    calc z = (U_R * Uinv_R)ᵀ *ᵥ z := by rw [hUUinv, Matrix.transpose_one, Matrix.one_mulVec]
      _ = Uinv_Rᵀ *ᵥ y := by rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  rw [linearIndepOn_col_iff_mulVec_eq_zero]
  have hker_iff : (∀ x, (∀ c ∉ S, x c = 0) → A_R *ᵥ x = 0 → x = 0) ↔
      ∀ z : {v : V // v ≠ v₀} → ℝ, (∀ c ∉ S, zExt z (o.tail (edgePartitionEquiv G T c)) =
        zExt z (o.head (edgePartitionEquiv G T c))) → z = 0 :=
    ⟨fun h z hz ↦ htr_inj (h (A₀_Rᵀ *ᵥ z) (fun c hc ↦
        (reducedIncidence_transpose_mulVec_apply G o v₀ z _).trans (sub_eq_zero.mpr (hz c hc)))
      ((ker_cographicMatrix_eq_range_transpose G o T v₀ _).mpr ⟨z, rfl⟩)),
     fun h x hx_supp hx_mul ↦ by
      obtain ⟨z, hz⟩ := (ker_cographicMatrix_eq_range_transpose G o T v₀ x).mp hx_mul
      have hz_const (c) (hc : c ∉ S) : zExt z (o.tail (edgePartitionEquiv G T c)) =
          zExt z (o.head (edgePartitionEquiv G T c)) := by
        have happ := reducedIncidence_transpose_mulVec_apply G o v₀ z (edgePartitionEquiv G T c)
        have hzc : (((o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℝ).submatrix
            (nonRootEquiv G v₀) id)ᵀ *ᵥ z) (edgePartitionEquiv G T c) = x c := by
          simpa [A₀_R, Matrix.mulVec, dotProduct] using congrFun hz c
        exact sub_eq_zero.mp (happ.symm.trans (hzc.trans (hx_supp c hc)))
      rw [← hz, h z hz_const, Matrix.mulVec_zero]⟩
  rw [hker_iff]
  constructor
  · intro h; have : Nonempty V := ⟨v₀⟩; refine ⟨fun a b ↦ ?_⟩
    have hreach_v₀ (u : V) : (G.deleteEdges J).Reachable v₀ u := by
      by_contra hnu
      let z : {v : V // v ≠ v₀} → ℝ := fun v ↦ if (G.deleteEdges J).Reachable v₀ v.1 then 0 else 1
      have hz_const (c) (hc : c ∉ S) : zExt z (o.tail (edgePartitionEquiv G T c)) =
          zExt z (o.head (edgePartitionEquiv G T c)) := by
        let e := edgePartitionEquiv G T c
        have heJ : e.1 ∉ J := fun ⟨c', hc'S, hc'eq⟩ ↦
          hc ((edgePartitionEquiv G T).injective (Subtype.ext hc'eq.symm) ▸ hc'S)
        have hlink := (Graph.ofSimpleGraph_isLink G e.1 _ _).mp (o.isLink e)
        have hadj : (G.deleteEdges J).Adj (o.tail e).1 (o.head e).1 :=
          SimpleGraph.deleteEdges_adj.mpr ⟨G.mem_edgeSet.mp (hlink.1 ▸ hlink.2), hlink.1 ▸ heJ⟩
        have hite (w : V(Graph.ofSimpleGraph G)) :
            zExt z w = if (G.deleteEdges J).Reachable v₀ w.1 then 0 else 1 := by
          by_cases hw : w.1 = v₀ <;> simp [zExt, z, hw]
        rw [hite, hite]
        exact if_congr ⟨fun hr ↦ hr.trans hadj.reachable,
          fun hr ↦ hr.trans hadj.symm.reachable⟩ rfl rfl
      have hne : u ≠ v₀ := fun h0 ↦ hnu (h0 ▸ SimpleGraph.Reachable.refl (G := G.deleteEdges J) v₀)
      have hzu := congrFun (h z hz_const) ⟨u, hne⟩; simp [z, hnu] at hzu
    exact (hreach_v₀ a).symm.trans (hreach_v₀ b)
  · intro hconn z hz; ext ⟨v, hv⟩; obtain ⟨w⟩ := hconn v₀ v
    suffices hwalk : ∀ {a b : V}, (G.deleteEdges J).Walk a b →
        (if h : a = v₀ then (0 : ℝ) else z ⟨a, h⟩) = (if h : b = v₀ then 0 else z ⟨b, h⟩) by
      simpa [hv] using (hwalk w).symm
    intro a b p; induction p with
    | nil => rfl
    | @cons x y u hxy _ ih =>
      have hadj := SimpleGraph.deleteEdges_adj.mp hxy
      let e : E(Graph.ofSimpleGraph G) := ⟨s(x, y), G.mem_edgeSet.mpr hadj.1⟩
      let c := (edgePartitionEquiv G T).symm e
      have heq := hz c (fun hcS ↦ hadj.2 ⟨c, hcS, by simp [c, e]⟩)
      simp only [c, Equiv.apply_symm_apply, zExt] at heq
      have hlink := (Graph.ofSimpleGraph_isLink G e.1 x y).mpr ⟨rfl, e.2⟩
      have hstep : (if h : x = v₀ then (0 : ℝ) else z ⟨x, h⟩) =
          (if h : y = v₀ then 0 else z ⟨y, h⟩) := by
        rcases hlink.eq_and_eq_or_eq_and_eq (o.isLink e) with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simpa [hx, hy] using heq
        · simpa [hx, hy] using heq.symm
      exact hstep.trans ih

/-- Equivalence between `LinearIndepOn` on columns of `cographicMatrix`, containing a spanning
tree in the complement edge set, and independence in `(Graph.ofSimpleGraph G).bondMatroid`. -/
theorem linearIndependent_cols_cographicMatrix_iff_bondMatroid (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    (S : Set (NonTreeEdge G T ⊕ TreeEdge G T)) :
    let J : Set (Sym2 V) := (fun c ↦ (edgePartitionEquiv G T c).1) '' S
    (LinearIndepOn ℝ ((cographicMatrix G o T v₀).map (Int.cast : ℤ → ℝ)).col S ↔
        (Graph.ofSimpleGraph G).bondMatroid.Indep J) ∧
      ((Graph.ofSimpleGraph G).bondMatroid.Indep J ↔
        ∃ T' : G.SpanningTree, T'.toSimpleGraph.edgeSet ⊆ G.edgeSet \ J) := by
  let J : Set (Sym2 V) := (fun c ↦ (edgePartitionEquiv G T c).1) '' S
  have hJG : J ⊆ E(Graph.ofSimpleGraph G) := by
    rintro _ ⟨c, _, rfl⟩; exact (edgePartitionEquiv G T c).2
  have hG : G.Connected := T.isTree.connected.mono T.le
  have hconn_iff : (G.deleteEdges J).Connected ↔ (Graph.ofSimpleGraph G).bondMatroid.Indep J := by
    rw [Graph.bondMatroid_indep_iff, and_iff_right hJG]
    refine ⟨fun hdel x y ↦ ?_, fun hreach ↦ ?_⟩
    · simp only [Graph.ofSimpleGraph_deleteEdges, SimpleGraph.reachable_ofSimpleGraph_iff]
      exact ⟨fun _ ↦ hG x y, fun _ ↦ hdel x y⟩
    · have : Nonempty V := ⟨v₀⟩; refine ⟨fun x y ↦ ?_⟩
      have h := (@hreach x y).mpr ((SimpleGraph.reachable_ofSimpleGraph_iff G x y).mpr (hG x y))
      rwa [Graph.ofSimpleGraph_deleteEdges, SimpleGraph.reachable_ofSimpleGraph_iff] at h
  have htree_iff : (Graph.ofSimpleGraph G).bondMatroid.Indep J ↔
      ∃ T' : G.SpanningTree, T'.toSimpleGraph.edgeSet ⊆ G.edgeSet \ J := by
    rw [← hconn_iff]
    refine ⟨fun hdel ↦ ?_, fun ⟨T', hT'sub⟩ ↦ T'.isTree.connected.mono fun u v huv ↦
      SimpleGraph.deleteEdges_adj.mpr
        ⟨T'.le huv, (hT'sub ((SimpleGraph.mem_edgeSet T'.toSimpleGraph).mpr huv)).2⟩⟩
    obtain ⟨T', hT'le, hT'tree⟩ := hdel.exists_isTree_le
    exact ⟨⟨T', hT'le.trans (SimpleGraph.deleteEdges_le J), hT'tree⟩,
      SimpleGraph.edgeSet_deleteEdges (G := G) J ▸ SimpleGraph.edgeSet_mono hT'le⟩
  exact ⟨(linearIndependent_cols_cographicMatrix_iff G o T v₀ S).trans hconn_iff, htree_iff⟩

/-- Every linearly independent column subset of `cographicMatrix` (under any finite reindexing)
has `submatrixMinorGcd` equal to `1`. -/
theorem cographicMatrix_minorGcd_eq_one {n m : ℕ} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    (eRow : NonTreeEdge G T ≃ Fin n) (eCol : NonTreeEdge G T ⊕ TreeEdge G T ≃ Fin m)
    {F : Finset (Fin m)} (hF : F ∈ ((cographicMatrix G o T v₀).reindex eRow eCol).indepColSubsets) :
    ((cographicMatrix G o T v₀).reindex eRow eCol).submatrixMinorGcd F = 1 :=
  submatrixMinorGcd_eq_one_of_isTotallyUnimodular
    ((isTotallyUnimodular_cographicMatrix G o T v₀).reindex eRow eCol) hF

/-- On non-tree chords `r, r'`, `cographicMatrixOnEdges` restricts to the identity matrix. -/
theorem cographicMatrixOnEdges_apply_inl (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    (r r' : NonTreeEdge G T) :
    cographicMatrixOnEdges G o T v₀ r r'.1 = if r = r' then 1 else 0 := by
  have hs : (edgePartitionEquiv G T).symm r'.1 = Sum.inl r' :=
    (edgePartitionEquiv G T).symm_apply_eq.mpr (by simp [edgePartitionEquiv])
  rw [cographicMatrixOnEdges_def, Matrix.submatrix_apply, id_eq, hs, cographicMatrix_def,
    Matrix.fromCols_apply_inl, Matrix.one_apply]

private lemma cographicMatrixOnEdges_apply_inr (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    (r : NonTreeEdge G T) (t : TreeEdge G T) :
    cographicMatrixOnEdges G o T v₀ r t.1 =
      -networkMatrix G o T v₀ ((treeVertexEquiv G T v₀).symm t) r := by
  have hs : (edgePartitionEquiv G T).symm t.1 = Sum.inr t :=
    (edgePartitionEquiv G T).symm_apply_eq.mpr (by simp [edgePartitionEquiv])
  rw [cographicMatrixOnEdges_def, Matrix.submatrix_apply, id_eq, hs, cographicMatrix_def,
    Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq, Matrix.neg_apply,
    Matrix.transpose_apply]

/-- Row-orthogonality `A_G * (A_G^△)ᵀ = 0` between the oriented incidence matrix and
`cographicMatrixOnEdges`. -/
theorem incidenceMatrix_mul_cographicMatrixOnEdges_transpose (G : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph G)] (o : (Graph.ofSimpleGraph G).Orientation)
    (T : G.SpanningTree) (v₀ : V) :
    o.incidenceMatrix ℤ * (cographicMatrixOnEdges G o T v₀)ᵀ = 0 := by
  classical
  let _ : Fintype (NonTreeEdge G T) := Fintype.ofFinite _
  let _ : Fintype (TreeEdge G T) := Fintype.ofFinite _; let eE := edgePartitionEquiv G T
  let A₀ := (o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ ℤ).submatrix (nonRootEquiv G v₀) eE
  have hA₀ : A₀ * (cographicMatrix G o T v₀)ᵀ = 0 := by
    have heq : A₀ = treeSquareIncidenceMatrix G o T v₀ * networkExtendedMatrix G o T v₀ := by
      rw [networkExtendedMatrix_eq_mul, ← Matrix.mul_assoc, treeSquare_mul_treeInv, Matrix.one_mul]
    rw [heq, Matrix.mul_assoc, networkMatrix_mul_cographicMatrix_transpose, Matrix.mul_zero]
  have hne (u : V(Graph.ofSimpleGraph G)) (hu : u.1 ≠ v₀) (r : NonTreeEdge G T) :
      (o.incidenceMatrix ℤ * (cographicMatrixOnEdges G o T v₀)ᵀ) u r = 0 := by
    have h0 := congrFun (congrFun hA₀ ⟨u.1, hu⟩) r
    rw [Matrix.mul_apply, Matrix.zero_apply] at h0; rw [Matrix.mul_apply, ← h0]
    exact Fintype.sum_equiv eE.symm _ _ fun _ ↦ by
      simp [A₀, eE, nonRootEquiv, cographicMatrixOnEdges_def,
        Graph.Orientation.reducedIncidenceMatrix_apply]
  ext ⟨w, hw⟩ r; by_cases hw0 : w = v₀
  · subst hw0; rw [Matrix.zero_apply]
    have hsum : ∑ u : V(Graph.ofSimpleGraph G),
        (o.incidenceMatrix ℤ * (cographicMatrixOnEdges G o T w)ᵀ) u r = 0 := by
      simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun e _ ↦ by
        rw [← Finset.sum_mul, o.sum_incidenceMatrix_col, zero_mul]
    rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨w, hw⟩), Finset.sum_eq_zero
      (fun u hu ↦ hne u (fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)) r), add_zero] at hsum
  · exact hne ⟨w, hw⟩ hw0 r

/-- Reconstruction of any matrix `M` in the right kernel of `o.incidenceMatrix R` from its
non-tree chord rows via `(cographicMatrixOnEdges G o T v₀)ᵀ`. -/
theorem cographicMatrixOnEdges_transpose_mul_submatrix {R κ : Type*} [CommRing R]
    (G : SimpleGraph V) [Fintype E(Graph.ofSimpleGraph G)]
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    [Fintype (NonTreeEdge G T)] {M : Matrix E(Graph.ofSimpleGraph G) κ R}
    (hM : o.incidenceMatrix R * M = 0) :
    ((cographicMatrixOnEdges G o T v₀).map (Int.cast : ℤ → R))ᵀ *
      M.submatrix Subtype.val id = M := by
  classical
  let _ : Fintype (TreeEdge G T) := Fintype.ofFinite _
  let eE := edgePartitionEquiv G T; let eT := treeVertexEquiv G T v₀; let f := Int.castRingHom R
  let A₀ := (o.reducedIncidenceMatrix ⟨v₀, Set.mem_univ v₀⟩ R).submatrix (nonRootEquiv G v₀) eE
  have hA₀M : A₀ * M.submatrix eE id = 0 := by
    ext v k; have h0 := congrFun (congrFun hM ⟨v.1, Set.mem_univ v.1⟩) k
    rw [Matrix.mul_apply, Matrix.zero_apply] at h0 ⊢; rw [← h0]
    exact Fintype.sum_equiv eE _ _ fun _ ↦ by
      simp [A₀, nonRootEquiv, Graph.Orientation.reducedIncidenceMatrix_apply]
  have hBM : (networkExtendedMatrix G o T v₀).map f * M.submatrix eE id = 0 := by
    have hB_eq : (networkExtendedMatrix G o T v₀).map f = (treeInvMatrix G o T v₀).map f * A₀ := by
      rw [networkExtendedMatrix_eq_mul, Matrix.map_mul]; congr 1
      ext v c; simp [A₀, eE, f, Graph.Orientation.reducedIncidenceMatrix_apply,
        ← o.map_incidenceMatrix (Int.castRingHom R)]
    rw [hB_eq, Matrix.mul_assoc, hA₀M, Matrix.mul_zero]
  ext e k; rw [Matrix.mul_apply]; rcases hc : eE.symm e with r | t
  · have he : e = r.1 := by simpa [eE, edgePartitionEquiv] using eE.symm_apply_eq.mp hc
    subst he; simp [cographicMatrixOnEdges_apply_inl]
  · have he : e = t.1 := by simpa [eE, edgePartitionEquiv] using eE.symm_apply_eq.mp hc
    have hv := congrFun (congrFun hBM (eT.symm t)) k
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply] at hv
    have htree : ∑ t' : TreeEdge G T, ((networkExtendedMatrix G o T v₀).map f)
        (eT.symm t) (Sum.inr t') * M (eE (Sum.inr t')) k = M e k := by
      rw [Finset.sum_eq_single t (fun t' _ ht' ↦ by
          rw [Matrix.map_apply, networkExtendedMatrix_def, Matrix.fromCols_apply_inr,
            Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne (eT.symm.injective.ne ht'.symm),
            map_zero, zero_mul]) (fun h ↦ (h (Finset.mem_univ t)).elim),
        Matrix.map_apply, networkExtendedMatrix_def, Matrix.fromCols_apply_inr,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq, map_one, one_mul]
      have ht1 : eE (Sum.inr t) = t.1 := by simp [eE, edgePartitionEquiv]
      rw [ht1, he]
    have hchord : ∑ r' : NonTreeEdge G T,
        (((cographicMatrixOnEdges G o T v₀).map (Int.cast : ℤ → R))ᵀ e r' *
          M.submatrix Subtype.val id r' k) =
        -(∑ r' : NonTreeEdge G T, ((networkExtendedMatrix G o T v₀).map f)
          (eT.symm t) (Sum.inl r') * M.submatrix eE id (Sum.inl r') k) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have hr1 : eE (Sum.inl r') = r'.1 := by simp [eE, edgePartitionEquiv]
      rw [he, Matrix.transpose_apply, Matrix.map_apply, cographicMatrixOnEdges_apply_inr,
        Int.cast_neg, neg_mul, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        networkExtendedMatrix_def, Matrix.fromCols_apply_inl, Matrix.submatrix_apply, id_eq, hr1]
      rfl
    dsimp only [Matrix.submatrix_apply, id_eq] at hv; rw [htree] at hv
    exact neg_eq_iff_add_eq_zero.mpr hv ▸ hchord

/-- Unimodular equivalence of `cographicMatrixOnEdges` across spanning trees and roots: up to row
reindexing `eR`, changing `(T₁, v₁)` to `(T₂, v₂)` left-multiplies the cographic representation
matrix by an integer unimodular matrix `U ∈ GL (NonTreeEdge G T₁) ℤ`. -/
theorem cographicMatrixOnEdges_unimodular_equiv (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T₁ T₂ : G.SpanningTree) (v₁ v₂ : V)
    [Fintype (NonTreeEdge G T₁)] :
    ∃ (eR : NonTreeEdge G T₁ ≃ NonTreeEdge G T₂)
      (U : Matrix.GeneralLinearGroup (NonTreeEdge G T₁) ℤ),
      (cographicMatrixOnEdges G o T₂ v₂).submatrix eR id =
        (U : Matrix (NonTreeEdge G T₁) (NonTreeEdge G T₁) ℤ) *
          cographicMatrixOnEdges G o T₁ v₁ := by
  classical
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  let _ : Fintype (NonTreeEdge G T₂) := Fintype.ofFinite _
  let C₁ := cographicMatrixOnEdges G o T₁ v₁; let C₂ := cographicMatrixOnEdges G o T₂ v₂
  let P₁₂ : Matrix (NonTreeEdge G T₁) (NonTreeEdge G T₂) ℤ := C₂ᵀ.submatrix Subtype.val id
  let P₂₁ : Matrix (NonTreeEdge G T₂) (NonTreeEdge G T₁) ℤ := C₁ᵀ.submatrix Subtype.val id
  have h₁₂ : C₁ᵀ * P₁₂ = C₂ᵀ := by
    ext e r; simpa [C₁, C₂, P₁₂, Matrix.mul_apply] using congrFun (congrFun
      (cographicMatrixOnEdges_transpose_mul_submatrix G o T₁ v₁
        (incidenceMatrix_mul_cographicMatrixOnEdges_transpose G o T₂ v₂)) e) r
  have h₂₁ : C₂ᵀ * P₂₁ = C₁ᵀ := by
    ext e r; simpa [C₁, C₂, P₂₁, Matrix.mul_apply] using congrFun (congrFun
      (cographicMatrixOnEdges_transpose_mul_submatrix G o T₂ v₂
        (incidenceMatrix_mul_cographicMatrixOnEdges_transpose G o T₁ v₁)) e) r
  have hsub (T : G.SpanningTree) (v₀ : V) :
      (cographicMatrixOnEdges G o T v₀)ᵀ.submatrix (Subtype.val : NonTreeEdge G T → _) id = 1 := by
    ext r r'; simp [cographicMatrixOnEdges_apply_inl, Matrix.one_apply, eq_comm]
  have hP₁₂ : P₁₂ * P₂₁ = 1 := by
    calc P₁₂ * P₂₁ = (C₁ᵀ.submatrix Subtype.val id) * (P₁₂ * P₂₁) := by
          rw [hsub T₁ v₁, Matrix.one_mul]
      _ = (C₁ᵀ * (P₁₂ * P₂₁)).submatrix Subtype.val id := rfl
      _ = 1 := by rw [← Matrix.mul_assoc, h₁₂, h₂₁, hsub T₁ v₁]
  have hP₂₁ : P₂₁ * P₁₂ = 1 := by
    calc P₂₁ * P₁₂ = (C₂ᵀ.submatrix Subtype.val id) * (P₂₁ * P₁₂) := by
          rw [hsub T₂ v₂, Matrix.one_mul]
      _ = (C₂ᵀ * (P₂₁ * P₁₂)).submatrix Subtype.val id := rfl
      _ = 1 := by rw [← Matrix.mul_assoc, h₂₁, h₁₂, hsub T₂ v₂]
  let eR : NonTreeEdge G T₁ ≃ NonTreeEdge G T₂ :=
    Fintype.equivOfCardEq ((card_nonTreeEdge_eq G T₁ v₁).trans (card_nonTreeEdge_eq G T₂ v₂).symm)
  refine ⟨eR, ⟨P₁₂ᵀ.submatrix eR id, P₂₁ᵀ.submatrix id eR, ?_, ?_⟩, ?_⟩
  · ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have h := congrFun (congrFun (congrArg Matrix.transpose hP₂₁) (eR i)) (eR j)
    rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_apply] at h
    exact h.trans (by simp [Matrix.one_apply, eR.injective.eq_iff])
  · ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_equiv eR _ (fun r ↦ P₂₁ᵀ i r * P₁₂ᵀ r j) fun _ ↦ rfl]
    have h := congrFun (congrFun (congrArg Matrix.transpose hP₁₂) i) j
    rwa [Matrix.transpose_mul, Matrix.transpose_one, Matrix.mul_apply] at h
  · have hC₂ : C₂ = P₁₂ᵀ * C₁ := by
      simpa [Matrix.transpose_mul] using (congrArg Matrix.transpose h₁₂).symm
    change C₂.submatrix eR id = _; rw [hC₂]; rfl

end NetworkAndCographic

/-! ### 3. Ehrhart Polynomial of the Cographic Tocyclotope -/

section CographicEhrhart

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of edge subsets `J ⊆ G.edgeSet` of cardinality `k` whose complement
`G.edgeSet \ J` is a spanning set of `G` (i.e. `G.deleteEdges J` is connected). -/
noncomputable def spanningComplementOfCard (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun J : Finset (Sym2 V) ↦
    (J : Set (Sym2 V)) ⊆ G.edgeSet ∧ J.card = k ∧ (G.deleteEdges (J : Set (Sym2 V))).Connected

/-- Membership criterion for `spanningComplementOfCard`. -/
@[simp]
theorem mem_spanningComplementOfCard_iff (G : SimpleGraph V) {k : ℕ} {J : Finset (Sym2 V)} :
    J ∈ spanningComplementOfCard G k ↔
      (J : Set (Sym2 V)) ⊆ G.edgeSet ∧ J.card = k ∧
        (G.deleteEdges (J : Set (Sym2 V))).Connected := by
  classical
  simp [spanningComplementOfCard]

/-- The finset of spanning edge sets `S ⊆ G.edgeSet` of cardinality `s` (i.e. `fromEdgeSet S` is
connected). -/
noncomputable def spanningSetsOfCard (G : SimpleGraph V) (s : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun S : Finset (Sym2 V) ↦
    (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card = s ∧
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Connected

/-- Membership criterion for `spanningSetsOfCard`. -/
@[simp]
theorem mem_spanningSetsOfCard_iff (G : SimpleGraph V) {s : ℕ} {S : Finset (Sym2 V)} :
    S ∈ spanningSetsOfCard G s ↔
      (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card = s ∧
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Connected := by
  classical
  simp [spanningSetsOfCard]

/-- Counting spanning-set complements of size `k` equals counting spanning sets of size
`|E| - k`. -/
theorem card_spanningComplementOfCard_eq_spanningSetsOfCard (G : SimpleGraph V)
    {k : ℕ} (hk : k ≤ G.edgeSet.ncard) :
    (spanningComplementOfCard G k).card =
      (spanningSetsOfCard G (G.edgeSet.ncard - k)).card := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hm : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  refine Finset.card_bij (fun J _ ↦ G.edgeFinset \ J) ?_ ?_ ?_
  · intro J hJ; obtain ⟨_, hJG, rfl, hconn⟩ := Finset.mem_filter.mp hJ
    have hJG' : J ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hJG he)
    have hfg : SimpleGraph.fromEdgeSet (G.edgeSet \ (J : Set (Sym2 V))) =
        G.deleteEdges (J : Set (Sym2 V)) := by
      ext u v; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
        ne_eq, SimpleGraph.deleteEdges_adj]
      exact ⟨fun ⟨⟨h, hJ⟩, _⟩ ↦ ⟨h, hJ⟩, fun ⟨h, hJ⟩ ↦ ⟨⟨h, hJ⟩, h.ne⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦
      SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1,
      by rw [Finset.card_sdiff_of_subset hJG', hm], ?_⟩
    rwa [Finset.coe_sdiff, SimpleGraph.coe_edgeFinset, hfg]
  · intro J₁ hJ₁ J₂ hJ₂ heq
    rw [← Finset.sdiff_sdiff_eq_self (fun e he ↦
        SimpleGraph.mem_edgeFinset.mpr ((Finset.mem_filter.mp hJ₁).2.1 he)),
      ← Finset.sdiff_sdiff_eq_self (fun e he ↦
        SimpleGraph.mem_edgeFinset.mpr ((Finset.mem_filter.mp hJ₂).2.1 he)), heq]
  · intro S hS; obtain ⟨_, hSG, hcardS, hconn⟩ := Finset.mem_filter.mp hS
    have hSG' : S ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hSG he)
    have hdg : G.deleteEdges (G.edgeSet \ (S : Set (Sym2 V))) =
        SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) := by
      ext u v; simp only [SimpleGraph.deleteEdges_adj, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
        not_and, not_not, SimpleGraph.fromEdgeSet_adj, ne_eq]
      exact ⟨fun ⟨huv, hnot⟩ ↦ ⟨hnot huv, huv.ne⟩,
        fun ⟨hs, _⟩ ↦ ⟨G.mem_edgeSet.mp (hSG hs), fun _ ↦ hs⟩⟩
    refine ⟨G.edgeFinset \ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦
      SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp he)).1,
      by rw [Finset.card_sdiff_of_subset hSG', hm, hcardS]; exact Nat.sub_sub_self hk, ?_⟩,
      Finset.sdiff_sdiff_eq_self hSG'⟩
    rwa [Finset.coe_sdiff, SimpleGraph.coe_edgeFinset, hdg]

omit [DecidableEq V] in
private lemma card_le_nonTreeEdge_of_connected_deleteEdges {G : SimpleGraph V}
    {J : Finset (Sym2 V)} (hJG : (J : Set (Sym2 V)) ⊆ G.edgeSet)
    (hconn : (G.deleteEdges (J : Set (Sym2 V))).Connected) :
    Fintype.card V - 1 ≤ G.edgeSet.ncard ∧
      J.card ≤ G.edgeSet.ncard + 1 - Fintype.card V := by
  classical
  obtain ⟨T', hT'le, hT'tree⟩ := hconn.exists_isTree_le
  let _ : Fintype G.edgeSet := Fintype.ofFinite _; let _ : Fintype T'.edgeSet := Fintype.ofFinite _
  have hm : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hT'card : T'.edgeFinset.card + 1 = Fintype.card V := hT'tree.card_edgeFinset
  have hsub : T'.edgeFinset ⊆ G.edgeFinset \ J := fun e he ↦ by
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    have he_del := SimpleGraph.edgeSet_mono hT'le (SimpleGraph.mem_edgeFinset.mp he)
    rwa [SimpleGraph.edgeSet_deleteEdges] at he_del
  have hJsub : J ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hJG he)
  have hJle := Finset.card_le_card hJsub; have hle_sdiff := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hJsub, hm] at hle_sdiff; rw [hm] at hJle; omega

/-- Exact tight-degree Ehrhart formula for the cographic tocyclotope of a finite simple graph
with spanning tree `T`, summing up to `|E| + 1 - |V|`. -/
theorem ehrCount_cographicTocyclotope_tight (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) (t : ℕ) :
    LatticePolytope.ehrCount (cographicTocyclotope G o T v₀) t =
      ∑ k ∈ Finset.range (G.edgeSet.ncard + 2 - Fintype.card V),
        (spanningComplementOfCard G k).card * t ^ k := by
  classical
  let _ : Fintype (NonTreeEdge G T) := Fintype.ofFinite _
  let _ : Fintype (TreeEdge G T) := Fintype.ofFinite _
  let nr := Fintype.card (NonTreeEdge G T); let m := Fintype.card (NonTreeEdge G T ⊕ TreeEdge G T)
  let eR : NonTreeEdge G T ≃ Fin nr := Fintype.equivFin _
  let eCol : NonTreeEdge G T ⊕ TreeEdge G T ≃ Fin m := Fintype.equivFin _
  let A := (cographicMatrix G o T v₀).reindex eR eCol
  have hnr : nr = G.edgeSet.ncard + 1 - Fintype.card V := card_nonTreeEdge_eq G T v₀
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hT_le : Fintype.card V - 1 ≤ G.edgeSet.ncard :=
    (card_le_nonTreeEdge_of_connected_deleteEdges (G := G) (J := (∅ : Finset (Sym2 V)))
      (by simp) (by simpa using T.isTree.connected.mono T.le)).1
  have hrange : G.edgeSet.ncard + 2 - Fintype.card V = nr + 1 := by omega
  let toEdge : Fin m → Sym2 V := fun j ↦ (edgePartitionEquiv G T (eCol.symm j)).1
  have htoEdge_inj : Function.Injective toEdge := fun _ _ h ↦
    eCol.symm.injective ((edgePartitionEquiv G T).injective (Subtype.ext h))
  have hmem_indep (F : Finset (Fin m)) :
      F ∈ A.indepColSubsets ↔
        (G.deleteEdges ((F.image toEdge : Finset (Sym2 V)) : Set (Sym2 V))).Connected := by
    let S : Set (NonTreeEdge G T ⊕ TreeEdge G T) := eCol.symm '' (F : Set (Fin m))
    have hJS : ((F.image toEdge : Finset (Sym2 V)) : Set (Sym2 V)) =
        (fun c ↦ (edgePartitionEquiv G T c).1) '' S := by
      ext e; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, toEdge]
      exact ⟨fun ⟨j, hj, hje⟩ ↦ ⟨eCol.symm j, ⟨j, hj, rfl⟩, hje⟩,
        fun ⟨c, ⟨j, hj, hje⟩, hce⟩ ↦ ⟨j, hj, hje ▸ hce⟩⟩
    let eFS : F ≃ S :=
      { toFun := fun j ↦ ⟨eCol.symm j.1, j.1, j.2, rfl⟩
        invFun := fun c ↦ ⟨eCol c.1, by
          rcases c.2 with ⟨j, hj, hje⟩
          exact (by rw [← hje, Equiv.apply_symm_apply] : eCol c.1 = j) ▸ hj⟩
        left_inv := fun _ ↦ Subtype.ext (Equiv.apply_symm_apply _ _)
        right_inv := fun _ ↦ Subtype.ext (Equiv.symm_apply_apply _ _) }
    let fLin : (NonTreeEdge G T → ℝ) ≃ₗ[ℝ] (Fin nr → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ eR.symm
    have hcomp : (fun j : F ↦ fun i : Fin nr ↦ (A i j.1 : ℝ)) = fLin.toLinearMap ∘
        fun j : F ↦ fun r : NonTreeEdge G T ↦
          ((cographicMatrix G o T v₀).map (Int.cast : ℤ → ℝ)) r (eCol.symm j.1) := rfl
    have hli := linearIndependent_cols_cographicMatrix_iff G o T v₀ S; dsimp only at hli
    rw [Matrix.mem_indepColSubsets_iff, hJS, ← hli, LinearIndepOn, ← linearIndependent_equiv eFS]
    change LinearIndependent ℝ (fun j : F ↦ fun i : Fin nr ↦ (A i j.1 : ℝ)) ↔
      LinearIndependent ℝ
        ((fun c : S ↦ ((cographicMatrix G o T v₀).map (Int.cast : ℤ → ℝ)).col c.1) ∘ eFS)
    rw [hcomp, fLin.toLinearMap.linearIndependent_iff fLin.ker]; rfl
  rw [cographicTocyclotope_def, ehrCount_zonotope_reindex eR eCol (cographicMatrix G o T v₀) t]
  change LatticePolytope.ehrCount (Matrix.zonotope (A.map Int.cast)) t = _
  rw [LatticePolytope.ehrCount_zonotope_eq_sum]
  have hsum1 : (∑ F ∈ A.indepColSubsets, A.submatrixMinorGcd F * t ^ F.card) =
      ∑ F ∈ A.indepColSubsets, t ^ F.card := Finset.sum_congr rfl fun F hF ↦ by
    rw [cographicMatrix_minorGcd_eq_one G o T v₀ eR eCol hF, one_mul]
  rw [hsum1, hrange]
  let allComps : Finset (Finset (Sym2 V)) := Finset.univ.filter fun J : Finset (Sym2 V) ↦
    (J : Set (Sym2 V)) ⊆ G.edgeSet ∧ (G.deleteEdges (J : Set (Sym2 V))).Connected
  have hsum2 : (∑ F ∈ A.indepColSubsets, t ^ F.card) = ∑ J ∈ allComps, t ^ J.card := by
    refine Finset.sum_bij (fun F _ ↦ F.image toEdge) ?_
      (fun _ _ _ _ h ↦ Finset.image_injective htoEdge_inj h) ?_
      (fun F _ ↦ by rw [Finset.card_image_of_injective F htoEdge_inj])
    · intro F hF
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_, (hmem_indep F).mp hF⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨j, _, rfl⟩
      exact (edgePartitionEquiv G T (eCol.symm j)).2
    · intro J hJ; obtain ⟨_, hJG, hconn⟩ := Finset.mem_filter.mp hJ
      let F : Finset (Fin m) := Finset.univ.filter fun j ↦ toEdge j ∈ J
      have hFJ : F.image toEdge = J := by
        ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, F]
        refine ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun he ↦ ?_⟩
        let j : Fin m := eCol ((edgePartitionEquiv G T).symm ⟨e, hJG he⟩)
        exact ⟨j, by simpa [toEdge, j] using he, by simp [toEdge, j]⟩
      exact ⟨F, (hmem_indep F).mpr (by rwa [hFJ]), hFJ⟩
  rw [hsum2]
  have hmaps : ∀ J ∈ allComps, J.card ∈ Finset.range (nr + 1) := fun J hJ ↦ by
    obtain ⟨_, hJG, hconn⟩ := Finset.mem_filter.mp hJ
    have hle := (card_le_nonTreeEdge_of_connected_deleteEdges hJG hconn).2
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun J ↦ t ^ J.card)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : allComps.filter (fun J ↦ J.card = k) = spanningComplementOfCard G k := by
    ext J; simp only [allComps, spanningComplementOfCard, Finset.mem_filter, Finset.mem_univ,
      true_and]; tauto
  rw [hfilt, Finset.sum_congr rfl (fun J hJ ↦ by rw [(Finset.mem_filter.mp hJ).2.2.1]),
    Finset.sum_const, smul_eq_mul]

/-- **Cographic Tocyclotope Ehrhart Theorem**: for any finite
connected simple graph $G = (V, E)$, the Ehrhart polynomial of the tocyclotope
$\mathcal{Z}(\mathbf{A}_G^\triangle)$ equals $\sum_{k=0}^{|E|-|V|+1} d_k t^k$, where $d_k$ is
the number of complements of spanning sets of size $k$ in $G$. -/
theorem ehrCount_cographicTocyclotope (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) (t : ℕ) :
    LatticePolytope.ehrCount (cographicTocyclotope G o T v₀) t =
      ∑ k ∈ Finset.range (G.edgeSet.ncard - Fintype.card V + 2),
        (spanningComplementOfCard G k).card * t ^ k := by
  classical
  rw [ehrCount_cographicTocyclotope_tight G o T v₀ t]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk_big hk_small ↦ ?_
  rw [Finset.mem_range] at hk_big hk_small
  have hzero : spanningComplementOfCard G k = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro J hJ; rw [spanningComplementOfCard, Finset.mem_filter] at hJ
    obtain ⟨_, hJG, rfl, hconn⟩ := hJ
    have hle2 := card_le_nonTreeEdge_of_connected_deleteEdges hJG hconn; omega
  simp [hzero]

/-- The Ehrhart polynomial of `cographicTocyclotope G o T v₀` is independent of the choice of
spanning tree `T` and root vertex `v₀`. -/
theorem ehrCount_cographicTocyclotope_eq_of_spanningTree (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (T₁ T₂ : G.SpanningTree) (v₁ v₂ : V) (t : ℕ) :
    LatticePolytope.ehrCount (cographicTocyclotope G o T₁ v₁) t =
      LatticePolytope.ehrCount (cographicTocyclotope G o T₂ v₂) t := by
  rw [ehrCount_cographicTocyclotope_tight G o T₁ v₁ t,
    ehrCount_cographicTocyclotope_tight G o T₂ v₂ t]

/-- The finset of acyclic edge subsets (forests) `F ⊆ G.edgeSet` of cardinality `r`. -/
noncomputable def forestSubsetsOfCard (G : SimpleGraph V) (r : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun F : Finset (Sym2 V) ↦
    (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card = r ∧
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic

omit [DecidableEq V] in
/-- Membership criterion for `forestSubsetsOfCard`. -/
@[simp]
theorem mem_forestSubsetsOfCard_iff (G : SimpleGraph V) {r : ℕ} {F : Finset (Sym2 V)} :
    F ∈ forestSubsetsOfCard G r ↔
      (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card = r ∧
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic := by
  classical
  simp [forestSubsetsOfCard]

end CographicEhrhart

end Papers.arxiv_2409_15227
