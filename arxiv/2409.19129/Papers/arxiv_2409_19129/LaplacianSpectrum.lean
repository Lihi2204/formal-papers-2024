module

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Weighted Graph Laplacians, Matrix-Tree Identities, and Spectral Bounds (`arXiv:2409.19129`)

Formalizes the directed and symmetric weighted graph Laplacian foundations, matrix-tree identities,
rank-one all-ones spectral perturbations, determinant inequalities, and complete-graph Weyl
eigenvalue lower bounds from Zheng–Duan–Roy, *Consistency of Graphical Model-based Clustering:
Robust Clustering using Bayesian Spanning Forest* (`arXiv:2409.19129`, `CC0 1.0`).

## Main declarations

- **Directed and symmetric weight Laplacians**: `directedWeightLapMatrix`,
  `completeLooplessDigraph`, `outLaplacianMatrix_completeLooplessDigraph`,
  `det_submatrix_directedWeightLapMatrix_eq_arborescenceWeightSum`,
  `det_submatrix_eraseOrderEmb_directedWeightLapMatrix_eq_arborescenceWeightSum`,
  `det_submatrix_directedWeightLapMatrix_fin_three`,
  `exists_pos_weight_det_submatrix_ne_secS1_outArborescence`,
  `weightLapMatrix`, `weightLapMatrix_eq_directedWeightLapMatrix_of_symm`,
  `weightLapMatrix_mulVec_one`, `isSymm_weightLapMatrix`,
  `isHermitian_weightLapMatrix`, `posSemidef_weightLapMatrix`,
  `weightLapMatrix_card_one_minor`,
  `det_submatrix_weightLapMatrix_eq_sum_spanningTree`,
  `det_submatrix_weightLapMatrix_eq_of_isSymm`, `allOnesMatrix`.
- **Laplacian eigenvalues and determinant identities**:
  `eigenvalues₀_last_eq_zero_of_posSemidef`, `disagreementOrthogonalMatrix`,
  `charpoly_add_smul_one_add_smul_allOnes`,
  `eigenvalues_add_smul_one_add_smul_allOnes`,
  `eigenvalues₀_add_smul_one_add_smul_allOnes`,
  `det_add_smul_one_add_smul_allOnes`,
  `det_add_inv_card_smul_allOnes_eq_prod`,
  `det_add_smul_allOnes_eq_card_sq_mul_det_submatrix`,
  `det_add_inv_card_smul_allOnes_eq_card_mul_det_submatrix`.
- **Determinant lemma, monotonicity, and positive definiteness**:
  `matrix_determinant_lemma`, `det_le_det_add_of_posDef_posSemidef`,
  `det_le_det_add_of_posSemidef`,
  `posSemidef_weightLapMatrix_add_smul_allOnes`,
  `posDef_weightLapMatrix_add_smul_allOnes_of_pos`.
- **Weyl complete-graph eigenvalue lower bound**:
  `weightLapMatrix_const_eq_smul_consensusProjMatrix`,
  `eigenvalues₀_consensusProjMatrix_lt`,
  `card_mul_le_eigenvalues₀_weightLapMatrix`.

## Source correspondence

`main_bj.tex` (`arXiv:2409.19129`, `CC0 1.0`):
- Section 2.1 (`L114–119`): `directedWeightLapMatrix`, `weightLapMatrix`,
  `weightLapMatrix_card_one_minor`, `allOnesMatrix`.
- `\label{lem:dir_mat_tree_thm}` (`L282–297`) & Section 2.3 (`L319–321`):
  `completeLooplessDigraph`, `outLaplacianMatrix_completeLooplessDigraph`,
  `det_submatrix_directedWeightLapMatrix_eq_arborescenceWeightSum`,
  `det_submatrix_eraseOrderEmb_directedWeightLapMatrix_eq_arborescenceWeightSum`,
  `det_submatrix_weightLapMatrix_eq_sum_spanningTree`, `det_submatrix_weightLapMatrix_eq_of_isSymm`.
- Section S1 (`L1437–1446`): `det_submatrix_directedWeightLapMatrix_fin_three`,
  `exists_pos_weight_det_submatrix_ne_secS1_outArborescence`.
- `\label{lem:eigens}` (`L1012–1015`): `eigenvalues₀_last_eq_zero_of_posSemidef`,
  `disagreementOrthogonalMatrix`, `charpoly_add_smul_one_add_smul_allOnes`,
  `eigenvalues_add_smul_one_add_smul_allOnes`, `eigenvalues₀_add_smul_one_add_smul_allOnes`,
  `det_add_smul_one_add_smul_allOnes`.
- `\label{remark:det_Ln+J/n}` (`L1021–1028`, Eq. (9)):
  `det_add_inv_card_smul_allOnes_eq_prod`,
  `det_add_smul_allOnes_eq_card_sq_mul_det_submatrix`,
  `det_add_inv_card_smul_allOnes_eq_card_mul_det_submatrix`.
- `\label{lem:matrix_det_lamma}` (`L1031–1034`): `matrix_determinant_lemma`.
- `\label{lem:ineq_det}` (`L1036–1039`) & positivity:
  `det_le_det_add_of_posDef_posSemidef`, `det_le_det_add_of_posSemidef`,
  `posSemidef_weightLapMatrix_add_smul_allOnes`,
  `posDef_weightLapMatrix_add_smul_allOnes_of_pos`.
- Section S2 (`L1572–1576`): `weightLapMatrix_const_eq_smul_consensusProjMatrix`,
  `eigenvalues₀_consensusProjMatrix_lt`, `card_mul_le_eigenvalues₀_weightLapMatrix`.

## Formalization notes

- **Directed matrix-tree orientation (`lem:dir_mat_tree_thm`, `L282–297`; Section 2.3,
  `L157–158`; Section S1, `L1437–1446`, Fig. 2 `L1483–1517`)**: the paper defines the directed
  Laplacian $L_V$ with diagonal entries $\sum_{m \neq i} w_{im}$ (outgoing weight sums) and
  off-diagonal entries $-w_{ij}$, while describing the spanning trees in $\mathcal{T}_{r_0}$ as
  oriented away from the root $r_0$ (out-arborescences). By Tutte's directed matrix-tree theorem for
  the outgoing Laplacian, $|L_V[r_0]|$ equals the weight sum over $r_0$-rooted **in**-arborescences
  (edges directed toward $r_0$). On three vertices with root `0`, the principal cofactor equals
  $w_{10} w_{20} + w_{10} w_{21} + w_{12} w_{20}$
  (`det_submatrix_directedWeightLapMatrix_fin_three`), whereas the Section S1 out-arborescence sum
  $w_{01} w_{02} + w_{01} w_{12} + w_{02} w_{21}$ differs for asymmetric positive weights
  (`exists_pos_weight_det_submatrix_ne_secS1_outArborescence`). Both formulas coincide in the
  symmetric-kernel setting ($w_{ij} = w_{ji}$) adopted throughout Sections 2.3–5.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2409_19129

/-! ### 1. Directed & Symmetric Weight Laplacians and Matrix-Tree Identities -/

section DirectedLaplacian

/-- Weighted directed outgoing Laplacian matrix on vertex type `V` with weight matrix
`w : V → V → R`: diagonal entry `∑ m ∈ univ.erase i, w i m` and off-diagonal entry `-w i j`. -/
def directedWeightLapMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) : Matrix V V R :=
  Matrix.of fun i j ↦ if i = j then ∑ m ∈ Finset.univ.erase i, w i m else -w i j

/-- Definitional expansion of `directedWeightLapMatrix`. -/
theorem directedWeightLapMatrix_def {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) :
    directedWeightLapMatrix w =
      Matrix.of fun i j ↦ if i = j then ∑ m ∈ Finset.univ.erase i, w i m else -w i j := rfl

/-- Diagonal entry of `directedWeightLapMatrix w` at `i`. -/
@[simp, grind =]
theorem directedWeightLapMatrix_apply_same {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) (i : V) :
    directedWeightLapMatrix w i i = ∑ m ∈ Finset.univ.erase i, w i m := by
  simp [directedWeightLapMatrix_def]

/-- Off-diagonal entry of `directedWeightLapMatrix w` at `i ≠ j`. -/
@[simp, grind =]
theorem directedWeightLapMatrix_apply_ne {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (w : V → V → R) {i j : V} (hij : i ≠ j) :
    directedWeightLapMatrix w i j = -w i j := by
  simp [directedWeightLapMatrix_def, hij]

/-- Complete loopless directed graph on `V` whose edges are ordered distinct vertex pairs. -/
def completeLooplessDigraph (V : Type*) : DirectedMultigraph V {e : V × V // e.1 ≠ e.2} where
  src e := e.1.1
  tgt e := e.1.2

/-- Definitional expansion of `completeLooplessDigraph`. -/
theorem completeLooplessDigraph_def (V : Type*) :
    completeLooplessDigraph V = ⟨fun e ↦ e.1.1, fun e ↦ e.1.2⟩ := rfl

/-- Source vertex of an edge in `completeLooplessDigraph`. -/
@[simp, grind =]
theorem completeLooplessDigraph_src {V : Type*} (e : {e : V × V // e.1 ≠ e.2}) :
    (completeLooplessDigraph V).src e = e.1.1 := rfl

/-- Target vertex of an edge in `completeLooplessDigraph`. -/
@[simp, grind =]
theorem completeLooplessDigraph_tgt {V : Type*} (e : {e : V × V // e.1 ≠ e.2}) :
    (completeLooplessDigraph V).tgt e = e.1.2 := rfl

/-- The outgoing Laplacian of `completeLooplessDigraph V` with edge weights `w e.1.1 e.1.2`
equals `directedWeightLapMatrix w`. -/
theorem outLaplacianMatrix_completeLooplessDigraph {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (w : V → V → R) :
    (completeLooplessDigraph V).outLaplacianMatrix (fun e ↦ w e.1.1 e.1.2) =
      directedWeightLapMatrix w := by
  ext i j
  rw [DirectedMultigraph.outLaplacianMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [directedWeightLapMatrix_apply_same]
    have hloop :
        ((completeLooplessDigraph V).outEdges i).filter
          (fun e ↦ (completeLooplessDigraph V).tgt e = i) = ∅ := by
      ext e
      rw [Finset.mem_filter, DirectedMultigraph.mem_outEdges]
      simp only [completeLooplessDigraph_src, completeLooplessDigraph_tgt,
        Finset.notMem_empty, iff_false, not_and]
      exact fun hs ht ↦ e.2 (hs.trans ht.symm)
    rw [hloop, Finset.sum_empty]
    simp only [↓reduceIte, sub_zero]
    refine (Finset.sum_bij
      (fun m hm ↦ ⟨(i, m), (Finset.mem_erase.mp hm).1.symm⟩) ?_ ?_ ?_ ?_).symm
    · intro m _
      rw [DirectedMultigraph.mem_outEdges, completeLooplessDigraph_src]
    · intro m₁ _ m₂ _ h
      exact congrArg (fun e : {e : V × V // e.1 ≠ e.2} ↦ e.1.2) h
    · intro e he
      rw [DirectedMultigraph.mem_outEdges, completeLooplessDigraph_src] at he
      refine ⟨e.1.2, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · exact fun h ↦ e.2 (he.trans h.symm)
      · exact Subtype.ext (Prod.ext he.symm rfl)
    · intro m _; rfl
  · rw [directedWeightLapMatrix_apply_ne w hij]
    simp only [hij, ↓reduceIte, zero_sub]
    have hfilt :
        ((completeLooplessDigraph V).outEdges i).filter
          (fun e ↦ (completeLooplessDigraph V).tgt e = j) = {⟨(i, j), hij⟩} := by
      ext e
      rw [Finset.mem_filter, DirectedMultigraph.mem_outEdges]
      simp only [completeLooplessDigraph_src, completeLooplessDigraph_tgt,
        Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff]
    rw [hfilt, Finset.sum_singleton]

/-- Directed Matrix-Tree Theorem (`Subtype.val` principal `(r₀, r₀)` minor): the cofactor of
`directedWeightLapMatrix w` obtained by deleting row and column `r₀` equals the weight sum over
all `r₀`-rooted in-arborescences of `completeLooplessDigraph V`. -/
theorem det_submatrix_directedWeightLapMatrix_eq_arborescenceWeightSum {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (w : V → V → R) (r₀ : V) :
    ((directedWeightLapMatrix w).submatrix (fun x : {v : V // v ≠ r₀} ↦ x.1)
      (fun x : {v : V // v ≠ r₀} ↦ x.1)).det =
      (completeLooplessDigraph V).arborescenceWeightSum (fun e ↦ w e.1.1 e.1.2) r₀ := by
  rw [← outLaplacianMatrix_completeLooplessDigraph]
  exact (completeLooplessDigraph V).det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum
    (fun e ↦ w e.1.1 e.1.2) r₀

/-- Directed Matrix-Tree Theorem (`SimpleGraph.eraseOrderEmb` principal `(r₀, r₀)` minor): on a
finite linearly ordered vertex type `V`, deleting row and column `r₀` of
`directedWeightLapMatrix w` yields the weight sum over all `r₀`-rooted in-arborescences of
`completeLooplessDigraph V`. -/
theorem det_submatrix_eraseOrderEmb_directedWeightLapMatrix_eq_arborescenceWeightSum
    {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R] (w : V → V → R) (r₀ : V) :
    ((directedWeightLapMatrix w).submatrix (SimpleGraph.eraseOrderEmb r₀)
      (SimpleGraph.eraseOrderEmb r₀)).det =
      (completeLooplessDigraph V).arborescenceWeightSum (fun e ↦ w e.1.1 e.1.2) r₀ := by
  rw [← outLaplacianMatrix_completeLooplessDigraph,
    DirectedMultigraph.det_submatrix_eraseOrderEmb_outLaplacianMatrix]
  have hsign : (-1 : R) ^ (SimpleGraph.ordRank r₀ + SimpleGraph.ordRank r₀) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul]

/-- Explicit 3-vertex principal minor of `directedWeightLapMatrix w` deleting vertex `0`, equal to
the sum over the three `0`-rooted in-arborescences. -/
theorem det_submatrix_directedWeightLapMatrix_fin_three (w : Fin 3 → Fin 3 → ℝ) :
    ((directedWeightLapMatrix w).submatrix Fin.succ Fin.succ).det =
      w 1 0 * w 2 0 + w 1 0 * w 2 1 + w 1 2 * w 2 0 := by
  rw [Matrix.det_fin_two]
  have h11 : ((directedWeightLapMatrix w).submatrix Fin.succ Fin.succ) 0 0 =
      w 1 0 + w 1 2 := by
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, directedWeightLapMatrix_apply_same]
    have hsum : w 1 1 + ∑ m ∈ (Finset.univ : Finset (Fin 3)).erase 1, w 1 m =
        w 1 0 + w 1 1 + w 1 2 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ 1), Fin.sum_univ_three]
    linarith
  have h12 : ((directedWeightLapMatrix w).submatrix Fin.succ Fin.succ) 0 1 = -w 1 2 := by
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    exact directedWeightLapMatrix_apply_ne w (by decide)
  have h21 : ((directedWeightLapMatrix w).submatrix Fin.succ Fin.succ) 1 0 = -w 2 1 := by
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    exact directedWeightLapMatrix_apply_ne w (by decide)
  have h22 : ((directedWeightLapMatrix w).submatrix Fin.succ Fin.succ) 1 1 =
      w 2 0 + w 2 1 := by
    simp only [Matrix.submatrix_apply, Fin.succ_one_eq_two, directedWeightLapMatrix_apply_same]
    have hsum : w 2 2 + ∑ m ∈ (Finset.univ : Finset (Fin 3)).erase 2, w 2 m =
        w 2 0 + w 2 1 + w 2 2 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ 2), Fin.sum_univ_three]
    linarith
  rw [h11, h12, h21, h22]
  ring

/-- Strictly positive asymmetric weight witness on `Fin 3` showing that the principal cofactor
`|(directedWeightLapMatrix w)[0]|` (in-arborescence sum) differs from the out-arborescence sum
`w 0 1 * w 0 2 + w 0 1 * w 1 2 + w 0 2 * w 2 1`. -/
theorem exists_pos_weight_det_submatrix_ne_secS1_outArborescence :
    ∃ w : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 < w i j) ∧
      ((directedWeightLapMatrix w).submatrix Fin.succ Fin.succ).det ≠
        w 0 1 * w 0 2 + w 0 1 * w 1 2 + w 0 2 * w 2 1 := by
  let w : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i.val < j.val then 2 else 1
  refine ⟨w, fun i j ↦ ?_, ?_⟩
  · dsimp only [w]
    split_ifs <;> norm_num
  · rw [det_submatrix_directedWeightLapMatrix_fin_three]
    simp only [w]
    norm_num

end DirectedLaplacian

section SymmetricLaplacian

/-- Weighted combinatorial Laplacian of the complete graph on `V` with weights `f : V → V → R`,
defined as `SimpleGraph.weightedLapMatrix ⊤ f`. -/
noncomputable def weightLapMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (f : V → V → R) : Matrix V V R :=
  SimpleGraph.weightedLapMatrix ⊤ f

/-- Definitional expansion of `weightLapMatrix`. -/
theorem weightLapMatrix_def {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (f : V → V → R) :
    weightLapMatrix f = SimpleGraph.weightedLapMatrix ⊤ f := rfl

/-- Diagonal entry of `weightLapMatrix f` at `i`. -/
@[simp, grind =]
theorem weightLapMatrix_apply_same {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (f : V → V → R) (i : V) :
    weightLapMatrix f i i = ∑ k ∈ Finset.univ.erase i, f k i := by
  classical
  rw [weightLapMatrix_def, SimpleGraph.weightedLapMatrix_apply_same]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [SimpleGraph.top_adj, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [(Finset.mem_erase.mp hk).1]

/-- Off-diagonal entry of `weightLapMatrix f` at `i ≠ j`. -/
@[simp, grind =]
theorem weightLapMatrix_apply_ne {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (f : V → V → R) {i j : V} (hij : i ≠ j) :
    weightLapMatrix f i j = -f i j := by
  classical
  rw [weightLapMatrix_def, SimpleGraph.weightedLapMatrix_apply_of_ne ⊤ f hij]
  simp [hij]

/-- Under symmetric weights `∀ i j, f i j = f j i`, `weightLapMatrix f` coincides with
`directedWeightLapMatrix f`. -/
theorem weightLapMatrix_eq_directedWeightLapMatrix_of_symm {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {f : V → V → R} (hf : ∀ i j, f i j = f j i) :
    weightLapMatrix f = directedWeightLapMatrix f := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [weightLapMatrix_apply_same, directedWeightLapMatrix_apply_same]
    exact Finset.sum_congr rfl fun k _ ↦ hf k i
  · simp [hij]

/-- Under symmetric weights, `weightLapMatrix f *ᵥ (fun _ ↦ 1) = 0`. -/
theorem weightLapMatrix_mulVec_one {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {f : V → V → R} (hf : ∀ i j, f i j = f j i) :
    weightLapMatrix f *ᵥ (fun _ ↦ (1 : R)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  exact SimpleGraph.sum_row_weightedLapMatrix_eq_zero ⊤ hf i

/-- Under symmetric weights, `weightLapMatrix f` is symmetric. -/
theorem isSymm_weightLapMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {f : V → V → R} (hf : ∀ i j, f i j = f j i) :
    (weightLapMatrix f).IsSymm :=
  SimpleGraph.isSymm_weightedLapMatrix ⊤ hf

/-- Under symmetric real weights, `weightLapMatrix f` is Hermitian. -/
theorem isHermitian_weightLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {f : V → V → ℝ}
    (hf : ∀ i j, f i j = f j i) :
    (weightLapMatrix f).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightLapMatrix hf)

/-- Quadratic form expansion of a symmetric weight Laplacian:
`2 * (x ⬝ᵥ (weightLapMatrix f *ᵥ x)) = ∑ i, ∑ j ∈ univ.erase i, f i j * (x i - x j) ^ 2`. -/
theorem two_mul_dotProduct_weightLapMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {f : V → V → ℝ} (hf : ∀ i j, f i j = f j i) (x : V → ℝ) :
    2 * (x ⬝ᵥ (weightLapMatrix f *ᵥ x)) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j * (x i - x j) ^ 2 := by
  have h1 : x ⬝ᵥ (weightLapMatrix f *ᵥ x) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j * (x i * x i - x i * x j) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), weightLapMatrix_apply_same,
      Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [weightLapMatrix_apply_ne f hij, hf j i]
    ring
  have h2 : ∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j * (x j * x j - x j * x i) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j * (x i * x i - x i * x j) := by
    have hite : ∀ g : V → V → ℝ,
        (∑ i : V, ∑ j ∈ Finset.univ.erase i, g i j) =
          ∑ i : V, ∑ j : V, if i = j then 0 else g i j := fun g ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [hij, ↓reduceIte]
    rw [hite, hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij, hf i j]
  rw [h1, two_mul]
  conv_lhs => rhs; rw [← h2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A real weight Laplacian with symmetric weights nonnegative off the diagonal is positive
semidefinite. -/
theorem posSemidef_weightLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {f : V → V → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) :
    (weightLapMatrix f).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_weightLapMatrix hf_symm) ?_
  intro x
  rw [star_trivial]
  have h2 : 0 ≤ 2 * (x ⬝ᵥ (weightLapMatrix f *ᵥ x)) := by
    rw [two_mul_dotProduct_weightLapMatrix_mulVec hf_symm x]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
    exact mul_nonneg (hf_nonneg i j (Finset.mem_erase.mp hj).1.symm) (sq_nonneg _)
  linarith

/-- Single-vertex minor convention: when `Fintype.card V = 1`, deleting row and column `r₀` of
`weightLapMatrix f` yields a `0 × 0` matrix of determinant `1`. -/
theorem weightLapMatrix_card_one_minor {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]
    (f : V → V → R) (r₀ : V) (hcard : Fintype.card V = 1) :
    ((weightLapMatrix f).submatrix (SimpleGraph.eraseOrderEmb r₀)
      (SimpleGraph.eraseOrderEmb r₀)).det = 1 := by
  have _ : IsEmpty (Fin (Fintype.card V - 1)) := ⟨fun k ↦ by have := k.isLt; omega⟩
  exact Matrix.det_isEmpty

/-- **Kirchhoff's Matrix-Tree Theorem** for `weightLapMatrix f`: under symmetric weights, the
principal minor deleting row and column `r₀` equals the sum over spanning trees of `⊤` of the
edge-weight products. -/
theorem det_submatrix_weightLapMatrix_eq_sum_spanningTree {V R : Type*} [Fintype V] [LinearOrder V]
    [CommRing R] {f : V → V → R} (hf : ∀ i j, f i j = f j i) (r₀ : V) :
    ((weightLapMatrix f).submatrix (SimpleGraph.eraseOrderEmb r₀)
      (SimpleGraph.eraseOrderEmb r₀)).det =
      ∑ T : (⊤ : SimpleGraph V).SpanningTree,
        ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight f e := by
  rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate]
  have hsign : (-1 : R) ^ (SimpleGraph.ordRank r₀ + SimpleGraph.ordRank r₀) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul, weightLapMatrix_def]
  exact SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree ⊤ hf r₀ r₀

/-- Under symmetric weights, all principal `(r, r)` minors of `weightLapMatrix f` coincide. -/
theorem det_submatrix_weightLapMatrix_eq_of_isSymm {V R : Type*} [Fintype V] [LinearOrder V]
    [CommRing R] {f : V → V → R} (hf : ∀ i j, f i j = f j i) (r₁ r₂ : V) :
    ((weightLapMatrix f).submatrix (SimpleGraph.eraseOrderEmb r₁)
      (SimpleGraph.eraseOrderEmb r₁)).det =
      ((weightLapMatrix f).submatrix (SimpleGraph.eraseOrderEmb r₂)
        (SimpleGraph.eraseOrderEmb r₂)).det := by
  rw [det_submatrix_weightLapMatrix_eq_sum_spanningTree hf r₁,
    det_submatrix_weightLapMatrix_eq_sum_spanningTree hf r₂]

/-- Under symmetric weights, the sum of all principal `(r, r)` cofactors of `weightLapMatrix f`
equals `Fintype.card V` times any single principal cofactor `r₀`. -/
theorem sum_det_submatrix_weightLapMatrix_eq_card_mul {V R : Type*} [Fintype V] [LinearOrder V]
    [CommRing R] {f : V → V → R} (hf : ∀ i j, f i j = f j i) (r₀ : V) :
    ∑ r : V, ((weightLapMatrix f).submatrix (SimpleGraph.eraseOrderEmb r)
      (SimpleGraph.eraseOrderEmb r)).det =
      (Fintype.card V : R) *
        ((weightLapMatrix f).submatrix (SimpleGraph.eraseOrderEmb r₀)
          (SimpleGraph.eraseOrderEmb r₀)).det := by
  rw [Finset.sum_congr rfl fun r _ ↦ det_submatrix_weightLapMatrix_eq_of_isSymm hf r r₀,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The square matrix of all ones `J = 1 ⊗ 1` on index type `V` over `R`. -/
def allOnesMatrix (V : Type*) (R : Type*) [One R] : Matrix V V R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnesMatrix`. -/
theorem allOnesMatrix_def (V R : Type*) [One R] :
    allOnesMatrix V R = Matrix.of fun _ _ ↦ 1 := rfl

/-- Every entry of `allOnesMatrix V R` equals `1`. -/
@[simp, grind =]
theorem allOnesMatrix_apply {V R : Type*} [One R] (i j : V) :
    allOnesMatrix V R i j = 1 := rfl

/-- `allOnesMatrix V R` equals the rank-one outer product `Matrix.vecMulVec (fun _ ↦ 1)
(fun _ ↦ 1)`. -/
theorem allOnesMatrix_eq_vecMulVec (V R : Type*) [MulOneClass R] :
    allOnesMatrix V R = Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- `allOnesMatrix V R` is symmetric. -/
theorem isSymm_allOnesMatrix (V R : Type*) [One R] :
    (allOnesMatrix V R).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply]

/-- Over `ℝ`, `allOnesMatrix V ℝ` is Hermitian. -/
theorem isHermitian_allOnesMatrix (V : Type*) :
    (allOnesMatrix V ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_allOnesMatrix V ℝ)

/-- Over `ℝ`, `allOnesMatrix V ℝ` is positive semidefinite. -/
theorem posSemidef_allOnesMatrix (V : Type*) [Finite V] :
    (allOnesMatrix V ℝ).PosSemidef := by
  rw [allOnesMatrix_eq_vecMulVec]
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (fun _ : V ↦ (1 : ℝ))

end SymmetricLaplacian

/-! ### 2. Eigenvalues and Determinants of `L + a I + b J` -/

section SpectralPerturbation

/-- On a nonempty finite index type `V`, any real positive semidefinite matrix `L` with the
all-ones vector in its kernel has smallest sorted eigenvalue `0`. -/
theorem eigenvalues₀_last_eq_zero_of_posSemidef {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL_psd : L.PosSemidef) (hL1 : L *ᵥ (fun _ ↦ 1) = 0) :
    hL_psd.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = 0 := by
  let hL := hL_psd.isHermitian
  have hnot_inj : ¬ Function.Injective L.mulVec := by
    intro hinj
    have hzero : (fun _ : V ↦ (1 : ℝ)) = 0 := hinj (hL1.trans (Matrix.mulVec_zero L).symm)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    simpa using congrFun hzero v₀
  have hdet0 : L.det = 0 := by
    by_contra hne
    exact hnot_inj (Matrix.mulVec_injective_of_det_ne_zero hne)
  rw [hL.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet0
  obtain ⟨i₀, -, hi₀⟩ := hdet0
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k₀ : Fin (Fintype.card V) := e.symm i₀
  let last : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hk₀ : hL.eigenvalues₀ k₀ = 0 := by
    simpa [k₀, e, Matrix.IsHermitian.eigenvalues] using hi₀
  have hle : hL.eigenvalues₀ last ≤ 0 :=
    hk₀ ▸ hL.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k₀.isLt)
  have hge : 0 ≤ hL.eigenvalues₀ last := by
    simpa [e, Matrix.IsHermitian.eigenvalues] using hL_psd.eigenvalues_nonneg (e last)
  exact le_antisymm hle hge

/-- Explicit `V × (Fin 1 ⊕ κ)` orthogonal matrix whose left column is `Matrix.consensusUnitVec V`
and whose remaining columns form a disagreement matrix `R : Matrix V κ ℝ`. -/
noncomputable def disagreementOrthogonalMatrix {V κ : Type*} [Fintype V] (R : Matrix V κ ℝ) :
    Matrix V (Fin 1 ⊕ κ) ℝ :=
  Matrix.fromCols (Matrix.of fun i (_ : Fin 1) ↦ Matrix.consensusUnitVec V i) R

/-- Definitional expansion of `disagreementOrthogonalMatrix`. -/
theorem disagreementOrthogonalMatrix_def {V κ : Type*} [Fintype V] (R : Matrix V κ ℝ) :
    disagreementOrthogonalMatrix R =
      Matrix.fromCols (Matrix.of fun i (_ : Fin 1) ↦ Matrix.consensusUnitVec V i) R := rfl

/-- When `R` is an orthonormal disagreement basis on a nonempty finite set `V`,
`U = disagreementOrthogonalMatrix R` satisfies `Uᵀ * U = 1`. -/
theorem disagreementOrthogonalMatrix_transpose_mul_self {V κ : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype κ] [DecidableEq κ] {R : Matrix V κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) :
    (disagreementOrthogonalMatrix R)ᵀ * disagreementOrthogonalMatrix R = 1 := by
  let C : Matrix V (Fin 1) ℝ := Matrix.of fun i _ ↦ Matrix.consensusUnitVec V i
  rw [disagreementOrthogonalMatrix_def]
  change (Matrix.fromCols C R)ᵀ * Matrix.fromCols C R = 1
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one]
  congr 1
  · ext i j
    fin_cases i; fin_cases j
    simpa [C, Matrix.mul_apply, dotProduct, Function.swap] using
      Matrix.consensusUnitVec_dotProduct_self (ι := V)
  · ext i j
    fin_cases i
    simpa [C, Matrix.mul_apply, dotProduct] using hR.dotProduct_consensusUnitVec_col j
  · ext i j
    fin_cases j
    simpa [C, Matrix.mul_apply, dotProduct, mul_comm] using hR.dotProduct_consensusUnitVec_col i
  · exact hR.transpose_mul_self

/-- When `R` is an orthonormal disagreement basis on `V`, `U = disagreementOrthogonalMatrix R`
satisfies `U * Uᵀ = 1`. -/
theorem disagreementOrthogonalMatrix_mul_transpose {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R) :
    disagreementOrthogonalMatrix R * (disagreementOrthogonalMatrix R)ᵀ = 1 := by
  let C : Matrix V (Fin 1) ℝ := Matrix.of fun i _ ↦ Matrix.consensusUnitVec V i
  rw [disagreementOrthogonalMatrix_def]
  change Matrix.fromCols C R * (Matrix.fromCols C R)ᵀ = 1
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  have hCC : C * Cᵀ =
      Matrix.vecMulVec (Matrix.consensusUnitVec V) (Matrix.consensusUnitVec V) := by
    ext i j
    simp [C, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [hCC, hR.mul_transpose, Matrix.consensusProjMatrix_eq_one_sub_vecMulVec, add_sub_cancel]

private lemma disagreementOrthogonalMatrix_transpose_mul_mul {V κ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype κ] [DecidableEq κ] {R : Matrix V κ ℝ}
    (hR : Matrix.IsDisagreementBasis R) {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (hL1 : L *ᵥ (fun _ ↦ 1) = 0) (a b : ℝ) :
    (disagreementOrthogonalMatrix R)ᵀ * (L + a • 1 + b • allOnesMatrix V ℝ) *
        disagreementOrthogonalMatrix R =
      Matrix.fromBlocks (((Fintype.card V : ℝ) * b + a) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        0 0 (Rᵀ * L * R + a • 1) := by
  let U := disagreementOrthogonalMatrix R
  let C : Matrix V (Fin 1) ℝ := Matrix.of fun i _ ↦ Matrix.consensusUnitVec V i
  have hLu : L *ᵥ Matrix.consensusUnitVec V = 0 := by
    rw [Matrix.consensusUnitVec_def, Matrix.mulVec_smul, hL1, smul_zero]
  have hLt : Lᵀ = L := by simpa using hL.eq
  have huL : Matrix.consensusUnitVec V ᵥ* L = 0 := by
    rw [← Matrix.mulVec_transpose, hLt, hLu]
  have hU_L : Uᵀ * L * U = Matrix.fromBlocks 0 0 0 (Rᵀ * L * R) := by
    have hU : U = Matrix.fromCols C R := disagreementOrthogonalMatrix_def R
    rw [hU, Matrix.transpose_fromCols, Matrix.mul_assoc, Matrix.mul_fromCols,
      Matrix.fromRows_mul_fromCols]
    congr 1
    · ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
      change Matrix.consensusUnitVec V ⬝ᵥ (L *ᵥ Matrix.consensusUnitVec V) = 0
      rw [hLu, dotProduct_zero]
    · ext i j
      rw [Fin.eq_zero i]
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
      calc ∑ k : V, Matrix.consensusUnitVec V k * ∑ m : V, L k m * R m j
          = ∑ k : V, ∑ m : V, (Matrix.consensusUnitVec V k * L k m) * R m j := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ m : V, (∑ k : V, Matrix.consensusUnitVec V k * L k m) * R m j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
        _ = (Matrix.consensusUnitVec V ᵥ* L) ⬝ᵥ fun m ↦ R m j := rfl
        _ = 0 := by rw [huL, zero_dotProduct]
    · ext i j
      rw [Fin.eq_zero j]
      simp only [C, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
      change (fun k ↦ R k i) ⬝ᵥ (L *ᵥ Matrix.consensusUnitVec V) = 0
      rw [hLu, dotProduct_zero]
    · exact (Matrix.mul_assoc _ _ _).symm
  have hU_I : Uᵀ * (a • (1 : Matrix V V ℝ)) * U =
      Matrix.fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 (a • 1) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      disagreementOrthogonalMatrix_transpose_mul_self hR, ← Matrix.fromBlocks_one]
    simp only [Matrix.fromBlocks_smul, smul_zero]
  have hJ : allOnesMatrix V ℝ = (Fintype.card V : ℝ) • (C * Cᵀ) := by
    have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    ext i j
    simp only [allOnesMatrix_apply, Matrix.smul_apply, Matrix.mul_apply, C, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.consensusUnitVec_apply, smul_eq_mul, Fintype.sum_unique]
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  have hUC : Uᵀ * C = Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
    have hU : U = Matrix.fromCols C R := disagreementOrthogonalMatrix_def R
    rw [hU, Matrix.transpose_fromCols, Matrix.fromRows_mul]
    congr 1
    · ext i j
      fin_cases i; fin_cases j
      simpa [C, Matrix.mul_apply, dotProduct, Function.swap] using
        Matrix.consensusUnitVec_dotProduct_self (ι := V)
    · ext i j
      fin_cases j
      simpa [C, Matrix.mul_apply, dotProduct, mul_comm] using hR.dotProduct_consensusUnitVec_col i
  have hCU : Cᵀ * U = Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
    rw [← Matrix.transpose_transpose (Cᵀ * U), Matrix.transpose_mul, Matrix.transpose_transpose,
      hUC, Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_zero]
  have hU_J : Uᵀ * (b • allOnesMatrix V ℝ) * U =
      Matrix.fromBlocks (((Fintype.card V : ℝ) * b) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 0 := by
    calc Uᵀ * (b • allOnesMatrix V ℝ) * U
        = ((Fintype.card V : ℝ) * b) • ((Uᵀ * C) * (Cᵀ * U)) := by
            rw [hJ, smul_smul, mul_comm b (Fintype.card V : ℝ), Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = ((Fintype.card V : ℝ) * b) •
            (Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 * Matrix.fromCols 1 0) := by
            rw [hUC, hCU]
      _ = Matrix.fromBlocks (((Fintype.card V : ℝ) * b) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            0 0 0 := by
            rw [Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.mul_zero]
            simp only [Matrix.fromBlocks_smul, Matrix.zero_mul, smul_zero]
  calc Uᵀ * (L + a • 1 + b • allOnesMatrix V ℝ) * U
      = Uᵀ * L * U + Uᵀ * (a • (1 : Matrix V V ℝ)) * U + Uᵀ * (b • allOnesMatrix V ℝ) * U := by
          simp only [Matrix.mul_add, Matrix.add_mul]
    _ = Matrix.fromBlocks (((Fintype.card V : ℝ) * b + a) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          0 0 (Rᵀ * L * R + a • 1) := by
          rw [hU_L, hU_I, hU_J, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
          congr 1
          · rw [zero_add, ← add_smul, add_comm a _]
          · simp
          · simp
          · rw [add_zero]

private lemma charpoly_conj_orthogonal {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] (hcard : Fintype.card κ = Fintype.card V) {U : Matrix V κ ℝ}
    (hUU : U * Uᵀ = 1) (M : Matrix V V ℝ) :
    (Uᵀ * M * U).charpoly = M.charpoly := by
  have hcomm := Matrix.charpoly_mul_comm' Uᵀ (M * U)
  rw [hcard, ← Matrix.mul_assoc, Matrix.mul_assoc M U Uᵀ, hUU, Matrix.mul_one] at hcomm
  exact (Polynomial.isRegular_X_pow (R := ℝ) (Fintype.card V)).left.eq_iff.mp hcomm

/-- Helper proving `isHermitian` for `L + a • 1 + b • allOnesMatrix V ℝ` when `L` is Hermitian. -/
theorem isHermitian_add_smul_one_add_smul_allOnes {V : Type*} [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (a b : ℝ) :
    (L + a • 1 + b • allOnesMatrix V ℝ).IsHermitian :=
  (hL.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a))).add
    ((isHermitian_allOnesMatrix V).smul (IsSelfAdjoint.all b))

private lemma charpoly_add_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (a : R) :
    (M + a • (1 : Matrix n n R)).charpoly = M.charpoly.comp (Polynomial.X - Polynomial.C a) := by
  have hsub : M + a • (1 : Matrix n n R) = M - Matrix.scalar n (-a) := by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, neg_smul, sub_neg_eq_add]
  rw [hsub, Matrix.charpoly_sub_scalar, map_neg, ← sub_eq_add_neg]

/-- Characteristic polynomial of `L + a • 1 + b • J` for a real PSD matrix `L` with
`L *ᵥ (fun _ ↦ 1) = 0`. -/
theorem charpoly_add_smul_one_add_smul_allOnes {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL_psd : L.PosSemidef) (hL1 : L *ᵥ (fun _ ↦ 1) = 0) (a b : ℝ) :
    (L + a • 1 + b • allOnesMatrix V ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) * b + a)) *
        ∏ i : Fin (Fintype.card V - 1),
          (Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues₀
            (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a)) := by
  obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis (ι := V)
  let U := disagreementOrthogonalMatrix R
  have hcard : Fintype.card (Fin 1 ⊕ Fin (Fintype.card V - 1)) = Fintype.card V := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hUU : U * Uᵀ = 1 := disagreementOrthogonalMatrix_mul_transpose hR
  have hL_char : L.charpoly = Polynomial.X * (Rᵀ * L * R).charpoly := by
    have h0 := disagreementOrthogonalMatrix_transpose_mul_mul hR hL_psd.isHermitian hL1 0 0
    simp only [zero_smul, add_zero, mul_zero] at h0
    rw [← charpoly_conj_orthogonal hcard hUU L, h0, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_zero, Fintype.card_fin, pow_one]
  have hL_eig : L.charpoly =
      Polynomial.X * ∏ i : Fin (Fintype.card V - 1),
        (Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues₀
          (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)))) := by
    rw [hL_psd.isHermitian.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hprod :
        (∏ i : V, (Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues i))) =
          ∏ k : Fin (Fintype.card V),
            (Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues₀ k)) := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      refine Fintype.prod_equiv e.symm _ _ fun i ↦ ?_
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [hprod]
    have hsplit : Fintype.card V = (Fintype.card V - 1) + 1 :=
      (Nat.sub_add_cancel Fintype.card_pos).symm
    let fCast : Fin ((Fintype.card V - 1) + 1) ≃ Fin (Fintype.card V) := finCongr hsplit.symm
    rw [Fintype.prod_equiv fCast.symm _ (fun k ↦
      Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues₀ (fCast k))) (fun _ ↦ by simp),
      Fin.prod_univ_castSucc, mul_comm]
    have hlast : hL_psd.isHermitian.eigenvalues₀ (fCast (Fin.last (Fintype.card V - 1))) = 0 := by
      have heq : fCast (Fin.last (Fintype.card V - 1)) =
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := Fin.ext rfl
      rw [heq]
      exact eigenvalues₀_last_eq_zero_of_posSemidef hL_psd hL1
    rw [hlast, Polynomial.C_0, sub_zero]
    congr 1
  have hR_char : (Rᵀ * L * R).charpoly =
      ∏ i : Fin (Fintype.card V - 1),
        (Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues₀
          (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)))) :=
    mul_left_cancel₀ Polynomial.X_ne_zero (hL_char.symm.trans hL_eig)
  have hshift : (Rᵀ * L * R + a • 1).charpoly =
      ∏ i : Fin (Fintype.card V - 1),
        (Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues₀
          (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a)) := by
    rw [charpoly_add_smul_one, hR_char, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
    ring
  have h11 : (((Fintype.card V : ℝ) * b + a) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly =
      Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) * b + a) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_one]
  rw [← charpoly_conj_orthogonal hcard hUU,
    disagreementOrthogonalMatrix_transpose_mul_mul hR hL_psd.isHermitian hL1 a b,
    Matrix.charpoly_fromBlocks_zero₁₂, h11, hshift]

/-- Eigenvalue multiset of `L + a • 1 + b • J` for a real PSD matrix `L` with
`L *ᵥ (fun _ ↦ 1) = 0`. -/
theorem eigenvalues_add_smul_one_add_smul_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {L : Matrix V V ℝ} (hL_psd : L.PosSemidef) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (a b : ℝ) (hM : (L + a • 1 + b • allOnesMatrix V ℝ).IsHermitian) :
    Finset.univ.val.map hM.eigenvalues =
      ((Fintype.card V : ℝ) * b + a) ::ₘ
        Finset.univ.val.map (fun i : Fin (Fintype.card V - 1) ↦
          hL_psd.isHermitian.eigenvalues₀
            (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a) := by
  have hroots := hM.roots_charpoly_eq_eigenvalues
  have hrhs :
      ((Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) * b + a)) *
        ∏ i : Fin (Fintype.card V - 1),
          (Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues₀
            (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a))).roots =
        ((Fintype.card V : ℝ) * b + a) ::ₘ
          Finset.univ.val.map (fun i : Fin (Fintype.card V - 1) ↦
            hL_psd.isHermitian.eigenvalues₀
              (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a) := by
    have hprod_ne :
        (∏ i : Fin (Fintype.card V - 1),
          (Polynomial.X - Polynomial.C (hL_psd.isHermitian.eigenvalues₀
            (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hprod_ne),
      Polynomial.roots_X_sub_C, Polynomial.roots_prod _ _ hprod_ne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [Multiset.singleton_add]
  rw [charpoly_add_smul_one_add_smul_allOnes hL_psd hL1 a b] at hroots
  simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hroots.symm.trans hrhs

/-- Sorted-index eigenvalue multiset of `L + a • 1 + b • J` for a real PSD matrix `L` with
`L *ᵥ (fun _ ↦ 1) = 0`. -/
theorem eigenvalues₀_add_smul_one_add_smul_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {L : Matrix V V ℝ} (hL_psd : L.PosSemidef) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (a b : ℝ) (hM : (L + a • 1 + b • allOnesMatrix V ℝ).IsHermitian) :
    Finset.univ.val.map hM.eigenvalues₀ =
      ((Fintype.card V : ℝ) * b + a) ::ₘ
        Finset.univ.val.map (fun i : Fin (Fintype.card V - 1) ↦
          hL_psd.isHermitian.eigenvalues₀
            (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a) := by
  have h1 := hM.roots_charpoly_eq_eigenvalues
  have h2 := hM.roots_charpoly_eq_eigenvalues₀
  have heq : Finset.univ.val.map hM.eigenvalues₀ = Finset.univ.val.map hM.eigenvalues := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using h2.symm.trans h1
  exact heq.trans (eigenvalues_add_smul_one_add_smul_allOnes hL_psd hL1 a b hM)

/-- Determinant formula for `L + a • 1 + b • J` via the spectrum of a real PSD matrix `L`
with `L *ᵥ (fun _ ↦ 1) = 0`. -/
theorem det_add_smul_one_add_smul_allOnes {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL_psd : L.PosSemidef) (hL1 : L *ᵥ (fun _ ↦ 1) = 0) (a b : ℝ) :
    (L + a • 1 + b • allOnesMatrix V ℝ).det =
      ((Fintype.card V : ℝ) * b + a) *
        ∏ i : Fin (Fintype.card V - 1),
          (hL_psd.isHermitian.eigenvalues₀
            (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a) := by
  let M := L + a • 1 + b • allOnesMatrix V ℝ
  have heval := congrArg (Polynomial.eval (0 : ℝ))
    (charpoly_add_smul_one_add_smul_allOnes hL_psd hL1 a b)
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.diagonal_zero, zero_sub,
    Matrix.det_neg] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, zero_sub] at heval
  have hprod :
      (∏ x : Fin (Fintype.card V - 1), -(hL_psd.isHermitian.eigenvalues₀
        (x.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a)) =
        (-1 : ℝ) ^ (Fintype.card V - 1) *
          ∏ x : Fin (Fintype.card V - 1), (hL_psd.isHermitian.eigenvalues₀
            (x.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a) := by
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [hprod] at heval
  have hpow : (-1 : ℝ) * (-1 : ℝ) ^ (Fintype.card V - 1) = (-1 : ℝ) ^ Fintype.card V := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpos]
  have hcancel :
      (-1 : ℝ) ^ Fintype.card V * M.det =
        (-1 : ℝ) ^ Fintype.card V *
          (((Fintype.card V : ℝ) * b + a) *
            ∏ i : Fin (Fintype.card V - 1),
              (hL_psd.isHermitian.eigenvalues₀
                (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) + a)) := by
    rw [heval, ← hpow]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hcancel

/-- First equality of Remark `det_Ln+J/n`:
`(L + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det = ∏ i, eigenvalues₀ i.castSucc`. -/
theorem det_add_inv_card_smul_allOnes_eq_prod {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL_psd : L.PosSemidef) (hL1 : L *ᵥ (fun _ ↦ 1) = 0) :
    (L + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det =
      ∏ i : Fin (Fintype.card V - 1),
        hL_psd.isHermitian.eigenvalues₀
          (i.castSucc.cast (Nat.sub_add_cancel Fintype.card_pos)) := by
  have hdet := det_add_smul_one_add_smul_allOnes hL_psd hL1 0 (Fintype.card V : ℝ)⁻¹
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [hne] using hdet

private lemma det_eq_zero_of_mulVec_one {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [Nonempty V] {M : Matrix V V R} (hM : M *ᵥ (fun _ ↦ 1) = 0) : M.det = 0 := by
  obtain ⟨r₀⟩ := ‹Nonempty V›
  have hdet := Matrix.det_updateCol_sum M r₀ (fun _ ↦ (1 : R))
  have hzero : M.updateCol r₀ (fun i ↦ ∑ j : V, (1 : R) • M i j) = M.updateCol r₀ 0 := by
    ext i j
    by_cases hj : j = r₀
    · subst hj
      simpa only [Matrix.updateCol_self, Pi.zero_apply, one_smul, Matrix.mulVec, dotProduct,
        mul_one] using congrFun hM i
    · simp [hj]
  rw [hzero, Matrix.det_eq_zero_of_column_eq_zero r₀ (fun _ ↦ by simp)] at hdet
  simpa using hdet.symm

private lemma adjugate_eq_const_of_isHermitian_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {L : Matrix V V ℝ} (hL : L.IsHermitian) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (i j r₀ : V) :
    L.adjugate i j = L.adjugate r₀ r₀ := by
  have hcol : ∀ u v : V, L.adjugate u v = L.adjugate v v := fun u v ↦ by
    let N := L.updateRow v (Pi.single u (1 : ℝ) - Pi.single v 1)
    have hN1 : N *ᵥ (fun _ ↦ 1) = 0 := by
      ext k
      by_cases hk : k = v
      · subst hk
        simp [N, Matrix.mulVec, dotProduct, Matrix.updateRow_self, Finset.sum_sub_distrib,
          Pi.single_apply]
      · simpa only [N, Matrix.mulVec, dotProduct, mul_one, Matrix.updateRow_ne hk,
          Pi.zero_apply] using congrFun hL1 k
    have hdiff : N.det = 0 := det_eq_zero_of_mulVec_one hN1
    have hadd := Matrix.det_updateRow_add L v (Pi.single u (1 : ℝ) - Pi.single v 1) (Pi.single v 1)
    rw [sub_add_cancel, hdiff, zero_add] at hadd
    rw [Matrix.adjugate_apply, hadd, ← Matrix.adjugate_apply]
  have hLt : Lᵀ = L := by simpa using hL.eq
  have hsymm : L.adjugateᵀ = L.adjugate := by
    rw [Matrix.adjugate_transpose, hLt]
  have htr : L.adjugate j r₀ = L.adjugate r₀ j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm r₀) j
  calc L.adjugate i j = L.adjugate j j := hcol i j
    _ = L.adjugate r₀ j := (hcol r₀ j).symm
    _ = L.adjugate j r₀ := htr.symm
    _ = L.adjugate r₀ r₀ := hcol j r₀

/-- General rank-one cofactor determinant formula for any real symmetric matrix `L` with
`L *ᵥ (fun _ ↦ 1) = 0`: `(L + b • J).det = n ^ 2 * b * |L[r₀]|`. -/
theorem det_add_smul_allOnes_eq_card_sq_mul_det_submatrix {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] {L : Matrix V V ℝ} (hL : L.IsHermitian) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (r₀ : V) (b : ℝ) :
    (L + b • allOnesMatrix V ℝ).det =
      (Fintype.card V : ℝ) ^ 2 * b *
        (L.submatrix (SimpleGraph.eraseOrderEmb r₀) (SimpleGraph.eraseOrderEmb r₀)).det := by
  have hbJ : b • allOnesMatrix V ℝ = Matrix.vecMulVec (fun _ ↦ b) (fun _ ↦ 1) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hdet0 : L.det = 0 := det_eq_zero_of_mulVec_one hL1
  have hadj :
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (L.adjugate *ᵥ (fun _ ↦ b)) =
        (Fintype.card V : ℝ) ^ 2 * b * L.adjugate r₀ r₀ := by
    simp only [dotProduct, Matrix.mulVec, one_mul]
    calc ∑ i : V, ∑ j : V, L.adjugate i j * b
        = ∑ _i : V, ∑ _j : V, L.adjugate r₀ r₀ * b := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [adjugate_eq_const_of_isHermitian_mulVec_one hL hL1 i j r₀]
      _ = (Fintype.card V : ℝ) ^ 2 * b * L.adjugate r₀ r₀ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  have hminor :
      (L.submatrix (SimpleGraph.eraseOrderEmb r₀) (SimpleGraph.eraseOrderEmb r₀)).det =
        L.adjugate r₀ r₀ := by
    rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate]
    have hsign : (-1 : ℝ) ^ (SimpleGraph.ordRank r₀ + SimpleGraph.ordRank r₀) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul]
  rw [hbJ, Matrix.det_add_vecMulVec_adjugate, hdet0, zero_add, hadj, hminor]

/-- Specialization of `det_add_smul_allOnes_eq_card_sq_mul_det_submatrix` at
`b = (Fintype.card V : ℝ)⁻¹` (Remark `det_Ln+J/n`, Eq. (9)):
`(L + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det = Fintype.card V * |L[r₀]|`. -/
theorem det_add_inv_card_smul_allOnes_eq_card_mul_det_submatrix {V : Type*} [Fintype V]
    [LinearOrder V] [Nonempty V] {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (hL1 : L *ᵥ (fun _ ↦ 1) = 0) (r₀ : V) :
    (L + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det =
      (Fintype.card V : ℝ) *
        (L.submatrix (SimpleGraph.eraseOrderEmb r₀) (SimpleGraph.eraseOrderEmb r₀)).det := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [det_add_smul_allOnes_eq_card_sq_mul_det_submatrix hL hL1 r₀ (Fintype.card V : ℝ)⁻¹]
  have hsq : (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ)⁻¹ = Fintype.card V := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [hsq]

end SpectralPerturbation

/-! ### 3. Matrix Determinant Lemma, Determinant Monotonicity, and Positive Definiteness -/

section DetInequalities

/-- **Matrix Determinant Lemma**: for any invertible matrix `M : Matrix V V R` over a commutative
ring `R` and vectors `a, b : V → R`,
`(M + Matrix.vecMulVec a b).det = M.det * (1 + b ⬝ᵥ (M⁻¹ *ᵥ a))`. -/
theorem matrix_determinant_lemma {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {M : Matrix V V R} (hM : IsUnit M) (a b : V → R) :
    (M + Matrix.vecMulVec a b).det = M.det * (1 + b ⬝ᵥ (M⁻¹ *ᵥ a)) :=
  Matrix.det_add_vecMulVec hM a b

/-- Adding a positive semidefinite matrix to a positive definite real matrix does not decrease the
determinant. -/
theorem det_le_det_add_of_posDef_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det :=
  hA.posSemidef.det_le_det_add hB

/-- Adding a positive semidefinite matrix to a positive semidefinite real matrix does not decrease
the determinant. -/
theorem det_le_det_add_of_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det :=
  hA.det_le_det_add hB

/-- For symmetric off-diagonal-nonnegative weights `f` and `0 ≤ b`,
`weightLapMatrix f + b • allOnesMatrix V ℝ` is positive semidefinite. -/
theorem posSemidef_weightLapMatrix_add_smul_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    {f : V → V → ℝ} (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j)
    {b : ℝ} (hb : 0 ≤ b) :
    (weightLapMatrix f + b • allOnesMatrix V ℝ).PosSemidef :=
  (posSemidef_weightLapMatrix hf_symm hf_nonneg).add ((posSemidef_allOnesMatrix V).smul hb)

/-- For symmetric strictly positive off-diagonal weights `w` (`∀ i j, i ≠ j → 0 < w i j`) and
`0 < b`, `weightLapMatrix w + b • allOnesMatrix V ℝ` is positive definite. -/
theorem posDef_weightLapMatrix_add_smul_allOnes_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw_symm : ∀ i j, w i j = w j i) (hw_pos : ∀ i j, i ≠ j → 0 < w i j)
    {b : ℝ} (hb : 0 < b) :
    (weightLapMatrix w + b • allOnesMatrix V ℝ).PosDef := by
  have hpsd : (weightLapMatrix w + b • allOnesMatrix V ℝ).PosSemidef :=
    posSemidef_weightLapMatrix_add_smul_allOnes hw_symm (fun i j hij ↦ (hw_pos i j hij).le) hb.le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  rw [star_trivial]
  have hx_nonneg : 0 ≤ x ⬝ᵥ ((weightLapMatrix w + b • allOnesMatrix V ℝ) *ᵥ x) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hx_nonneg (Ne.symm fun h0 ↦ hx ?_)
  have hL_nonneg : 0 ≤ x ⬝ᵥ (weightLapMatrix w *ᵥ x) := by
    have hL_psd := posSemidef_weightLapMatrix hw_symm (fun i j hij ↦ (hw_pos i j hij).le)
    simpa [star_trivial] using hL_psd.dotProduct_mulVec_nonneg x
  have hJ_eq : x ⬝ᵥ ((b • allOnesMatrix V ℝ) *ᵥ x) = b * (∑ i : V, x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul,
      mul_one, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  have hJ_nonneg : 0 ≤ x ⬝ᵥ ((b • allOnesMatrix V ℝ) *ᵥ x) := by
    rw [hJ_eq]
    exact mul_nonneg hb.le (sq_nonneg _)
  rw [Matrix.add_mulVec, dotProduct_add] at h0
  have hL0 : x ⬝ᵥ (weightLapMatrix w *ᵥ x) = 0 := by linarith
  have hJ0 : x ⬝ᵥ ((b • allOnesMatrix V ℝ) *ᵥ x) = 0 := by linarith
  rw [hJ_eq] at hJ0
  have hsum0 : ∑ i : V, x i = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hJ0).resolve_left hb.ne')
  have h2L : ∑ i : V, ∑ j ∈ Finset.univ.erase i, w i j * (x i - x j) ^ 2 = 0 := by
    rw [← two_mul_dotProduct_weightLapMatrix_mulVec hw_symm, hL0, mul_zero]
  have hterm : ∀ i j : V, x i = x j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · have hi0 : ∑ k ∈ Finset.univ.erase i, w i k * (x i - x k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          Finset.sum_nonneg fun m hm ↦
            mul_nonneg (hw_pos k m (Finset.mem_erase.mp hm).1.symm).le (sq_nonneg _)).mp
          h2L i (Finset.mem_univ i)
      have hj0 : w i j * (x i - x j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
          mul_nonneg (hw_pos i m (Finset.mem_erase.mp hm).1.symm).le (sq_nonneg _)).mp
          hi0 j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      have hsq : (x i - x j) ^ 2 = 0 := (mul_eq_zero.mp hj0).resolve_left (hw_pos i j hij).ne'
      linarith [sq_eq_zero_iff.mp hsq]
  cases isEmpty_or_nonempty V with
  | inl _ => ext i; exact isEmptyElim i
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    have hconst : ∑ i : V, x i = (Fintype.card V : ℝ) * x i₀ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i i₀, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum0] at hconst
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)).ne'
    have hxi₀ : x i₀ = 0 := (mul_eq_zero.mp hconst.symm).resolve_left hcard_ne
    ext i
    exact (hterm i i₀).trans hxi₀

end DetInequalities

/-! ### 4. Weyl Complete-Graph Eigenvalue Lower Bound -/

section WeylLowerBound

/-- The weight Laplacian with constant edge weights `γ` equals `(Fintype.card W * γ)` times the
consensus projection matrix `Matrix.consensusProjMatrix W`. -/
theorem weightLapMatrix_const_eq_smul_consensusProjMatrix {W : Type*} [Fintype W] [DecidableEq W]
    (γ : ℝ) :
    weightLapMatrix (fun _ _ : W ↦ γ) =
      ((Fintype.card W : ℝ) * γ) • Matrix.consensusProjMatrix W := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨i⟩
    have hne : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [weightLapMatrix_apply_same, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one, Matrix.smul_apply,
      Matrix.consensusProjMatrix_apply]
    simp only [↓reduceIte, smul_eq_mul]
    field_simp [hne]
  · have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨i⟩
    have hne : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [weightLapMatrix_apply_ne _ hij, Matrix.smul_apply, Matrix.consensusProjMatrix_apply]
    simp only [hij, ite_false, zero_sub, smul_eq_mul]
    field_simp [hne]

/-- All `Fintype.card W - 1` nontrivial sorted eigenvalues of `Matrix.consensusProjMatrix W` equal
`1`. -/
theorem eigenvalues₀_consensusProjMatrix_lt {W : Type*} [Fintype W] [DecidableEq W]
    (k : Fin (Fintype.card W)) (hk : k.val < Fintype.card W - 1) :
    (Matrix.isHermitian_consensusProjMatrix (ι := W)).eigenvalues₀ k = 1 := by
  have _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let P := Matrix.consensusProjMatrix W
  let hP := Matrix.isHermitian_consensusProjMatrix (ι := W)
  have hP_eq : P = (0 : Matrix W W ℝ) + (1 : ℝ) • 1 + (-(Fintype.card W : ℝ)⁻¹) •
      allOnesMatrix W ℝ := by
    dsimp only [P]
    rw [zero_add, one_smul, neg_smul, ← sub_eq_add_neg, Matrix.consensusProjMatrix_def,
      allOnesMatrix_def]
  have hchar : P.charpoly =
      Polynomial.X * (Polynomial.X - 1) ^ (Fintype.card W - 1) := by
    have h0 : (0 : Matrix W W ℝ) *ᵥ (fun _ ↦ 1) = 0 := Matrix.zero_mulVec _
    have hc := charpoly_add_smul_one_add_smul_allOnes (Matrix.PosSemidef.zero (n := W)) h0 1
      (-(Fintype.card W : ℝ)⁻¹)
    have hne_card : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcoef : (Fintype.card W : ℝ) * (-(Fintype.card W : ℝ)⁻¹) + 1 = 0 := by
      rw [mul_neg, mul_inv_cancel₀ hne_card, neg_add_cancel]
    have heig0 : ∀ i : Fin (Fintype.card W),
        (Matrix.isHermitian_zero (n := W) (α := ℝ)).eigenvalues₀ i = 0 := by
      intro i
      have hmem :
          ((Matrix.isHermitian_zero (n := W) (α := ℝ)).eigenvalues₀ i : ℝ) ∈
            (0 : Matrix W W ℝ).charpoly.roots := by
        rw [(Matrix.isHermitian_zero (n := W) (α := ℝ)).roots_charpoly_eq_eigenvalues₀]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
      rw [Matrix.charpoly_zero, Polynomial.roots_X_pow, Multiset.nsmul_singleton,
        Multiset.mem_replicate] at hmem
      exact hmem.2
    rw [← hP_eq, hcoef, Polynomial.C_0, sub_zero] at hc
    rw [hc]
    congr 1
    simp only [heig0, zero_add, Polynomial.C_1, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hroots : Finset.univ.val.map hP.eigenvalues₀ =
      (0 : ℝ) ::ₘ Multiset.replicate (Fintype.card W - 1) 1 := by
    have hr := hP.roots_charpoly_eq_eigenvalues₀
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hr
    have hprod_ne : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (Fintype.card W - 1) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)
    rw [← hr, hchar]
    simp only [← Polynomial.C_1]
    rw [Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hprod_ne),
      Polynomial.roots_X, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.singleton_add]
  have hle1 : hP.eigenvalues₀ k ≤ 1 := by
    have hmem : hP.eigenvalues₀ k ∈ Finset.univ.val.map hP.eigenvalues₀ :=
      Multiset.mem_map.mpr ⟨k, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hroots, Multiset.mem_cons, Multiset.mem_replicate] at hmem
    rcases hmem with h0 | ⟨_, h1⟩ <;> linarith
  have hge1 : 1 ≤ hP.eigenvalues₀ k := by
    by_contra hlt
    push Not at hlt
    have hcount_eq :
        Multiset.count (1 : ℝ) (Finset.univ.val.map hP.eigenvalues₀) = Fintype.card W - 1 := by
      rw [hroots, Multiset.count_cons_of_ne (by norm_num), Multiset.count_replicate]
      simp only [↓reduceIte]
    have hsub :
        Finset.univ.filter (fun j : Fin (Fintype.card W) ↦ hP.eigenvalues₀ j = 1) ⊆
          Finset.univ.filter (fun j : Fin (Fintype.card W) ↦ j.val < k.val) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hle_jk
      push Not at hle_jk
      have hle_eig : hP.eigenvalues₀ j ≤ hP.eigenvalues₀ k :=
        hP.eigenvalues₀_antitone hle_jk
      linarith [hj.2]
    have hcard_le :
        Multiset.count (1 : ℝ) (Finset.univ.val.map hP.eigenvalues₀) ≤ k.val := by
      have hcount_eq_card :
          Multiset.count (1 : ℝ) (Finset.univ.val.map hP.eigenvalues₀) =
            (Finset.univ.filter (fun j : Fin (Fintype.card W) ↦
              hP.eigenvalues₀ j = 1)).card := by
        rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
        change (Finset.univ.val.filter (fun j ↦ 1 = hP.eigenvalues₀ j)).card =
          (Finset.univ.val.filter (fun j ↦ hP.eigenvalues₀ j = 1)).card
        congr 2
        funext a
        exact propext eq_comm
      rw [hcount_eq_card]
      exact (Finset.card_le_card hsub).trans (by
        rw [show Finset.univ.filter (fun j : Fin (Fintype.card W) ↦ j.val < k.val) =
            Finset.Iio k from Finset.ext fun j ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
              exact Fin.lt_def.symm, Fin.card_Iio])
    omega
  exact le_antisymm hle1 hge1

private lemma eigenvalues₀_congr {W : Type*} [Fintype W] [DecidableEq W]
    {A B : Matrix W W ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card W)) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst hAB
  rfl

private lemma eigenvalues₀_smul_of_nonneg {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hB : (c • A).IsHermitian)
    (k : Fin (Fintype.card W)) :
    hB.eigenvalues₀ k = c * hA.eigenvalues₀ k := by
  have hchar : (c • A).charpoly =
      ∏ i : Fin (Fintype.card W), (Polynomial.X - Polynomial.C (c * hA.eigenvalues₀ i)) := by
    have hspec : c • A = (hA.eigenvectorUnitary : Matrix W W ℝ) *
        Matrix.diagonal (fun i ↦ c * hA.eigenvalues i) *
        star (hA.eigenvectorUnitary : Matrix W W ℝ) := by
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.charpoly_diagonal]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W))
    refine Fintype.prod_equiv e.symm _ _ fun i ↦ ?_
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hroots : (c • A).charpoly.roots =
      Multiset.map (fun i : Fin (Fintype.card W) ↦ c * hA.eigenvalues₀ i) Finset.univ.val := by
    have hprod_ne :
        (∏ i : Fin (Fintype.card W),
          (Polynomial.X - Polynomial.C (c * hA.eigenvalues₀ i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [hchar, Polynomial.roots_prod _ _ hprod_ne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hsort :
      List.ofFn hB.eigenvalues₀ =
        List.ofFn (fun i : Fin (Fintype.card W) ↦ c * hA.eigenvalues₀ i) := by
    have h1 := hB.sort_roots_charpoly_eq_eigenvalues₀
    have hre : (c • A).charpoly.roots.map RCLike.re = (c • A).charpoly.roots := by
      simp
    rw [hre] at h1
    rw [← h1, hroots, Fin.univ_val_map, Multiset.coe_sort]
    refine List.mergeSort_of_pairwise ?_
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact Antitone.sortedGE_ofFn
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone h) hc)
  exact congrFun (List.ofFn_injective hsort) k

/-- **Weyl complete-graph eigenvalue lower bound** (Sec. S2): if `0 ≤ γ`, `f : W → W → ℝ` is
symmetric, and `∀ i j, i ≠ j → γ ≤ f i j`, then every nontrivial sorted eigenvalue
(`k.val < Fintype.card W - 1`) of `weightLapMatrix f` is at least `Fintype.card W * γ`. -/
theorem card_mul_le_eigenvalues₀_weightLapMatrix {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {γ : ℝ} (hγ : 0 ≤ γ) {f : W → W → ℝ} (hf_symm : ∀ i j, f i j = f j i)
    (hf_ge : ∀ i j, i ≠ j → γ ≤ f i j)
    (hL : (weightLapMatrix f).IsHermitian)
    (k : Fin (Fintype.card W)) (hk : k.val < Fintype.card W - 1) :
    (Fintype.card W : ℝ) * γ ≤ hL.eigenvalues₀ k := by
  let Lγ := weightLapMatrix (fun _ _ : W ↦ γ)
  let LΔ := weightLapMatrix (fun i j ↦ f i j - γ)
  have hLγ : Lγ.IsHermitian := isHermitian_weightLapMatrix fun _ _ ↦ rfl
  have hLΔ_psd : LΔ.PosSemidef :=
    posSemidef_weightLapMatrix (fun i j ↦ by rw [hf_symm i j])
      (fun i j hij ↦ sub_nonneg.mpr (hf_ge i j hij))
  have hsplit : Lγ + LΔ = weightLapMatrix f := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Lγ, LΔ, Finset.sum_sub_distrib]
    · simp only [Lγ, LΔ, Matrix.add_apply, weightLapMatrix_apply_ne _ hij]
      ring
  let last : Fin (Fintype.card W) :=
    ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hk_idx : (k : ℕ) + Fintype.card W ≤ (k : ℕ) + (last : ℕ) + 1 := by
    have hpos : 0 < Fintype.card W := Fintype.card_pos
    simp only [last]
    omega
  have hweyl := hLγ.le_eigenvalues₀_add hLΔ_psd.isHermitian hk_idx
  have hLγ_eig : hLγ.eigenvalues₀ k = (Fintype.card W : ℝ) * γ := by
    have hsmul : Lγ = ((Fintype.card W : ℝ) * γ) • Matrix.consensusProjMatrix W :=
      weightLapMatrix_const_eq_smul_consensusProjMatrix γ
    have hP_smul : (((Fintype.card W : ℝ) * γ) • Matrix.consensusProjMatrix W).IsHermitian := by
      rw [← hsmul]
      exact hLγ
    rw [eigenvalues₀_congr hsmul hLγ hP_smul k,
      eigenvalues₀_smul_of_nonneg Matrix.isHermitian_consensusProjMatrix
        (mul_nonneg (Nat.cast_nonneg _) hγ) hP_smul k,
      eigenvalues₀_consensusProjMatrix_lt k hk, mul_one]
  have hLΔ_nonneg : 0 ≤ hLΔ_psd.isHermitian.eigenvalues₀ last :=
    hLΔ_psd.eigenvalues₀_nonneg last
  rw [eigenvalues₀_congr hsplit (hLγ.add hLΔ_psd.isHermitian) hL k] at hweyl
  linarith

end WeylLowerBound

end Papers.arxiv_2409_19129
