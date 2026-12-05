module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaun Fallat, Himanshu Gupta, Jephian C.-H.
   Lin, "Inverse Eigenvalue Problem for Laplacian Matrices of a Graph", arXiv:2411.00292,
   https://arxiv.org/abs/2411.00292, DOI: https://doi.org/10.1137/24m1714472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.Ramsey.GallaiRamsey
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedLaplacian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Core Definitions and Foundational API for the Inverse Eigenvalue Problem for Laplacians

This module defines the core mathematical objects of Fallat, Gupta, and Lin (`arXiv:2411.00292`):
the matrix classes $\mathcal{S}(G)$ and $\mathcal{S}_L(G)$, weighted Laplacians, Laplacian
realizable spectra, ordered multiplicity lists, maximum multiplicity $M(G)$, the canonical star
isomorphism between `SimpleGraph.starGraph` and `SimpleGraph.completeBipartiteGraph` (built on
`SimpleGraph.completeBipartiteGraphFinOneIsoStarGraph`), and the minimum variance quantities
$\mathcal{S}_L^s(G)$, $\mathbb{E}(A)$, $\mathrm{Var}(A)$, $p_2(A)$, $\mathrm{mv}(G)$,
$\mathrm{amv}(G)$, $\mathrm{var}_{\mathbf{1}}(G)$, $M_2 = 4I + B$, eligibility, and the feasible
simplex $R$.

## Main declarations

- `MemSymmGraph`, `MemGenLaplacian`, `weightedLaplacian`: symmetric matrices $\mathcal{S}(G)$,
  generalized Laplacian matrices $\mathcal{S}_L(G)$, and positive-weight construction.
- `MemGenLaplacian.posSemidef`, `MemGenLaplacian.finrank_ker_eq_card_connectedComponent`,
  `MemGenLaplacian.count_zero_charpoly_roots`, `MemGenLaplacian.count_zero_eq_one_of_connected`,
  `MemGenLaplacian.count_zero_eq_one_iff_connected`,
  `MemGenLaplacian.forall_pos_mem_erase_zero_iff_connected`: positive semidefiniteness,
  nullity-component identity, and simplicity/positivity of $\lambda_2$ characterizing connectedness.
- `count_charpoly_roots_eq_finrank_ker`, `card_charpoly_roots`, `sum_charpoly_roots`,
  `sum_sq_charpoly_roots`: real Hermitian eigenvalue multiplicity, cardinality, trace, and
  second-moment identities.
- `IsLaplacianRealizable`, `orderedMultList`, `IsOrderedMultListRealizable`, `maxMult`,
  `maxMult_iso`: spectral realizability, ordered multiplicity lists, and maximum multiplicity
  $M(G)$.
- `starGraphIsoCompleteBipartite`: canonical isomorphism between Mathlib's
  `SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)` and
  `SimpleGraph.completeBipartiteGraph (Fin 1) (Fin (n - 1))`, wrapping
  `SimpleGraph.completeBipartiteGraphFinOneIsoStarGraph`.
- `MemSizeNormGenLaplacian`, `lapMean`, `lapP2`, `lapVar`, `minVariance`, `combLapVar`,
  `lineGraphM2`, `approxMinVariance`, `IsEligible`, `feasibleRegion`: Section 4 variance and
  quadratic programming objects, together with `posDef_lineGraphM2` and
  `two_mul_dotProduct_le_lineGraphM2`.

## Source correspondence

Corresponds to definitions and standing properties in `IEPL.tex`
(`arXiv:2411.00292`, Sections 1, 3, and 4, including `\label{fig:labeledg}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_00292

open Finset Matrix Polynomial SimpleGraph

/-! ### Matrix classes $\mathcal{S}(G)$ and $\mathcal{S}_L(G)$ -/

section SymmGraph

variable {V : Type*}

/-- The class $\mathcal{S}(G)$ of real symmetric matrices whose off-diagonal nonzero pattern matches
the adjacency relation of `G`. -/
def MemSymmGraph (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  A.IsSymm ∧ (∀ i j, G.Adj i j → A i j ≠ 0) ∧ (∀ i j, i ≠ j → ¬G.Adj i j → A i j = 0)

/-- Characterization of `MemSymmGraph`. -/
@[simp]
theorem memSymmGraph_iff {G : SimpleGraph V} {A : Matrix V V ℝ} :
    MemSymmGraph G A ↔
      A.IsSymm ∧ (∀ i j, G.Adj i j → A i j ≠ 0) ∧ (∀ i j, i ≠ j → ¬G.Adj i j → A i j = 0) := by
  rfl

end SymmGraph

section MatrixClasses

variable {V : Type*} [Fintype V]

/-- The class $\mathcal{S}_L(G)$ of real symmetric generalized Laplacian matrices of `G`: negative
entries on edges, zero on distinct non-edges, and zero row sums. -/
def MemGenLaplacian (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  G.IsGeneralizedLaplacian A ∧ A *ᵥ (1 : V → ℝ) = 0

/-- Equivalence between `MemGenLaplacian` and `SimpleGraph.IsGeneralizedLaplacian` with zero row
sums (`A *ᵥ 1 = 0`). -/
theorem memGenLaplacian_iff_isGeneralizedLaplacian {G : SimpleGraph V} {A : Matrix V V ℝ} :
    MemGenLaplacian G A ↔ G.IsGeneralizedLaplacian A ∧ A *ᵥ (1 : V → ℝ) = 0 :=
  Iff.rfl

/-- Characterization of `MemGenLaplacian`. -/
@[simp]
theorem memGenLaplacian_iff {G : SimpleGraph V} {A : Matrix V V ℝ} :
    MemGenLaplacian G A ↔
      A.IsSymm ∧ (∀ i j, G.Adj i j → A i j < 0) ∧ (∀ i j, i ≠ j → ¬G.Adj i j → A i j = 0) ∧
        (∀ i, ∑ j : V, A i j = 0) := by
  rw [memGenLaplacian_iff_isGeneralizedLaplacian, G.isGeneralizedLaplacian_iff_adj, funext_iff]
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  tauto

namespace MemGenLaplacian

variable {G : SimpleGraph V} {A : Matrix V V ℝ}

/-- Every matrix in $\mathcal{S}_L(G)$ is a generalized Laplacian of `G` in the sense of
`SimpleGraph.IsGeneralizedLaplacian`. -/
theorem isGeneralizedLaplacian (hA : MemGenLaplacian G A) : G.IsGeneralizedLaplacian A :=
  hA.1

/-- Every generalized Laplacian matrix is symmetric. -/
theorem isSymm (hA : MemGenLaplacian G A) : A.IsSymm :=
  hA.isGeneralizedLaplacian.isSymm

/-- Every generalized Laplacian matrix is real Hermitian. -/
theorem isHermitian (hA : MemGenLaplacian G A) : A.IsHermitian :=
  hA.isGeneralizedLaplacian.isHermitian

/-- Every generalized Laplacian matrix has negative off-diagonal entries on edges. -/
theorem neg_of_adj (hA : MemGenLaplacian G A) {i j : V} (hij : G.Adj i j) : A i j < 0 :=
  hA.isGeneralizedLaplacian.lt_zero_of_adj hij

/-- Every generalized Laplacian matrix vanishes on distinct non-adjacent pairs. -/
theorem zero_of_not_adj (hA : MemGenLaplacian G A) {i j : V} (hne : i ≠ j) (hn : ¬G.Adj i j) :
    A i j = 0 :=
  hA.isGeneralizedLaplacian.eq_zero_of_not_adj hne hn

/-- Every row of a generalized Laplacian matrix sums to zero. -/
theorem row_sum_eq_zero (hA : MemGenLaplacian G A) (i : V) : ∑ j : V, A i j = 0 := by
  simpa [mulVec, dotProduct] using congr_fun hA.2 i

/-- Every generalized Laplacian matrix lies in $\mathcal{S}(G)$. -/
theorem memSymmGraph (hA : MemGenLaplacian G A) : MemSymmGraph G A :=
  memSymmGraph_iff.mpr ⟨hA.isSymm, fun _ _ h ↦ (hA.neg_of_adj h).ne, fun _ _ ↦ hA.zero_of_not_adj⟩

/-- Every generalized Laplacian matrix annihilates the all-ones vector. -/
theorem mulVec_one_eq_zero (hA : MemGenLaplacian G A) : A *ᵥ (1 : V → ℝ) = 0 :=
  hA.2

/-- On a graph with decidable adjacency, the diagonal entry equals minus the sum of neighbor
entries. -/
theorem diag_eq_neg_sum_neighborFinset [DecidableRel G.Adj] (hA : MemGenLaplacian G A) (i : V) :
    A i i = -∑ j ∈ G.neighborFinset i, A i j := by
  classical
  have hrow := hA.row_sum_eq_zero i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
  have hsum : ∑ j ∈ G.neighborFinset i, A i j = ∑ j ∈ Finset.univ.erase i, A i j := by
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp hj
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ j⟩
    · exact hA.zero_of_not_adj (Finset.mem_erase.mp hj).1.symm
        (by simpa [SimpleGraph.mem_neighborFinset] using hnot)
  linarith

/-- Positive scalar multiples preserve $\mathcal{S}_L(G)$. -/
theorem smul_pos (hA : MemGenLaplacian G A) {c : ℝ} (hc : 0 < c) : MemGenLaplacian G (c • A) :=
  ⟨hA.isGeneralizedLaplacian.smul_of_pos hc, by
    rw [Matrix.smul_mulVec, hA.mulVec_one_eq_zero, smul_zero]⟩

/-- Reindexing a generalized Laplacian matrix along a graph isomorphism preserves
$\mathcal{S}_L$. -/
theorem reindex_iso {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hA : MemGenLaplacian G A) (e : G ≃g H) :
    MemGenLaplacian H (A.reindex e.toEquiv e.toEquiv) := by
  refine ⟨e.symm.isGeneralizedLaplacian_submatrix hA.isGeneralizedLaplacian, ?_⟩
  ext i
  simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Pi.one_apply, mul_one,
    Pi.zero_apply]
  exact (Equiv.sum_comp e.symm.toEquiv (fun k ↦ A (e.symm i) k)).trans (hA.row_sum_eq_zero _)

/-- Quadratic form identity for a generalized Laplacian matrix:
$x^\top A x = \frac{1}{2} \sum_{i, j} (-A_{ij}) (x_i - x_j)^2$. -/
theorem dotProduct_mulVec_eq (hA : MemGenLaplacian G A) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = (∑ i : V, ∑ j : V, (-A i j) * (x i - x j) ^ 2) / 2 :=
  hA.isGeneralizedLaplacian.dotProduct_mulVec_of_mulVec_one_eq_zero hA.mulVec_one_eq_zero x

/-- Every generalized Laplacian matrix is positive semidefinite. -/
theorem posSemidef (hA : MemGenLaplacian G A) : A.PosSemidef :=
  hA.isGeneralizedLaplacian.posSemidef_of_mulVec_one_eq_zero hA.mulVec_one_eq_zero

/-- On a nonempty vertex set, every generalized Laplacian matrix is singular. -/
theorem det_eq_zero [Nonempty V] [DecidableEq V] (hA : MemGenLaplacian G A) : A.det = 0 := by
  by_contra hdet
  have h1 : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    intro h
    have := congrFun h v
    simp at this
  exact h1 (Matrix.eq_zero_of_mulVec_eq_zero hdet hA.mulVec_one_eq_zero)

/-- The kernel of a generalized Laplacian consists of vectors constant on adjacent pairs. -/
theorem mulVec_eq_zero_iff_forall_adj (hA : MemGenLaplacian G A) (x : V → ℝ) :
    A *ᵥ x = 0 ↔ ∀ i j : V, G.Adj i j → x i = x j := by
  constructor
  · intro hx i j hadj
    have hq : x ⬝ᵥ (A *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [hA.dotProduct_mulVec_eq, div_eq_zero_iff] at hq
    have hsum : ∑ a : V, ∑ b : V, (-A a b) * (x a - x b) ^ 2 = 0 :=
      hq.resolve_right (by norm_num)
    have hnn : ∀ a b : V, 0 ≤ (-A a b) * (x a - x b) ^ 2 := fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp
      · by_cases h : G.Adj a b
        · exact mul_nonneg (neg_nonneg.mpr (hA.neg_of_adj h).le) (sq_nonneg _)
        · simp [hA.zero_of_not_adj hab h]
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hnn a b)).mp hsum i (Finset.mem_univ i)
    have hent0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hnn i b)).mp hrow0 j
      (Finset.mem_univ j)
    have hpos : 0 < -A i j := neg_pos.mpr (hA.neg_of_adj hadj)
    have hsq0 : (x i - x j) ^ 2 = 0 := (mul_eq_zero.mp hent0).resolve_left hpos.ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro hconst
    ext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    have hterm : ∀ j : V, A i j * x j = A i j * x i := fun j ↦ by
      by_cases hij : i = j
      · subst hij; rfl
      · by_cases hadj : G.Adj i j
        · rw [hconst i j hadj]
        · simp [hA.zero_of_not_adj hij hadj]
    simp_rw [hterm, ← Finset.sum_mul, hA.row_sum_eq_zero, zero_mul]

/-- The kernel of a generalized Laplacian consists of vectors constant on connected components. -/
theorem mulVec_eq_zero_iff_forall_reachable (hA : MemGenLaplacian G A) (x : V → ℝ) :
    A *ᵥ x = 0 ↔ ∀ i j : V, G.Reachable i j → x i = x j := by
  rw [hA.mulVec_eq_zero_iff_forall_adj]
  constructor
  · intro h i j hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | @cons u v w hadj _ ih => exact (h u v hadj).trans ih
  · intro h i j hadj
    exact h i j hadj.reachable

/-- The kernel of any generalized Laplacian of `G` coincides with the kernel of the combinatorial
Laplacian `G.lapMatrix ℝ`. -/
theorem ker_toLin'_eq_lapMatrix [DecidableEq V] [DecidableRel G.Adj]
    (hA : MemGenLaplacian G A) :
    LinearMap.ker A.toLin' = LinearMap.ker (G.lapMatrix ℝ).toLin' := by
  ext x
  simp only [LinearMap.mem_ker, toLin'_apply, hA.mulVec_eq_zero_iff_forall_reachable,
    G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]

/-- The nullity of any generalized Laplacian of `G` equals the number of connected components of
`G`. -/
theorem finrank_ker_eq_card_connectedComponent [DecidableEq V]
    (hA : MemGenLaplacian G A) :
    Module.finrank ℝ (LinearMap.ker A.toLin') = Nat.card G.ConnectedComponent := by
  classical
  rw [hA.ker_toLin'_eq_lapMatrix, ← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix,
    Nat.card_eq_fintype_card]

end MemGenLaplacian

end MatrixClasses

/-! ### Weighted Laplacian construction -/

section WeightedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted Laplacian matrix of `G` with edge weights `w : G.edgeSet → ℝ`. -/
@[expose]
noncomputable def weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) : Matrix V V ℝ :=
  G.weightedLapMatrix fun i j ↦ if h : G.Adj i j then w ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0

/-- Relation between `weightedLaplacian` and `SimpleGraph.weightedLapMatrix`. -/
theorem weightedLaplacian_eq_weightedLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) :
    weightedLaplacian G w =
      G.weightedLapMatrix fun i j ↦
        if h : G.Adj i j then w ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0 :=
  rfl

/-- Definitional equation for `weightedLaplacian`. -/
theorem weightedLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) :
    weightedLaplacian G w =
      Matrix.of fun i j ↦
        if i = j then
          ∑ k : V, if h : G.Adj i k then w ⟨s(i, k), G.mem_edgeSet.mpr h⟩ else 0
        else if h : G.Adj i j then -w ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0 := by
  rw [weightedLaplacian_eq_weightedLapMatrix, G.weightedLapMatrix_def]
  ext i j
  simp only [Matrix.of_apply]
  split_ifs with hij hadj
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : G.Adj k i
    · have hsym : (⟨s(k, i), G.mem_edgeSet.mpr h⟩ : G.edgeSet) =
          ⟨s(i, k), G.mem_edgeSet.mpr h.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      simp [h, h.symm, hsym]
    · have h' : ¬G.Adj i k := fun h' ↦ h h'.symm
      simp [h, h']
  · simp
  · simp

/-- Diagonal entry of `weightedLaplacian`. -/
@[simp]
theorem weightedLaplacian_apply_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (i : V) :
    weightedLaplacian G w i i =
      ∑ k : V, if h : G.Adj i k then w ⟨s(i, k), G.mem_edgeSet.mpr h⟩ else 0 := by
  rw [weightedLaplacian_def]
  simp

/-- Off-diagonal entry of `weightedLaplacian` on an edge. -/
theorem weightedLaplacian_apply_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) {i j : V} (h : G.Adj i j) :
    weightedLaplacian G w i j = -w ⟨s(i, j), G.mem_edgeSet.mpr h⟩ := by
  rw [weightedLaplacian_eq_weightedLapMatrix, G.weightedLapMatrix_apply_of_adj _ h]
  simp [h]

/-- Off-diagonal entry of `weightedLaplacian` on a distinct non-edge. -/
theorem weightedLaplacian_apply_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) {i j : V} (hne : i ≠ j) (hn : ¬G.Adj i j) :
    weightedLaplacian G w i j = 0 := by
  rw [weightedLaplacian_eq_weightedLapMatrix, G.weightedLapMatrix_apply_of_not_adj _ hne hn]

/-- The all-ones weight recovers the combinatorial Laplacian `G.lapMatrix ℝ`. -/
@[simp]
theorem weightedLaplacian_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedLaplacian G (1 : G.edgeSet → ℝ) = G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [weightedLaplacian_apply_diag, lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, Matrix.of_apply, ite_eq_right (G.loopless.irrefl i), sub_zero,
      G.degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : G.Adj i k <;> simp [h]
  · by_cases hadj : G.Adj i j
    · rw [weightedLaplacian_apply_of_adj G 1 hadj, lapMatrix, degMatrix, adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, ite_eq_left hadj]
      simp
    · rw [weightedLaplacian_apply_of_not_adj G 1 hij hadj, lapMatrix, degMatrix, adjMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, ite_eq_right hadj]
      simp

/-- Positive edge weights produce a matrix in $\mathcal{S}_L(G)$. -/
theorem weightedLaplacian_memGenLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 < w e) :
    MemGenLaplacian G (weightedLaplacian G w) := by
  have hwsymm : ∀ i j : V,
      (if h : G.Adj i j then w ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) =
        (if h : G.Adj j i then w ⟨s(j, i), G.mem_edgeSet.mpr h⟩ else 0) := by
    intro i j
    by_cases hadj : G.Adj i j
    · have hsym : (⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) =
          ⟨s(j, i), G.mem_edgeSet.mpr hadj.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      simp [hadj, hadj.symm, hsym]
    · have hn : ¬G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hn]
  refine memGenLaplacian_iff.mpr ⟨G.isSymm_weightedLapMatrix hwsymm, fun i j h ↦ ?_,
    fun i j hne hn ↦ weightedLaplacian_apply_of_not_adj G w hne hn, fun i ↦ ?_⟩
  · rw [weightedLaplacian_apply_of_adj G w h]
    exact neg_lt_zero.mpr (hw _)
  · exact G.sum_row_weightedLapMatrix_eq_zero hwsymm i

/-- The combinatorial Laplacian `G.lapMatrix ℝ` belongs to $\mathcal{S}_L(G)$. -/
theorem lapMatrix_memGenLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] :
    MemGenLaplacian G (G.lapMatrix ℝ) := by
  rw [← weightedLaplacian_one]
  exact weightedLaplacian_memGenLaplacian G (fun _ ↦ zero_lt_one)

/-- A matrix lies in $\mathcal{S}_L(G)$ iff it is `weightedLaplacian G w` for some positive
edge-weight vector `w`. -/
theorem memGenLaplacian_iff_exists_pos_weight (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Matrix V V ℝ) :
    MemGenLaplacian G A ↔ ∃ w : G.edgeSet → ℝ, (∀ e, 0 < w e) ∧ A = weightedLaplacian G w := by
  constructor
  · intro hA
    let w : G.edgeSet → ℝ := fun e ↦
      Sym2.lift ⟨fun i j ↦ -A i j, fun i j ↦ by simp [hA.isSymm.apply]⟩ e.1
    refine ⟨w, fun e ↦ ?_, ?_⟩
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ i j =>
        exact neg_pos.mpr (hA.neg_of_adj (G.mem_edgeSet.mp he))
    · ext i j
      by_cases hij : i = j
      · subst hij
        rw [weightedLaplacian_apply_diag]
        have hrow := hA.row_sum_eq_zero i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
        have hsum : ∑ k : V, (if h : G.Adj i k then w ⟨s(i, k), G.mem_edgeSet.mpr h⟩ else 0) =
            -∑ k ∈ Finset.univ.erase i, A i k := by
          rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hirr : ¬G.Adj i i := G.loopless.irrefl i
          simp only [hirr, ↓reduceDIte, zero_add]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : i ≠ k := (Finset.mem_erase.mp hk).1.symm
          by_cases hadj : G.Adj i k
          · simp [w, hadj]
          · simp [hadj, hA.zero_of_not_adj hne hadj]
        linarith
      · by_cases hadj : G.Adj i j
        · simp [weightedLaplacian_apply_of_adj G w hadj, w]
        · rw [weightedLaplacian_apply_of_not_adj G w hij hadj, hA.zero_of_not_adj hij hadj]
  · rintro ⟨w, hw, rfl⟩
    exact weightedLaplacian_memGenLaplacian G hw

/-- The trace of `weightedLaplacian G w` equals twice the sum of the edge weights. -/
theorem trace_weightedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) :
    (weightedLaplacian G w).trace = 2 * ∑ e : G.edgeSet, w e := by
  classical
  have h1 : (weightedLaplacian G w).trace =
      ∑ i : V, ∑ j : V, if h : G.Adj i j then w ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0 := by
    simp [Matrix.trace, weightedLaplacian_apply_diag]
  rw [h1]
  have hpair : (∑ i : V, ∑ j : V,
        if h : G.Adj i j then w ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) =
      ∑ d : G.Dart, w ⟨d.edge, d.edge_mem⟩ := by
    rw [← Fintype.sum_prod_type']
    have hsub : (∑ p : V × V,
          if h : G.Adj p.1 p.2 then w ⟨s(p.1, p.2), G.mem_edgeSet.mpr h⟩ else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
          if h : G.Adj p.1 p.2 then w ⟨s(p.1, p.2), G.mem_edgeSet.mpr h⟩ else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : G.Adj p.1 p.2 <;> simp [h]
    rw [hsub]
    refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ by cases h; rfl)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, by cases d; rfl⟩)
      (fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2, SimpleGraph.Dart.edge])
  rw [hpair]
  have hfiber : ∑ d : G.Dart, w ⟨d.edge, d.edge_mem⟩ =
      ∑ e : G.edgeSet, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ :
        G.edgeSet) = e), w e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ :
      G.edgeSet)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    rw [(Finset.mem_filter.mp hd).2]
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  suffices hcard : (Finset.univ.filter (fun d : G.Dart ↦
      (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e)).card = 2 by
    rw [hcard]; norm_cast
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    let d₁ : G.Dart := ⟨(u, v), huv⟩
    let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
    have hne : d₁ ≠ d₂ := by
      intro h
      have h1 : u = v := congrArg (fun d : G.Dart ↦ d.fst) h
      exact G.ne_of_adj huv h1
    have hset : Finset.univ.filter (fun d : G.Dart ↦
        (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = ⟨s(u, v), he⟩) = {d₁, d₂} := by
      ext ⟨⟨a, b⟩, hab⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.mk.injEq, Finset.mem_insert,
        Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
        Prod.mk.injEq, SimpleGraph.Dart.mk.injEq, d₁, d₂]
    rw [hset, Finset.card_pair hne]

end WeightedLaplacian

/-! ### Eigenvalue multiplicities, spectral realizability, and ordered multiplicity lists -/

section SpectrumAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_filter_eq_add_ne {α : Type*} [Fintype α] {β : Type*}
    [DecidableEq β] (f : α → β) (b : β) :
    (Finset.univ.filter (fun i : α ↦ f i = b)).card +
      (Finset.univ.filter (fun i : α ↦ f i ≠ b)).card = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  have hunion : Finset.univ.filter (fun i : α ↦ f i = b) ∪
      Finset.univ.filter (fun i : α ↦ f i ≠ b) = Finset.univ := by
    ext i; simp [em]
  rw [hunion, Finset.card_univ]

/-- For a real Hermitian matrix `A`, the algebraic multiplicity of `μ` as a root of `A.charpoly`
equals the geometric multiplicity `finrank ℝ (ker (A - μ • 1).toLin')`. -/
theorem count_charpoly_roots_eq_finrank_ker {A : Matrix V V ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    A.charpoly.roots.count μ =
      Module.finrank ℝ (LinearMap.ker (A - μ • (1 : Matrix V V ℝ)).toLin') := by
  have hcard_roots : A.charpoly.roots.count μ = (Finset.univ.filter (fun i : V ↦
      hA.eigenvalues i = μ)).card := by
    rw [hA.roots_charpoly_eq_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map, Finset.card_def]
    congr 1
    exact Multiset.filter_congr fun a _ ↦ eq_comm
  rw [hcard_roots]
  have hnull := LinearMap.finrank_range_add_finrank_ker (A - μ • (1 : Matrix V V ℝ)).toLin'
  have hrank : Module.finrank ℝ (LinearMap.range (A - μ • (1 : Matrix V V ℝ)).toLin') =
      (A - μ • (1 : Matrix V V ℝ)).rank := rfl
  have hdim : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
  have hconj : Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) (star hA.eigenvectorUnitary)
      (A - μ • (1 : Matrix V V ℝ)) = diagonal (fun i ↦ hA.eigenvalues i - μ) := by
    rw [map_sub, map_smul, map_one, hA.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hrank_diag : (A - μ • (1 : Matrix V V ℝ)).rank =
      (diagonal (fun i ↦ hA.eigenvalues i - μ)).rank := by
    let U := hA.eigenvectorUnitary
    have hmul : (star (U : Matrix V V ℝ)) * (A - μ • 1) * (U : Matrix V V ℝ) =
        diagonal (fun i ↦ hA.eigenvalues i - μ) := by
      simpa [U, Unitary.conjStarAlgAut_apply, mul_assoc] using hconj
    rw [← hmul]
    have hu1 : IsUnit (U : Matrix V V ℝ) :=
      isUnit_iff_exists_inv.mpr ⟨star (U : Matrix V V ℝ), Matrix.mem_unitaryGroup_iff.mp U.2⟩
    have hu2 : IsUnit (star (U : Matrix V V ℝ)) :=
      isUnit_iff_exists_inv.mpr ⟨(U : Matrix V V ℝ), Matrix.mem_unitaryGroup_iff'.mp U.2⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2)]
  have hrank_card : (diagonal (fun i ↦ hA.eigenvalues i - μ)).rank =
      (Finset.univ.filter (fun i : V ↦ hA.eigenvalues i ≠ μ)).card := by
    have hD : (diagonal (fun i ↦ hA.eigenvalues i - μ)).IsHermitian := isHermitian_diagonal _
    have hcp : (diagonal (fun i ↦ hA.eigenvalues i - μ)).charpoly =
        ∏ i : V, (X - C (hA.eigenvalues i - μ)) := Matrix.charpoly_diagonal _
    have hroots : (diagonal (fun i ↦ hA.eigenvalues i - μ)).charpoly.roots =
        Finset.univ.val.map (fun i ↦ hA.eigenvalues i - μ) := by
      rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [hD.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hcount0 : (Finset.univ.filter (fun i : V ↦ hD.eigenvalues i = 0)).card =
        (Finset.univ.filter (fun i : V ↦ hA.eigenvalues i = μ)).card := by
      have h1 : (diagonal (fun i ↦ hA.eigenvalues i - μ)).charpoly.roots.count 0 =
          (Finset.univ.filter (fun i : V ↦ hD.eigenvalues i = 0)).card := by
        rw [hD.roots_charpoly_eq_eigenvalues]
        simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map, Finset.card_def]
        congr 1
        exact Multiset.filter_congr fun a _ ↦ eq_comm
      have h2 : (diagonal (fun i ↦ hA.eigenvalues i - μ)).charpoly.roots.count 0 =
          (Finset.univ.filter (fun i : V ↦ hA.eigenvalues i = μ)).card := by
        rw [hroots, Multiset.count_map, Finset.card_def]
        congr 1
        exact Multiset.filter_congr fun a _ ↦ by rw [eq_comm, sub_eq_zero]
      omega
    have hsum1 := card_filter_eq_add_ne hD.eigenvalues 0
    have hsum2 := card_filter_eq_add_ne hA.eigenvalues μ
    omega
  have hcomp := card_filter_eq_add_ne hA.eigenvalues μ
  omega

/-- The multiplicity of `0` as an eigenvalue of any `A ∈ S_L(G)` equals the number of connected
components of `G`. -/
theorem MemGenLaplacian.count_zero_charpoly_roots {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : MemGenLaplacian G A) :
    A.charpoly.roots.count 0 = Nat.card G.ConnectedComponent := by
  rw [count_charpoly_roots_eq_finrank_ker hA.isHermitian, zero_smul, sub_zero]
  exact hA.finrank_ker_eq_card_connectedComponent

/-- For a connected graph `G`, `0` is a simple eigenvalue of every `A ∈ S_L(G)`. -/
theorem MemGenLaplacian.count_zero_eq_one_of_connected {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hG : G.Connected) (hA : MemGenLaplacian G A) :
    A.charpoly.roots.count 0 = 1 := by
  rw [hA.count_zero_charpoly_roots]
  obtain ⟨v₀⟩ := hG.nonempty
  have : Unique G.ConnectedComponent :=
    ⟨⟨G.connectedComponentMk v₀⟩, fun c ↦ by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact SimpleGraph.ConnectedComponent.eq.mpr (hG v v₀)⟩
  exact Nat.card_unique

/-- For any `A ∈ S_L(G)`, `0` is a simple eigenvalue of `A` iff `G` is connected. -/
theorem MemGenLaplacian.count_zero_eq_one_iff_connected {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : MemGenLaplacian G A) :
    A.charpoly.roots.count 0 = 1 ↔ G.Connected := by
  refine ⟨fun hcount ↦ ?_, fun hG ↦ hA.count_zero_eq_one_of_connected hG⟩
  rw [hA.count_zero_charpoly_roots] at hcount
  obtain ⟨hsub, ⟨c₀⟩⟩ := Nat.card_eq_one_iff_unique.mp hcount
  have hne : Nonempty V := ⟨c₀.out⟩
  exact ⟨fun u v ↦ SimpleGraph.ConnectedComponent.exact
    (Subsingleton.elim (G.connectedComponentMk u) (G.connectedComponentMk v))⟩

/-- Every eigenvalue of `A ∈ S_L(G)` is nonnegative. -/
theorem MemGenLaplacian.nonneg_of_mem_charpoly_roots {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : MemGenLaplacian G A) {r : ℝ} (hr : r ∈ A.charpoly.roots) : 0 ≤ r := by
  rw [hA.isHermitian.roots_charpoly_eq_eigenvalues] at hr
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and] at hr
  obtain ⟨i, rfl⟩ := hr
  exact hA.posSemidef.eigenvalues_nonneg i

/-- Every nonzero eigenvalue of `A ∈ S_L(G)` is strictly positive. -/
theorem MemGenLaplacian.pos_of_mem_charpoly_roots_ne_zero {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : MemGenLaplacian G A) {r : ℝ} (hr : r ∈ A.charpoly.roots) (hne : r ≠ 0) : 0 < r :=
  lt_of_le_of_ne (hA.nonneg_of_mem_charpoly_roots hr) hne.symm

/-- For any `A ∈ S_L(G)` on a nonempty finite vertex type, every eigenvalue remaining after
removing one `0` is strictly positive iff `G` is connected ($\lambda_2(A) > 0$). -/
theorem MemGenLaplacian.forall_pos_mem_erase_zero_iff_connected [Nonempty V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : MemGenLaplacian G A) :
    (∀ r ∈ A.charpoly.roots.erase 0, 0 < r) ↔ G.Connected := by
  have hcount_pos : 0 < A.charpoly.roots.count 0 := by
    rw [hA.count_zero_charpoly_roots]
    exact Nat.card_pos
  constructor
  · intro hpos
    rw [← hA.count_zero_eq_one_iff_connected]
    have h0 : (0 : ℝ) ∉ A.charpoly.roots.erase 0 := fun h ↦ lt_irrefl 0 (hpos 0 h)
    have hcnt0 : (A.charpoly.roots.erase 0).count 0 = 0 := Multiset.count_eq_zero.mpr h0
    rw [Multiset.count_erase_self] at hcnt0
    omega
  · intro hG r hr
    have h0 : (0 : ℝ) ∉ A.charpoly.roots.erase 0 := by
      rw [← Multiset.count_eq_zero, Multiset.count_erase_self,
        hA.count_zero_eq_one_of_connected hG]
    have hne : r ≠ 0 := fun h ↦ h0 (h ▸ hr)
    exact hA.pos_of_mem_charpoly_roots_ne_zero (Multiset.mem_of_mem_erase hr) hne

/-- The multiset of roots of `A.charpoly` has cardinality `Fintype.card V` for any real Hermitian
matrix `A`. -/
theorem card_charpoly_roots {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.charpoly.roots.card = Fintype.card V := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- The sum of the eigenvalues of a real Hermitian matrix equals its trace. -/
theorem sum_charpoly_roots {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.charpoly.roots.sum = A.trace := by
  rw [hA.roots_charpoly_eq_eigenvalues, hA.trace_eq_sum_eigenvalues]
  rfl

/-- The sum of the squares of the eigenvalues of a real Hermitian matrix equals `tr(A^2)`. -/
theorem sum_sq_charpoly_roots {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (A.charpoly.roots.map (· ^ 2)).sum = (A ^ 2).trace := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, hA.trace_pow_eq_sum_eigenvalues_pow 2]
  rfl

/-- A multiset `Λ` of real numbers is *Laplacian realizable* for `G` if there exists
`A ∈ S_L(G)` with spectrum `A.charpoly.roots = Λ`. -/
def IsLaplacianRealizable (G : SimpleGraph V) (Λ : Multiset ℝ) : Prop :=
  ∃ A : Matrix V V ℝ, MemGenLaplacian G A ∧ A.charpoly.roots = Λ

/-- Characterization of `IsLaplacianRealizable`. -/
@[simp]
theorem isLaplacianRealizable_iff {G : SimpleGraph V} {Λ : Multiset ℝ} :
    IsLaplacianRealizable G Λ ↔
      ∃ A : Matrix V V ℝ, MemGenLaplacian G A ∧ A.charpoly.roots = Λ := by
  rfl

/-- Laplacian realizability is invariant under graph isomorphism. -/
theorem isLaplacianRealizable_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {Λ : Multiset ℝ} :
    IsLaplacianRealizable G Λ ↔ IsLaplacianRealizable H Λ := by
  constructor
  · rintro ⟨A, hA, hspec⟩
    exact ⟨A.reindex e.toEquiv e.toEquiv, hA.reindex_iso e, by
      rw [Matrix.charpoly_reindex, hspec]⟩
  · rintro ⟨B, hB, hspec⟩
    exact ⟨B.reindex e.symm.toEquiv e.symm.toEquiv, hB.reindex_iso e.symm, by
      rw [Matrix.charpoly_reindex, hspec]⟩

/-- Scaling a Laplacian realizable spectrum by a positive scalar preserves realizability. -/
theorem IsLaplacianRealizable.smul_pos {G : SimpleGraph V} {Λ : Multiset ℝ}
    (h : IsLaplacianRealizable G Λ) {c : ℝ} (hc : 0 < c) :
    IsLaplacianRealizable G (Λ.map (c * ·)) := by
  obtain ⟨A, hA, rfl⟩ := h
  refine ⟨c • A, hA.smul_pos hc, ?_⟩
  let U := star hA.isHermitian.eigenvectorUnitary
  have hconj : Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U (c • A) =
      diagonal (fun i ↦ c * hA.isHermitian.eigenvalues i) := by
    rw [map_smul, hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j; simp [diagonal_apply]
  have hsim : (c • A).charpoly =
      (diagonal (fun i ↦ c * hA.isHermitian.eigenvalues i)).charpoly := by
    rw [← hconj, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp U.2, one_mul]
  rw [hsim, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _),
    hA.isHermitian.roots_charpoly_eq_eigenvalues]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, RCLike.ofReal_real_eq_id,
    Multiset.map_map, Function.comp_def, id_eq]

/-- The ordered multiplicity list of a real matrix `A`: the multiplicities of the distinct real
eigenvalues of `A`, listed in strictly increasing order of the eigenvalues. -/
noncomputable def orderedMultList (A : Matrix V V ℝ) : List ℕ :=
  (A.charpoly.roots.toFinset.sort (· ≤ ·)).map (fun r ↦ A.charpoly.roots.count r)

/-- Definitional equation for `orderedMultList`. -/
theorem orderedMultList_def (A : Matrix V V ℝ) :
    orderedMultList A =
      (A.charpoly.roots.toFinset.sort (· ≤ ·)).map (fun r ↦ A.charpoly.roots.count r) := by
  rfl

/-- Equal characteristic polynomials yield equal ordered multiplicity lists. -/
theorem orderedMultList_eq_of_charpoly_eq {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix V V ℝ} {B : Matrix W W ℝ} (h : A.charpoly = B.charpoly) :
    orderedMultList A = orderedMultList B := by
  simp [orderedMultList, h]

/-- Every entry in `orderedMultList A` is strictly positive. -/
theorem orderedMultList_pos_of_mem {A : Matrix V V ℝ} {m : ℕ} (hm : m ∈ orderedMultList A) :
    0 < m := by
  simp only [orderedMultList, List.mem_map, Finset.mem_sort, Multiset.mem_toFinset] at hm
  obtain ⟨r, hr, rfl⟩ := hm
  exact Multiset.count_pos.mpr hr

/-- The sum of the entries of `orderedMultList A` equals `Fintype.card V` for real Hermitian `A`. -/
theorem orderedMultList_sum_eq_card {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (orderedMultList A).sum = Fintype.card V := by
  rw [orderedMultList, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  change ∑ r ∈ A.charpoly.roots.toFinset, A.charpoly.roots.count r = Fintype.card V
  rw [Multiset.toFinset_sum_count_eq, card_charpoly_roots hA]

/-- For a connected graph `G`, the first entry of `orderedMultList A` for `A ∈ S_L(G)` is `1`. -/
theorem MemGenLaplacian.orderedMultList_head? {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hG : G.Connected) (hA : MemGenLaplacian G A) :
    (orderedMultList A).head? = some 1 := by
  have h0mem : (0 : ℝ) ∈ A.charpoly.roots :=
    Multiset.count_pos.mp (by rw [hA.count_zero_eq_one_of_connected hG]; exact zero_lt_one)
  have h0fin : (0 : ℝ) ∈ A.charpoly.roots.toFinset := Multiset.mem_toFinset.mpr h0mem
  set s := A.charpoly.roots.toFinset
  have hsort_ne : s.sort (· ≤ ·) ≠ [] := by
    intro h
    have := (Finset.mem_sort (r := (· ≤ ·))).mpr h0fin
    simp [h] at this
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hsort_ne
  have hx_mem : x ∈ s := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hxs])
  have hx_nonneg : 0 ≤ x := hA.nonneg_of_mem_charpoly_roots (Multiset.mem_toFinset.mp hx_mem)
  have hx_le0 : x ≤ 0 := by
    have hsorted := s.pairwise_sort (· ≤ ·)
    rw [hxs, List.pairwise_cons] at hsorted
    have h0in : (0 : ℝ) ∈ x :: xs := hxs ▸ (Finset.mem_sort (r := (· ≤ ·))).mpr h0fin
    rcases List.mem_cons.mp h0in with rfl | h0xs
    · exact le_rfl
    · exact hsorted.1 0 h0xs
  have hx0 : x = 0 := le_antisymm hx_le0 hx_nonneg
  rw [orderedMultList, show A.charpoly.roots.toFinset = s from rfl, hxs, hx0]
  simp only [List.map_cons, List.head?_cons, hA.count_zero_eq_one_of_connected hG]

/-- A real Hermitian matrix has ordered multiplicity list `(1, ..., 1)` iff all eigenvalues are
distinct (`A.charpoly.roots.Nodup`). -/
theorem orderedMultList_eq_replicate_one_iff {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    orderedMultList A = List.replicate (Fintype.card V) 1 ↔ A.charpoly.roots.Nodup := by
  constructor
  · intro h
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    by_cases hr : r ∈ A.charpoly.roots
    · have hmem : A.charpoly.roots.count r ∈ orderedMultList A := by
        rw [orderedMultList]
        exact List.mem_map_of_mem ((Finset.mem_sort (r := (· ≤ ·))).mpr
          (Multiset.mem_toFinset.mpr hr))
      rw [h] at hmem
      exact (List.eq_of_mem_replicate hmem).le
    · simp [Multiset.count_eq_zero.mpr hr]
  · intro hnodup
    have hlen : (A.charpoly.roots.toFinset.sort (· ≤ ·)).length = Fintype.card V := by
      rw [Finset.length_sort, Multiset.toFinset_card_of_nodup hnodup, card_charpoly_roots hA]
    refine List.eq_replicate_iff.mpr ⟨by simp [orderedMultList, hlen], fun m hm ↦ ?_⟩
    simp only [orderedMultList, List.mem_map, Finset.mem_sort, Multiset.mem_toFinset] at hm
    obtain ⟨r, hr, rfl⟩ := hm
    have hle := Multiset.nodup_iff_count_le_one.mp hnodup r
    have hpos := Multiset.count_pos.mpr hr
    omega

/-- An ordered multiplicity list `l` is Laplacian realizable for `G` if some `A ∈ S_L(G)` has
`orderedMultList A = l`. -/
def IsOrderedMultListRealizable (G : SimpleGraph V) (l : List ℕ) : Prop :=
  ∃ A : Matrix V V ℝ, MemGenLaplacian G A ∧ orderedMultList A = l

/-- Characterization of `IsOrderedMultListRealizable`. -/
@[simp]
theorem isOrderedMultListRealizable_iff {G : SimpleGraph V} {l : List ℕ} :
    IsOrderedMultListRealizable G l ↔
      ∃ A : Matrix V V ℝ, MemGenLaplacian G A ∧ orderedMultList A = l := by
  rfl

/-- Ordered multiplicity list realizability is invariant under graph isomorphism. -/
theorem isOrderedMultListRealizable_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {l : List ℕ} :
    IsOrderedMultListRealizable G l ↔ IsOrderedMultListRealizable H l := by
  constructor
  · rintro ⟨A, hA, hl⟩
    exact ⟨A.reindex e.toEquiv e.toEquiv, hA.reindex_iso e, by
      rw [orderedMultList_eq_of_charpoly_eq (Matrix.charpoly_reindex e.toEquiv A), hl]⟩
  · rintro ⟨B, hB, hl⟩
    exact ⟨B.reindex e.symm.toEquiv e.symm.toEquiv, hB.reindex_iso e.symm, by
      rw [orderedMultList_eq_of_charpoly_eq (Matrix.charpoly_reindex e.symm.toEquiv B), hl]⟩

/-- The maximum eigenvalue multiplicity $M(G)$ over all matrices in $\mathcal{S}(G)$. -/
noncomputable def maxMult (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ A : Matrix V V ℝ, MemSymmGraph G A ∧ ∃ μ : ℝ, A.charpoly.roots.count μ = k}

/-- Definitional equation for `maxMult`. -/
theorem maxMult_def (G : SimpleGraph V) :
    maxMult G =
      sSup {k : ℕ | ∃ A : Matrix V V ℝ, MemSymmGraph G A ∧
        ∃ μ : ℝ, A.charpoly.roots.count μ = k} := by
  rfl

/-- Any eigenvalue multiplicity of a matrix in $\mathcal{S}(G)$ is at most `maxMult G`. -/
theorem count_le_maxMult {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : MemSymmGraph G A) (μ : ℝ) :
    A.charpoly.roots.count μ ≤ maxMult G := by
  rw [maxMult_def]
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨A, hA, μ, rfl⟩
  rintro k ⟨B, hB, ν, rfl⟩
  exact (Multiset.count_le_card ν B.charpoly.roots).trans
    (card_charpoly_roots (isHermitian_iff_isSymm.mpr hB.1)).le

/-- Upper bound criterion for `maxMult G`. -/
theorem maxMult_le_of_forall {G : SimpleGraph V} {b : ℕ}
    (hb : ∀ A : Matrix V V ℝ, MemSymmGraph G A → ∀ μ : ℝ, A.charpoly.roots.count μ ≤ b) :
    maxMult G ≤ b := by
  rw [maxMult_def]
  refine csSup_le' ?_
  rintro k ⟨A, hA, μ, rfl⟩
  exact hb A hA μ

private theorem memSymmGraph_reindex {U₁ U₂ : Type*}
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂} (φ : G₁ ≃g G₂) {A : Matrix U₁ U₁ ℝ}
    (hA : MemSymmGraph G₁ A) :
    MemSymmGraph G₂ (A.reindex φ.toEquiv φ.toEquiv) := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hne hna ↦ ?_⟩
  · ext i j
    exact hA.1.apply (φ.toEquiv.symm i) (φ.toEquiv.symm j)
  · exact hA.2.1 (φ.symm i) (φ.symm j) (φ.symm.map_rel_iff.mpr hij)
  · exact hA.2.2 (φ.symm i) (φ.symm j) (fun h ↦ hne (φ.symm.injective h))
      (fun h ↦ hna (φ.symm.map_rel_iff.mp h))

/-- Maximum eigenvalue multiplicity is invariant under graph isomorphism. -/
theorem maxMult_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxMult G = maxMult H := by
  refine le_antisymm ?_ ?_
  · refine maxMult_le_of_forall fun A hA μ ↦ ?_
    have h := count_le_maxMult (memSymmGraph_reindex e hA) μ
    rwa [Matrix.charpoly_reindex] at h
  · refine maxMult_le_of_forall fun B hB μ ↦ ?_
    have h := count_le_maxMult (memSymmGraph_reindex e.symm hB) μ
    rwa [Matrix.charpoly_reindex] at h

end SpectrumAPI

/-! ### Canonical star graph isomorphism -/

section StarIso

private def starFinEquivIso (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph.starGraph (⟨0, hn⟩ : Fin n) ≃g SimpleGraph.starGraph (0 : Fin ((n - 1) + 1)) where
  toEquiv := finCongr (Nat.sub_add_cancel hn).symm
  map_rel_iff' := by
    intro i j
    simp only [SimpleGraph.starGraph_adj, finCongr_apply, ne_eq, Fin.ext_iff,
      Fin.val_cast, Fin.val_zero]

/-- Canonical graph isomorphism between Mathlib's `SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)` and
`completeBipartiteGraph (Fin 1) (Fin (n - 1))` for `1 ≤ n`, wrapping
`SimpleGraph.completeBipartiteGraphFinOneIsoStarGraph`. -/
def starGraphIsoCompleteBipartite (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph.starGraph (⟨0, hn⟩ : Fin n) ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)) :=
  (starFinEquivIso n hn).trans (SimpleGraph.completeBipartiteGraphFinOneIsoStarGraph (n - 1)).symm

/-- Evaluation of `(starGraphIsoCompleteBipartite n hn).symm` on the center vertex. -/
@[simp]
theorem starGraphIsoCompleteBipartite_symm_inl (n : ℕ) (hn : 1 ≤ n) (a : Fin 1) :
    (starGraphIsoCompleteBipartite n hn).symm (Sum.inl a) = ⟨0, hn⟩ := by
  simp [starGraphIsoCompleteBipartite, starFinEquivIso, Fin.ext_iff]

/-- Evaluation of `(starGraphIsoCompleteBipartite n hn).symm` on a leaf vertex. -/
@[simp]
theorem starGraphIsoCompleteBipartite_symm_inr (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    (starGraphIsoCompleteBipartite n hn).symm (Sum.inr j) = ⟨j.val + 1, by omega⟩ := by
  simp [starGraphIsoCompleteBipartite, starFinEquivIso, Fin.ext_iff]

end StarIso

/-! ### Minimum variance, $M_2 = 4I + B$, eligibility, and feasible region -/

section VarianceBasic

variable {V : Type*} [Fintype V]

/-- The class $\mathcal{S}_L^s(G)$ of size-normalized generalized Laplacian matrices of `G`:
$A \in \mathcal{S}_L(G)$ with $\mathrm{tr}(A) = 2|E(G)|$. -/
def MemSizeNormGenLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (A : Matrix V V ℝ) : Prop :=
  MemGenLaplacian G A ∧ A.trace = 2 * (G.edgeFinset.card : ℝ)

/-- Characterization of `MemSizeNormGenLaplacian`. -/
@[simp]
theorem memSizeNormGenLaplacian_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Matrix V V ℝ} :
    MemSizeNormGenLaplacian G A ↔
      MemGenLaplacian G A ∧ A.trace = 2 * (G.edgeFinset.card : ℝ) := by
  rfl

/-- The feasible simplex $R = \{w \in \mathbb{R}^{E(G)} : \mathbf{1}^\top w = m,\; w \ge 0\}$ of
Problem `pbm:m2`. -/
def feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] : Set (G.edgeSet → ℝ) :=
  {w | (∑ e : G.edgeSet, w e = (G.edgeFinset.card : ℝ)) ∧ ∀ e : G.edgeSet, 0 ≤ w e}

/-- Membership characterization for `feasibleRegion`. -/
@[simp]
theorem mem_feasibleRegion_iff (G : SimpleGraph V) [DecidableRel G.Adj] {w : G.edgeSet → ℝ} :
    w ∈ feasibleRegion G ↔
      (∑ e : G.edgeSet, w e = (G.edgeFinset.card : ℝ)) ∧ ∀ e : G.edgeSet, 0 ≤ w e := by
  rfl

end VarianceBasic

section LineGraphM2

variable {V : Type*}

/-- The matrix $M_2 = 4I + B$ indexed by `G.edgeSet`, where $B$ is the adjacency matrix of the
line graph `G.lineGraph`. -/
noncomputable def lineGraphM2 (G : SimpleGraph V) : Matrix G.edgeSet G.edgeSet ℝ :=
  Matrix.of fun e₁ e₂ ↦
    @ite ℝ (e₁ = e₂) (Classical.propDecidable _) 4 0 +
      @ite ℝ (G.lineGraph.Adj e₁ e₂) (Classical.propDecidable _) 1 0

/-- Relation `lineGraphM2 G = 4 • 1 + G.lineGraph.adjMatrix ℝ` for any decidable instances. -/
theorem lineGraphM2_eq_four_smul_one_add_adjMatrix (G : SimpleGraph V)
    [DecidableEq G.edgeSet] [DecidableRel G.lineGraph.Adj] :
    lineGraphM2 G = (4 : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) + G.lineGraph.adjMatrix ℝ := by
  classical
  ext e₁ e₂
  simp only [lineGraphM2, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases h1 : e₁ = e₂ <;> by_cases h2 : G.lineGraph.Adj e₁ e₂ <;> simp [h1, h2]

/-- Entrywise evaluation of `lineGraphM2`. -/
theorem lineGraphM2_apply (G : SimpleGraph V) [DecidableEq G.edgeSet]
    [DecidableRel G.lineGraph.Adj] (e₁ e₂ : G.edgeSet) :
    lineGraphM2 G e₁ e₂ =
      (if e₁ = e₂ then (4 : ℝ) else 0) + (if G.lineGraph.Adj e₁ e₂ then (1 : ℝ) else 0) := by
  rw [lineGraphM2_eq_four_smul_one_add_adjMatrix]
  simp [Matrix.one_apply, SimpleGraph.adjMatrix_apply]

/-- Diagonal entry of `lineGraphM2 G`. -/
@[simp]
theorem lineGraphM2_apply_diag (G : SimpleGraph V) (e : G.edgeSet) :
    lineGraphM2 G e e = 4 := by
  classical
  rw [lineGraphM2_apply]
  simp

/-- Off-diagonal entry of `lineGraphM2 G` on adjacent edges in `G.lineGraph`. -/
theorem lineGraphM2_apply_of_adj (G : SimpleGraph V) {e₁ e₂ : G.edgeSet}
    (h : G.lineGraph.Adj e₁ e₂) :
    lineGraphM2 G e₁ e₂ = 1 := by
  classical
  rw [lineGraphM2_apply]
  simp [G.lineGraph.ne_of_adj h, h]

/-- Off-diagonal entry of `lineGraphM2 G` on distinct non-adjacent edges in `G.lineGraph`. -/
theorem lineGraphM2_apply_of_not_adj (G : SimpleGraph V) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (h : ¬G.lineGraph.Adj e₁ e₂) :
    lineGraphM2 G e₁ e₂ = 0 := by
  classical
  rw [lineGraphM2_apply]
  simp [hne, h]

/-- `lineGraphM2 G` is symmetric. -/
theorem isSymm_lineGraphM2 (G : SimpleGraph V) : (lineGraphM2 G).IsSymm := by
  classical
  ext e₁ e₂
  simp only [transpose_apply, lineGraphM2_apply, eq_comm, G.lineGraph.adj_comm]

/-- `lineGraphM2 G` is Hermitian. -/
theorem isHermitian_lineGraphM2 (G : SimpleGraph V) : (lineGraphM2 G).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_lineGraphM2 G)

/-- Spectral lower bound $w^\top M_2 w \ge 2 \|w\|_2^2$ via
$M_2 = 2I + N_{\mathrm{un}}^\top N_{\mathrm{un}}$. -/
theorem two_mul_dotProduct_le_lineGraphM2 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) :
    2 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (lineGraphM2 G *ᵥ w) := by
  classical
  have hgram : w ⬝ᵥ (lineGraphM2 G *ᵥ w) =
      2 * (w ⬝ᵥ w) + ∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then w e else 0) ^ 2 := by
    have hsq : ∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then w e else 0) ^ 2 =
        ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet, w e₁ * w e₂ *
          (∑ v : V, if v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) then (1 : ℝ) else 0) := by
      calc
        ∑ v : V, (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then w e else 0) ^ 2
            = ∑ v : V, ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet,
                (if v ∈ (e₁ : Sym2 V) then w e₁ else 0) *
                (if v ∈ (e₂ : Sym2 V) then w e₂ else 0) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet, ∑ v : V,
              (if v ∈ (e₁ : Sym2 V) then w e₁ else 0) *
              (if v ∈ (e₂ : Sym2 V) then w e₂ else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_comm
        _ = ∑ e₁ : G.edgeSet, ∑ e₂ : G.edgeSet, w e₁ * w e₂ *
              (∑ v : V, if v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases h1 : v ∈ (e₁ : Sym2 V) <;> by_cases h2 : v ∈ (e₂ : Sym2 V) <;>
                simp [h1, h2]
    have hcnt : ∀ e₁ e₂ : G.edgeSet,
        (∑ v : V, if v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) then (1 : ℝ) else 0) =
          (if e₁ = e₂ then 2 else 0) + (if G.lineGraph.Adj e₁ e₂ then 1 else 0) := by
      intro e₁ e₂
      by_cases heq : e₁ = e₂
      · subst heq
        have hirr : ¬G.lineGraph.Adj e₁ e₁ := G.lineGraph.loopless.irrefl e₁
        simp only [↓reduceIte, hirr, add_zero, and_self]
        rcases e₁ with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp he)
          have hfilt : (Finset.univ.filter (fun x : V ↦ x ∈ s(u, v))) = {u, v} := by
            ext x; simp [Sym2.mem_iff]
          rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
          norm_num
      · simp only [heq, ↓reduceIte, zero_add]
        by_cases hadj : G.lineGraph.Adj e₁ e₂
        · simp only [hadj, ↓reduceIte]
          obtain ⟨_, v₀, hv1, hv2⟩ := G.lineGraph_adj_iff_exists.mp hadj
          have huniq : ∀ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) → v = v₀ := by
            intro v ⟨h1, h2⟩
            by_contra hvv0
            exact heq (Subtype.ext (Sym2.eq_of_ne_mem hvv0 h1 hv1 h2 hv2))
          rw [Finset.sum_eq_single v₀]
          · simp [hv1, hv2]
          · intro v _ hv
            simp [show ¬(v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) from fun h ↦ hv (huniq v h)]
          · intro hmem; exact absurd (Finset.mem_univ v₀) hmem
        · simp only [hadj, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hnot : ¬(v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) := fun ⟨h1, h2⟩ ↦
            hadj (G.lineGraph_adj_iff_exists.mpr ⟨heq, v, h1, h2⟩)
          simp [hnot]
    rw [hsq]
    simp_rw [hcnt, dotProduct, mulVec, dotProduct, Finset.mul_sum, lineGraphM2_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    have hdiag : 2 * (w e₁ * w e₁) =
        ∑ e₂ : G.edgeSet, if e₁ = e₂ then 2 * (w e₁ * w e₂) else 0 := by
      simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    by_cases h1 : e₁ = e₂ <;> by_cases h2 : G.lineGraph.Adj e₁ e₂ <;> simp [h1, h2] <;> ring
  rw [hgram]
  linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦
    sq_nonneg (∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then w e else 0)]

/-- `lineGraphM2 G` is positive definite for any graph on a finite vertex type. -/
theorem posDef_lineGraphM2 [Finite V] (G : SimpleGraph V) :
    (lineGraphM2 G).PosDef := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_lineGraphM2 G) fun w hw ↦ ?_
  rw [star_trivial]
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hw
  have hpos : 0 < w ⬝ᵥ w := by
    simp only [dotProduct]
    refine Finset.sum_pos' (fun e _ ↦ mul_self_nonneg (w e)) ⟨e₀, Finset.mem_univ e₀, ?_⟩
    exact mul_self_pos.mpr he₀
  linarith [two_mul_dotProduct_le_lineGraphM2 G w]

end LineGraphM2

section VarianceDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mean $\mathbb{E}(A) = \frac{1}{n-1}\sum_{i=2}^n \lambda_i$ of the $n - 1$ eigenvalues
remaining after removing one zero eigenvalue. -/
noncomputable def lapMean (A : Matrix V V ℝ) : ℝ :=
  (A.charpoly.roots.erase 0).sum / ((Fintype.card V - 1 : ℕ) : ℝ)

/-- Definitional equation for `lapMean`. -/
theorem lapMean_def (A : Matrix V V ℝ) :
    lapMean A = (A.charpoly.roots.erase 0).sum / ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rfl

/-- The second spectral moment $p_2(A) = \sum_{i=2}^n \lambda_i^2$. -/
noncomputable def lapP2 (A : Matrix V V ℝ) : ℝ :=
  ((A.charpoly.roots.erase 0).map (· ^ 2)).sum

/-- Definitional equation for `lapP2`. -/
theorem lapP2_def (A : Matrix V V ℝ) :
    lapP2 A = ((A.charpoly.roots.erase 0).map (· ^ 2)).sum := by
  rfl

/-- The eigenvalue variance
$\mathrm{Var}(A) = \frac{1}{n-1}\sum_{i=2}^n (\lambda_i - \mathbb{E}(A))^2$. -/
noncomputable def lapVar (A : Matrix V V ℝ) : ℝ :=
  ((A.charpoly.roots.erase 0).map (fun r ↦ (r - lapMean A) ^ 2)).sum /
    ((Fintype.card V - 1 : ℕ) : ℝ)

/-- Definitional equation for `lapVar`. -/
theorem lapVar_def (A : Matrix V V ℝ) :
    lapVar A =
      ((A.charpoly.roots.erase 0).map (fun r ↦ (r - lapMean A) ^ 2)).sum /
        ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rfl

/-- `lapVar A` is always nonnegative. -/
theorem lapVar_nonneg (A : Matrix V V ℝ) : 0 ≤ lapVar A := by
  rw [lapVar_def]
  refine div_nonneg (Multiset.sum_nonneg fun x hx ↦ ?_) (Nat.cast_nonneg _)
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
  exact sq_nonneg _

/-- The minimum variance $\mathrm{mv}(G) = \inf\{\mathrm{Var}(A) : A \in \mathcal{S}_L^s(G)\}$. -/
noncomputable def minVariance (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf (lapVar '' {A : Matrix V V ℝ | MemSizeNormGenLaplacian G A})

/-- Definitional equation for `minVariance`. -/
theorem minVariance_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    minVariance G = sInf (lapVar '' {A : Matrix V V ℝ | MemSizeNormGenLaplacian G A}) := by
  rfl

/-- The combinatorial Laplacian variance $\mathrm{var}_{\mathbf{1}}(G) = \mathrm{Var}(L(G))$. -/
noncomputable def combLapVar (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  lapVar (G.lapMatrix ℝ)

/-- Definitional equation for `combLapVar`. -/
theorem combLapVar_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    combLapVar G = lapVar (G.lapMatrix ℝ) := by
  rfl

/-- `lineGraphM2 G` is invertible. -/
theorem isUnit_lineGraphM2 (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsUnit (lineGraphM2 G) :=
  (posDef_lineGraphM2 G).isUnit

/-- The quadratic form `1ᵀ M_2⁻¹ 1` is strictly positive whenever `G` has at least one edge. -/
theorem one_dotProduct_inv_lineGraphM2_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    0 < (1 : G.edgeSet → ℝ) ⬝ᵥ ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) := by
  obtain ⟨e, he⟩ := hE
  have h1ne : (1 : G.edgeSet → ℝ) ≠ 0 := by
    intro h
    have := congrFun h ⟨e, G.mem_edgeFinset.mp he⟩
    simp at this
  simpa using (posDef_lineGraphM2 G).inv.dotProduct_mulVec_pos h1ne

/-- The approximated minimum variance
$\mathrm{amv}(G) = \frac{m^2}{(n-1)\mathbf{1}^\top M_2^{-1} \mathbf{1}} - (2m/(n-1))^2$. -/
noncomputable def approxMinVariance (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.edgeFinset.card : ℝ) ^ 2 /
    (((Fintype.card V - 1 : ℕ) : ℝ) *
      ((1 : G.edgeSet → ℝ) ⬝ᵥ ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)))) -
    (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2

/-- Definitional equation for `approxMinVariance`. -/
theorem approxMinVariance_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    approxMinVariance G =
      (G.edgeFinset.card : ℝ) ^ 2 /
        (((Fintype.card V - 1 : ℕ) : ℝ) *
          ((1 : G.edgeSet → ℝ) ⬝ᵥ ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)))) -
        (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2 := by
  rfl

/-- A graph `G` is *eligible* if `M_2⁻¹ 1` is entrywise strictly positive. -/
def IsEligible (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ e : G.edgeSet, 0 < ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) e

/-- Characterization of `IsEligible`. -/
@[simp]
theorem isEligible_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEligible G ↔ ∀ e : G.edgeSet, 0 < ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) e := by
  rfl

/-- `lapVar` is invariant under matrix reindexing by an equivalence. -/
theorem lapVar_reindex_equiv {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix V V ℝ) (e : V ≃ W) :
    lapVar (A.reindex e e) = lapVar A := by
  rw [lapVar_def, lapVar_def, lapMean_def, lapMean_def, Matrix.charpoly_reindex,
    Fintype.card_congr e]

/-- `minVariance` is invariant under graph isomorphism. -/
theorem minVariance_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    minVariance G = minVariance H := by
  have hcard : G.edgeFinset.card = H.edgeFinset.card := by
    simpa [SimpleGraph.edgeFinset_card] using Fintype.card_congr e.mapEdgeSet
  have htrace : ∀ A : Matrix V V ℝ, (A.reindex e.toEquiv e.toEquiv).trace = A.trace := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag, reindex_apply, submatrix_apply]
    exact Equiv.sum_comp e.symm.toEquiv (fun i ↦ A i i)
  have htrace' : ∀ B : Matrix W W ℝ, (B.reindex e.symm.toEquiv e.symm.toEquiv).trace = B.trace :=
    fun B ↦ by
      simp only [Matrix.trace, Matrix.diag, reindex_apply, submatrix_apply]
      exact Equiv.sum_comp e.toEquiv (fun i ↦ B i i)
  simp only [minVariance_def]
  congr 1
  ext r
  constructor
  · rintro ⟨A, ⟨hA, htr⟩, rfl⟩
    refine ⟨A.reindex e.toEquiv e.toEquiv, ⟨hA.reindex_iso e, ?_⟩,
      lapVar_reindex_equiv A e.toEquiv⟩
    rw [htrace, htr, hcard]
  · rintro ⟨B, ⟨hB, htr⟩, rfl⟩
    refine ⟨B.reindex e.symm.toEquiv e.symm.toEquiv, ⟨hB.reindex_iso e.symm, ?_⟩,
      lapVar_reindex_equiv B e.symm.toEquiv⟩
    rw [htrace', htr, hcard]

/-- `combLapVar` is invariant under graph isomorphism. -/
theorem combLapVar_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    combLapVar G = combLapVar H := by
  rw [combLapVar_def, combLapVar_def]
  have hlap : (G.lapMatrix ℝ).reindex e.toEquiv e.toEquiv = H.lapMatrix ℝ := by
    ext i j
    simp only [reindex_apply, submatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.of_apply, ite_eq_right (G.loopless.irrefl _), sub_zero,
        lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.of_apply, ite_eq_right (H.loopless.irrefl _), sub_zero]
      exact congrArg Nat.cast (e.symm.degree_eq i)
    · have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
      have hadj : G.Adj (e.symm i) (e.symm j) ↔ H.Adj i j := e.symm.map_adj_iff
      change G.degMatrix ℝ (e.symm i) (e.symm j) - G.adjMatrix ℝ (e.symm i) (e.symm j) =
        H.degMatrix ℝ i j - H.adjMatrix ℝ i j
      simp [degMatrix, adjMatrix, hne, hij, hadj]
  rw [← hlap, lapVar_reindex_equiv]

/-- `IsEligible` is invariant under graph isomorphism. -/
theorem isEligible_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsEligible G ↔ IsEligible H := by
  classical
  let f : G.edgeSet ≃ H.edgeSet := e.mapEdgeSet
  have hM : (lineGraphM2 G).reindex f f = lineGraphM2 H := by
    ext a b
    simp only [reindex_apply, submatrix_apply, lineGraphM2_apply, f.symm.injective.eq_iff]
    have hadj : G.lineGraph.Adj (f.symm a) (f.symm b) ↔ H.lineGraph.Adj a b :=
      e.lineGraph.symm.map_adj_iff
    simp [hadj]
  have hinv : ((lineGraphM2 G)⁻¹).reindex f f = (lineGraphM2 H)⁻¹ := by
    have hunit : IsUnit (lineGraphM2 G).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lineGraphM2 G)
    have hunitH : IsUnit (lineGraphM2 H).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lineGraphM2 H)
    have hrmul : ∀ A B : Matrix G.edgeSet G.edgeSet ℝ,
        (A.reindex f f) * (B.reindex f f) = (A * B).reindex f f := fun A B ↦ by
      ext a b
      simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
      exact Equiv.sum_comp f.symm (fun k ↦ A (f.symm a) k * B k (f.symm b))
    have hrone : (1 : Matrix G.edgeSet G.edgeSet ℝ).reindex f f = 1 := by
      ext a b
      simp [reindex_apply, submatrix_apply, Matrix.one_apply, f.symm.injective.eq_iff]
    have hmul : ((lineGraphM2 G)⁻¹).reindex f f * lineGraphM2 H = 1 := by
      rw [← hM, hrmul, Matrix.nonsing_inv_mul _ hunit, hrone]
    have hleft := congrArg (· * (lineGraphM2 H)⁻¹) hmul
    simpa [mul_assoc, Matrix.mul_nonsing_inv _ hunitH] using hleft
  have hvec : ∀ b : H.edgeSet,
      ((lineGraphM2 H)⁻¹ *ᵥ (1 : H.edgeSet → ℝ)) b =
        ((lineGraphM2 G)⁻¹ *ᵥ (1 : G.edgeSet → ℝ)) (f.symm b) := by
    intro b
    rw [← hinv]
    simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Pi.one_apply, mul_one]
    exact Equiv.sum_comp f.symm (fun x ↦ (lineGraphM2 G)⁻¹ (f.symm b) x)
  constructor
  · intro h b; rw [hvec]; exact h (f.symm b)
  · intro h a; have := h (f a); rwa [hvec, Equiv.symm_apply_apply] at this

end VarianceDefs

end Papers.arxiv_2411_00292
