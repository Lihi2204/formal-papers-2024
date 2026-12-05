module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costy Kodsi, Dimosthenis Pasadakis,
   "Nonlinear PageRank Problem for Local Graph Partitioning", arXiv:2409.01834,
   https://arxiv.org/abs/2409.01834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01834.GraphConductance
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Representations, Incidence/Laplacian Rank, and Moore–Penrose Identities

This module formalizes Sections 2.3, 2.4, and 2.5 (`sec:prelim`) of Kodsi and Pasadakis,
*Nonlinear PageRank Problem for Local Graph Partitioning* (`arXiv:2409.01834`):

1. **Graph matrices and Hadamard operations**:
   `adjacencyMatrix` (`A`), `degreeMatrix` (`D`), `transitionMatrix` (`P = D⁻¹ A`),
   `IsEdgeOrientation`, `orientedIncMatrix` (`B`), `edgeWeightMatrix` (`C`), `onesVec` (`q`),
   `onesMatrix` (`Q`), `hadamardMul` (`⊙`), `hadamardPow`, `hadamardRpow`, and `vecSubsetSum`
   (`x[S]`), together with `L = D - A = Bᵀ C B`.
2. **Rank of incidence and Laplacian matrices**:
   - `rank_orientedIncMatrix_of_connected`: `rank B = n - 1` for a simple
     connected graph with `n` vertices.
   - `rank_weightedLaplacian_of_connected`: `rank L = n - 1` for a
     simple, connected, weighted graph with `n` vertices.
3. **Moore–Penrose pseudoinverse identities**:
   - `pinv_eq_inv_conjTranspose_mul_self_mul`: `Y.pinv = (Yᴴ * Y)⁻¹ * Yᴴ` when `Y` has full
     column rank (`rank Y = n`).
   - `pinv_pinv_mul_self`: `(Y.pinv * Y).pinv = Y.pinv * Y` for any
     rectangular matrix `Y`.

## Main declarations

- `Papers.arxiv_2409_01834.adjacencyMatrix`, `Papers.arxiv_2409_01834.degreeMatrix`,
  `Papers.arxiv_2409_01834.transitionMatrix`, `Papers.arxiv_2409_01834.orientedIncMatrix`,
  `Papers.arxiv_2409_01834.edgeWeightMatrix`
- `Papers.arxiv_2409_01834.onesVec`, `Papers.arxiv_2409_01834.onesMatrix`,
  `Papers.arxiv_2409_01834.hadamardMul`, `Papers.arxiv_2409_01834.hadamardPow`,
  `Papers.arxiv_2409_01834.hadamardRpow`, `Papers.arxiv_2409_01834.vecSubsetSum`
- `Papers.arxiv_2409_01834.rank_orientedIncMatrix_of_connected`,
  `Papers.arxiv_2409_01834.rank_weightedLaplacian_of_connected`,
  `Papers.arxiv_2409_01834.pinv_pinv_mul_self`

## Source correspondence

- `prelim.tex`:
  - `\label{prop:rnkB}`: `rank_orientedIncMatrix_of_connected`.
  - `\label{prop:lapsing}`: `rank_weightedLaplacian_of_connected`.
  - `\label{prop:mpi}`: `pinv_pinv_mul_self`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2409_01834

section MatrixRepresentations

variable {V : Type*}

/-- Weighted adjacency matrix `A` with entries `a_{ij} = w(v_i, v_j)`. -/
def adjacencyMatrix (N : ElectricalNetwork.ResistorNetwork V) : Matrix V V ℝ :=
  Matrix.of N.conductance

/-- Definitional unfolding of `adjacencyMatrix`. -/
theorem adjacencyMatrix_def (N : ElectricalNetwork.ResistorNetwork V) :
    adjacencyMatrix N = Matrix.of N.conductance := rfl

/-- Entrywise evaluation of `adjacencyMatrix`. -/
@[simp, grind =]
theorem adjacencyMatrix_apply (N : ElectricalNetwork.ResistorNetwork V) (u v : V) :
    adjacencyMatrix N u v = N.conductance u v := rfl

/-- `adjacencyMatrix N` is symmetric. -/
theorem isSymm_adjacencyMatrix (N : ElectricalNetwork.ResistorNetwork V) :
    (adjacencyMatrix N).IsSymm := by
  ext u v
  exact N.conductance_symm v u

/-- Weighted degree matrix `D = diag(d(v_1), ..., d(v_n))`. -/
def degreeMatrix (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V] :
    Matrix V V ℝ :=
  Matrix.diagonal (weightedDegree N)

/-- Definitional unfolding of `degreeMatrix`. -/
theorem degreeMatrix_def (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V] :
    degreeMatrix N = Matrix.diagonal (weightedDegree N) := rfl

/-- `L = D - A`: the weighted Laplacian matrix equals `degreeMatrix N - adjacencyMatrix N`. -/
theorem laplacianMatrix_eq_degreeMatrix_sub_adjacencyMatrix
    (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V] :
    N.laplacianMatrix = degreeMatrix N - adjacencyMatrix N := by
  ext u v
  rw [N.laplacianMatrix_apply, Matrix.sub_apply, degreeMatrix_def, adjacencyMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.diagonal_apply_eq, N.conductance_self, sub_zero, weightedDegree_def]
    refine Finset.sum_congr rfl fun k _ ↦ N.conductance_symm u k
  · simp [huv]

/-- Random-walk transition probability matrix `P = D⁻¹ A`. -/
noncomputable def transitionMatrix (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    [DecidableEq V] : Matrix V V ℝ :=
  (degreeMatrix N)⁻¹ * adjacencyMatrix N

/-- Definitional unfolding of `transitionMatrix`. -/
theorem transitionMatrix_def (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    [DecidableEq V] :
    transitionMatrix N = (degreeMatrix N)⁻¹ * adjacencyMatrix N := rfl

/-- An edge orientation assigns an ordered pair `(o(e), t(e))` of endpoints to every edge `e` of
`G`. -/
def IsEdgeOrientation (G : SimpleGraph V) (orient : G.edgeSet → V × V) : Prop :=
  ∀ e : G.edgeSet, s((orient e).1, (orient e).2) = e.1

/-- Definitional unfolding of `IsEdgeOrientation`. -/
theorem isEdgeOrientation_def (G : SimpleGraph V) (orient : G.edgeSet → V × V) :
    IsEdgeOrientation G orient = ∀ e : G.edgeSet, s((orient e).1, (orient e).2) = e.1 := rfl

/-- Every simple graph admits an edge orientation. -/
theorem exists_isEdgeOrientation (G : SimpleGraph V) :
    ∃ orient : G.edgeSet → V × V, IsEdgeOrientation G orient :=
  ⟨fun e ↦ e.1.out, fun e ↦ Quot.out_eq e.1⟩

/-- Endpoints of an oriented edge in a simple graph are adjacent and therefore distinct. -/
theorem IsEdgeOrientation.adj {G : SimpleGraph V} {orient : G.edgeSet → V × V}
    (horient : IsEdgeOrientation G orient) (e : G.edgeSet) :
    G.Adj (orient e).1 (orient e).2 := by
  have he : s((orient e).1, (orient e).2) ∈ G.edgeSet := (horient e).symm ▸ e.2
  exact G.mem_edgeSet.mp he

/-- Origin and terminus of an oriented edge in a simple graph are distinct. -/
theorem IsEdgeOrientation.ne {G : SimpleGraph V} {orient : G.edgeSet → V × V}
    (horient : IsEdgeOrientation G orient) (e : G.edgeSet) :
    (orient e).1 ≠ (orient e).2 :=
  (horient.adj e).ne

/-- Oriented `m × n` incidence matrix `B` of `G` with respect to an edge orientation `orient`:
`B e v = 1` if `v = t(e)`, `-1` if `v = o(e)`, and `0` otherwise. -/
def orientedIncMatrix (G : SimpleGraph V) [DecidableEq V] (orient : G.edgeSet → V × V) :
    Matrix G.edgeSet V ℝ :=
  Matrix.of fun e v ↦ if v = (orient e).2 then 1 else if v = (orient e).1 then -1 else 0

/-- Definitional unfolding of `orientedIncMatrix`. -/
theorem orientedIncMatrix_def (G : SimpleGraph V) [DecidableEq V] (orient : G.edgeSet → V × V) :
    orientedIncMatrix G orient =
      Matrix.of fun e v ↦ if v = (orient e).2 then 1 else if v = (orient e).1 then -1 else 0 := rfl

/-- Entrywise evaluation of `orientedIncMatrix`. -/
@[simp, grind =]
theorem orientedIncMatrix_apply (G : SimpleGraph V) [DecidableEq V] (orient : G.edgeSet → V × V)
    (e : G.edgeSet) (v : V) :
    orientedIncMatrix G orient e v =
      if v = (orient e).2 then 1 else if v = (orient e).1 then -1 else 0 := rfl

/-- Action of `B` on a vertex vector `x`: `(B *ᵥ x) e = x(t(e)) - x(o(e))`. -/
theorem orientedIncMatrix_mulVec_apply [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {orient : G.edgeSet → V × V} (horient : IsEdgeOrientation G orient) (x : V → ℝ)
    (e : G.edgeSet) :
    (orientedIncMatrix G orient *ᵥ x) e = x (orient e).2 - x (orient e).1 := by
  have hne : (orient e).1 ≠ (orient e).2 := horient.ne e
  simp only [Matrix.mulVec, dotProduct, orientedIncMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (orient e).2),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (orient e).1⟩),
    Finset.sum_eq_zero]
  · simp [hne, sub_eq_add_neg]
  · intro w hw
    rcases Finset.mem_erase.mp hw with ⟨hw1, hw'⟩
    simp [hw1, (Finset.mem_erase.mp hw').1]

/-- All-ones vector `q : ι → ℝ`. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ (1 : ℝ) := rfl

/-- Entrywise evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply {ι : Type*} (i : ι) : onesVec ι i = 1 := rfl

/-- All-ones square matrix `Q : Matrix ι ι ℝ`. -/
def onesMatrix (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `onesMatrix`. -/
theorem onesMatrix_def (ι : Type*) : onesMatrix ι = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

/-- Entrywise evaluation of `onesMatrix`. -/
@[simp, grind =]
theorem onesMatrix_apply {ι : Type*} (i j : ι) : onesMatrix ι i j = 1 := rfl

/-- `onesMatrix V` equals `ElectricalNetwork.allOnesMatrix V`. -/
theorem onesMatrix_eq_allOnesMatrix (V : Type*) :
    onesMatrix V = ElectricalNetwork.allOnesMatrix V := rfl

/-- Hadamard (entrywise) product `u ⊙ v` of vectors. -/
def hadamardMul {ι : Type*} (u v : ι → ℝ) : ι → ℝ := fun i ↦ u i * v i

/-- Definitional unfolding of `hadamardMul`. -/
theorem hadamardMul_def {ι : Type*} (u v : ι → ℝ) :
    hadamardMul u v = fun i ↦ u i * v i := rfl

/-- Entrywise evaluation of `hadamardMul`. -/
@[simp, grind =]
theorem hadamardMul_apply {ι : Type*} (u v : ι → ℝ) (i : ι) :
    hadamardMul u v i = u i * v i := rfl

/-- Hadamard natural-number power `u ^∘ k`. -/
def hadamardPow {ι : Type*} (u : ι → ℝ) (k : ℕ) : ι → ℝ := fun i ↦ u i ^ k

/-- Definitional unfolding of `hadamardPow`. -/
theorem hadamardPow_def {ι : Type*} (u : ι → ℝ) (k : ℕ) :
    hadamardPow u k = fun i ↦ u i ^ k := rfl

/-- Entrywise evaluation of `hadamardPow`. -/
@[simp, grind =]
theorem hadamardPow_apply {ι : Type*} (u : ι → ℝ) (k : ℕ) (i : ι) :
    hadamardPow u k i = u i ^ k := rfl

/-- Hadamard real power `u ^∘ p`. -/
noncomputable def hadamardRpow {ι : Type*} (u : ι → ℝ) (p : ℝ) : ι → ℝ := fun i ↦ u i ^ p

/-- Definitional unfolding of `hadamardRpow`. -/
theorem hadamardRpow_def {ι : Type*} (u : ι → ℝ) (p : ℝ) :
    hadamardRpow u p = fun i ↦ u i ^ p := rfl

/-- Entrywise evaluation of `hadamardRpow`. -/
@[simp, grind =]
theorem hadamardRpow_apply {ι : Type*} (u : ι → ℝ) (p : ℝ) (i : ι) :
    hadamardRpow u p i = u i ^ p := rfl

/-- Subset coordinate sum `x[S] = ∑_{v ∈ S} x(v)`. -/
def vecSubsetSum (x : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, x v

/-- Definitional unfolding of `vecSubsetSum`. -/
theorem vecSubsetSum_def (x : V → ℝ) (S : Finset V) :
    vecSubsetSum x S = ∑ v ∈ S, x v := rfl

/-- The all-ones vector `q` lies in the kernel of `B` (`B q = 0`). -/
@[simp]
theorem orientedIncMatrix_mulVec_onesVec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {orient : G.edgeSet → V × V} (horient : IsEdgeOrientation G orient) :
    orientedIncMatrix G orient *ᵥ onesVec V = 0 := by
  ext e
  rw [orientedIncMatrix_mulVec_apply horient]
  simp [onesVec_apply]

/-- On a connected simple graph, `B *ᵥ x = 0` if and only if `x` is constant. -/
theorem orientedIncMatrix_mulVec_eq_zero_iff_const [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {orient : G.edgeSet → V × V}
    (horient : IsEdgeOrientation G orient) (x : V → ℝ) :
    orientedIncMatrix G orient *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨x v₀, funext fun v ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected v₀ v
    suffices hwalk : ∀ {a b : V} (p : G.Walk a b), x b = x a from hwalk w
    intro a b p
    induction p with
    | nil => rfl
    | @cons u w z hadj rest ih =>
      let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
      have h0 : x (orient e).2 - x (orient e).1 = 0 := by
        simpa [orientedIncMatrix_mulVec_apply horient x e] using congrFun hx e
      have he_eq : s((orient e).1, (orient e).2) = s(u, w) := horient e
      have hsub : x w = x u := by
        rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h2, ← h1]; linarith
        · rw [← h1, ← h2]; linarith
      exact ih.trans hsub
  · rintro ⟨c, rfl⟩
    ext e
    rw [orientedIncMatrix_mulVec_apply horient]
    simp

/-- Diagonal `m × m` edge-weight matrix `C = diag(w(e_1), ..., w(e_m))`. -/
def edgeWeightMatrix (N : ElectricalNetwork.ResistorNetwork V) [DecidableEq V] :
    Matrix N.supportGraph.edgeSet N.supportGraph.edgeSet ℝ :=
  Matrix.diagonal (fun e ↦ N.conductanceSym2 e.1)

/-- Definitional unfolding of `edgeWeightMatrix`. -/
theorem edgeWeightMatrix_def (N : ElectricalNetwork.ResistorNetwork V) [DecidableEq V] :
    edgeWeightMatrix N = Matrix.diagonal (fun e ↦ N.conductanceSym2 e.1) := rfl

/-- Factorization `L = Bᵀ * C * B` of the weighted graph Laplacian. -/
theorem orientedIncMatrix_transpose_mul_edgeWeightMatrix_mul
    (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] {orient : N.supportGraph.edgeSet → V × V}
    (horient : IsEdgeOrientation N.supportGraph orient) :
    (orientedIncMatrix N.supportGraph orient)ᵀ * edgeWeightMatrix N *
      orientedIncMatrix N.supportGraph orient = N.laplacianMatrix := by
  ext u v
  rw [Matrix.mul_apply, N.laplacianMatrix_apply]
  have hrow : ∀ e : N.supportGraph.edgeSet,
      ((orientedIncMatrix N.supportGraph orient)ᵀ * edgeWeightMatrix N) u e *
        orientedIncMatrix N.supportGraph orient e v =
        N.conductanceSym2 e.1 *
          (orientedIncMatrix N.supportGraph orient e u *
            orientedIncMatrix N.supportGraph orient e v) := fun e ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single e]
    · simp only [Matrix.transpose_apply, edgeWeightMatrix_def, Matrix.diagonal_apply_eq]
      ring
    · intro e' _ hne
      simp [edgeWeightMatrix_def, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ e))
  simp_rw [hrow]
  rcases eq_or_ne u v with rfl | huv
  · simp only [↓reduceIte]
    have hdiag : ∀ e : N.supportGraph.edgeSet,
        N.conductanceSym2 e.1 *
          (orientedIncMatrix N.supportGraph orient e u *
            orientedIncMatrix N.supportGraph orient e u) =
          if u ∈ e.1 then N.conductanceSym2 e.1 else 0 := fun e ↦ by
      have hmem : u ∈ e.1 ↔ u = (orient e).1 ∨ u = (orient e).2 := by
        rw [← horient e, Sym2.mem_iff]
      by_cases hu2 : u = (orient e).2
      · split_ifs with h1
        · simp [orientedIncMatrix_apply, hu2]
        · exact False.elim (h1 (hmem.mpr (Or.inr hu2)))
      · by_cases hu1 : u = (orient e).1
        · split_ifs with h1
          · simp [orientedIncMatrix_apply, hu1, horient.ne e]
          · exact False.elim (h1 (hmem.mpr (Or.inl hu1)))
        · split_ifs with h1
          · exact False.elim ((hmem.mp h1).elim hu1 hu2)
          · simp [orientedIncMatrix_apply, hu2, hu1]
    simp_rw [hdiag, ← Finset.sum_filter]
    rw [← Finset.sum_subset (Finset.subset_univ (N.supportGraph.neighborFinset u))]
    · refine Finset.sum_bij (s := Finset.univ.filter (fun e : N.supportGraph.edgeSet ↦ u ∈ e.1))
        (t := N.supportGraph.neighborFinset u)
        (fun e _ ↦ if (orient e).1 = u then (orient e).2 else (orient e).1)
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun w hw ↦ ?_) (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hadj : N.supportGraph.Adj (orient e).1 (orient e).2 := horient.adj e
        rcases Sym2.mem_iff.mp (horient e ▸ he) with h1 | h2
        · simp only [h1.symm, ↓reduceIte]
          rw [SimpleGraph.mem_neighborFinset]
          exact h1 ▸ hadj
        · have hne : (orient e).1 ≠ u := fun h ↦ horient.ne e (h.trans h2)
          simp only [hne, ↓reduceIte]
          rw [SimpleGraph.mem_neighborFinset]
          exact h2 ▸ hadj.symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have hmem₁ : u = (orient e₁).1 ∨ u = (orient e₁).2 :=
          Sym2.mem_iff.mp (horient e₁ ▸ he₁)
        have hmem₂ : u = (orient e₂).1 ∨ u = (orient e₂).2 :=
          Sym2.mem_iff.mp (horient e₂ ▸ he₂)
        have hne₁ : (orient e₁).1 ≠ (orient e₁).2 := horient.ne e₁
        have hne₂ : (orient e₂).1 ≠ (orient e₂).2 := horient.ne e₂
        apply Subtype.ext
        rw [← horient e₁, ← horient e₂]
        rcases hmem₁ with h1 | h1 <;> rcases hmem₂ with h2 | h2
        · have h1' : (orient e₁).1 = u := h1.symm
          have h2' : (orient e₂).1 = u := h2.symm
          simp only [h1', h2', ↓reduceIte] at heq
          rw [h1', h2', heq]
        · have h1' : (orient e₁).1 = u := h1.symm
          have h2' : (orient e₂).1 ≠ u := fun h ↦ hne₂ (h.trans h2)
          simp only [h1', h2', ↓reduceIte] at heq
          rw [h1', ← h2, heq, Sym2.eq_swap]
        · have h1' : (orient e₁).1 ≠ u := fun h ↦ hne₁ (h.trans h1)
          have h2' : (orient e₂).1 = u := h2.symm
          simp only [h1', h2', ↓reduceIte] at heq
          rw [← h1, h2', heq, Sym2.eq_swap]
        · have h1' : (orient e₁).1 ≠ u := fun h ↦ hne₁ (h.trans h1)
          have h2' : (orient e₂).1 ≠ u := fun h ↦ hne₂ (h.trans h2)
          simp only [h1', h2', ↓reduceIte] at heq
          rw [← h1, ← h2, heq]
      · have hadj : N.supportGraph.Adj u w := by
          rwa [SimpleGraph.mem_neighborFinset] at hw
        let e : N.supportGraph.edgeSet := ⟨s(u, w), N.supportGraph.mem_edgeSet.mpr hadj⟩
        have he_eq : s((orient e).1, (orient e).2) = s(u, w) := horient e
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Sym2.mem_mk_left u w⟩, ?_⟩
        rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · simp [h1, hadj.ne.symm]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases Sym2.mem_iff.mp (horient e ▸ he) with h1 | h2
        · simp only [h1.symm, ↓reduceIte]
          rw [← horient e, ← h1]
          rfl
        · have hne : (orient e).1 ≠ u := fun h ↦ horient.ne e (h.trans h2)
          simp only [hne, ↓reduceIte]
          rw [← horient e, ← h2, Sym2.eq_swap]
          rfl
    · intro k _ hk
      rw [SimpleGraph.mem_neighborFinset] at hk
      exact le_antisymm (not_lt.mp hk) (N.conductance_nonneg u k)
  · simp only [huv, ↓reduceIte]
    by_cases hadj : N.supportGraph.Adj u v
    · let e₀ : N.supportGraph.edgeSet := ⟨s(u, v), N.supportGraph.mem_edgeSet.mpr hadj⟩
      have he₀_eq : s((orient e₀).1, (orient e₀).2) = s(u, v) := horient e₀
      rw [Finset.sum_eq_single e₀]
      · have hprod : orientedIncMatrix N.supportGraph orient e₀ u *
            orientedIncMatrix N.supportGraph orient e₀ v = -1 := by
          rcases Sym2.eq_iff.mp he₀_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [orientedIncMatrix_apply, h1, h2, huv]
          · simp [orientedIncMatrix_apply, h1, h2, huv.symm]
        rw [hprod, mul_neg_one]
        rfl
      · intro e _ hne
        have hor : orientedIncMatrix N.supportGraph orient e u = 0 ∨
            orientedIncMatrix N.supportGraph orient e v = 0 := by
          by_contra hnot
          push Not at hnot
          have hu : u = (orient e).2 ∨ u = (orient e).1 := by
            by_contra hu'
            push Not at hu'
            exact hnot.1 (by simp [orientedIncMatrix_apply, hu'.1, hu'.2])
          have hv : v = (orient e).2 ∨ v = (orient e).1 := by
            by_contra hv'
            push Not at hv'
            exact hnot.2 (by simp [orientedIncMatrix_apply, hv'.1, hv'.2])
          apply hne
          apply Subtype.ext
          rw [← horient e]
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact False.elim (huv rfl)
          · exact Sym2.eq_swap
          · rfl
          · exact False.elim (huv rfl)
        rcases hor with h0 | h0
        · rw [h0, zero_mul, mul_zero]
        · rw [h0, mul_zero, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ e₀))
    · have h0 : N.conductance u v = 0 := le_antisymm (not_lt.mp hadj) (N.conductance_nonneg u v)
      rw [h0, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hu : u = (orient e).2 ∨ u = (orient e).1
      · have hv : ¬ (v = (orient e).2 ∨ v = (orient e).1) := by
          rintro (rfl | rfl)
          · rcases hu with rfl | rfl
            · exact huv rfl
            · exact hadj (horient.adj e)
          · rcases hu with rfl | rfl
            · exact hadj (horient.adj e).symm
            · exact huv rfl
        push Not at hv
        simp [orientedIncMatrix_apply, hv.1, hv.2]
      · push Not at hu
        simp [orientedIncMatrix_apply, hu.1, hu.2]

/-- **Proposition 2.1 (`prop:rnkB`)**: For a simple and connected graph `G` with `n` vertices and
arbitrary edge orientation `orient`, the oriented incidence matrix `B` satisfies
`rank B = n - 1`. -/
theorem rank_orientedIncMatrix_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {orient : G.edgeSet → V × V}
    (horient : IsEdgeOrientation G orient) :
    (orientedIncMatrix G orient).rank = Fintype.card V - 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  let B := orientedIncMatrix G orient
  have hker : LinearMap.ker B.mulVecLin = Submodule.span ℝ ({onesVec V} : Set (V → ℝ)) := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, orientedIncMatrix_mulVec_eq_zero_iff_const
      hconn horient, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, funext fun v ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, funext fun v ↦ ?_⟩⟩
    · simpa [onesVec_apply] using (congrFun hc v).symm
    · simpa [onesVec_apply] using (congrFun hc v).symm
  have hne : onesVec V ≠ (0 : V → ℝ) := by
    intro h
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact one_ne_zero (congrFun h v₀)
  have hfin_ker : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hne]
  have hrn := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hfin_ker, ← Matrix.rank] at hrn
  dsimp only [B] at hrn
  omega

/-- **Proposition 2.2 (`prop:lapsing`)**: For a simple, connected, weighted graph `N` with `n`
vertices, the weighted Laplacian matrix `L` satisfies `rank L = n - 1` (proved via `ker L = ker B`
and Proposition 2.1). -/
theorem rank_weightedLaplacian_of_connected (N : ElectricalNetwork.ResistorNetwork V)
    [Fintype V] [DecidableEq V] (hconn : N.Connected) :
    N.laplacianMatrix.rank = Fintype.card V - 1 := by
  classical
  obtain ⟨orient, horient⟩ := exists_isEdgeOrientation N.supportGraph
  let B := orientedIncMatrix N.supportGraph orient
  let C := edgeWeightMatrix N
  have hL : Bᵀ * C * B = N.laplacianMatrix :=
    orientedIncMatrix_transpose_mul_edgeWeightMatrix_mul N horient
  have hker : LinearMap.ker N.laplacianMatrix.mulVecLin = LinearMap.ker B.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hquad : (B *ᵥ x) ⬝ᵥ (C *ᵥ (B *ᵥ x)) = 0 := by
        have h0 : x ⬝ᵥ (N.laplacianMatrix *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
        rw [← hL, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
        rwa [← Matrix.mulVec_mulVec] at h0
      have hsum : ∑ e : N.supportGraph.edgeSet, N.conductanceSym2 e.1 * ((B *ᵥ x) e) ^ 2 = 0 := by
        rw [dotProduct] at hquad
        refine (Finset.sum_congr rfl fun e _ ↦ ?_).symm.trans hquad
        simp only [C, edgeWeightMatrix_def, Matrix.mulVec_diagonal]
        ring
      have hterm : ∀ e : N.supportGraph.edgeSet,
          N.conductanceSym2 e.1 * ((B *ᵥ x) e) ^ 2 = 0 := by
        intro e
        exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
          mul_nonneg (N.conductanceSym2_nonneg e'.1) (sq_nonneg _)).mp hsum e (Finset.mem_univ e)
      ext e
      have hw_pos : 0 < N.conductanceSym2 e.1 := by
        rcases e with ⟨ee, hee⟩
        induction ee using Sym2.ind with
        | _ u v =>
          simpa [ElectricalNetwork.ResistorNetwork.conductanceSym2_mk] using
            (N.supportGraph.mem_edgeSet.mp hee)
      have hsq : ((B *ᵥ x) e) ^ 2 = 0 :=
        (mul_eq_zero.mp (hterm e)).resolve_left hw_pos.ne'
      exact sq_eq_zero_iff.mp hsq
    · rw [← hL, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hx, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hrnL := N.laplacianMatrix.mulVecLin.finrank_range_add_finrank_ker
  have hrnB := B.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, Module.finrank_pi, ← Matrix.rank] at hrnL
  rw [Module.finrank_pi, ← Matrix.rank] at hrnB
  have hrank : N.laplacianMatrix.rank = B.rank := by omega
  rw [hrank]
  exact rank_orientedIncMatrix_of_connected hconn horient

/-- Explicit Moore–Penrose formula `Y⁺ = (Yᵀ Y)⁻¹ Yᵀ` for a real matrix `Y` of full column rank. -/
theorem pinv_eq_inv_transpose_mul_self_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Y : Matrix m n ℝ) (hrank : Y.rank = Fintype.card n) :
    Y.pinv = (Yᵀ * Y)⁻¹ * Yᵀ := by
  have hinj : Function.Injective Y.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective Y).mp hrank
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective hinj

/-- **Proposition 2.3 (`prop:mpi`)**: For any matrix `Y : Matrix m n 𝕜` over a star-ordered field
`𝕜`, `(Y⁺ Y)⁺ = Y⁺ Y`. -/
theorem pinv_pinv_mul_self {𝕜 m n : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] [Fintype m] [Fintype n] (Y : Matrix m n 𝕜) :
    (Y.pinv * Y).pinv = Y.pinv * Y := by
  let Z : Matrix n n 𝕜 := Y.pinv * Y
  have hZZ : Z * Z = Z := by
    calc Z * Z = (Y.pinv * Y * Y.pinv) * Y := by simp only [Z, Matrix.mul_assoc]
      _ = Y.pinv * Y := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hZH : Z.IsHermitian := Matrix.isHermitian_pinv_mul Y
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hZZ, hZZ]
  · rw [hZZ, hZZ]
  · rw [hZZ]; exact hZH
  · rw [hZZ]; exact hZH

end MatrixRepresentations

end Papers.arxiv_2409_01834
