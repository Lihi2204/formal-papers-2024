module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v3), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2406_09769.Defs
import Mathlib.Analysis.Complex.Order

/-!
# Density Matrices and Recursive Kronecker Caching

Formalization under standard Lean axioms (without `sorry`) of the density matrix definitions and
recursive Kronecker cache identities from Section `sec:dm` (`def:dm`, `\eqref{eq:dm_cache}`,
`densitymatrix.tex:41-49, 168-186`) of `arXiv:2406.09769v3`:

1. **Density matrices (`def:dm`, `densitymatrix.tex:41-49`)**: `gramDensityMatrix`,
   `matricizeTensorNetwork`, `densityMatrix`, `densityMatrixVertex`, `densityMatrixEdge`,
   symmetry (`*_transpose_eq`), and positive semidefiniteness (`*_posSemidef`).
2. **Recursive Kronecker cache relation (`\eqref{eq:dm_cache}`, `densitymatrix.tex:168-186`)**:
   `piKronecker`, Mathlib `Matrix.kronecker` (`⊗ₖ`) bridges, `densityMatrixVertex_eq_kronecker`,
   and `densityMatrixEdge_eq_kronecker`.
-/

public section

namespace Papers.arxiv_2406_09769

open SimpleGraph TreeTensorNetwork
open scoped ComplexOrder Matrix Kronecker

/-! ### 1. Density Matrices (`def:dm`, `densitymatrix.tex:41-49`) -/

section DensityMatrixDefs

/-- Gram density matrix `M * Mᵀ` of a matricized tensor `M : Matrix ι κ ℝ`. -/
def gramDensityMatrix {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  M * Mᵀ

theorem gramDensityMatrix_def {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    gramDensityMatrix M = M * Mᵀ := by
  simp only [gramDensityMatrix]

@[simp] theorem gramDensityMatrix_apply {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (i j : ι) :
    gramDensityMatrix M i j = ∑ l : κ, M i l * M j l := by
  simp [gramDensityMatrix, Matrix.mul_apply]

/-- Symmetry of `gramDensityMatrix M`: `(M * Mᵀ)ᵀ = M * Mᵀ`. -/
theorem gramDensityMatrix_transpose_eq {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    (gramDensityMatrix M)ᵀ = gramDensityMatrix M := by
  rw [gramDensityMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `gramDensityMatrix M`. -/
theorem gramDensityMatrix_posSemidef {ι κ : Type*} [Finite ι] [Fintype κ]
    (M : Matrix ι κ ℝ) :
    (gramDensityMatrix M).PosSemidef := by
  simpa only [gramDensityMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose M

/-- Congruence `A * L * Aᵀ` preserves positive semidefiniteness over `ℝ`. -/
theorem posSemidef_mul_mul_transpose {ι κ : Type*} [Finite ι] [Fintype κ]
    {L : Matrix κ κ ℝ} (hL : L.PosSemidef) (A : Matrix ι κ ℝ) :
    (A * L * Aᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hL.mul_mul_conjTranspose_same A

section TensorNetworkDensity

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Splices open-edge indices `row` on `Etilde` and traced-edge indices `col` on
`N.graph.uncontractedEdges \ Etilde` into a full uncontracted assignment. -/
def spliceUncontracted (N : TensorNetwork V E ℝ) (Etilde : Finset E)
    (row : (e : Etilde) → Fin (N.modeSize e.1))
    (col : (e : {e : E // e ∈ N.graph.uncontractedEdges \ Etilde}) → Fin (N.modeSize e.1))
    (e : N.graph.uncontractedEdges) : Fin (N.modeSize e.1) :=
  if he : e.1 ∈ Etilde then row ⟨e.1, he⟩
  else col ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, he⟩⟩

/-- Matricization `T_{(Etilde)}` of a tensor network `N` (`def:dm`, `densitymatrix.tex:44`). -/
noncomputable def matricizeTensorNetwork (N : TensorNetwork V E ℝ) (Etilde : Finset E) :
    Matrix ((e : Etilde) → Fin (N.modeSize e.1))
      ((e : {e : E // e ∈ N.graph.uncontractedEdges \ Etilde}) → Fin (N.modeSize e.1)) ℝ :=
  Matrix.of fun row col ↦ N.eval (spliceUncontracted N Etilde row col)

/-- Density matrix `density_matrix_T(v, Etilde) = T_{(Etilde)} T_{(Etilde)}^T` (`def:dm`,
`densitymatrix.tex:45-47`). -/
noncomputable def densityMatrix (N : TensorNetwork V E ℝ) (Etilde : Finset E) :
    Matrix ((e : Etilde) → Fin (N.modeSize e.1)) ((e : Etilde) → Fin (N.modeSize e.1)) ℝ :=
  gramDensityMatrix (matricizeTensorNetwork N Etilde)

theorem densityMatrix_transpose_eq (N : TensorNetwork V E ℝ) (Etilde : Finset E) :
    (densityMatrix N Etilde)ᵀ = densityMatrix N Etilde :=
  gramDensityMatrix_transpose_eq _

theorem densityMatrix_posSemidef (N : TensorNetwork V E ℝ) (Etilde : Finset E) :
    (densityMatrix N Etilde).PosSemidef :=
  gramDensityMatrix_posSemidef _

end TensorNetworkDensity

section TreeTensorDensity

/-- Open physical index type `E_T(v, *)` at vertex `v` (`Fin (n v)` if `v ∈ Vext`, else `Fin 1`). -/
abbrev VertexOpenIdx {V : Type*} [DecidableEq V] (Vext : Finset V) (n : Vext → ℕ)
    (v : V) : Type _ :=
  Fin (if hv : v ∈ Vext then n ⟨v, hv⟩ else 1)

/-- Remaining physical indices at vertices `w ∈ Vext` with `w ≠ v`. -/
abbrev VertexRestIdx {V : Type*} (Vext : Finset V) (n : Vext → ℕ) (v : V) : Type _ :=
  (w : {w : Vext // w.1 ≠ v}) → Fin (n w.1)

/-- Splices the open mode `i_v` at `v` with the remaining external modes `i_rest`. -/
def spliceVertexIdx {V : Type*} [DecidableEq V] (Vext : Finset V) (n : Vext → ℕ) (v : V)
    (i_v : VertexOpenIdx Vext n v) (i_rest : VertexRestIdx Vext n v) (w : Vext) : Fin (n w) :=
  if hw : w.1 = v then
    Fin.cast ((dite_eq_left (hw ▸ w.2)).trans (congrArg n (Subtype.ext hw.symm))) i_v
  else i_rest ⟨w, hw⟩

@[simp] theorem spliceVertexIdx_of_ne {V : Type*} [DecidableEq V] (Vext : Finset V)
    (n : Vext → ℕ) (v : V) (i_v : VertexOpenIdx Vext n v) (i_rest : VertexRestIdx Vext n v)
    (w : Vext) (hw : w.1 ≠ v) :
    spliceVertexIdx Vext n v i_v i_rest w = i_rest ⟨w, hw⟩ := by
  simp [spliceVertexIdx, hw]

/-- Matricization `T_{(E_T(v, *))}` of a tree tensor network around `v`. -/
noncomputable def vertexMatricize {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (v : V) :
    Matrix (VertexOpenIdx Vext n v) (VertexRestIdx Vext n v) ℝ :=
  Matrix.of fun i_v i_rest ↦ G.eval (spliceVertexIdx Vext n v i_v i_rest)

/-- Vertex density matrix `density_matrix_T(v)` (`def:dm`, `densitymatrix.tex:48`). -/
noncomputable def densityMatrixVertex {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (v : V) :
    Matrix (VertexOpenIdx Vext n v) (VertexOpenIdx Vext n v) ℝ :=
  gramDensityMatrix (vertexMatricize G v)

@[simp] theorem densityMatrixVertex_apply {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (v : V)
    (a b : VertexOpenIdx Vext n v) :
    densityMatrixVertex G v a b =
      ∑ i_rest : VertexRestIdx Vext n v,
        G.eval (spliceVertexIdx Vext n v a i_rest) *
          G.eval (spliceVertexIdx Vext n v b i_rest) := by
  simp [densityMatrixVertex, gramDensityMatrix, vertexMatricize, Matrix.mul_apply]

theorem densityMatrixVertex_transpose_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (v : V) :
    (densityMatrixVertex G v)ᵀ = densityMatrixVertex G v :=
  gramDensityMatrix_transpose_eq _

theorem densityMatrixVertex_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (v : V) :
    (densityMatrixVertex G v).PosSemidef :=
  gramDensityMatrix_posSemidef _

/-- Directed-edge density matrix `density_matrix_T(v, z)` (`def:dm`, `densitymatrix.tex:48`). -/
noncomputable def densityMatrixEdge {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ}
    (G : TreeTensor T Vext n r ℝ) (v z : V) (hvz : T.Adj v z) :
    Matrix (Fin (r ⟨s(v, z), hvz⟩)) (Fin (r ⟨s(v, z), hvz⟩)) ℝ :=
  gramDensityMatrix
    (Matrix.of fun (α : Fin (r ⟨s(v, z), hvz⟩))
        (i_sub : (w : sideExt T Vext v z) → Fin (n w.1)) ↦
      G.subtreeEval v z hvz α i_sub)

@[simp] theorem densityMatrixEdge_apply {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ}
    (G : TreeTensor T Vext n r ℝ) (v z : V) (hvz : T.Adj v z)
    (α β : Fin (r ⟨s(v, z), hvz⟩)) :
    densityMatrixEdge G v z hvz α β =
      ∑ i_sub : (w : sideExt T Vext v z) → Fin (n w.1),
        G.subtreeEval v z hvz α i_sub * G.subtreeEval v z hvz β i_sub := by
  simp [densityMatrixEdge, gramDensityMatrix, Matrix.mul_apply]

theorem densityMatrixEdge_transpose_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ}
    (G : TreeTensor T Vext n r ℝ) (v z : V) (hvz : T.Adj v z) :
    (densityMatrixEdge G v z hvz)ᵀ = densityMatrixEdge G v z hvz :=
  gramDensityMatrix_transpose_eq _

theorem densityMatrixEdge_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ}
    (G : TreeTensor T Vext n r ℝ) (v z : V) (hvz : T.Adj v z) :
    (densityMatrixEdge G v z hvz).PosSemidef :=
  gramDensityMatrix_posSemidef _

end TreeTensorDensity

end DensityMatrixDefs

/-! ### 2. Recursive Kronecker Cache Relation (`\eqref{eq:dm_cache}`,
  `densitymatrix.tex:168-186`) -/

section KroneckerCache

/-- Dependent finite-product Kronecker product `⨂_{u ∈ I} A u`. -/
def piKronecker {I : Type*} [Fintype I] {d : I → Type*} {R : Type*} [CommSemiring R]
    (A : (u : I) → Matrix (d u) (d u) R) :
    Matrix ((u : I) → d u) ((u : I) → d u) R :=
  Matrix.of fun α β ↦ ∏ u : I, A u (α u) (β u)

@[simp] theorem piKronecker_apply {I : Type*} [Fintype I] {d : I → Type*} {R : Type*}
    [CommSemiring R] (A : (u : I) → Matrix (d u) (d u) R) (α β : (u : I) → d u) :
    piKronecker A α β = ∏ u : I, A u (α u) (β u) := by
  simp only [piKronecker, Matrix.of_apply]

/-- Equivalence between `piKronecker` on `Fin 2` and Mathlib's binary `Matrix.kronecker` (`⊗ₖ`).
-/
theorem piKronecker_finTwo_eq_kronecker {d : Fin 2 → Type*} {R : Type*} [CommSemiring R]
    (A : (u : Fin 2) → Matrix (d u) (d u) R) :
    piKronecker A = (A 0 ⊗ₖ A 1).submatrix (fun α ↦ (α 0, α 1)) (fun β ↦ (β 0, β 1)) := by
  ext α β
  simp [piKronecker_apply, Fin.prod_univ_two]

/-- Inductive decomposition of `piKronecker` over `Option I` into `A none ⊗ₖ piKronecker ...`. -/
theorem piKronecker_option_eq_kronecker {I : Type*} [Fintype I] {d : Option I → Type*}
    {R : Type*} [CommSemiring R] (A : (u : Option I) → Matrix (d u) (d u) R) :
    piKronecker A =
      (A none ⊗ₖ piKronecker fun i : I ↦ A (some i)).submatrix
        (fun α ↦ (α none, fun i ↦ α (some i))) (fun β ↦ (β none, fun i ↦ β (some i))) := by
  ext α β
  simp [piKronecker_apply, Fintype.prod_option]

section CacheIdentities

/-- Unified core evaluation at vertex `v` taking `VertexOpenIdx Vext n v`. -/
def dmVertexCore {V : Type*} [DecidableEq V] {T : SimpleGraph V} {Vext : Finset V}
    {n : Vext → ℕ} {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (v : V)
    (iw : VertexOpenIdx Vext n v)
    (α : (u : T.neighborSet v) → Fin (r ⟨s(v, u.1), u.2⟩)) : ℝ :=
  if hv : v ∈ Vext then G.extCore ⟨v, hv⟩ (Fin.cast (dite_eq_left hv) iw) α
  else G.intCore ⟨v, hv⟩ α

/-- Local core matricization `M^{(v)}_{E_T(v, *)}` (`densitymatrix.tex:185`). -/
noncomputable def vertexCoreMat {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (v : V) :
    Matrix (VertexOpenIdx Vext n v) ((u : T.neighborSet v) → Fin (r ⟨s(v, u.1), u.2⟩)) ℝ :=
  Matrix.of fun iw α ↦ dmVertexCore G v iw α

@[simp] theorem vertexCoreMat_apply {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (v : V)
    (iw : VertexOpenIdx Vext n v) (α : (u : T.neighborSet v) → Fin (r ⟨s(v, u.1), u.2⟩)) :
    vertexCoreMat G v iw α = dmVertexCore G v iw α := by
  simp only [vertexCoreMat, Matrix.of_apply]

/-- Combines non-`z` neighbor bonds `rowBonds` and the `(v, z)` bond `col` around `v`. -/
def dmCombineBond {V : Type*} [DecidableEq V] {T : SimpleGraph V} {r : T.edgeSet → ℕ}
    (v z : V) (hvz : T.Adj v z)
    (rowBonds : (u : {u : T.neighborSet v // u.1 ≠ z}) → Fin (r ⟨s(v, u.1.1), u.1.2⟩))
    (col : Fin (r ⟨s(v, z), hvz⟩)) (u : T.neighborSet v) : Fin (r ⟨s(v, u.1), u.2⟩) :=
  if hu : u.1 = z then Fin.cast (by subst hu; rfl) col else rowBonds ⟨u, hu⟩

/-- Local core matricization `M^{(v)}_{E_T(v, z)}` (`densitymatrix.tex:185`). -/
noncomputable def edgeCoreMat {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ}
    (G : TreeTensor T Vext n r ℝ) (v z : V) (hvz : T.Adj v z) :
    Matrix (Fin (r ⟨s(v, z), hvz⟩))
      (VertexOpenIdx Vext n v ×
        ((u : {u : T.neighborSet v // u.1 ≠ z}) → Fin (r ⟨s(v, u.1.1), u.1.2⟩))) ℝ :=
  Matrix.of fun α p ↦ dmVertexCore G v p.1 (dmCombineBond v z hvz p.2 α)

@[simp] theorem edgeCoreMat_apply {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ}
    (G : TreeTensor T Vext n r ℝ) (v z : V) (hvz : T.Adj v z)
    (α : Fin (r ⟨s(v, z), hvz⟩))
    (p : VertexOpenIdx Vext n v ×
      ((u : {u : T.neighborSet v // u.1 ≠ z}) → Fin (r ⟨s(v, u.1.1), u.1.2⟩))) :
    edgeCoreMat G v z hvz α p = dmVertexCore G v p.1 (dmCombineBond v z hvz p.2 α) := by
  simp only [edgeCoreMat, Matrix.of_apply]

private lemma dm_isBridge {W : Type*} {G0 : SimpleGraph W} (hG0 : G0.IsTree) {u w : W}
    (huw : G0.Adj u w) : G0.IsBridge s(u, w) :=
  isAcyclic_iff_forall_adj_isBridge.mp hG0.isAcyclic huw

private lemma dm_app_subtype_eq {ι A : Type*} (β : A → Type*) (S : ι → Set A)
    (f : ∀ i, (a : S i) → β a.1) {i j : ι} (hij : i = j) {a : A} (hi : a ∈ S i) (hj : a ∈ S j) :
    f i ⟨a, hi⟩ = f j ⟨a, hj⟩ := by
  subst hij
  rfl

private lemma dm_eval_eq_sum_vertexCore {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (v : V)
    (iw : VertexOpenIdx Vext n v) (i_rest : VertexRestIdx Vext n v) :
    G.eval (spliceVertexIdx Vext n v iw i_rest) =
      ∑ α : (u : T.neighborSet v) →
          Fin (r ⟨s(v, u.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v u.1).mp u.2)⟩),
        dmVertexCore G v iw α *
          ∏ u : T.neighborSet v,
            G.subtreeEval u.1 v ((T.mem_neighborSet v u.1).mp u.2).symm
              (adjEdgeCast r ((T.mem_neighborSet v u.1).mp u.2) (α u))
              (restrictSide (T := T) (Vext := Vext) u.1 v
                (spliceVertexIdx Vext n v iw i_rest)) := by
  by_cases hv : v ∈ Vext
  · rw [G.eval_eq_sum_extCore_prod_subtreeEval hT ⟨v, hv⟩ (spliceVertexIdx Vext n v iw i_rest)]
    refine Finset.sum_congr rfl fun α _ ↦ congrArg (· * _) ?_
    simp only [dmVertexCore, hv, ↓reduceDIte]
    exact congrArg (fun idx ↦ G.extCore ⟨v, hv⟩ idx α) (Fin.ext (by simp [spliceVertexIdx]))
  · rw [G.eval_eq_sum_intCore_prod_subtreeEval hT ⟨v, hv⟩ (spliceVertexIdx Vext n v iw i_rest)]
    exact Finset.sum_congr rfl fun α _ ↦ congrArg (· * _) (by simp [dmVertexCore, hv])

private noncomputable def vertexRestBranchEquiv {V : Type*} [Fintype V] {T : SimpleGraph V}
    {Vext : Finset V} {n : Vext → ℕ} (hT : T.IsTree) (v : V) :
    VertexRestIdx Vext n v ≃
      ((u : T.neighborSet v) → (w : sideExt T Vext u.1 v) → Fin (n w.1)) where
  toFun i_rest u w := i_rest ⟨w.1, fun h ↦
    (dm_isBridge hT ((T.mem_neighborSet v u.1).mp u.2).symm).notMem_edgeSide
      ((congrArg (· ∈ T.edgeSide u.1 v) h).mp w.2)⟩
  invFun f w :=
    let h := existsUnique_neighbor_mem_edgeSide hT w.2
    f h.choose ⟨w.1, h.choose_spec.1⟩
  left_inv _ := funext fun _ ↦ rfl
  right_inv f := funext fun u ↦ funext fun w ↦ by
    have hw_ne : w.1.1 ≠ v := fun h ↦
      (dm_isBridge hT ((T.mem_neighborSet v u.1).mp u.2).symm).notMem_edgeSide
        ((congrArg (· ∈ T.edgeSide u.1 v) h).mp w.2)
    let h := existsUnique_neighbor_mem_edgeSide hT hw_ne
    exact dm_app_subtype_eq (fun a : Vext ↦ Fin (n a))
      (fun x : T.neighborSet v ↦ sideExt T Vext x.1 v)
      f (h.choose_spec.2 u w.2).symm h.choose_spec.1 w.2

private lemma sum_mul_sum_comm_three {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f g : ι → κ → ℝ) :
    (∑ i : ι, (∑ k₁ : κ, f i k₁) * (∑ k₂ : κ, g i k₂)) =
      ∑ k₁ : κ, ∑ k₂ : κ, ∑ i : ι, f i k₁ * g i k₂ := by
  have h1 : ∀ i : ι, (∑ k₁ : κ, f i k₁) * (∑ k₂ : κ, g i k₂) =
      ∑ k₁ : κ, ∑ k₂ : κ, f i k₁ * g i k₂ := fun i ↦
    (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_mul_prod_eq_mul_prod_sum {C : Type*} [Fintype C] [DecidableEq C]
    {I : C → Type*} [∀ c, Fintype (I c)] (a b : ℝ) (f g : (c : C) → I c → ℝ) :
    (∑ ibr : (c : C) → I c, (a * ∏ c, f c (ibr c)) * (b * ∏ c, g c (ibr c))) =
      a * b * ∏ c : C, ∑ i : I c, f c i * g c i := by
  have hfac : ∀ ibr : (c : C) → I c,
      (a * ∏ c, f c (ibr c)) * (b * ∏ c, g c (ibr c)) =
      a * b * ∏ c, (f c (ibr c) * g c (ibr c)) := fun ibr ↦
    (mul_mul_mul_comm _ _ _ _).trans (congrArg (a * b * ·) Finset.prod_mul_distrib.symm)
  rw [Finset.sum_congr rfl fun ibr _ ↦ hfac ibr, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun c i ↦ f c i * g c i)]

/-- **Recursive vertex density matrix identity (`\eqref{eq:dm_cache}`, line 1)**:
`density_matrix_T(v) = M^{(v)}_{E_T(v,*)} (⨂_{u ∈ N(v)} density_matrix_T(u, v))
M^{(v)T}_{E_T(v,*)}`. -/
theorem densityMatrixVertex_eq_kronecker {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree) (v : V) :
    densityMatrixVertex G v =
      vertexCoreMat G v *
        piKronecker (fun u : T.neighborSet v ↦
          castEdgeMat u.2
            (densityMatrixEdge G u.1 v ((T.mem_neighborSet v u.1).mp u.2).symm)) *
        (vertexCoreMat G v)ᵀ := by
  ext a b
  rw [densityMatrixVertex_apply]
  simp_rw [dm_eval_eq_sum_vertexCore G hT v]
  let E_v (α : (u : T.neighborSet v) →
      Fin (r ⟨s(v, u.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v u.1).mp u.2)⟩))
      (u : T.neighborSet v) (i_sub : (w : sideExt T Vext u.1 v) → Fin (n w.1)) : ℝ :=
    G.subtreeEval u.1 v ((T.mem_neighborSet v u.1).mp u.2).symm
      (adjEdgeCast r ((T.mem_neighborSet v u.1).mp u.2) (α u)) i_sub
  refine (sum_mul_sum_comm_three
    (fun i_rest α ↦ dmVertexCore G v a α *
      ∏ u, E_v α u (restrictSide (T := T) (Vext := Vext) u.1 v
        (spliceVertexIdx Vext n v a i_rest)))
    (fun i_rest β ↦ dmVertexCore G v b β *
      ∏ u, E_v β u (restrictSide (T := T) (Vext := Vext) u.1 v
        (spliceVertexIdx Vext n v b i_rest)))).trans ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vertexCoreMat_apply, piKronecker_apply]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hrest : ∀ (c : VertexOpenIdx Vext n v) (i_rest : VertexRestIdx Vext n v)
      (u : T.neighborSet v),
      restrictSide (T := T) (Vext := Vext) u.1 v (spliceVertexIdx Vext n v c i_rest) =
        vertexRestBranchEquiv (Vext := Vext) (n := n) hT v i_rest u := fun c i_rest u ↦
    funext fun w ↦ (restrictSide_apply _ _ _ _).trans
      (spliceVertexIdx_of_ne Vext n v c _ _ fun h ↦
        (dm_isBridge hT ((T.mem_neighborSet v u.1).mp u.2).symm).notMem_edgeSide
          ((congrArg (· ∈ T.edgeSide u.1 v) h).mp w.2))
  have h1 :
      (∑ i_rest : VertexRestIdx Vext n v,
        (dmVertexCore G v a α *
          ∏ u, E_v α u (restrictSide (T := T) (Vext := Vext) u.1 v
            (spliceVertexIdx Vext n v a i_rest))) *
        (dmVertexCore G v b β *
          ∏ u, E_v β u (restrictSide (T := T) (Vext := Vext) u.1 v
            (spliceVertexIdx Vext n v b i_rest)))) =
      ∑ f : (u : T.neighborSet v) → (w : sideExt T Vext u.1 v) → Fin (n w.1),
        (dmVertexCore G v a α * ∏ u, E_v α u (f u)) *
        (dmVertexCore G v b β * ∏ u, E_v β u (f u)) :=
    Fintype.sum_equiv (vertexRestBranchEquiv (Vext := Vext) (n := n) hT v) _ _ fun i_rest ↦ by
      simp only [hrest]
  refine h1.trans ((sum_mul_prod_eq_mul_prod_sum
    (dmVertexCore G v a α) (dmVertexCore G v b β) (E_v α) (E_v β)).trans ?_)
  have hprod :
      (∏ u : T.neighborSet v, ∑ i_sub, E_v α u i_sub * E_v β u i_sub) =
      ∏ u : T.neighborSet v,
        castEdgeMat u.2
          (densityMatrixEdge G u.1 v ((T.mem_neighborSet v u.1).mp u.2).symm)
          (α u) (β u) :=
    Finset.prod_congr rfl fun u _ ↦
      ((castEdgeMat_apply ((T.mem_neighborSet v u.1).mp u.2)
          (densityMatrixEdge G u.1 v ((T.mem_neighborSet v u.1).mp u.2).symm)
          (α u) (β u)).trans
        (densityMatrixEdge_apply G u.1 v ((T.mem_neighborSet v u.1).mp u.2).symm _ _)).symm
  rw [hprod]
  ring

private lemma dm_edgeSide_child_subset_erase {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {u z c : V} (hT : T.IsTree)
    (huc : T.Adj u c) (hc : c ≠ z) :
    T.edgeSide c u ⊆ (T.edgeSide u z).erase u := fun w hw ↦ by
  refine Finset.mem_erase.mpr ⟨fun h ↦ (dm_isBridge hT huc.symm).notMem_edgeSide (h ▸ hw), ?_⟩
  obtain ⟨q⟩ := mem_edgeSide.mp hw
  have hwalk {a b : V} (p : (T.deleteEdges {s(c, u)}).Walk a b) :
      a ∈ T.edgeSide c u → a ∈ T.edgeSide u z → b ∈ T.edgeSide u z := by
    induction p with
    | nil => exact fun _ ha ↦ ha
    | @cons a d b had _ ih =>
      intro ha_cu ha_uz; obtain ⟨had_adj, had_ne⟩ := deleteEdges_adj.mp had
      have hd_cu := (had_adj.mem_edgeSide_iff had_ne).mp ha_cu
      refine ih hd_cu ((had_adj.mem_edgeSide_iff fun heq ↦ ?_).mp ha_uz)
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left u z) with rfl | rfl
      exacts [(dm_isBridge hT huc.symm).notMem_edgeSide ha_cu,
        (dm_isBridge hT huc.symm).notMem_edgeSide hd_cu]
  exact hwalk q (T.self_mem_edgeSide c u)
    ((huc.mem_edgeSide_iff fun h ↦ hc (Sym2.congr_right.mp h)).mp (T.self_mem_edgeSide u z))

private lemma dm_mem_edgeSide_child {V : Type*} [Fintype V] {T : SimpleGraph V}
    {u z c : V} (hT : T.IsTree)
    (huc : T.Adj u c) (hc : c ≠ z) {w : V} (hw : w ∈ T.edgeSide c u) : w ∈ T.edgeSide u z := by
  classical
  exact Finset.mem_of_mem_erase (dm_edgeSide_child_subset_erase hT huc hc hw)

private lemma dm_mem_sideEdges_nbr {V : Type*} [Fintype V] {T : SimpleGraph V}
    {u z : V} (hT : T.IsTree) (huz : T.Adj u z)
    (c : {c : T.neighborSet u // c.1 ≠ z}) :
    (⟨s(u, c.1.1), (T.mem_neighborSet u c.1.1).mp c.1.2⟩ : T.edgeSet) ∈ sideEdges T u z :=
  (edge_mem_sideEdges_iff hT huz _).mpr ⟨fun heq ↦ c.2 (Sym2.congr_right.mp heq), u,
    Sym2.mem_mk_left u c.1.1, T.self_mem_edgeSide u z⟩

private lemma dm_mem_sideEdges_child {V : Type*} [Fintype V] {T : SimpleGraph V}
    {u z c : V} (hT : T.IsTree) (huc : T.Adj u c) (hc : c ≠ z)
    {e : T.edgeSet} (he : e ∈ sideEdges T c u) : e ∈ sideEdges T u z :=
  fun x hx ↦ dm_mem_edgeSide_child hT huc hc (he x hx)

private lemma dm_mem_sideEdges_child_of_not_mem {V : Type*} [Fintype V] {T : SimpleGraph V}
    {u z : V} (hT : T.IsTree) (huz : T.Adj u z)
    (e : sideEdges T u z) (hue : u ∉ e.1.1) :
    ∃! c : {c : T.neighborSet u // c.1 ≠ z}, e.1 ∈ sideEdges T c.1.1 u := by
  obtain ⟨c, hc, huniq⟩ := (mem_sideEdges_iff_existsUnique hT u e.1).mp hue
  refine ⟨⟨c, fun heq ↦ Finset.disjoint_left.mp (dm_isBridge hT huz).disjoint_edgeSide
    (e.2 _ (Sym2.out_fst_mem _)) (by have hm := hc _ (Sym2.out_fst_mem e.1.1); rwa [heq] at hm)⟩,
    hc, fun c' hc' ↦ Subtype.ext (huniq c'.1 hc')⟩

private noncomputable def dmSideExtStarEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (Vext : Finset V) (n : Vext → ℕ)
    {u z : V} (huz : T.Adj u z) :
    ((w : sideExt T Vext u z) → Fin (n w.1)) ≃
      VertexOpenIdx Vext n u ×
        ((c : {c : T.neighborSet u // c.1 ≠ z}) → (w : sideExt T Vext c.1.1 u) → Fin (n w.1)) where
  toFun i_sub := (if hu : u ∈ Vext then
      Fin.cast (dite_eq_left hu).symm (i_sub ⟨⟨u, hu⟩, T.self_mem_edgeSide u z⟩)
    else Fin.cast (dite_eq_right hu).symm 0,
    fun c w ↦ i_sub ⟨w.1, dm_mem_edgeSide_child hT ((T.mem_neighborSet u c.1.1).mp c.1.2) c.2 w.2⟩)
  invFun p w := if hwu : w.1.1 = u then
      Fin.cast ((dite_eq_left (hwu ▸ w.1.2)).trans (congrArg n (Subtype.ext hwu.symm))) p.1
    else let h := existsUnique_neighbor_mem_edgeSide hT hwu
      p.2 ⟨h.choose, fun heq ↦ Finset.disjoint_left.mp (dm_isBridge hT huz).disjoint_edgeSide
        w.2 (by simpa only [heq] using h.choose_spec.1)⟩ ⟨w.1, h.choose_spec.1⟩
  left_inv i_sub := funext fun w ↦ by
    by_cases hwu : w.1.1 = u
    · simp only [hwu, ↓reduceDIte, hwu ▸ w.1.2]
      exact Fin.ext (by
        simpa using congrArg (fun x : sideExt T Vext u z ↦ (i_sub x).1)
          (Subtype.ext (Subtype.ext hwu) : w = ⟨⟨u, hwu ▸ w.1.2⟩, T.self_mem_edgeSide u z⟩).symm)
    · simp only [hwu, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨iu, ibr⟩
    refine Prod.ext (Fin.ext ?_) (funext fun c ↦ funext fun w ↦ ?_)
    · by_cases hu : u ∈ Vext <;> simp only [hu, ↓reduceDIte, Fin.val_cast]
      have := Nat.lt_of_lt_of_eq iu.isLt (dite_eq_right hu)
      omega
    · have hwu : w.1.1 ≠ u := fun h ↦
        (dm_isBridge hT ((T.mem_neighborSet u c.1.1).mp c.1.2).symm).notMem_edgeSide
          ((congrArg (· ∈ T.edgeSide c.1.1 u) h).mp w.2)
      simp only [hwu, ↓reduceDIte]
      let h := existsUnique_neighbor_mem_edgeSide hT hwu
      exact dm_app_subtype_eq (fun a : Vext ↦ Fin (n a))
        (fun x : {c : T.neighborSet u // c.1 ≠ z} ↦ sideExt T Vext x.1.1 u)
        ibr (Subtype.ext (h.choose_spec.2 c.1 w.2).symm) h.choose_spec.1 w.2

private noncomputable def dmSideEdgeBondEquiv {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : T.edgeSet → ℕ)
    {u z : V} (huz : T.Adj u z) :
    ((e : sideEdges T u z) → Fin (r e.1)) ≃
      ((c : {c : T.neighborSet u // c.1 ≠ z}) →
        Fin (r ⟨s(u, c.1.1), (T.mem_neighborSet u c.1.1).mp c.1.2⟩)) ×
        ((c : {c : T.neighborSet u // c.1 ≠ z}) → (e : sideEdges T c.1.1 u) → Fin (r e.1)) where
  toFun α_sub :=
    (fun c ↦ α_sub ⟨⟨s(u, c.1.1), (T.mem_neighborSet u c.1.1).mp c.1.2⟩,
        dm_mem_sideEdges_nbr hT huz c⟩,
     fun c e ↦ α_sub ⟨e.1,
       dm_mem_sideEdges_child hT ((T.mem_neighborSet u c.1.1).mp c.1.2) c.2 e.2⟩)
  invFun p e := by
    classical
    exact if hu : u ∈ e.1.1 then
      have huc : T.Adj u (Sym2.Mem.other hu) := by
        rw [← mem_edgeSet, Sym2.other_spec hu]; exact e.1.2
      have hcz : Sym2.Mem.other hu ≠ z := fun heq ↦ ((edge_mem_sideEdges_iff hT huz e.1).mp e.2).1
        (by rw [← Sym2.other_spec hu]; exact congrArg (s(u, ·)) heq)
      Fin.cast (congrArg r (Subtype.ext (Sym2.other_spec hu)))
        (p.1 ⟨⟨Sym2.Mem.other hu, huc⟩, hcz⟩)
    else let h := dm_mem_sideEdges_child_of_not_mem hT huz e hu; p.2 h.choose ⟨e.1, h.choose_spec.1⟩
  left_inv α_sub := funext fun e ↦ by
    classical
    by_cases hu : u ∈ e.1.1
    · dsimp only; rw [dite_eq_left hu]
      exact Fin.ext (by
        simpa using congrArg (fun y : sideEdges T u z ↦ (α_sub y).1)
          (Subtype.ext (Subtype.ext (Sym2.other_spec hu))))
    · dsimp only; rw [dite_eq_right hu]
  right_inv p := by
    classical
    rcases p with ⟨rb, α_br⟩
    refine Prod.ext (funext fun c ↦ ?_) (funext fun c ↦ funext fun e ↦ ?_)
    · have hu : u ∈ s(u, c.1.1) := Sym2.mem_mk_left u c.1.1
      dsimp only; rw [dite_eq_left hu]
      exact Fin.ext (by
        simpa using congrArg (fun x : {c : T.neighborSet u // c.1 ≠ z} ↦ (rb x).1)
          (Subtype.ext (Subtype.ext (Sym2.congr_right.mp (Sym2.other_spec hu)))))
    · have hu : u ∉ e.1.1 := fun hm ↦
        (dm_isBridge hT ((T.mem_neighborSet u c.1.1).mp c.1.2).symm).notMem_edgeSide (e.2 u hm)
      dsimp only; rw [dite_eq_right hu]
      let h := dm_mem_sideEdges_child_of_not_mem hT huz ⟨e.1,
        dm_mem_sideEdges_child hT ((T.mem_neighborSet u c.1.1).mp c.1.2) c.2 e.2⟩ hu
      exact dm_app_subtype_eq (fun a : T.edgeSet ↦ Fin (r a))
        (fun x : {c : T.neighborSet u // c.1 ≠ z} ↦ sideEdges T x.1.1 u)
        α_br (h.choose_spec.2 c e.2).symm h.choose_spec.1 e.2

private noncomputable def dmSidePredBranchEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (P : V → Prop) {u z : V} (huz : T.Adj u z) :
    {w : {x : V // P x} // w.1 ∈ T.edgeSide u z} ≃
      {_a : Unit // P u} ⊕
        (Σ c : {c : T.neighborSet u // c.1 ≠ z},
          {w : {x : V // P x} // w.1 ∈ T.edgeSide c.1.1 u}) where
  toFun w := if hwu : w.1.1 = u then .inl ⟨(), hwu ▸ w.1.2⟩ else
    let h := existsUnique_neighbor_mem_edgeSide hT hwu
    .inr ⟨⟨h.choose, fun heq ↦ Finset.disjoint_left.mp (dm_isBridge hT huz).disjoint_edgeSide
      w.2 (by simpa only [heq] using h.choose_spec.1)⟩, ⟨w.1, h.choose_spec.1⟩⟩
  invFun
    | .inl a => ⟨⟨u, a.2⟩, T.self_mem_edgeSide u z⟩
    | .inr ⟨c, w⟩ =>
        ⟨w.1, dm_mem_edgeSide_child hT ((T.mem_neighborSet u c.1.1).mp c.1.2) c.2 w.2⟩
  left_inv | ⟨⟨val, _⟩, _⟩ => by by_cases hwu : val = u <;> simp [hwu]
  right_inv p := by
    rcases p with ⟨_, _⟩ | ⟨⟨c, hcz⟩, ⟨w, hw⟩⟩
    · dsimp only; rw [dite_eq_left rfl]
    · have hwu : w.1 ≠ u := fun h ↦
        (dm_isBridge hT ((T.mem_neighborSet u c.1).mp c.2).symm).notMem_edgeSide (h ▸ hw)
      dsimp only; rw [dite_eq_right hwu, Sum.inr.injEq]
      let h := existsUnique_neighbor_mem_edgeSide hT hwu
      have hc1 : h.choose = c := (h.choose_spec.2 c hw).symm
      subst hc1; rfl

private noncomputable abbrev dmSideExtBranchEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (Vext : Finset V) {u z : V} (huz : T.Adj u z) :
    sideExt T Vext u z ≃
      {_a : Unit // u ∈ Vext} ⊕
        (Σ c : {c : T.neighborSet u // c.1 ≠ z}, sideExt T Vext c.1.1 u) :=
  dmSidePredBranchEquiv hT (· ∈ Vext) huz

private lemma dmSideExtBranchEquiv_symm_inl {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (Vext : Finset V) {u z : V} (huz : T.Adj u z)
    (a : {_a : Unit // u ∈ Vext}) :
    (dmSideExtBranchEquiv hT Vext huz).symm (.inl a) = ⟨⟨u, a.2⟩, T.self_mem_edgeSide u z⟩ :=
  rfl

private noncomputable abbrev dmSideIntBranchEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (Vext : Finset V) {u z : V} (huz : T.Adj u z) :
    sideInt T Vext u z ≃
      {_a : Unit // u ∉ Vext} ⊕
        (Σ c : {c : T.neighborSet u // c.1 ≠ z}, sideInt T Vext c.1.1 u) :=
  dmSidePredBranchEquiv hT (· ∉ Vext) huz

private lemma dmSideIntBranchEquiv_symm_inl {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (Vext : Finset V) {u z : V} (huz : T.Adj u z)
    (a : {_a : Unit // u ∉ Vext}) :
    (dmSideIntBranchEquiv hT Vext huz).symm (.inl a) = ⟨⟨u, a.2⟩, T.self_mem_edgeSide u z⟩ :=
  rfl

private lemma dm_subtreeEval_eq_sum_edgeCore {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree)
    (v z : V) (hvz : T.Adj v z) (α : Fin (r ⟨s(v, z), hvz⟩))
    (iu : VertexOpenIdx Vext n v)
    (ibr : (c : {c : T.neighborSet v // c.1 ≠ z}) → (w : sideExt T Vext c.1.1 v) → Fin (n w.1)) :
    G.subtreeEval v z hvz α ((dmSideExtStarEquiv hT Vext n hvz).symm (iu, ibr)) =
      ∑ rowBonds : (c : {c : T.neighborSet v // c.1 ≠ z}) →
          Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩),
        dmVertexCore G v iu (dmCombineBond v z hvz rowBonds α) *
          ∏ c : {c : T.neighborSet v // c.1 ≠ z},
            G.subtreeEval c.1.1 v ((T.mem_neighborSet v c.1.1).mp c.1.2).symm
              (adjEdgeCast r ((T.mem_neighborSet v c.1.1).mp c.1.2) (rowBonds c))
              (ibr c) := by
  rw [TreeTensor.subtreeEval_def, ← (dmSideEdgeBondEquiv hT r hvz).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rowBonds _ ↦ ?_
  simp_rw [TreeTensor.subtreeEval_def, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α_br _ ↦ ?_
  let α_sub := (dmSideEdgeBondEquiv hT r hvz).symm (rowBonds, α_br)
  have hspec := (dmSideEdgeBondEquiv hT r hvz).apply_symm_apply (rowBonds, α_br)
  have hrb : ∀ c : {c : T.neighborSet v // c.1 ≠ z},
      α_sub ⟨⟨s(v, c.1.1), (T.mem_neighborSet v c.1.1).mp c.1.2⟩,
        dm_mem_sideEdges_nbr hT hvz c⟩ = rowBonds c :=
    fun c ↦ congrFun (congrArg Prod.fst hspec) c
  have hbr : ∀ (c : {c : T.neighborSet v // c.1 ≠ z}) (e : sideEdges T c.1.1 v),
      α_sub ⟨e.1, dm_mem_sideEdges_child hT ((T.mem_neighborSet v c.1.1).mp c.1.2) c.2 e.2⟩ =
        α_br c e :=
    fun c e ↦ congrFun (congrFun (congrArg Prod.snd hspec) c) e
  have hbond_v : ∀ hv_mem : v ∈ T.edgeSide v z,
      restrictSubtreeBond hvz α α_sub hv_mem = dmCombineBond v z hvz rowBonds α := by
    intro hv_mem; funext u
    by_cases huz : u.1 = z
    · rw [restrictSubtreeBond_of_eq hvz α α_sub hv_mem u (by subst huz; rfl)]
      simp [dmCombineBond, huz]
    · have hne_uvz : s(v, u.1) ≠ s(v, z) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact huz h2
        · exact u.2.ne h2.symm
      rw [restrictSubtreeBond_of_ne hvz α α_sub hv_mem u hne_uvz]
      simp only [dmCombineBond, huz, ↓reduceDIte]
      exact hrb ⟨u, huz⟩
  have hbond_c : ∀ (c : {c : T.neighborSet v // c.1 ≠ z}) (w : V) (hw : w ∈ T.edgeSide c.1.1 v)
      (hw_vz : w ∈ T.edgeSide v z),
      restrictSubtreeBond hvz α α_sub hw_vz =
      restrictSubtreeBond ((T.mem_neighborSet v c.1.1).mp c.1.2).symm
        (adjEdgeCast r ((T.mem_neighborSet v c.1.1).mp c.1.2) (rowBonds c)) (α_br c) hw := by
    intro c w hw hw_vz; funext u
    have hne_vz : s(w, u.1) ≠ s(v, z) := fun h ↦ by
      have hvc : T.Adj v c.1.1 := (T.mem_neighborSet v c.1.1).mp c.1.2
      rcases Sym2.eq_iff.mp h with ⟨hwv, _⟩ | ⟨hwz, _⟩
      · exact (dm_isBridge hT hvc.symm).notMem_edgeSide (hwv ▸ hw)
      · exact (dm_isBridge hT hvz).notMem_edgeSide (hwz ▸ hw_vz)
    rw [restrictSubtreeBond_of_ne hvz α α_sub hw_vz u hne_vz]
    by_cases hcv : s(w, u.1) = s(c.1.1, v)
    · rw [restrictSubtreeBond_of_eq _ _ _ hw u hcv]
      have he : (⟨⟨s(w, u.1), u.2⟩, mem_sideEdges_of_adj_ne hw_vz u.2 hne_vz⟩ :
          sideEdges T v z) =
          ⟨⟨s(v, c.1.1), (T.mem_neighborSet v c.1.1).mp c.1.2⟩,
            dm_mem_sideEdges_nbr hT hvz c⟩ :=
        Subtype.ext (Subtype.ext (hcv.trans Sym2.eq_swap))
      have hval := congrArg (fun x : sideEdges T v z ↦ (α_sub x).1) he
      rw [hrb c] at hval; exact Fin.ext hval
    · rw [restrictSubtreeBond_of_ne _ _ _ hw u hcv]
      exact hbr c ⟨⟨s(w, u.1), u.2⟩, mem_sideEdges_of_adj_ne hw u.2 hcv⟩
  have hext_eq :
      (∏ w : sideExt T Vext v z,
        G.extCore w.1 (((dmSideExtStarEquiv hT Vext n hvz).symm (iu, ibr)) w)
          (restrictSubtreeBond hvz α α_sub w.2)) =
      (if hv : v ∈ Vext then
        G.extCore ⟨v, hv⟩ (Fin.cast (dite_eq_left hv) iu) (dmCombineBond v z hvz rowBonds α)
      else 1) *
      ∏ c : {c : T.neighborSet v // c.1 ≠ z},
        ∏ w : sideExt T Vext c.1.1 v,
          G.extCore w.1 (ibr c w)
            (restrictSubtreeBond ((T.mem_neighborSet v c.1.1).mp c.1.2).symm
              (adjEdgeCast r ((T.mem_neighborSet v c.1.1).mp c.1.2) (rowBonds c))
              (α_br c) w.2) := by
    let g_ext : sideExt T Vext v z → ℝ := fun w ↦
      G.extCore w.1 (((dmSideExtStarEquiv hT Vext n hvz).symm (iu, ibr)) w)
        (restrictSubtreeBond hvz α α_sub w.2)
    have hprod_eq :
        (∏ w : sideExt T Vext v z, g_ext w) =
          (∏ x : {_a : Unit // v ∈ Vext},
            g_ext ((dmSideExtBranchEquiv hT Vext hvz).symm (.inl x))) *
          ∏ c : {c : T.neighborSet v // c.1 ≠ z},
            ∏ w : sideExt T Vext c.1.1 v,
              g_ext ((dmSideExtBranchEquiv hT Vext hvz).symm (.inr ⟨c, w⟩)) := by
      rw [← (dmSideExtBranchEquiv hT Vext hvz).symm.prod_comp, Fintype.prod_sum_type,
        Fintype.prod_sigma]
    refine hprod_eq.trans (congrArg₂ (· * ·) ?_ ?_)
    · by_cases hv : v ∈ Vext
      · have huniv : (Finset.univ : Finset {_a : Unit // v ∈ Vext}) = {⟨(), hv⟩} := by
          ext ⟨⟨⟩, _⟩; simp
        simp only [hv, ↓reduceDIte, huniv, Finset.prod_singleton, dmSideExtBranchEquiv_symm_inl,
          g_ext]
        congr 1
        · simp [dmSideExtStarEquiv, hv]
        · exact hbond_v _
      · have hemp : IsEmpty {_a : Unit // v ∈ Vext} := ⟨fun a ↦ hv a.2⟩
        simp [hv]
    · refine Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
      have hi : ((dmSideExtStarEquiv hT Vext n hvz).symm (iu, ibr))
          ⟨w.1, dm_mem_edgeSide_child hT ((T.mem_neighborSet v c.1.1).mp c.1.2) c.2 w.2⟩ =
          ibr c w :=
        congrFun (congrFun (congrArg Prod.snd
          ((dmSideExtStarEquiv hT Vext n hvz).apply_symm_apply (iu, ibr))) c) w
      change G.extCore w.1 (((dmSideExtStarEquiv hT Vext n hvz).symm (iu, ibr))
        ⟨w.1, dm_mem_edgeSide_child hT ((T.mem_neighborSet v c.1.1).mp c.1.2) c.2 w.2⟩) _ = _
      rw [hi]
      exact congrArg (G.extCore w.1 (ibr c w)) (hbond_c c w.1 _ _)
  have hint_eq :
      (∏ w : sideInt T Vext v z,
        G.intCore w.1 (restrictSubtreeBond hvz α α_sub w.2)) =
      (if hv : v ∈ Vext then 1 else
        G.intCore ⟨v, hv⟩ (dmCombineBond v z hvz rowBonds α)) *
      ∏ c : {c : T.neighborSet v // c.1 ≠ z},
        ∏ w : sideInt T Vext c.1.1 v,
          G.intCore w.1
            (restrictSubtreeBond ((T.mem_neighborSet v c.1.1).mp c.1.2).symm
              (adjEdgeCast r ((T.mem_neighborSet v c.1.1).mp c.1.2) (rowBonds c))
              (α_br c) w.2) := by
    let g_int : sideInt T Vext v z → ℝ := fun w ↦
      G.intCore w.1 (restrictSubtreeBond hvz α α_sub w.2)
    have hprod_eq :
        (∏ w : sideInt T Vext v z, g_int w) =
          (∏ x : {_a : Unit // v ∉ Vext},
            g_int ((dmSideIntBranchEquiv hT Vext hvz).symm (.inl x))) *
          ∏ c : {c : T.neighborSet v // c.1 ≠ z},
            ∏ w : sideInt T Vext c.1.1 v,
              g_int ((dmSideIntBranchEquiv hT Vext hvz).symm (.inr ⟨c, w⟩)) := by
      rw [← (dmSideIntBranchEquiv hT Vext hvz).symm.prod_comp, Fintype.prod_sum_type,
        Fintype.prod_sigma]
    refine hprod_eq.trans (congrArg₂ (· * ·) ?_ ?_)
    · by_cases hv : v ∈ Vext
      · have hemp : IsEmpty {_a : Unit // v ∉ Vext} := ⟨fun a ↦ a.2 hv⟩
        simp [hv]
      · have huniv : (Finset.univ : Finset {_a : Unit // v ∉ Vext}) = {⟨(), hv⟩} := by
          ext ⟨⟨⟩, _⟩; simp
        simp only [hv, ↓reduceDIte, huniv, Finset.prod_singleton, dmSideIntBranchEquiv_symm_inl,
          g_int]
        exact congrArg (G.intCore ⟨v, hv⟩) (hbond_v _)
    · refine Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
      exact congrArg (G.intCore w.1) (hbond_c c w.1 _ _)
  rw [hext_eq, hint_eq, mul_mul_mul_comm]
  congr 1
  · by_cases hv : v ∈ Vext <;> simp [dmVertexCore, hv]
  · exact Finset.prod_mul_distrib.symm

private lemma sum_prod_kronecker_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : ι → κ → ℝ) (b : ι → κ → ℝ) (w : κ → κ → ℝ) :
    (∑ p₂ : ι × κ,
      (∑ p₁ : ι × κ,
        a p₁.1 p₁.2 * ((if p₁.1 = p₂.1 then (1 : ℝ) else 0) * w p₁.2 p₂.2)) * b p₂.1 p₂.2) =
      ∑ i₁ : ι, ∑ k₂ : κ, ∑ k₁ : κ, a i₁ k₁ * b i₁ k₂ * w k₁ k₂ := by
  simp only [Fintype.sum_prod_type]
  have hswap_i₂ : ∀ i₂ : ι,
      (∑ k₂ : κ, (∑ i₁ : ι, ∑ k₁ : κ,
        a i₁ k₁ * ((if i₁ = i₂ then (1 : ℝ) else 0) * w k₁ k₂)) * b i₂ k₂) =
      ∑ i₁ : ι, ∑ k₂ : κ, ∑ k₁ : κ,
        a i₁ k₁ * ((if i₁ = i₂ then (1 : ℝ) else 0) * w k₁ k₂) * b i₂ k₂ := fun i₂ ↦ by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun i₂ _ ↦ hswap_i₂ i₂]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_eq_single (s := Finset.univ) i₁ (fun i₂ _ hne ↦ by simp [hne]) (by simp)]
  simp only [↓reduceIte, one_mul]; ring

private lemma sum_prod_sum_mul_prod {ι₁ C : Type*} [Fintype ι₁] [Fintype C] [DecidableEq C]
    {I : C → Type*} [∀ c, Fintype (I c)] {κ : Type*} [Fintype κ]
    (A B : ι₁ → κ → ℝ) (E : κ → (c : C) → I c → ℝ) :
    (∑ i₁ : ι₁, ∑ ibr : (c : C) → I c,
      (∑ k₁ : κ, A i₁ k₁ * ∏ c, E k₁ c (ibr c)) *
      (∑ k₂ : κ, B i₁ k₂ * ∏ c, E k₂ c (ibr c))) =
    ∑ i₁ : ι₁, ∑ k₂ : κ, ∑ k₁ : κ,
      A i₁ k₁ * B i₁ k₂ * ∏ c : C, ∑ i : I c, E k₁ c i * E k₂ c i := by
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  have h1 : ∀ ibr : (c : C) → I c,
      (∑ k₁ : κ, A i₁ k₁ * ∏ c, E k₁ c (ibr c)) *
      (∑ k₂ : κ, B i₁ k₂ * ∏ c, E k₂ c (ibr c)) =
      ∑ k₁ : κ, ∑ k₂ : κ,
        (A i₁ k₁ * ∏ c, E k₁ c (ibr c)) * (B i₁ k₂ * ∏ c, E k₂ c (ibr c)) := fun ibr ↦
    (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
  rw [Finset.sum_congr rfl fun ibr _ ↦ h1 ibr, Finset.sum_comm,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦
    sum_mul_prod_eq_mul_prod_sum (A i₁ k₁) (B i₁ k₂) (E k₁) (E k₂)

private lemma dm_edge_expand {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree)
    (v z : V) (hvz : T.Adj v z) (α β : Fin (r ⟨s(v, z), hvz⟩)) :
    densityMatrixEdge G v z hvz α β =
      ∑ iu₁ : VertexOpenIdx Vext n v,
        ∑ rb₂ : (c : {c : T.neighborSet v // c.1 ≠ z}) →
          Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩),
        ∑ rb₁ : (c : {c : T.neighborSet v // c.1 ≠ z}) →
          Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩),
          dmVertexCore G v iu₁ (dmCombineBond v z hvz rb₁ α) *
            dmVertexCore G v iu₁ (dmCombineBond v z hvz rb₂ β) *
            ∏ u : {u : T.neighborSet v // u.1 ≠ z},
              castEdgeMat u.1.2
                (densityMatrixEdge G u.1.1 v ((T.mem_neighborSet v u.1.1).mp u.1.2).symm)
                (rb₁ u) (rb₂ u) ∧
    (edgeCoreMat G v z hvz *
      ((1 : Matrix (VertexOpenIdx Vext n v) (VertexOpenIdx Vext n v) ℝ) ⊗ₖ
        piKronecker fun u : {u : T.neighborSet v // u.1 ≠ z} ↦
          castEdgeMat u.1.2
            (densityMatrixEdge G u.1.1 v ((T.mem_neighborSet v u.1.1).mp u.1.2).symm)) *
      (edgeCoreMat G v z hvz)ᵀ) α β =
      ∑ iu₁ : VertexOpenIdx Vext n v,
        ∑ rb₂ : (c : {c : T.neighborSet v // c.1 ≠ z}) →
          Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩),
        ∑ rb₁ : (c : {c : T.neighborSet v // c.1 ≠ z}) →
          Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩),
          dmVertexCore G v iu₁ (dmCombineBond v z hvz rb₁ α) *
            dmVertexCore G v iu₁ (dmCombineBond v z hvz rb₂ β) *
            ∏ u : {u : T.neighborSet v // u.1 ≠ z},
              castEdgeMat u.1.2
                (densityMatrixEdge G u.1.1 v ((T.mem_neighborSet v u.1.1).mp u.1.2).symm)
                (rb₁ u) (rb₂ u) := by
  let E_sub (rb : (c : {c : T.neighborSet v // c.1 ≠ z}) →
        Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩))
      (c : {c : T.neighborSet v // c.1 ≠ z})
      (i_sub : (w : sideExt T Vext c.1.1 v) → Fin (n w.1)) : ℝ :=
    G.subtreeEval c.1.1 v ((T.mem_neighborSet v c.1.1).mp c.1.2).symm
      (adjEdgeCast r ((T.mem_neighborSet v c.1.1).mp c.1.2) (rb c)) i_sub
  let A_α (iu : VertexOpenIdx Vext n v)
      (rb : (c : {c : T.neighborSet v // c.1 ≠ z}) →
        Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩)) : ℝ :=
    dmVertexCore G v iu (dmCombineBond v z hvz rb α)
  let B_β (iu : VertexOpenIdx Vext n v)
      (rb : (c : {c : T.neighborSet v // c.1 ≠ z}) →
        Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩)) : ℝ :=
    dmVertexCore G v iu (dmCombineBond v z hvz rb β)
  let W_edge (rb₁ rb₂ : (c : {c : T.neighborSet v // c.1 ≠ z}) →
        Fin (r ⟨s(v, c.1.1), T.mem_edgeSet.mpr ((T.mem_neighborSet v c.1.1).mp c.1.2)⟩)) : ℝ :=
    ∏ u : {u : T.neighborSet v // u.1 ≠ z},
      castEdgeMat u.1.2
        (densityMatrixEdge G u.1.1 v ((T.mem_neighborSet v u.1.1).mp u.1.2).symm)
        (rb₁ u) (rb₂ u)
  refine ⟨?_, ?_⟩
  · have hstep1 : densityMatrixEdge G v z hvz α β =
        ∑ iu : VertexOpenIdx Vext n v,
          ∑ ibr : (c : {c : T.neighborSet v // c.1 ≠ z}) →
              (w : sideExt T Vext c.1.1 v) → Fin (n w.1),
            (∑ rb₁, A_α iu rb₁ * ∏ c, E_sub rb₁ c (ibr c)) *
              (∑ rb₂, B_β iu rb₂ * ∏ c, E_sub rb₂ c (ibr c)) := by
      rw [densityMatrixEdge_apply, ← (dmSideExtStarEquiv hT Vext n hvz).symm.sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun iu _ ↦ Finset.sum_congr rfl fun ibr _ ↦ ?_
      rw [dm_subtreeEval_eq_sum_edgeCore, dm_subtreeEval_eq_sum_edgeCore]
    refine hstep1.trans ((sum_prod_sum_mul_prod A_α B_β E_sub).trans ?_)
    refine Finset.sum_congr rfl fun iu₁ _ ↦ Finset.sum_congr rfl fun rb₂ _ ↦
      Finset.sum_congr rfl fun rb₁ _ ↦ congrArg (A_α iu₁ rb₁ * B_β iu₁ rb₂ * ·) <|
      Finset.prod_congr rfl fun u _ ↦
        ((castEdgeMat_apply ((T.mem_neighborSet v u.1.1).mp u.1.2)
            (densityMatrixEdge G u.1.1 v ((T.mem_neighborSet v u.1.1).mp u.1.2).symm)
            (rb₁ u) (rb₂ u)).trans
          (densityMatrixEdge_apply G u.1.1 v ((T.mem_neighborSet v u.1.1).mp u.1.2).symm _ _)).symm
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeCoreMat_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, piKronecker_apply]
    exact sum_prod_kronecker_one A_α B_β W_edge

/-- **Recursive directed-edge density matrix identity (`\eqref{eq:dm_cache}`, line 2)**:
`density_matrix_T(v, z) = M^{(v)}_{E_T(v,z)} (I ⊗ ⨂_{u ∈ N(v)\{z}} density_matrix_T(u, v))
M^{(v)T}_{E_T(v,z)}`. -/
theorem densityMatrixEdge_eq_kronecker {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} (G : TreeTensor T Vext n r ℝ) (hT : T.IsTree)
    (v z : V) (hvz : T.Adj v z) :
    densityMatrixEdge G v z hvz =
      edgeCoreMat G v z hvz *
        ((1 : Matrix (VertexOpenIdx Vext n v) (VertexOpenIdx Vext n v) ℝ) ⊗ₖ
          piKronecker fun u : {u : T.neighborSet v // u.1 ≠ z} ↦
            castEdgeMat u.1.2
              (densityMatrixEdge G u.1.1 v ((T.mem_neighborSet v u.1.1).mp u.1.2).symm)) *
        (edgeCoreMat G v z hvz)ᵀ := by
  ext α β
  exact (dm_edge_expand G hT v z hvz α β).1.trans (dm_edge_expand G hT v z hvz α β).2.symm

end CacheIdentities

end KroneckerCache

end Papers.arxiv_2406_09769
