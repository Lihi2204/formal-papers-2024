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

public import PaperLib.Combinatorics.SignedGraph.BiasMatroid
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2409_15227.LatticeGaleZonotope

import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Binet Matrices and the Signed Tocyclotope

Formalization of the Binet-matrix and signed-tocyclotope constructions of Subsection 6.1
(*Binet matrices and the tocyclotope*, lines 1101–1154) of Eleon Bach, Matthias Beck, and Sophie
Rehberg, *Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v2`) under standard Lean axioms:

- **Basis and non-basis submatrices**: `basisIncidenceMatrix`, `nonBasisIncidenceMatrix`,
  `edgeSplitEquiv`, `incidenceMatrix_submatrix_edgeSplitEquiv`, `IsInvertibleBasisSubmatrix`,
  `signedMatroid_eq_vectorMatroid_real`, `isInvertibleBasisSubmatrix_iff_isBase`, and
  `isInvertibleBasisSubmatrix_of_isBase`.
- **Binet matrices and integrality**: `binetMatrix`, `basisIncidenceMatrix_mul_binetMatrix`,
  `binetMatrix_unique`, `binetMatrix_eq_submatrix_inv_mul`,
  `submatrix_inv_mul_incidenceMatrix_edgeSplitEquiv`, `IsIntegralBinet`,
  `isIntegralBinet_iff_forall_exists_mulVec`, `intBinetMatrix`, and
  `basisIncidenceMatrix_mul_intBinetMatrix`.
- **Signed dual matrix and signed tocyclotope**: `signedDualBlockMatrix`, `signedDualMatrix`,
  `signedTocyclotope`, and `signedTocyclotope_eq_zonotope_signedDualMatrix`.

## Formalization Notes

None.
-/

public section

open Matrix Set Function
open scoped Graph Matrix BigOperators

namespace Papers.arxiv_2409_15227

open SignedGraph

private lemma map_mul_intCast {R : Type*} [Ring R] {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℤ) (B : Matrix β γ ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

/-! ### 1. Binet matrices and the signed tocyclotope -/

section BinetMatrices

/-- Submatrix $\mathbf{T} \in \mathbb{Z}^{V \times T}$ of the incidence matrix of a signed
bidirected graph $\Gamma$ formed by the columns in $T \subseteq E$. -/
def basisIncidenceMatrix {V E : Type*} [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) (T : Set E) : Matrix V T ℤ :=
  (Γ.incidenceMatrix τ).submatrix id Subtype.val

/-- Definitional characterization of `basisIncidenceMatrix`. -/
theorem basisIncidenceMatrix_def {V E : Type*} [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) (T : Set E) :
    basisIncidenceMatrix Γ τ T = (Γ.incidenceMatrix τ).submatrix id Subtype.val := by
  rfl

/-- Entrywise evaluation of `basisIncidenceMatrix`. -/
@[simp]
theorem basisIncidenceMatrix_apply {V E : Type*} [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) (T : Set E) (v : V) (t : T) :
    basisIncidenceMatrix Γ τ T v t = Γ.incidenceMatrix τ v t.1 := by
  rfl

/-- Submatrix $\mathbf{R} \in \mathbb{Z}^{V \times (E \setminus T)}$ of the incidence matrix of
$\Gamma$ formed by the non-basis columns in $T^c \subseteq E$. -/
def nonBasisIncidenceMatrix {V E : Type*} [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) (T : Set E) : Matrix V (Tᶜ : Set E) ℤ :=
  (Γ.incidenceMatrix τ).submatrix id Subtype.val

/-- Definitional characterization of `nonBasisIncidenceMatrix`. -/
theorem nonBasisIncidenceMatrix_def {V E : Type*} [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) (T : Set E) :
    nonBasisIncidenceMatrix Γ τ T = (Γ.incidenceMatrix τ).submatrix id Subtype.val := by
  rfl

/-- Entrywise evaluation of `nonBasisIncidenceMatrix`. -/
@[simp]
theorem nonBasisIncidenceMatrix_apply {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) (v : V) (r : (Tᶜ : Set E)) :
    nonBasisIncidenceMatrix Γ τ T v r = Γ.incidenceMatrix τ v r.1 := by
  rfl

/-- Canonical bijection $(E \setminus T) \oplus T \simeq E$ splitting edges into non-basis and
basis subsets. -/
def edgeSplitEquiv {E : Type*} (T : Set E) [DecidablePred (· ∈ T)] :
    (Tᶜ : Set E) ⊕ T ≃ E where
  toFun
    | .inl r => r.1
    | .inr t => t.1
  invFun e := if h : e ∈ T then .inr ⟨e, h⟩ else .inl ⟨e, h⟩
  left_inv
    | .inl ⟨e, he⟩ => by simp [show e ∉ T from he]
    | .inr ⟨e, he⟩ => by simp [he]
  right_inv e := by by_cases h : e ∈ T <;> simp [h]

/-- Evaluation of `edgeSplitEquiv` on a non-basis edge `.inl r`. -/
@[simp]
theorem edgeSplitEquiv_inl {E : Type*} (T : Set E) [DecidablePred (· ∈ T)] (r : (Tᶜ : Set E)) :
    edgeSplitEquiv T (.inl r) = r.1 := by
  rfl

/-- Evaluation of `edgeSplitEquiv` on a basis edge `.inr t`. -/
@[simp]
theorem edgeSplitEquiv_inr {E : Type*} (T : Set E) [DecidablePred (· ∈ T)] (t : T) :
    edgeSplitEquiv T (.inr t) = t.1 := by
  rfl

/-- Evaluation of `(edgeSplitEquiv T).symm` on an edge in `T`. -/
theorem edgeSplitEquiv_symm_of_mem {E : Type*} (T : Set E) [DecidablePred (· ∈ T)]
    {e : E} (he : e ∈ T) :
    (edgeSplitEquiv T).symm e = .inr ⟨e, he⟩ := by
  apply (edgeSplitEquiv T).injective
  simp

/-- Evaluation of `(edgeSplitEquiv T).symm` on an edge outside `T`. -/
theorem edgeSplitEquiv_symm_of_notMem {E : Type*} (T : Set E) [DecidablePred (· ∈ T)]
    {e : E} (he : e ∉ T) :
    (edgeSplitEquiv T).symm e = .inl ⟨e, he⟩ := by
  apply (edgeSplitEquiv T).injective
  simp

/-- Any two `DecidablePred` instances produce the exact same `edgeSplitEquiv`. -/
private lemma edgeSplitEquiv_congr {E : Type*} (T : Set E)
    (d₁ d₂ : DecidablePred (· ∈ T)) :
    @edgeSplitEquiv E T d₁ = @edgeSplitEquiv E T d₂ := by
  ext (r | t) <;> rfl

/-- Column block decomposition $[\mathbf{R} \mid \mathbf{T}]$ of `Γ.incidenceMatrix τ` along
`edgeSplitEquiv T`. -/
theorem incidenceMatrix_submatrix_edgeSplitEquiv {V E : Type*} [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) [DecidablePred (· ∈ T)] :
    (Γ.incidenceMatrix τ).submatrix id (edgeSplitEquiv T) =
      Matrix.fromCols (nonBasisIncidenceMatrix Γ τ T) (basisIncidenceMatrix Γ τ T) := by
  ext v (r | t) <;> simp

/-- Predicate asserting that the basis submatrix $\mathbf{T} \in \mathbb{Z}^{V \times T}$ is
square ($|T| = |V|$) and invertible over $\mathbb{R}$ (its columns are $\mathbb{R}$-linearly
independent). -/
def IsInvertibleBasisSubmatrix {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype T := Fintype.ofFinite T
  Fintype.card T = Fintype.card V ∧
    LinearIndependent ℝ ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col

/-- Definitional characterization of `IsInvertibleBasisSubmatrix` under `Fintype` instances. -/
theorem isInvertibleBasisSubmatrix_def {V E : Type*} [Fintype V] [DecidableEq V] [Finite E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) [Fintype T] :
    IsInvertibleBasisSubmatrix Γ τ T =
      (Fintype.card T = Fintype.card V ∧
        LinearIndependent ℝ ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col) := by
  unfold IsInvertibleBasisSubmatrix
  have hV : Fintype.ofFinite V = ‹Fintype V› := Subsingleton.elim _ _
  have hT : Fintype.ofFinite T = ‹Fintype T› := Subsingleton.elim _ _
  dsimp only
  rw [hV, hT]

/-- Characterization of `IsInvertibleBasisSubmatrix`. -/
@[simp]
theorem isInvertibleBasisSubmatrix_iff {V E : Type*} [Fintype V] [DecidableEq V] [Finite E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) [Fintype T] :
    IsInvertibleBasisSubmatrix Γ τ T ↔
      Fintype.card T = Fintype.card V ∧
        LinearIndependent ℝ ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col := by
  rw [isInvertibleBasisSubmatrix_def]

/-- Under `IsInvertibleBasisSubmatrix Γ τ T`, `Fintype.card T = Fintype.card V`. -/
theorem IsInvertibleBasisSubmatrix.card_eq {V E : Type*} [Fintype V] [DecidableEq V] [Finite E]
    {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E} [Fintype T]
    (h : IsInvertibleBasisSubmatrix Γ τ T) : Fintype.card T = Fintype.card V :=
  ((isInvertibleBasisSubmatrix_iff Γ τ T).mp h).1

/-- Under `IsInvertibleBasisSubmatrix Γ τ T`, the columns of `basisIncidenceMatrix Γ τ T` are
linearly independent over $\mathbb{R}$. -/
theorem IsInvertibleBasisSubmatrix.linearIndependent_col {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (h : IsInvertibleBasisSubmatrix Γ τ T) :
    LinearIndependent ℝ ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col :=
  h.2

/-- Under `IsInvertibleBasisSubmatrix Γ τ T`, `|Tᶜ| = |E| - |V|`. -/
theorem IsInvertibleBasisSubmatrix.card_compl_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E} [Fintype (Tᶜ : Set E)]
    (h : IsInvertibleBasisSubmatrix Γ τ T) :
    Fintype.card (Tᶜ : Set E) = Fintype.card E - Fintype.card V := by
  classical
  have hc : Fintype.card (Tᶜ : Set E) = @Fintype.card (Tᶜ : Set E) (Subtype.fintype _) :=
    Subsingleton.elim ‹Fintype (Tᶜ : Set E)› (Subtype.fintype _) ▸ rfl
  rw [hc, Fintype.card_compl_set, h.card_eq]

/-- Rank characterization of `IsInvertibleBasisSubmatrix`. -/
theorem isInvertibleBasisSubmatrix_iff_rank_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Finite E] (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) [Fintype T] :
    IsInvertibleBasisSubmatrix Γ τ T ↔
      Fintype.card T = Fintype.card V ∧
        ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V := by
  rw [isInvertibleBasisSubmatrix_iff]
  refine and_congr_right fun hcard ↦ ?_
  rw [Matrix.rank_eq_finrank_span_cols, ← Set.finrank,
    linearIndependent_iff_card_eq_finrank_span, hcard]
  exact ⟨Eq.symm, Eq.symm⟩

/-- Under `IsInvertibleBasisSubmatrix Γ τ T`, the full incidence matrix `Γ.incidenceMatrix τ` has
real rank `Fintype.card V`. -/
theorem IsInvertibleBasisSubmatrix.incidenceMatrix_rank_eq {V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (h : IsInvertibleBasisSubmatrix Γ τ T) :
    ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V := by
  let _ : Fintype T := Fintype.ofFinite T
  have hT := ((isInvertibleBasisSubmatrix_iff_rank_eq Γ τ T).mp h).2
  refine le_antisymm (Matrix.rank_le_card_height _) ?_
  rw [← hT]
  have hsub : (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) =
      ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).submatrix id Subtype.val := by
    ext v t; simp
  rw [hsub]
  exact Matrix.rank_submatrix_le _ id Subtype.val

/-- Injectivity of real `mulVec` for `basisIncidenceMatrix` under `IsInvertibleBasisSubmatrix`. -/
theorem IsInvertibleBasisSubmatrix.mulVec_injective {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E} [Fintype T]
    (h : IsInvertibleBasisSubmatrix Γ τ T) :
    Function.Injective (((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).mulVec) := by
  intro x y hxy
  have hsub : ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hsum : ∑ t : T, (x t - y t) •
      ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).col t = 0 := by
    ext v
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hsub v
  ext t
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.linearIndependent_col _ hsum t)

/-- For any bijection `e : T ≃ V`, the reindexed square submatrix of `basisIncidenceMatrix Γ τ T`
has invertible determinant over $\mathbb{R}$. -/
theorem IsInvertibleBasisSubmatrix.isUnit_det_submatrix_left {V E : Type*} [Finite V]
    [DecidableEq V] [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    {T : Set E} [Fintype T] (h : IsInvertibleBasisSubmatrix Γ τ T) (e : T ≃ V) :
    IsUnit ((((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id).det) := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hv_ne (h.mulVec_injective ?_)
  rw [Matrix.mulVec_zero]
  ext x
  simpa [Matrix.mulVec, dotProduct] using congrFun hv0 (e.symm x)

/-- For any bijection `e : V ≃ T`, the column-reindexed square submatrix of
`basisIncidenceMatrix Γ τ T` has invertible determinant over $\mathbb{R}$. -/
theorem IsInvertibleBasisSubmatrix.isUnit_det_submatrix_right {V E : Type*} [Fintype V]
    [DecidableEq V] [Finite E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    {T : Set E} (h : IsInvertibleBasisSubmatrix Γ τ T) (e : V ≃ T) :
    IsUnit ((((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix id e).det) := by
  let _ : Fintype T := Fintype.ofFinite T
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hinj : v ∘ e.symm = 0 := h.mulVec_injective (by
    rw [Matrix.mulVec_zero]; ext x
    have hsum := e.sum_comp
      (fun t : T ↦ ((basisIncidenceMatrix Γ τ T x t : ℤ) : ℝ) * v (e.symm t))
    simpa [Matrix.mulVec, dotProduct] using
      hsum.symm.trans (by simpa [Matrix.mulVec, dotProduct] using congrFun hv0 x))
  exact hv_ne (funext fun x ↦ by simpa using congrFun hinj (e x))

/-- The signed graphic matroid `Γ.signedMatroid` coincides with the real vector matroid of the
columns of `Γ.incidenceMatrix τ`. -/
theorem signedMatroid_eq_vectorMatroid_real {V E : Type*} [Finite V] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) :
    Γ.signedMatroid =
      Matroid.vectorMatroid ℝ ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).col Set.univ := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [← Γ.biasMatroid_eq_signedMatroid τ]
  change Matroid.vectorMatroid ℚ (fun e v ↦ (Γ.incidenceCol τ e v : ℚ)) Set.univ = _
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [Matroid.vectorMatroid_indep_iff, Matroid.vectorMatroid_indep_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [linearIndependent_iff_finset_linearIndependent,
    linearIndependent_iff_finset_linearIndependent]
  refine forall_congr' fun s ↦ ?_
  let M_s : Matrix s V ℤ := Matrix.of fun (e : s) (v : V) ↦ Γ.incidenceCol τ e.1.1 v
  have hQ : ((fun x : I ↦ fun v : V ↦ (Γ.incidenceCol τ x.1 v : ℚ)) ∘ Subtype.val :
      s → V → ℚ) = (M_s.map (algebraMap ℤ ℚ)).row := rfl
  have hR : ((fun x : I ↦ ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).col x.1) ∘
      Subtype.val : s → V → ℝ) = (M_s.map (algebraMap ℤ ℝ)).row := rfl
  rw [hQ, hR, Matrix.linearIndependent_map_algebraMap_row_iff,
    Matrix.linearIndependent_map_algebraMap_row_iff]

/-- When `Γ.incidenceMatrix τ` has full row rank `|V|`, `T` is a base of `Γ.signedMatroid` if and
only if `IsInvertibleBasisSubmatrix Γ τ T`. -/
theorem isInvertibleBasisSubmatrix_iff_isBase {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    (T : Set E) :
    IsInvertibleBasisSubmatrix Γ τ T ↔ Γ.signedMatroid.IsBase T := by
  let _ : Fintype T := Fintype.ofFinite T
  rw [signedMatroid_eq_vectorMatroid_real Γ τ, isInvertibleBasisSubmatrix_iff]
  let A_R : Matrix V E ℝ := (Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)
  let B_R : Matrix V T ℝ := (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)
  have hcol_eq : (fun x : T ↦ A_R.col x.1) = B_R.col := by
    ext t v; simp [A_R, B_R]
  have hrange_eq : A_R.col '' T = Set.range B_R.col := by
    rw [← hcol_eq]; ext y; simp
  have hspan_top : Submodule.span ℝ (Set.range A_R.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact Submodule.eq_top_of_finrank_eq
      (hrank.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)
  constructor
  · rintro ⟨hcard, hli⟩
    have hIndep : (Matroid.vectorMatroid ℝ A_R.col Set.univ).Indep T := by
      rw [Matroid.vectorMatroid_indep_iff]
      exact ⟨Set.subset_univ T, hcol_eq.symm ▸ hli⟩
    have hfinrank : Module.finrank ℝ ↥(Submodule.span ℝ (A_R.col '' T)) = Fintype.card V := by
      rw [hrange_eq, ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.mp hli, hcard]
    have hB_top : Submodule.span ℝ (A_R.col '' T) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (hfinrank.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)
    have hcl : (Matroid.vectorMatroid ℝ A_R.col Set.univ).closure T = Set.univ := by
      rw [Matroid.vectorMatroid_closure_eq, Set.inter_univ, hB_top]
      ext e; simp
    exact hIndep.isBase_of_spanning
      ((Matroid.spanning_iff_closure_eq (Set.subset_univ _)).mpr hcl)
  · intro hBase
    have hli : LinearIndependent ℝ B_R.col := by
      have hI := (Matroid.vectorMatroid_indep_iff.mp hBase.indep).2
      rwa [hcol_eq] at hI
    have hcl := hBase.closure_eq
    rw [Matroid.vectorMatroid_ground, Matroid.vectorMatroid_closure_eq, Set.inter_univ] at hcl
    have hB_top : Submodule.span ℝ (Set.range B_R.col) = ⊤ := by
      rw [← hrange_eq, eq_top_iff, ← hspan_top, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      exact (Set.mem_sep_iff.mp (hcl.symm.subset (Set.mem_univ e))).2
    have hcard : Fintype.card T = Fintype.card V := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hB_top, finrank_top,
        Module.finrank_fintype_fun_eq_card]
    exact ⟨hcard, hli⟩

/-- Every base `T` of `Γ.signedMatroid` yields an invertible basis submatrix when
`Γ.incidenceMatrix τ` has full row rank `|V|`. -/
theorem isInvertibleBasisSubmatrix_of_isBase {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {Γ : SignedBidirectedGraph V E} [IsLooplessLinks Γ] {τ : E → Bool}
    (hrank : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).rank = Fintype.card V)
    {T : Set E} (hBase : Γ.signedMatroid.IsBase T) :
    IsInvertibleBasisSubmatrix Γ τ T :=
  (isInvertibleBasisSubmatrix_iff_isBase Γ τ hrank T).mpr hBase

/-- The **Binet matrix** $\mathbf{B} = \mathbf{T}^{-1} \mathbf{R} \in \mathbb{R}^{T \times T^c}$
associated with a signed bidirected graph $\Gamma$, biorientation $\tau$, and subset $T \subseteq E$
(totalized to `0` when $|T| \ne |V|$). -/
noncomputable def binetMatrix {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) :
    Matrix T (Tᶜ : Set E) ℝ :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype T := Fintype.ofFinite T
  if h : Fintype.card T = Fintype.card V then
    let e : T ≃ V := Fintype.equivOfCardEq h
    (((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id)⁻¹ *
      ((nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id
  else 0

/-- Definitional characterization of `binetMatrix` under `Fintype` instances. -/
theorem binetMatrix_def {V E : Type*} [Fintype V] [DecidableEq V] [Finite E] [DecidableEq E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) [Fintype T] :
    binetMatrix Γ τ T =
      if h : Fintype.card T = Fintype.card V then
        let e : T ≃ V := Fintype.equivOfCardEq h
        (((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id)⁻¹ *
          ((nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id
      else 0 := by
  unfold binetMatrix
  have hV : Fintype.ofFinite V = ‹Fintype V› := Subsingleton.elim _ _
  have hT : Fintype.ofFinite T = ‹Fintype T› := Subsingleton.elim _ _
  dsimp only
  rw [hV, hT]

private lemma basisIncidence_mul_submatrix_inv_mul {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype T] (hInv : IsInvertibleBasisSubmatrix Γ τ T) (e : T ≃ V) :
    (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) *
      ((((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id)⁻¹ *
        ((nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id) =
      (nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) := by
  let B_R : Matrix V T ℝ := (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)
  let R_R : Matrix V (Tᶜ : Set E) ℝ := (nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)
  let T_sq : Matrix T T ℝ := B_R.submatrix e id
  have hmul : T_sq * T_sq⁻¹ = 1 :=
    Matrix.mul_nonsing_inv T_sq (hInv.isUnit_det_submatrix_left e)
  have hsub : (B_R * (T_sq⁻¹ * R_R.submatrix e id)).submatrix e id = R_R.submatrix e id := by
    calc (B_R * (T_sq⁻¹ * R_R.submatrix e id)).submatrix e id
        = T_sq * (T_sq⁻¹ * R_R.submatrix e id) := by ext t r; simp [T_sq, Matrix.mul_apply]
      _ = (T_sq * T_sq⁻¹) * R_R.submatrix e id := (Matrix.mul_assoc _ _ _).symm
      _ = R_R.submatrix e id := by rw [hmul, Matrix.one_mul]
  ext v r
  simpa [B_R, R_R, T_sq] using congrFun (congrFun hsub (e.symm v)) r

/-- Fundamental defining relation $\mathbf{T} \mathbf{B} = \mathbf{R}$ for `binetMatrix`. -/
theorem basisIncidenceMatrix_mul_binetMatrix {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype T] (hInv : IsInvertibleBasisSubmatrix Γ τ T) :
    (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) * binetMatrix Γ τ T =
      (nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [binetMatrix_def]
  split_ifs with h
  · exact basisIncidence_mul_submatrix_inv_mul hInv (Fintype.equivOfCardEq h)
  · exact absurd hInv.card_eq h

/-- Uniqueness characterization of `binetMatrix`: $M = \mathbf{B} \iff \mathbf{T} M = \mathbf{R}$.
-/
theorem binetMatrix_unique {V E : Type*} [Finite V] [DecidableEq V] [Finite E] [DecidableEq E]
    {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E} [Fintype T]
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (M : Matrix T (Tᶜ : Set E) ℝ) :
    M = binetMatrix Γ τ T ↔
      (basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) * M =
        (nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) := by
  refine ⟨fun h ↦ h ▸ basisIncidenceMatrix_mul_binetMatrix hInv, fun hM ↦ ?_⟩
  have hB := basisIncidenceMatrix_mul_binetMatrix hInv
  ext t r
  have hcol : ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)) *ᵥ M.col r =
      ((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)) *ᵥ (binetMatrix Γ τ T).col r := by
    ext v
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrFun (congrFun (hM.trans hB.symm) v) r
  exact congrFun (hInv.mulVec_injective hcol) t

/-- For every bijection `e : T ≃ V`, `binetMatrix Γ τ T` equals $\mathbf{T}_e^{-1} \mathbf{R}_e$,
independent of the choice of vertex-basis ordering `e`. -/
theorem binetMatrix_eq_submatrix_inv_mul {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E} [Fintype T]
    (hInv : IsInvertibleBasisSubmatrix Γ τ T) (e : T ≃ V) :
    binetMatrix Γ τ T =
      (((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id)⁻¹ *
        ((nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id :=
  ((binetMatrix_unique hInv _).mpr (basisIncidence_mul_submatrix_inv_mul hInv e)).symm

/-- Block form $\mathbf{T}^{-1} [\mathbf{R} \mid \mathbf{T}] = [\mathbf{B} \mid \mathbf{I}]$
(`arXiv:2409.15227v2`, equation (1117–1118)). -/
theorem submatrix_inv_mul_incidenceMatrix_edgeSplitEquiv {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [DecidablePred (· ∈ T)] (hInv : IsInvertibleBasisSubmatrix Γ τ T) (e : T ≃ V) :
    (((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id)⁻¹ *
      (((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).submatrix e (edgeSplitEquiv T)) =
      Matrix.fromCols (binetMatrix Γ τ T) 1 := by
  have hsplit : ((Γ.incidenceMatrix τ).map (Int.cast : ℤ → ℝ)).submatrix e (edgeSplitEquiv T) =
      Matrix.fromCols (((nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id)
        (((basisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ)).submatrix e id) := by
    ext t (r | s) <;> simp
  rw [hsplit, Matrix.mul_fromCols, ← binetMatrix_eq_submatrix_inv_mul hInv e,
    Matrix.nonsing_inv_mul _ (hInv.isUnit_det_submatrix_left e)]

/-- Integrality predicate asserting that `binetMatrix Γ τ T` has all entries in $\mathbb{Z}$. -/
def IsIntegralBinet {V E : Type*} [Finite V] [DecidableEq V] [Finite E] [DecidableEq E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) : Prop :=
  ∃ B_Z : Matrix T (Tᶜ : Set E) ℤ, B_Z.map (Int.cast : ℤ → ℝ) = binetMatrix Γ τ T

/-- Definitional characterization of `IsIntegralBinet`. -/
theorem isIntegralBinet_def {V E : Type*} [Finite V] [DecidableEq V] [Finite E] [DecidableEq E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) :
    IsIntegralBinet Γ τ T =
      (∃ B_Z : Matrix T (Tᶜ : Set E) ℤ, B_Z.map (Int.cast : ℤ → ℝ) = binetMatrix Γ τ T) := by
  rfl

/-- Characterization of `IsIntegralBinet`. -/
@[simp]
theorem isIntegralBinet_iff {V E : Type*} [Finite V] [DecidableEq V] [Finite E] [DecidableEq E]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (T : Set E) :
    IsIntegralBinet Γ τ T ↔
      ∃ B_Z : Matrix T (Tᶜ : Set E) ℤ, B_Z.map (Int.cast : ℤ → ℝ) = binetMatrix Γ τ T := by
  rfl

/-- Columnwise integer-solvability characterization of `IsIntegralBinet`: under
`IsInvertibleBasisSubmatrix Γ τ T`, the Binet matrix is integral if and only if every non-basis
column of `Γ.incidenceMatrix τ` is an integer linear combination of the basis columns. -/
theorem isIntegralBinet_iff_forall_exists_mulVec {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype T] (hInv : IsInvertibleBasisSubmatrix Γ τ T) :
    IsIntegralBinet Γ τ T ↔
      ∀ r : (Tᶜ : Set E), ∃ x : T → ℤ,
        basisIncidenceMatrix Γ τ T *ᵥ x = (nonBasisIncidenceMatrix Γ τ T).col r := by
  rw [isIntegralBinet_iff]
  constructor
  · rintro ⟨B_Z, hBZ⟩ r
    have hmul_R : ((basisIncidenceMatrix Γ τ T * B_Z).map (Int.cast : ℤ → ℝ)) =
        (nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) := by
      rw [map_mul_intCast, hBZ, basisIncidenceMatrix_mul_binetMatrix hInv]
    refine ⟨B_Z.col r, ?_⟩
    ext v
    have hv := Int.cast_injective (α := ℝ) (congrFun (congrFun hmul_R v) r)
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hv
  · intro hsol
    choose x hx using hsol
    let B_Z : Matrix T (Tᶜ : Set E) ℤ := Matrix.of fun t r ↦ x r t
    have hmul_Z : basisIncidenceMatrix Γ τ T * B_Z = nonBasisIncidenceMatrix Γ τ T := by
      ext v r
      simpa [B_Z, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hx r) v
    refine ⟨B_Z, (binetMatrix_unique hInv _).mpr ?_⟩
    rw [← map_mul_intCast, hmul_Z]

/-- Integer matrix $\mathbf{B} \in \mathbb{Z}^{T \times T^c}$ witnessing `IsIntegralBinet Γ τ T`.
-/
noncomputable def intBinetMatrix {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) : Matrix T (Tᶜ : Set E) ℤ :=
  ((isIntegralBinet_iff Γ τ T).mp hInt).choose

/-- Definitional characterization of `intBinetMatrix`. -/
theorem intBinetMatrix_def {V E : Type*} [Finite V] [DecidableEq V] [Finite E] [DecidableEq E]
    {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) :
    intBinetMatrix hInt = ((isIntegralBinet_iff Γ τ T).mp hInt).choose := by
  rfl

/-- Casting `intBinetMatrix hInt` to $\mathbb{R}$ recovers `binetMatrix Γ τ T`. -/
@[simp]
theorem intBinetMatrix_map_cast {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) :
    (intBinetMatrix hInt).map (Int.cast : ℤ → ℝ) = binetMatrix Γ τ T :=
  ((isIntegralBinet_iff Γ τ T).mp hInt).choose_spec

/-- Entrywise real cast of `intBinetMatrix hInt`. -/
@[simp]
theorem intBinetMatrix_apply_cast {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) (t : T) (r : (Tᶜ : Set E)) :
    ((intBinetMatrix hInt t r : ℤ) : ℝ) = binetMatrix Γ τ T t r :=
  congrFun (congrFun (intBinetMatrix_map_cast hInt) t) r

/-- Uniqueness of `intBinetMatrix`: any integer matrix casting to `binetMatrix Γ τ T` equals
`intBinetMatrix hInt`. -/
theorem intBinetMatrix_eq_of_map_cast {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) {B_Z : Matrix T (Tᶜ : Set E) ℤ}
    (hBZ : B_Z.map (Int.cast : ℤ → ℝ) = binetMatrix Γ τ T) :
    B_Z = intBinetMatrix hInt := by
  have heq := hBZ.trans (intBinetMatrix_map_cast hInt).symm
  ext t r
  exact Int.cast_injective (α := ℝ) (congrFun (congrFun heq t) r)

/-- Exact integer matrix identity $\mathbf{T} \mathbf{B} = \mathbf{R}$ for `intBinetMatrix`. -/
theorem basisIncidenceMatrix_mul_intBinetMatrix {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype T] (hInv : IsInvertibleBasisSubmatrix Γ τ T) (hInt : IsIntegralBinet Γ τ T) :
    basisIncidenceMatrix Γ τ T * intBinetMatrix hInt = nonBasisIncidenceMatrix Γ τ T := by
  have hmul_R : ((basisIncidenceMatrix Γ τ T * intBinetMatrix hInt).map (Int.cast : ℤ → ℝ)) =
      (nonBasisIncidenceMatrix Γ τ T).map (Int.cast : ℤ → ℝ) := by
    rw [map_mul_intCast, intBinetMatrix_map_cast, basisIncidenceMatrix_mul_binetMatrix hInv]
  ext v r
  exact Int.cast_injective (α := ℝ) (congrFun (congrFun hmul_R v) r)

/-- Block dual matrix $[\mathbf{I} \mid -\mathbf{B}^T] \in \mathbb{Z}^{T^c \times (T^c \oplus T)}$
associated with an integral Binet matrix. -/
noncomputable def signedDualBlockMatrix {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) : Matrix (Tᶜ : Set E) ((Tᶜ : Set E) ⊕ T) ℤ :=
  Matrix.fromCols 1 (-(intBinetMatrix hInt)ᵀ)

/-- Definitional characterization of `signedDualBlockMatrix`. -/
theorem signedDualBlockMatrix_def {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) :
    signedDualBlockMatrix hInt = Matrix.fromCols 1 (-(intBinetMatrix hInt)ᵀ) := by
  rfl

/-- Evaluation of `signedDualBlockMatrix` on `.inl r₂`. -/
@[simp]
theorem signedDualBlockMatrix_apply_inl {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) (r₁ r₂ : (Tᶜ : Set E)) :
    signedDualBlockMatrix hInt r₁ (.inl r₂) = if r₁ = r₂ then 1 else 0 := by
  simp [signedDualBlockMatrix, Matrix.one_apply]

/-- Evaluation of `signedDualBlockMatrix` on `.inr t`. -/
@[simp]
theorem signedDualBlockMatrix_apply_inr {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) (r : (Tᶜ : Set E)) (t : T) :
    signedDualBlockMatrix hInt r (.inr t) = -intBinetMatrix hInt t r := by
  rfl

/-- Reindexed dual matrix $\mathbf{D}^T \in \mathbb{Z}^{T^c \times E}$ obtained from
`signedDualBlockMatrix hInt` along `(edgeSplitEquiv T).symm`. -/
noncomputable def signedDualMatrix {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) : Matrix (Tᶜ : Set E) E ℤ := by
  classical
  exact (signedDualBlockMatrix hInt).submatrix id (edgeSplitEquiv T).symm

/-- Definitional characterization of `signedDualMatrix` under `[DecidablePred (· ∈ T)]`. -/
theorem signedDualMatrix_def {V E : Type*} [Finite V] [DecidableEq V] [Finite E] [DecidableEq E]
    {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E} [DecidablePred (· ∈ T)]
    (hInt : IsIntegralBinet Γ τ T) :
    signedDualMatrix hInt =
      (signedDualBlockMatrix hInt).submatrix id (edgeSplitEquiv T).symm := by
  unfold signedDualMatrix
  rw [edgeSplitEquiv_congr T (Classical.decPred _) ‹_›]

/-- Reindexing `signedDualMatrix hInt` along `edgeSplitEquiv T` recovers
`signedDualBlockMatrix hInt`. -/
@[simp]
theorem signedDualMatrix_submatrix_edgeSplitEquiv {V E : Type*} [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [DecidablePred (· ∈ T)] (hInt : IsIntegralBinet Γ τ T) :
    (signedDualMatrix hInt).submatrix id (edgeSplitEquiv T) = signedDualBlockMatrix hInt := by
  ext r x
  rw [Matrix.submatrix_apply, id_eq, signedDualMatrix_def, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply]

/-- Evaluation of `signedDualMatrix hInt` on a basis edge `e ∈ T`. -/
theorem signedDualMatrix_apply_of_mem {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) (r : (Tᶜ : Set E)) {e : E} (he : e ∈ T) :
    signedDualMatrix hInt r e = -intBinetMatrix hInt ⟨e, he⟩ r := by
  classical
  rw [signedDualMatrix_def, Matrix.submatrix_apply, id_eq, edgeSplitEquiv_symm_of_mem T he,
    signedDualBlockMatrix_apply_inr]

/-- Evaluation of `signedDualMatrix hInt` on a non-basis edge `e ∉ T`. -/
theorem signedDualMatrix_apply_of_notMem {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) (r : (Tᶜ : Set E)) {e : E} (he : e ∉ T) :
    signedDualMatrix hInt r e = if r = ⟨e, he⟩ then 1 else 0 := by
  classical
  rw [signedDualMatrix_def, Matrix.submatrix_apply, id_eq, edgeSplitEquiv_symm_of_notMem T he,
    signedDualBlockMatrix_apply_inl]

private lemma zonotope_submatrix_right_equiv {ι κ₁ κ₂ : Type*} [Fintype κ₁]
    [Fintype κ₂] (M : Matrix ι κ₂ ℝ) (e : κ₁ ≃ κ₂) :
    (M.submatrix id e).zonotope = M.zonotope := by
  ext x
  rw [Matrix.mem_zonotope_iff, Matrix.mem_zonotope_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ e.symm, fun k ↦ hc (e.symm k), ?_⟩
    ext i
    simpa [Matrix.mulVec, dotProduct] using
      (e.sum_comp (fun k ↦ M i k * c (e.symm k))).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ e, fun j ↦ hc (e j), ?_⟩
    ext i
    simpa [Matrix.mulVec, dotProduct] using e.sum_comp (fun k ↦ M i k * c k)

private lemma zonotope_submatrix_left_equiv {ι₁ ι₂ κ : Type*}
    [Fintype κ] (M : Matrix ι₂ κ ℝ) (e : ι₁ ≃ ι₂) :
    (M.submatrix e id).zonotope = LatticePolytope.reindexPolytope e.symm M.zonotope := by
  ext y
  rw [Matrix.mem_zonotope_iff, LatticePolytope.mem_reindexPolytope, Matrix.mem_zonotope_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hy; ext i₂
    simpa [Matrix.mulVec, dotProduct] using congrFun hy (e.symm i₂)
  · intro hy; ext i₁
    simpa [Matrix.mulVec, dotProduct] using congrFun hy (e i₁)

/-- The **signed tocyclotope** $\mathcal{Z}([\mathbf{I} \mid -\mathbf{B}^T]) \subseteq
\mathbb{R}^{T^c}$ associated with an integral Binet matrix (`arXiv:2409.15227v2`, line 1150). -/
noncomputable def signedTocyclotope {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) : Set ((Tᶜ : Set E) → ℝ) :=
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (Tᶜ : Set E) := Fintype.ofFinite _
  Matrix.zonotope ((signedDualBlockMatrix hInt).map (Int.cast : ℤ → ℝ))

/-- Definitional characterization of `signedTocyclotope` under `Fintype` instances. -/
theorem signedTocyclotope_def {V E : Type*} [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    [Fintype T] [Fintype (Tᶜ : Set E)] (hInt : IsIntegralBinet Γ τ T) :
    signedTocyclotope hInt =
      Matrix.zonotope ((signedDualBlockMatrix hInt).map (Int.cast : ℤ → ℝ)) := by
  unfold signedTocyclotope
  have hT : Fintype.ofFinite T = ‹Fintype T› := Subsingleton.elim _ _
  have hTc : Fintype.ofFinite (Tᶜ : Set E) = ‹Fintype (Tᶜ : Set E)› := Subsingleton.elim _ _
  dsimp only
  rw [hT, hTc]

/-- `signedTocyclotope hInt` coincides with the zonotope of `signedDualMatrix hInt`. -/
theorem signedTocyclotope_eq_zonotope_signedDualMatrix {V E : Type*} [Finite V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {T : Set E}
    (hInt : IsIntegralBinet Γ τ T) :
    signedTocyclotope hInt = Matrix.zonotope ((signedDualMatrix hInt).map (Int.cast : ℤ → ℝ)) := by
  classical
  have hT : Fintype T := Subtype.fintype _
  have hTc : Fintype (Tᶜ : Set E) := Subtype.fintype _
  rw [signedTocyclotope_def, signedDualMatrix_def]
  change _ = (((signedDualBlockMatrix hInt).map (Int.cast : ℤ → ℝ)).submatrix id
    (edgeSplitEquiv T).symm).zonotope
  exact (zonotope_submatrix_right_equiv _ _).symm

end BinetMatrices

end Papers.arxiv_2409_15227
