module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed Algebraic
Structure", arXiv:2408.00487 (staged source dated 2024-08-01), https://arxiv.org/abs/2408.00487v1.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_00487/README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.Matrix.HermitianSignature.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Mixed Laplacian-Adjacency Matrix, Symmetries, Inertia, and Signature

This module formalizes Section 2 (`\label{sec:prel}`, `sections/definitions.tex`) of
Riccardo Bonetto and Hildeberto Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed
Algebraic Structure* (`arXiv:2408.00487`), introducing the mixed operator
$M(\varepsilon) = L_{\mathcal{G}} + \varepsilon A_{\mathcal{H}}$ associated to an edge partition
$\mathcal{F} = \mathcal{G} \sqcup \mathcal{H}$ of a simple graph, its trace, symmetry subgroup,
Laplacian kernel eigenvectors, inertia, and signature (on canonical `Matrix.IsHermitian.signature`
from `TauCeti`).

## Main declarations

* `IsGraphPartition`: predicate asserting that simple graphs `G` and `H` are edge-disjoint with
  join `G ⊔ H = F`.
* `mixedMatrix`: the mixed matrix `G.lapMatrix R + ε • H.adjMatrix R`.
* `isSymm_mixedMatrix`, `isHermitian_mixedMatrix`, `mixedMatrix_spectral_eigenbasis`: symmetry,
  Hermitian property, real spectrum, and complete orthonormal eigenbasis of `mixedMatrix G H ε`
  (Remark 1).
* `trace_mixedMatrix`: `(mixedMatrix G H ε).trace = 2 * (G.edgeFinset.card : R)` (Lemma 1).
* `IsMatrixSymmetry`, `symmetrySubgroup`, `autPermMatrix`: matrix symmetries (`S * M = M * S`),
  the symmetry subgroup of `(Matrix V V R)ˣ`, and the permutation-matrix representation of
  `G ≃g G`.
* `aut_inter_comm_mixedMatrix`, `permMatrixHom_comm_mixedMatrix_iff`,
  `permMatrixHom_comm_mixedMatrix_iff_of_pos`: every common automorphism of `G` and `H` commutes
  with `mixedMatrix G H ε`, and for `ε ≠ 0` and `ε ≠ -1` (in particular `0 < ε`) a permutation
  matrix commutes with `mixedMatrix G H ε` iff it lies in `aut(G) ∩ aut(H)` (Proposition 1).
* `componentIndicator`, `componentIndicator_ne_zero`,
  `coe_lapMatrix_ker_basis_eq_componentIndicator`, `span_componentIndicator_eq_ker_lapMatrix`,
  `normalizedComponentIndicator`, `dotProduct_normalizedComponentIndicator`: connected-component
  indicator vectors $\mathbf{1}_{\mathcal{G}_i}$ forming a basis of $\ker(L_{\mathcal{G}})$
  (bridged to `SimpleGraph.lapMatrix_ker_basis`) and normalized zero eigenvectors
  $\hat{\mathbf{1}}_{\mathcal{G}_i}$ of $L_{\mathcal{G}}$ (Proposition 2 and Definition 6).
* `negEigenCount`, `zeroEigenCount`, `posEigenCount`, `inertia`,
  `signature_eq_posEigenCount_sub_negEigenCount`, `zeroEigenCount_eq_finrank_ker`,
  `inertia_of_isUnit`, `inertia_eq_inertia_iff_signature_eq_of_isUnit`, `inertia_congr`: inertia
  triplet $(N_-, N_0, N_+)$, signature bridge to canonical `Matrix.IsHermitian.signature`,
  nonsingular inertia-signature bijection, and Sylvester congruence invariance of inertia and
  signature (Definitions 7–8 and Remark 2).

## Source correspondence

- `arXiv:2408.00487`, Section 2 (`\label{sec:prel}`, `sections/definitions.tex`):
  - Definition 1 (`A_\mathcal{F}`) & Definition 2 (`L_\mathcal{F}`): `SimpleGraph.adjMatrix` and
    `SimpleGraph.lapMatrix`.
  - Definition 3 (`\label{def:matrixM}`, Eq. `\label{eq:matrix_M}`): `mixedMatrix`.
  - Remark 1: `isSymm_mixedMatrix`, `isHermitian_mixedMatrix`, `mixedMatrix_spectral_eigenbasis`.
  - Lemma 1 (Eq. `\label{eq:trace}`): `trace_mixedMatrix`.
  - Definition 4 & Definition 5: `IsMatrixSymmetry`, `symmetrySubgroup`,
    `autPermMatrix`.
  - Proposition 1: `aut_inter_comm_mixedMatrix`, `permMatrixHom_comm_mixedMatrix_iff`,
    `permMatrixHom_comm_mixedMatrix_iff_of_pos`.
  - Proposition 2 & Definition 6 (Eq. `\label{eq:normalised_eig}`):
    `lapMatrix_posSemidef_and_finrank_ker`, `componentIndicator`, `componentIndicator_ne_zero`,
    `coe_lapMatrix_ker_basis_eq_componentIndicator`, `span_componentIndicator_eq_ker_lapMatrix`,
    `normalizedComponentIndicator`, `dotProduct_normalizedComponentIndicator`.
  - Definition 7, Definition 8, Remark 2:
    `inertia`, `Matrix.IsHermitian.signature`, `signature_eq_posEigenCount_sub_negEigenCount`,
    `inertia_of_isUnit`, `inertia_eq_inertia_iff_signature_eq_of_isUnit`,
    `Matrix.IsHermitian.signature_congr`, `inertia_congr`.

## Formalization Notes

In `sections/definitions.tex`, Proposition 1 states that $\mathrm{aut}(\mathcal{G}) \cap
\mathrm{aut}(\mathcal{H})$ is the symmetry group of $M(\varepsilon)$, after Definition 4 defines
symmetries as arbitrary nonsingular matrices $S$ with $[M, S] = 0$. Over $GL_n(\mathbb{R})$, nonzero
scalar matrices $c I_n$ ($c \neq 0$) commute with $M(\varepsilon)$ without being permutation
matrices; restricted to permutation matrices $P_{\sigma}$ ($\sigma \in \mathrm{Perm}(V)$) for
$\varepsilon \notin \{0, -1\}$, $[P_{\sigma}, M(\varepsilon)] = 0$ holds iff
$\sigma \in \mathrm{aut}(\mathcal{G}) \cap \mathrm{aut}(\mathcal{H})$
(`permMatrixHom_comm_mixedMatrix_iff`).
-/

public section

namespace Papers.arxiv_2408_00487

open Finset Matrix SimpleGraph

section GraphPartition

variable {V : Type*}

/-- An edge partition of a simple graph `F` into two edge-disjoint spanning subgraphs `G` and `H`
(`Disjoint G H` and `G ⊔ H = F`). -/
def IsGraphPartition (G H F : SimpleGraph V) : Prop :=
  Disjoint G H ∧ G ⊔ H = F

/-- Unfolding characterization of `IsGraphPartition`. -/
@[simp, grind =]
theorem isGraphPartition_iff {G H F : SimpleGraph V} :
    IsGraphPartition G H F ↔ Disjoint G H ∧ G ⊔ H = F := by
  rfl

/-- In an edge partition `IsGraphPartition G H F`, `G` is a subgraph of `F`. -/
theorem IsGraphPartition.left_le {G H F : SimpleGraph V} (h : IsGraphPartition G H F) :
    G ≤ F :=
  h.2 ▸ le_sup_left

/-- In an edge partition `IsGraphPartition G H F`, `H` is a subgraph of `F`. -/
theorem IsGraphPartition.right_le {G H F : SimpleGraph V} (h : IsGraphPartition G H F) :
    H ≤ F :=
  h.2 ▸ le_sup_right

/-- In an edge partition `IsGraphPartition G H F`, no pair of vertices is adjacent in both `G`
and `H`. -/
theorem IsGraphPartition.not_adj_both {G H F : SimpleGraph V} (h : IsGraphPartition G H F)
    {u v : V} (hG : G.Adj u v) : ¬H.Adj u v := by
  intro hH
  have hinf : (G ⊓ H).Adj u v := ⟨hG, hH⟩
  rw [disjoint_iff.mp h.1] at hinf
  exact hinf

end GraphPartition

section MixedMatrix

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- The mixed Laplacian-adjacency matrix $M(\varepsilon) = L_{\mathcal{G}} + \varepsilon
A_{\mathcal{H}}$ of two simple graphs `G` and `H` on `V`. -/
def mixedMatrix [NonAssocRing R]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : R) : Matrix V V R :=
  G.lapMatrix R + ε • H.adjMatrix R

/-- Unfolding identity for `mixedMatrix`. -/
theorem mixedMatrix_def [NonAssocRing R]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : R) :
    mixedMatrix G H ε = G.lapMatrix R + ε • H.adjMatrix R := by
  rfl

/-- At `ε = 0`, `mixedMatrix G H 0` equals the Laplacian matrix `G.lapMatrix R`. -/
@[simp]
theorem mixedMatrix_zero [NonAssocRing R]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    mixedMatrix G H (0 : R) = G.lapMatrix R := by
  ext i j
  simp [mixedMatrix_def]

/-- Entrywise formula for `mixedMatrix G H ε` when `G` and `H` are edge-disjoint. -/
theorem mixedMatrix_apply_of_disjoint [CommRing R]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdisj : Disjoint G H) (ε : R) (i j : V) :
    mixedMatrix G H ε i j =
      if i = j then (G.degree i : R)
      else if G.Adj i j then (-1 : R)
      else if H.Adj i j then ε
      else 0 := by
  have hnotboth : ¬(G.Adj i j ∧ H.Adj i j) := by
    intro ⟨hG, hH⟩
    have hinf : (G ⊓ H).Adj i j := ⟨hG, hH⟩
    rw [disjoint_iff.mp hdisj] at hinf
    exact hinf
  by_cases hij : i = j
  · subst hij
    simp [mixedMatrix_def, lapMatrix, degMatrix]
  · by_cases hG : G.Adj i j
    · have hH : ¬H.Adj i j := fun hH ↦ hnotboth ⟨hG, hH⟩
      simp [mixedMatrix_def, lapMatrix, degMatrix, hij, hG, hH]
    · by_cases hH : H.Adj i j
      · simp [mixedMatrix_def, lapMatrix, degMatrix, hij, hG, hH]
      · simp [mixedMatrix_def, lapMatrix, degMatrix, hij, hG, hH]

/-- `mixedMatrix G H ε` is symmetric for any scalar `ε` in a commutative ring. -/
theorem isSymm_mixedMatrix [CommRing R]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : R) :
    (mixedMatrix G H ε).IsSymm := by
  rw [mixedMatrix_def]
  exact (G.isSymm_lapMatrix R).add (H.isSymm_adjMatrix.smul ε)

/-- `mixedMatrix G H ε` is Hermitian over `ℝ` for every `ε : ℝ` (Remark 1). -/
theorem isHermitian_mixedMatrix
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) :
    (mixedMatrix G H ε).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact isSymm_mixedMatrix (R := ℝ) G H ε

/-- Remark 1: `mixedMatrix G H ε` admits a complete orthonormal eigenbasis over `ℝ` with real
eigenvalues `(isHermitian_mixedMatrix G H ε).eigenvalues`. -/
theorem mixedMatrix_spectral_eigenbasis
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) :
    let hM := isHermitian_mixedMatrix G H ε
    Orthonormal ℝ ⇑hM.eigenvectorBasis ∧
      (∀ i j : V,
        (⇑(hM.eigenvectorBasis i) : V → ℝ) ⬝ᵥ (⇑(hM.eigenvectorBasis j) : V → ℝ) =
          if i = j then 1 else 0) ∧
      ∀ i : V, mixedMatrix G H ε *ᵥ ⇑(hM.eigenvectorBasis i) =
        hM.eigenvalues i • ⇑(hM.eigenvectorBasis i) := by
  let hM := isHermitian_mixedMatrix G H ε
  refine ⟨hM.eigenvectorBasis.orthonormal, fun i j ↦ ?_, hM.mulVec_eigenvectorBasis⟩
  have hinner := (orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal) j i
  simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, eq_comm] using hinner

/-- Lemma 1: the trace of $M(\varepsilon)$ equals twice the number of edges
of $\mathcal{G}$, independent of $\varepsilon$. -/
theorem trace_mixedMatrix [CommRing R]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : R) :
    (mixedMatrix G H ε).trace = 2 * (G.edgeFinset.card : R) := by
  rw [mixedMatrix_def, trace_add, trace_smul, trace_adjMatrix, smul_zero, add_zero,
    lapMatrix, trace_sub, trace_adjMatrix, sub_zero, degMatrix, trace_diagonal]
  have hsum : (∑ v : V, (G.degree v : R)) = ((∑ v : V, G.degree v : ℕ) : R) := by
    push_cast
    rfl
  rw [hsum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

end MixedMatrix

section Symmetries

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- A matrix `S` is a symmetry of `M` if `S` is invertible (`IsUnit S`) and commutes with `M`
(`S * M = M * S`, equivalently `S⁻¹ * M * S = M`). -/
def IsMatrixSymmetry [CommRing R] (S M : Matrix V V R) : Prop :=
  IsUnit S ∧ S * M = M * S

/-- Unfolding characterization of `IsMatrixSymmetry`. -/
@[simp, grind =]
theorem isMatrixSymmetry_iff [CommRing R] {S M : Matrix V V R} :
    IsMatrixSymmetry S M ↔ IsUnit S ∧ S * M = M * S := by
  rfl

/-- For an invertible matrix `S`, `S * M = M * S` is equivalent to `S⁻¹ * M * S = M`. -/
theorem isMatrixSymmetry_iff_inv_mul_eq [CommRing R] {S M : Matrix V V R} (hS : IsUnit S) :
    IsMatrixSymmetry S M ↔ S⁻¹ * M * S = M := by
  obtain ⟨u, rfl⟩ := hS
  have hinv : ((u : Matrix V V R))⁻¹ = ↑u⁻¹ :=
    inv_eq_left_inv (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  rw [hinv]
  refine ⟨fun ⟨_, hcomm⟩ ↦ ?_, fun hconj ↦ ⟨u.isUnit, ?_⟩⟩
  · rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  · conv_lhs => rw [← hconj]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul]

/-- The symmetry group of a matrix `M`, realized as the subgroup of `(Matrix V V R)ˣ` of
invertible matrices commuting with `M`. -/
def symmetrySubgroup [CommRing R] (M : Matrix V V R) : Subgroup (Matrix V V R)ˣ where
  carrier := {S | (S : Matrix V V R) * M = M * (S : Matrix V V R)}
  mul_mem' {S T} hS hT := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hS hT ⊢
    rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, hS, Matrix.mul_assoc]
  one_mem' := by simp
  inv_mem' {S} hS := by
    simp only [Set.mem_ofPred_eq] at hS ⊢
    have h1 : ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) * (S : Matrix V V R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 : (S : Matrix V V R) * ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) * M
          = ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) *
              (M * ((S : Matrix V V R) * ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R))) := by
            rw [h2, Matrix.mul_one]
      _ = ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) *
            ((S : Matrix V V R) * M) * ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) := by
            rw [← Matrix.mul_assoc M, ← Matrix.mul_assoc, hS]
      _ = (((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) * (S : Matrix V V R)) * M *
            ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) := by
            simp only [Matrix.mul_assoc]
      _ = M * ((S⁻¹ : (Matrix V V R)ˣ) : Matrix V V R) := by
            rw [h1, Matrix.one_mul]

/-- Unfolding membership in `symmetrySubgroup M`. -/
@[simp, grind =]
theorem mem_symmetrySubgroup_iff [CommRing R] {M : Matrix V V R} {S : (Matrix V V R)ˣ} :
    S ∈ symmetrySubgroup M ↔ (S : Matrix V V R) * M = M * (S : Matrix V V R) := by
  rfl

/-- Permutation-matrix representation of a graph automorphism `σ : G ≃g G` as a unit of
`Matrix V V R`. -/
def autPermMatrix [CommRing R] {G : SimpleGraph V} (σ : G ≃g G) : (Matrix V V R)ˣ where
  val := Matrix.permMatrixHom σ.toEquiv
  inv := Matrix.permMatrixHom σ.symm.toEquiv
  val_inv := by
    rw [← map_mul]
    have h : σ.toEquiv * σ.symm.toEquiv = 1 := by
      ext v
      simp
    rw [h, map_one]
  inv_val := by
    rw [← map_mul]
    have h : σ.symm.toEquiv * σ.toEquiv = 1 := by
      ext v
      simp
    rw [h, map_one]

/-- Entrywise characterization of left multiplication by `Matrix.permMatrixHom σ`:
`(permMatrixHom σ * A) i j = A (σ.symm i) j`. -/
theorem permMatrixHom_mul_apply [CommRing R] (σ : Equiv.Perm V) (A : Matrix V V R) (i j : V) :
    (Matrix.permMatrixHom (R := R) σ * A) i j = A (σ.symm i) j := by
  simp only [permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.mul_apply, Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro k _ hk
    have hik : σ.symm i ≠ k := hk.symm
    simp [hik]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Right multiplication by `Matrix.permMatrixHom σ` permutes columns by `σ`. -/
theorem mul_permMatrixHom_apply [CommRing R] (σ : Equiv.Perm V) (A : Matrix V V R) (i j : V) :
    (A * Matrix.permMatrixHom (R := R) σ) i j = A i (σ j) := by
  simp only [permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.mul_apply, Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk
    have hsymm : σ.symm k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq σ).mp h)
    simp [hsymm]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- A permutation matrix commutes with a matrix `A` iff `A` is invariant under simultaneous
row and column permutation by `σ`. -/
theorem permMatrixHom_comm_iff [CommRing R] (σ : Equiv.Perm V) (A : Matrix V V R) :
    Matrix.permMatrixHom (R := R) σ * A = A * Matrix.permMatrixHom (R := R) σ ↔
      ∀ i j, A (σ i) (σ j) = A i j := by
  rw [← Matrix.ext_iff]
  constructor
  · intro h i j
    have hij := h (σ i) j
    rw [permMatrixHom_mul_apply, mul_permMatrixHom_apply, Equiv.symm_apply_apply] at hij
    exact hij.symm
  · intro h i j
    rw [permMatrixHom_mul_apply, mul_permMatrixHom_apply]
    have hij := h (σ.symm i) j
    rwa [Equiv.apply_symm_apply, eq_comm] at hij

/-- A permutation `σ : Equiv.Perm V` commutes with `G.adjMatrix R` iff `σ` preserves adjacency in
`G`. -/
theorem permMatrixHom_comm_adjMatrix_iff [CommRing R] [Nontrivial R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Equiv.Perm V) :
    Matrix.permMatrixHom (R := R) σ * G.adjMatrix R =
        G.adjMatrix R * Matrix.permMatrixHom (R := R) σ ↔
      ∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j := by
  rw [permMatrixHom_comm_iff]
  refine forall₂_congr fun i j ↦ ?_
  by_cases h1 : G.Adj (σ i) (σ j) <;> by_cases h2 : G.Adj i j <;> simp [h1, h2]

/-- Every graph automorphism `σ : G ≃g G` commutes with `G.adjMatrix R`. -/
theorem autPermMatrix_comm_adjMatrix [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G ≃g G) :
    (autPermMatrix (R := R) σ : Matrix V V R) * G.adjMatrix R =
      G.adjMatrix R * (autPermMatrix (R := R) σ : Matrix V V R) := by
  change Matrix.permMatrixHom (R := R) σ.toEquiv * G.adjMatrix R =
    G.adjMatrix R * Matrix.permMatrixHom (R := R) σ.toEquiv
  rw [permMatrixHom_comm_iff]
  intro i j
  simp [σ.map_rel_iff]

/-- Every graph automorphism `σ : G ≃g G` commutes with `G.lapMatrix R`. -/
theorem autPermMatrix_comm_lapMatrix [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G ≃g G) :
    (autPermMatrix (R := R) σ : Matrix V V R) * G.lapMatrix R =
      G.lapMatrix R * (autPermMatrix (R := R) σ : Matrix V V R) := by
  change Matrix.permMatrixHom (R := R) σ.toEquiv * G.lapMatrix R =
    G.lapMatrix R * Matrix.permMatrixHom (R := R) σ.toEquiv
  rw [permMatrixHom_comm_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [lapMatrix, degMatrix, σ.degree_eq i]
  · have hsij : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
    by_cases hadj : G.Adj i j
    · have hsadj : G.Adj (σ i) (σ j) := σ.map_rel_iff.mpr hadj
      simp [lapMatrix, degMatrix, hij, hsij, hadj, hsadj]
    · have hsadj : ¬G.Adj (σ i) (σ j) := fun h ↦ hadj (σ.map_rel_iff.mp h)
      simp [lapMatrix, degMatrix, hij, hsij, hadj, hsadj]

/-- Proposition 1 (forward direction): every permutation `σ : Equiv.Perm V` that is an
automorphism of both `G` and `H` commutes with `mixedMatrix G H ε` for all `ε : R`. -/
theorem aut_inter_comm_mixedMatrix [CommRing R]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : R)
    (σ : Equiv.Perm V)
    (hG : ∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j)
    (hH : ∀ i j, H.Adj (σ i) (σ j) ↔ H.Adj i j) :
    Matrix.permMatrixHom (R := R) σ * mixedMatrix G H ε =
      mixedMatrix G H ε * Matrix.permMatrixHom (R := R) σ := by
  let isoG : G ≃g G := { toEquiv := σ, map_rel_iff' := hG _ _ }
  let isoH : H ≃g H := { toEquiv := σ, map_rel_iff' := hH _ _ }
  have hcG := autPermMatrix_comm_lapMatrix (R := R) G isoG
  have hcH := autPermMatrix_comm_adjMatrix (R := R) H isoH
  change Matrix.permMatrixHom (R := R) σ * G.lapMatrix R =
    G.lapMatrix R * Matrix.permMatrixHom (R := R) σ at hcG
  change Matrix.permMatrixHom (R := R) σ * H.adjMatrix R =
    H.adjMatrix R * Matrix.permMatrixHom (R := R) σ at hcH
  rw [mixedMatrix_def, Matrix.mul_add, Matrix.add_mul, hcG, Matrix.mul_smul, Matrix.smul_mul, hcH]

/-- Proposition 1 (exact permutation characterization): when `G` and `H` are edge-disjoint and
`ε : ℝ` satisfies `ε ≠ 0` and `ε ≠ -1` (in particular whenever `0 < ε`), a permutation matrix
`Matrix.permMatrixHom σ` commutes with `mixedMatrix G H ε` if and only if `σ` is an automorphism
of both `G` and `H`. -/
theorem permMatrixHom_comm_mixedMatrix_iff
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdisj : Disjoint G H) {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : ε ≠ -1) (σ : Equiv.Perm V) :
    Matrix.permMatrixHom (R := ℝ) σ * mixedMatrix G H ε =
        mixedMatrix G H ε * Matrix.permMatrixHom (R := ℝ) σ ↔
      (∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) ∧ (∀ i j, H.Adj (σ i) (σ j) ↔ H.Adj i j) := by
  refine ⟨fun hcomm ↦ ?_, fun ⟨hG, hH⟩ ↦ aut_inter_comm_mixedMatrix G H ε σ hG hH⟩
  have hentry := (permMatrixHom_comm_iff (R := ℝ) σ (mixedMatrix G H ε)).mp hcomm
  have hnotboth : ∀ a b, ¬(G.Adj a b ∧ H.Adj a b) := by
    intro a b ⟨hGa, hHa⟩
    have hinf : (G ⊓ H).Adj a b := ⟨hGa, hHa⟩
    rw [disjoint_iff.mp hdisj] at hinf
    exact hinf
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp
    · have hsij : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      have h := hentry i j
      rw [mixedMatrix_apply_of_disjoint hdisj ε (σ i) (σ j),
        mixedMatrix_apply_of_disjoint hdisj ε i j] at h
      simp only [hsij, hij, ↓reduceIte] at h
      by_cases hG1 : G.Adj (σ i) (σ j) <;> by_cases hG2 : G.Adj i j <;>
        by_cases hH1 : H.Adj (σ i) (σ j) <;> by_cases hH2 : H.Adj i j <;>
        simp_all [eq_comm]
  · by_cases hij : i = j
    · subst hij
      simp
    · have hsij : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      have h := hentry i j
      rw [mixedMatrix_apply_of_disjoint hdisj ε (σ i) (σ j),
        mixedMatrix_apply_of_disjoint hdisj ε i j] at h
      simp only [hsij, hij, ↓reduceIte] at h
      by_cases hG1 : G.Adj (σ i) (σ j) <;> by_cases hG2 : G.Adj i j <;>
        by_cases hH1 : H.Adj (σ i) (σ j) <;> by_cases hH2 : H.Adj i j <;>
        simp_all [eq_comm]

/-- Proposition 1 on the paper's positive parameter domain `0 < ε` (Definition 3): for
edge-disjoint simple graphs `G` and `H` and any `ε > 0`, a permutation matrix commutes with
`mixedMatrix G H ε` if and only if `σ` is an automorphism of both `G` and `H`. -/
theorem permMatrixHom_comm_mixedMatrix_iff_of_pos
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdisj : Disjoint G H) {ε : ℝ} (hε : 0 < ε) (σ : Equiv.Perm V) :
    Matrix.permMatrixHom (R := ℝ) σ * mixedMatrix G H ε =
        mixedMatrix G H ε * Matrix.permMatrixHom (R := ℝ) σ ↔
      (∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) ∧ (∀ i j, H.Adj (σ i) (σ j) ↔ H.Adj i j) :=
  permMatrixHom_comm_mixedMatrix_iff hdisj hε.ne' (by linarith) σ

end Symmetries

section LaplacianKernel

variable {V : Type*}

/-- Indicator vector $\mathbf{1}_{\mathcal{G}_c}$ supported on a connected component
`c : G.ConnectedComponent` (Proposition 2). -/
def componentIndicator (G : SimpleGraph V) [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) : V → ℝ :=
  fun v ↦ if G.connectedComponentMk v = c then 1 else 0

/-- Unfolding identity for `componentIndicator`. -/
theorem componentIndicator_def (G : SimpleGraph V) [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) :
    componentIndicator G c = fun v ↦ if G.connectedComponentMk v = c then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `componentIndicator`. -/
@[simp]
theorem componentIndicator_apply (G : SimpleGraph V) [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) (v : V) :
    componentIndicator G c v = if G.connectedComponentMk v = c then 1 else 0 := by
  rfl

/-- Every connected-component indicator vector `componentIndicator G c` is non-zero, so it is a
genuine eigenvector for eigenvalue `0` of `G.lapMatrix ℝ` (Proposition 2). -/
theorem componentIndicator_ne_zero (G : SimpleGraph V) [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) :
    componentIndicator G c ≠ 0 := by
  obtain ⟨v, hv⟩ := Quot.exists_rep c
  have hmk : G.connectedComponentMk v = c := hv
  intro h
  have hv0 : componentIndicator G c v = 0 := congr_fun h v
  simp [componentIndicator_apply, hmk] at hv0

variable [Fintype V]

/-- Every connected component `c` of `G` has strictly positive vertex cardinality. -/
theorem card_connectedComponent_pos (G : SimpleGraph V) [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) :
    0 < Fintype.card {v : V // G.connectedComponentMk v = c} := by
  obtain ⟨v, hv⟩ := Quot.exists_rep c
  exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩

/-- Normalized zero eigenvector $\hat{\mathbf{1}}_{\mathcal{G}_c} = \mathbf{1}_{\mathcal{G}_c} /
\sqrt{\# \mathcal{V}_{\mathcal{G}_c}}$ of $L_{\mathcal{G}}$ (`\label{eq:normalised_eig}`,
Definition 6). -/
noncomputable def normalizedComponentIndicator
    (G : SimpleGraph V) [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) : V → ℝ :=
  (Real.sqrt (Fintype.card {v : V // G.connectedComponentMk v = c}))⁻¹ • componentIndicator G c

/-- Unfolding identity for `normalizedComponentIndicator`. -/
theorem normalizedComponentIndicator_def
    (G : SimpleGraph V) [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) :
    normalizedComponentIndicator G c =
      (Real.sqrt (Fintype.card {v : V // G.connectedComponentMk v = c}))⁻¹ •
        componentIndicator G c := by
  rfl

/-- `componentIndicator G c` lies in the kernel of `G.lapMatrix ℝ` (Proposition 2). -/
theorem lapMatrix_mulVec_componentIndicator [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) :
    G.lapMatrix ℝ *ᵥ componentIndicator G c = 0 := by
  rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  intro i j hreach
  have heq : G.connectedComponentMk i = G.connectedComponentMk j := ConnectedComponent.eq.mpr hreach
  simp [componentIndicator, heq]

/-- `normalizedComponentIndicator G c` lies in the kernel of `G.lapMatrix ℝ` (Definition 6). -/
theorem lapMatrix_mulVec_normalizedComponentIndicator [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) :
    G.lapMatrix ℝ *ᵥ normalizedComponentIndicator G c = 0 := by
  rw [normalizedComponentIndicator_def, Matrix.mulVec_smul,
    lapMatrix_mulVec_componentIndicator, smul_zero]

/-- Inner product of two component indicators is the component size on the diagonal and `0` off
the diagonal. -/
theorem dotProduct_componentIndicator
    (G : SimpleGraph V) [DecidableEq G.ConnectedComponent] (c d : G.ConnectedComponent) :
    componentIndicator G c ⬝ᵥ componentIndicator G d =
      if c = d then (Fintype.card {v : V // G.connectedComponentMk v = c} : ℝ) else 0 := by
  simp only [dotProduct, componentIndicator, Fintype.card_subtype]
  by_cases hcd : c = d
  · subst hcd
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
    have hsum : (∑ x : V, if G.connectedComponentMk x = c then
        (if G.connectedComponentMk x = c then (1 : ℝ) else 0) else 0) =
        ∑ x : V, if G.connectedComponentMk x = c then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : G.connectedComponentMk x = c <;> simp [hx]
    rw [hsum, Finset.sum_boole]
  · simp only [hcd, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : G.connectedComponentMk v = c <;> simp [hv, hcd]

/-- The normalized component indicators $\hat{\mathbf{1}}_{\mathcal{G}_c}$ form an orthonormal
family in `V → ℝ`. -/
theorem dotProduct_normalizedComponentIndicator
    (G : SimpleGraph V) [DecidableEq G.ConnectedComponent] (c d : G.ConnectedComponent) :
    normalizedComponentIndicator G c ⬝ᵥ normalizedComponentIndicator G d =
      if c = d then 1 else 0 := by
  rw [normalizedComponentIndicator_def, normalizedComponentIndicator_def,
    smul_dotProduct, dotProduct_smul, dotProduct_componentIndicator]
  by_cases hcd : c = d
  · subst hcd
    set m : ℝ := (Fintype.card {v : V // G.connectedComponentMk v = c} : ℝ)
    have hpos : 0 < m := by
      dsimp [m]
      exact_mod_cast card_connectedComponent_pos G c
    have hsq : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [↓reduceIte, smul_eq_mul]
    calc
      (Real.sqrt m)⁻¹ * ((Real.sqrt m)⁻¹ * m)
          = ((Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹) * m := by rw [← mul_assoc]
      _ = ((Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹) * (Real.sqrt m * Real.sqrt m) := by
            rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := by field_simp [hsq]
  · simp [hcd]

/-- Proposition 2 (basis bridge): the canonical Laplacian kernel basis `G.lapMatrix_ker_basis` has
underlying vector `componentIndicator G c` at each connected component `c`. -/
theorem coe_lapMatrix_ker_basis_eq_componentIndicator [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) :
    ((G.lapMatrix_ker_basis c : LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ))) : V → ℝ) =
      componentIndicator G c := by
  simp [SimpleGraph.lapMatrix_ker_basis, SimpleGraph.lapMatrix_ker_basis_aux,
    componentIndicator_def]

/-- Proposition 2 (kernel span): the component indicator vectors $\mathbf{1}_{\mathcal{G}_c}$ span
the entire kernel of `G.lapMatrix ℝ`. -/
theorem span_componentIndicator_eq_ker_lapMatrix [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent] :
    Submodule.span ℝ (Set.range (componentIndicator G)) =
      LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ)) := by
  let K := LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ))
  have hrange : Set.range (componentIndicator G) =
      ⇑K.subtype '' Set.range ⇑G.lapMatrix_ker_basis := by
    ext x
    simp [K, coe_lapMatrix_ker_basis_eq_componentIndicator]
  rw [hrange, ← Submodule.map_span, G.lapMatrix_ker_basis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- Proposition 2 (positive semidefiniteness and nullity of $L_{\mathcal{G}}$): `G.lapMatrix ℝ` is
positive semidefinite and the dimension of its kernel equals `Fintype.card G.ConnectedComponent`. -/
theorem lapMatrix_posSemidef_and_finrank_ker [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).PosSemidef ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ))) =
        Fintype.card G.ConnectedComponent :=
  ⟨SimpleGraph.posSemidef_lapMatrix ℝ G,
    G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix.symm⟩

end LaplacianKernel

section InertiaAndSignature

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number $N_-(Q)$ of strictly negative eigenvalues of a real Hermitian matrix `Q`, counted with
multiplicity. -/
noncomputable def negEigenCount {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i ↦ hQ.eigenvalues i < 0).card

/-- Unfolding identity for `negEigenCount`. -/
theorem negEigenCount_def {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    negEigenCount hQ = (Finset.univ.filter fun i ↦ hQ.eigenvalues i < 0).card := by
  rfl

/-- Number $N_0(Q)$ of zero eigenvalues of a real Hermitian matrix `Q`, counted with
multiplicity. -/
noncomputable def zeroEigenCount {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i ↦ hQ.eigenvalues i = 0).card

/-- Unfolding identity for `zeroEigenCount`. -/
theorem zeroEigenCount_def {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    zeroEigenCount hQ = (Finset.univ.filter fun i ↦ hQ.eigenvalues i = 0).card := by
  rfl

/-- Number $N_+(Q)$ of strictly positive eigenvalues of a real Hermitian matrix `Q`, counted with
multiplicity. -/
noncomputable def posEigenCount {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i ↦ 0 < hQ.eigenvalues i).card

/-- Unfolding identity for `posEigenCount`. -/
theorem posEigenCount_def {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    posEigenCount hQ = (Finset.univ.filter fun i ↦ 0 < hQ.eigenvalues i).card := by
  rfl

/-- Definition 7: the inertia triplet $(N_-(Q), N_0(Q), N_+(Q))$ of a
real Hermitian matrix `Q`. -/
noncomputable def inertia {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) : ℕ × ℕ × ℕ :=
  (negEigenCount hQ, zeroEigenCount hQ, posEigenCount hQ)

/-- Unfolding identity for `inertia`. -/
theorem inertia_def {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    inertia hQ = (negEigenCount hQ, zeroEigenCount hQ, posEigenCount hQ) := by
  rfl

/-- Definition 8: canonical `Matrix.IsHermitian.signature` equals
$N_+(Q) - N_-(Q)$. -/
theorem signature_eq_posEigenCount_sub_negEigenCount {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    hQ.signature = (posEigenCount hQ : ℤ) - (negEigenCount hQ : ℤ) := by
  rw [hQ.signature_def, posEigenCount_def, negEigenCount_def]
  have hterm : ∀ i : V,
      (if 0 < hQ.eigenvalues i then (1 : ℤ) else if hQ.eigenvalues i < 0 then -1 else 0) =
        (if 0 < hQ.eigenvalues i then (1 : ℤ) else 0) -
          (if hQ.eigenvalues i < 0 then (1 : ℤ) else 0) := by
    intro i
    by_cases hp : 0 < hQ.eigenvalues i
    · have hn : ¬hQ.eigenvalues i < 0 := not_lt.mpr hp.le
      simp [hp, hn]
    · by_cases hn : hQ.eigenvalues i < 0
      · simp [hp, hn]
      · simp [hp, hn]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

/-- The inertia counts partition all `Fintype.card V` eigenvalues of `Q`. -/
theorem negEigenCount_add_zeroEigenCount_add_posEigenCount
    {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    negEigenCount hQ + zeroEigenCount hQ + posEigenCount hQ = Fintype.card V := by
  have h1 : negEigenCount hQ + zeroEigenCount hQ =
      (Finset.univ.filter fun i ↦ hQ.eigenvalues i ≤ 0).card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (p := fun i ↦ hQ.eigenvalues i < 0)
      (s := Finset.univ.filter fun i ↦ hQ.eigenvalues i ≤ 0)
    rw [negEigenCount, zeroEigenCount]
    have ha : (Finset.univ.filter fun i ↦ hQ.eigenvalues i ≤ 0).filter
        (fun i ↦ hQ.eigenvalues i < 0) =
        Finset.univ.filter (fun i ↦ hQ.eigenvalues i < 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_lt h, h⟩⟩
    have hb : (Finset.univ.filter fun i ↦ hQ.eigenvalues i ≤ 0).filter
        (fun i ↦ ¬hQ.eigenvalues i < 0) =
        Finset.univ.filter (fun i ↦ hQ.eigenvalues i = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨le_of_eq h, ge_of_eq h⟩⟩
    rw [ha, hb] at hsplit
    exact hsplit
  have h2 := Finset.card_filter_add_card_filter_not
    (p := fun i ↦ hQ.eigenvalues i ≤ 0) (s := (Finset.univ : Finset V))
  have hc : (Finset.univ : Finset V).filter (fun i ↦ ¬hQ.eigenvalues i ≤ 0) =
      Finset.univ.filter (fun i ↦ 0 < hQ.eigenvalues i) := by
    ext i
    simp
  rw [h1, posEigenCount, ← hc, h2, Finset.card_univ]

/-- The rank of a real Hermitian matrix `Q` equals `posEigenCount hQ + negEigenCount hQ`, and
`Fintype.card V = Q.rank + zeroEigenCount hQ`. -/
theorem card_eq_rank_add_zeroEigenCount {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    Fintype.card V = Q.rank + zeroEigenCount hQ := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (p := fun i ↦ hQ.eigenvalues i ≠ 0) (s := (Finset.univ : Finset V))
  have hc : (Finset.univ : Finset V).filter (fun i ↦ ¬hQ.eigenvalues i ≠ 0) =
      Finset.univ.filter (fun i ↦ hQ.eigenvalues i = 0) := by
    ext i
    simp
  rw [hQ.rank_eq_card_non_zero_eigs, Fintype.card_subtype, zeroEigenCount, ← hc, hsplit,
    Finset.card_univ]

/-- For a real Hermitian matrix `Q`, `zeroEigenCount hQ` equals `dim(ker(Q))`
(`Module.finrank ℝ (LinearMap.ker (Matrix.toLin' Q))`). -/
theorem zeroEigenCount_eq_finrank_ker {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    zeroEigenCount hQ = Module.finrank ℝ (LinearMap.ker (Matrix.toLin' Q)) := by
  have h1 := card_eq_rank_add_zeroEigenCount hQ
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Q)
  rw [Module.finrank_pi (R := ℝ)] at h2
  have hrank : Q.rank = Module.finrank ℝ (LinearMap.range (Matrix.toLin' Q)) := rfl
  omega

/-- A real Hermitian matrix `Q` is invertible iff `zeroEigenCount hQ = 0`. -/
theorem zeroEigenCount_eq_zero_iff_isUnit {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    zeroEigenCount hQ = 0 ↔ IsUnit Q := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hQ.det_eq_prod_eigenvalues,
    Finset.prod_ne_zero_iff]
  simp only [zeroEigenCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies]
  refine forall_congr' fun i ↦ ?_
  exact ⟨fun h h0 ↦ h (by exact_mod_cast h0), fun h h0 ↦ h (by exact_mod_cast h0)⟩

/-- Remark 2 (part 1): for a nonsingular real Hermitian matrix `Q`, `zeroEigenCount hQ = 0` and
`hQ.signature` uniquely determines `(N_-, N_0, N_+)` via `2 * N_+ = n + s(Q)` and
`2 * N_- = n - s(Q)` (and vice versa). -/
theorem inertia_of_isUnit {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (hunit : IsUnit Q) :
    zeroEigenCount hQ = 0 ∧
      2 * (posEigenCount hQ : ℤ) = (Fintype.card V : ℤ) + hQ.signature ∧
      2 * (negEigenCount hQ : ℤ) = (Fintype.card V : ℤ) - hQ.signature := by
  have hz : zeroEigenCount hQ = 0 := (zeroEigenCount_eq_zero_iff_isUnit hQ).mpr hunit
  have hsum : (negEigenCount hQ : ℤ) + (zeroEigenCount hQ : ℤ) + (posEigenCount hQ : ℤ) =
      (Fintype.card V : ℤ) := by
    exact_mod_cast negEigenCount_add_zeroEigenCount_add_posEigenCount hQ
  rw [hz, Nat.cast_zero, add_zero] at hsum
  refine ⟨hz, ?_, ?_⟩ <;> rw [signature_eq_posEigenCount_sub_negEigenCount] <;> omega

/-- Remark 2 (bijective correspondence for nonsingular symmetric matrices): for two nonsingular
real Hermitian matrices `Q₁, Q₂ : Matrix V V ℝ`, their inertia triplets coincide if and only if
their signatures coincide. -/
theorem inertia_eq_inertia_iff_signature_eq_of_isUnit
    {Q₁ Q₂ : Matrix V V ℝ} (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian)
    (hu₁ : IsUnit Q₁) (hu₂ : IsUnit Q₂) :
    inertia hQ₁ = inertia hQ₂ ↔ hQ₁.signature = hQ₂.signature := by
  rcases inertia_of_isUnit hQ₁ hu₁ with ⟨hz₁, hp₁, hn₁⟩
  rcases inertia_of_isUnit hQ₂ hu₂ with ⟨hz₂, hp₂, hn₂⟩
  rw [inertia_def, inertia_def, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨hneg, _, hpos⟩
    rw [signature_eq_posEigenCount_sub_negEigenCount,
      signature_eq_posEigenCount_sub_negEigenCount, hpos, hneg]
  · intro hsig
    refine ⟨?_, hz₁.trans hz₂.symm, ?_⟩ <;> omega

/-- Remark 2 (part 2, Sylvester's law of inertia): both `hQ.signature` and `inertia hQ` are
invariant under nonsingular congruence `P * Q * Pᴴ` (change of basis in `ℝ^V`). -/
theorem inertia_congr {P Q : Matrix V V ℝ} (hP : IsUnit P.det) (hQ : Q.IsHermitian) :
    (Matrix.isHermitian_mul_mul_conjTranspose P hQ).signature = hQ.signature ∧
      inertia (Matrix.isHermitian_mul_mul_conjTranspose P hQ) = inertia hQ := by
  let hPQP := Matrix.isHermitian_mul_mul_conjTranspose P hQ
  have hsig : hPQP.signature = hQ.signature := hQ.signature_congr hP
  refine ⟨hsig, ?_⟩
  have hPH : IsUnit Pᴴ.det := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
    exact hP
  have hrank : (P * Q * Pᴴ).rank = Q.rank :=
    (Matrix.rank_mul_eq_left_of_isUnit_det Pᴴ (P * Q) hPH).trans
      (Matrix.rank_mul_eq_right_of_isUnit_det P Q hP)
  have hz : zeroEigenCount hPQP = zeroEigenCount hQ := by
    have h1 := card_eq_rank_add_zeroEigenCount hPQP
    have h2 := card_eq_rank_add_zeroEigenCount hQ
    change Fintype.card V = (P * Q * Pᴴ).rank + zeroEigenCount hPQP at h1
    omega
  have hsum1 := negEigenCount_add_zeroEigenCount_add_posEigenCount hPQP
  have hsum2 := negEigenCount_add_zeroEigenCount_add_posEigenCount hQ
  have hsig1 := signature_eq_posEigenCount_sub_negEigenCount hPQP
  have hsig2 := signature_eq_posEigenCount_sub_negEigenCount hQ
  have hneg : negEigenCount hPQP = negEigenCount hQ := by omega
  have hpos : posEigenCount hPQP = posEigenCount hQ := by omega
  rw [inertia_def, inertia_def, hneg, hz, hpos]

/-- A real Hermitian matrix `Q` is positive definite iff `posEigenCount hQ = Fintype.card V`. -/
theorem posDef_iff_posEigenCount_eq_card {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    Q.PosDef ↔ posEigenCount hQ = Fintype.card V := by
  rw [hQ.posDef_iff_eigenvalues_pos, posEigenCount, Finset.card_eq_iff_eq_univ,
    Finset.eq_univ_iff_forall]
  simp

/-- A real Hermitian matrix `Q` is positive semidefinite iff `negEigenCount hQ = 0`. -/
theorem posSemidef_iff_negEigenCount_eq_zero {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    Q.PosSemidef ↔ negEigenCount hQ = 0 := by
  rw [hQ.posSemidef_iff_eigenvalues_nonneg, negEigenCount, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  simp [Pi.le_def]

end InertiaAndSignature

end Papers.arxiv_2408_00487
