module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, "Spherical two-distance sets
   and graph eigenvalues", arXiv:2402.11787, https://arxiv.org/abs/2402.11787. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2402_11787.Preliminaries
public import Papers.arxiv_2402_11787.SphericalCodes

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Papers.arxiv_2402_11787.AlphaGraph

/-!
# Spectral Graph Families, Block Matrix Calculus, and Bounds Setup

This module provides block-diagonal Drazin-inverse and rank formulas, disjoint graph unions,
connected-component decompositions, the general quadratic-polynomial vertex bound for matrices
`A_G + μ I` (`1 < μ`), connected induced vertex-subset construction, and the spectral graph
family `IsInSpectralFamily` and extremal size functions `maxSpectralSize` (`N(r, p, μ)`) and
`maxSpectralSizeEq` (`N*(r, p, μ)`) needed for Section 5 of Jiang Zhou's paper *Spherical
two-distance sets and graph eigenvalues* (`arXiv:2402.11787`).

## Main declarations

* `drazinInverse_fromBlocks_zero`, `blockDiagonal'_mulVec`, `posSemidef_blockDiagonal'`,
  `rank_blockDiagonal'`, `drazinInverse_blockDiagonal'`: block-diagonal PSD, rank, range, and
  Drazin-inverse formulas.
* `disjointReplicatePlusComplete`, `adjMatrix_add_smul_one_eq_blockDiagonal'`: disjoint-sum
  construction `k · G ⊔ K_q` and connected-component decomposition of `A_G + μ I`.
* `card_le_of_posSemidef_rank_le`: quadratic vertex finiteness bound for `A_G + μ I` (`1 < μ`).
* `exists_connected_induce_card_eq`: existence of a connected induced subgraph of any size
  `1 ≤ m ≤ |V|`.
* `IsInSpectralFamily`, `maxSpectralSize`, `maxSpectralSizeEq`: the spectral family `𝒢_{μ, r}`
  and extremal vertex-count functions `N(r, p, μ)` and `N*(r, p, μ)`, with `Iso` invariance,
  boundedness, attainment, and monotonicity lemmas.
-/

@[expose] public section

open Matrix
open scoped Finset InnerProductSpace

namespace Papers.arxiv_2402_11787

/-! ### 1. Block-Diagonal Matrix Calculus for `fromBlocks` and `blockDiagonal'` -/

section BlockCalculus

/-- Positive semidefiniteness of `fromBlocks A 0 0 D` over `ℝ` follows from that of `A` and `D`.
-/
theorem posSemidef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hD.isHermitian.eq]
    simp
  · simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    have hdot : z ⬝ᵥ Sum.elim (A *ᵥ (z ∘ Sum.inl)) (D *ᵥ (z ∘ Sum.inr)) =
        (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (D *ᵥ (z ∘ Sum.inr)) := by
      rw [Matrix.dotProduct_block]
      rfl
    rw [hdot]
    exact add_nonneg (by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
      (by simpa [star_trivial] using hD.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

/-- The Drazin inverse of a block-diagonal Hermitian matrix `fromBlocks A 0 0 D` over `ℝ` is
`fromBlocks (drazinInverse A) 0 0 (drazinInverse D)`. -/
theorem drazinInverse_fromBlocks_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    drazinInverse (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D) =
      Matrix.fromBlocks (drazinInverse A) 0 0 (drazinInverse D) := by
  have hA_g := isDrazinInverseOf_one_iff_mul_and_comm.mp
    hA.isGroupInvertible.isDrazinInverseOf_drazinInverse
  have hD_g := isDrazinInverseOf_one_iff_mul_and_comm.mp
    hD.isGroupInvertible.isDrazinInverseOf_drazinInverse
  refine (eq_drazinInverse_of_group_inverse ?_ ?_ ?_).symm
  · simp [Matrix.fromBlocks_multiply, hA_g.1, hD_g.1]
  · simp [Matrix.fromBlocks_multiply, hA_g.2.1, hD_g.2.1]
  · simp [Matrix.fromBlocks_multiply, hA_g.2.2, hD_g.2.2]

/-- Entrywise action of `Matrix.blockDiagonal' M` on a vector `x : (Σ i, m' i) → ℝ`. -/
@[simp]
theorem blockDiagonal'_mulVec {o : Type*} [DecidableEq o] [Fintype o]
    {m' n' : o → Type*} [∀ i, Fintype (n' i)]
    (M : ∀ i, Matrix (m' i) (n' i) ℝ) (x : (Σ i, n' i) → ℝ) (i : o) (u : m' i) :
    (Matrix.blockDiagonal' M *ᵥ x) ⟨i, u⟩ = (M i *ᵥ (fun v ↦ x ⟨i, v⟩)) u := by
  rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.mulVec, dotProduct]
  · intro j hj
    exact Finset.sum_eq_zero fun v _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne M _ _ hj.symm, zero_mul]

/-- A vector `y` lies in `Set.range (Matrix.blockDiagonal' M).mulVec` if and only if each block
slice lies in `Set.range (M i).mulVec`. -/
theorem mem_range_blockDiagonal'_mulVec_iff {o : Type*} [DecidableEq o] [Fintype o]
    {m' n' : o → Type*} [∀ i, Fintype (n' i)]
    (M : ∀ i, Matrix (m' i) (n' i) ℝ) (y : (Σ i, m' i) → ℝ) :
    y ∈ Set.range (Matrix.blockDiagonal' M).mulVec ↔
      ∀ i : o, (fun u ↦ y ⟨i, u⟩) ∈ Set.range (M i).mulVec := by
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨fun v ↦ x ⟨i, v⟩, funext fun u ↦ (blockDiagonal'_mulVec M x i u).symm⟩
  · intro h
    choose x hx using h
    refine ⟨fun p ↦ x p.1 p.2, funext fun ⟨i, u⟩ ↦ ?_⟩
    rw [blockDiagonal'_mulVec]
    exact congrFun (hx i) u

/-- Hermiticity of `Matrix.blockDiagonal' M` holds whenever every diagonal block `M i` is
Hermitian. -/
theorem isHermitian_blockDiagonal' {o : Type*} [DecidableEq o] {m' : o → Type*}
    {M : ∀ i, Matrix (m' i) (m' i) ℝ} (hM : ∀ i, (M i).IsHermitian) :
    (Matrix.blockDiagonal' M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]
  congr 1
  funext i
  exact (hM i).eq

/-- Positive semidefiniteness of `Matrix.blockDiagonal' M` holds whenever every diagonal block
`M i` is positive semidefinite. -/
theorem posSemidef_blockDiagonal' {o : Type*} [DecidableEq o] [Finite o] {m' : o → Type*}
    [∀ i, Finite (m' i)] {M : ∀ i, Matrix (m' i) (m' i) ℝ} (hM : ∀ i, (M i).PosSemidef) :
    (Matrix.blockDiagonal' M).PosSemidef := by
  have := Fintype.ofFinite o
  have := fun i ↦ Fintype.ofFinite (m' i)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_blockDiagonal' fun i ↦ (hM i).isHermitian) fun z ↦ ?_
  rw [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hslice : (∑ u : m' i, star (z ⟨i, u⟩) * (Matrix.blockDiagonal' M *ᵥ z) ⟨i, u⟩) =
      star (fun u ↦ z ⟨i, u⟩) ⬝ᵥ (M i *ᵥ (fun u ↦ z ⟨i, u⟩)) := by
    simp [dotProduct, blockDiagonal'_mulVec]
  exact hslice ▸ (hM i).dotProduct_mulVec_nonneg (fun u ↦ z ⟨i, u⟩)

/-- Rank additivity for `Matrix.blockDiagonal'`: over `ℝ`, the rank of `Matrix.blockDiagonal' M`
equals `∑ i, (M i).rank`. -/
theorem rank_blockDiagonal' {o : Type*} [DecidableEq o] [Fintype o]
    {m' n' : o → Type*} [∀ i, Finite (m' i)] [∀ i, Fintype (n' i)]
    (M : ∀ i, Matrix (m' i) (n' i) ℝ) :
    (Matrix.blockDiagonal' M).rank = ∑ i : o, (M i).rank := by
  have := fun i ↦ Fintype.ofFinite (m' i)
  let eDom : ((Σ i, n' i) → ℝ) ≃ₗ[ℝ] (∀ i, n' i → ℝ) :=
    { toFun := fun x i v ↦ x ⟨i, v⟩
      invFun := fun y p ↦ y p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eCod : ((Σ i, m' i) → ℝ) ≃ₗ[ℝ] (∀ i, m' i → ℝ) :=
    { toFun := fun x i u ↦ x ⟨i, u⟩
      invFun := fun y p ↦ y p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let piLin : (∀ i, n' i → ℝ) →ₗ[ℝ] (∀ i, m' i → ℝ) :=
    LinearMap.pi fun i ↦ (M i).mulVecLin.comp (LinearMap.proj i)
  have hcomp :
      (eCod : ((Σ i, m' i) → ℝ) →ₗ[ℝ] (∀ i, m' i → ℝ)) ∘ₗ (Matrix.blockDiagonal' M).mulVecLin =
        piLin ∘ₗ (eDom : ((Σ i, n' i) → ℝ) →ₗ[ℝ] (∀ i, n' i → ℝ)) := by
    ext z i u
    change (Matrix.blockDiagonal' M *ᵥ z) ⟨i, u⟩ = (M i *ᵥ (fun v ↦ z ⟨i, v⟩)) u
    exact blockDiagonal'_mulVec M z i u
  have hrange_pi :
      LinearMap.range piLin = Submodule.pi Set.univ fun i ↦ LinearMap.range (M i).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, rfl⟩ i
      exact ⟨x i, rfl⟩
    · intro h
      choose x hx using h
      exact ⟨x, funext fun i ↦ hx i⟩
  have hrange :
      (LinearMap.range (Matrix.blockDiagonal' M).mulVecLin).map
          (eCod : ((Σ i, m' i) → ℝ) →ₗ[ℝ] (∀ i, m' i → ℝ)) =
        Submodule.pi Set.univ fun i ↦ LinearMap.range (M i).mulVecLin := by
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ eDom.range, hrange_pi]
  let p : ∀ i, Submodule ℝ (m' i → ℝ) := fun i ↦ LinearMap.range (M i).mulVecLin
  let ePi : ↥(Submodule.pi (Set.univ : Set o) p) ≃ₗ[ℝ] (∀ i, p i) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpi_finrank : Module.finrank ℝ (∀ i, p i) = ∑ i : o, Module.finrank ℝ (p i) :=
    @Module.finrank_pi_fintype ℝ _ _ o _ (fun i ↦ p i) _ _
      (fun i ↦ Module.Free.of_divisionRing ℝ (p i))
      (fun i ↦ Module.Finite.of_injective (p i).subtype Subtype.val_injective)
  calc
    (Matrix.blockDiagonal' M).rank
        = Module.finrank ℝ (LinearMap.range (Matrix.blockDiagonal' M).mulVecLin) := rfl
    _ = Module.finrank ℝ
          ((LinearMap.range (Matrix.blockDiagonal' M).mulVecLin).map
            (eCod : ((Σ i, m' i) → ℝ) →ₗ[ℝ] (∀ i, m' i → ℝ))) :=
        (eCod.finrank_map_eq _).symm
    _ = Module.finrank ℝ ↥(Submodule.pi Set.univ p) := by rw [hrange]
    _ = Module.finrank ℝ (∀ i, p i) := ePi.finrank_eq
    _ = ∑ i : o, Module.finrank ℝ (p i) := hpi_finrank
    _ = ∑ i : o, (M i).rank := rfl

/-- The Drazin inverse of a block-diagonal Hermitian matrix `Matrix.blockDiagonal' M` is
`Matrix.blockDiagonal' (fun i ↦ drazinInverse (M i))`. -/
theorem drazinInverse_blockDiagonal' {o : Type*} [DecidableEq o] [Fintype o]
    {m' : o → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    {M : ∀ i, Matrix (m' i) (m' i) ℝ} (hM : ∀ i, (M i).IsHermitian) :
    drazinInverse (Matrix.blockDiagonal' M) =
      Matrix.blockDiagonal' (fun i ↦ drazinInverse (M i)) := by
  have hg := fun i ↦ isDrazinInverseOf_one_iff_mul_and_comm.mp
    (hM i).isGroupInvertible.isDrazinInverseOf_drazinInverse
  refine (eq_drazinInverse_of_group_inverse ?_ ?_ ?_).symm
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i; exact (hg i).1
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i; exact (hg i).2.1
  · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i; exact (hg i).2.2

/-- All-ones quadratic form of `drazinInverse (Matrix.blockDiagonal' M)` equals the sum of the
block all-ones quadratic forms. -/
theorem dotProduct_drazinInverse_blockDiagonal'_allOnes {o : Type*} [DecidableEq o] [Fintype o]
    {m' : o → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    {M : ∀ i, Matrix (m' i) (m' i) ℝ} (hM : ∀ i, (M i).IsHermitian) :
    allOnes (Σ i, m' i) ⬝ᵥ
        (drazinInverse (Matrix.blockDiagonal' M) *ᵥ allOnes (Σ i, m' i)) =
      ∑ i : o, allOnes (m' i) ⬝ᵥ (drazinInverse (M i) *ᵥ allOnes (m' i)) := by
  rw [drazinInverse_blockDiagonal' hM, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmv : (Matrix.blockDiagonal' (fun i ↦ drazinInverse (M i)) *ᵥ allOnes (Σ i, m' i)) ⟨i, u⟩ =
      (drazinInverse (M i) *ᵥ allOnes (m' i)) u := by
    rw [blockDiagonal'_mulVec]
    rfl
  rw [allOnes_apply, allOnes_apply, hmv]

end BlockCalculus

/-! ### 2. Disjoint Graph Sums and Connected-Component Decomposition -/

section DisjointSumsAndComponents

/-- The disjoint union of `k` copies of a graph `G : SimpleGraph (Fin n)` together with a
complete graph `K_q`, represented on `(Fin k × Fin n) ⊕ Fin q`. -/
def disjointReplicatePlusComplete {n : ℕ} (G : SimpleGraph (Fin n)) (k q : ℕ) :
    SimpleGraph ((Fin k × Fin n) ⊕ Fin q) where
  Adj u v := match u, v with
    | Sum.inl (i, x), Sum.inl (j, y) => i = j ∧ G.Adj x y
    | Sum.inr a, Sum.inr b => a ≠ b
    | _, _ => False
  symm := ⟨by
    rintro (⟨i, x⟩ | a) (⟨j, y⟩ | b) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact False.elim h
    · exact False.elim h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (⟨i, x⟩ | a) h
    · exact G.loopless.irrefl x h.2
    · exact h rfl⟩

/-- Adjacency characterization within the `k` copies of `G` in `disjointReplicatePlusComplete`. -/
@[simp]
theorem disjointReplicatePlusComplete_adj_inl_inl {n : ℕ} (G : SimpleGraph (Fin n)) (k q : ℕ)
    (i j : Fin k) (x y : Fin n) :
    (disjointReplicatePlusComplete G k q).Adj (Sum.inl (i, x)) (Sum.inl (j, y)) ↔
      i = j ∧ G.Adj x y :=
  Iff.rfl

/-- Adjacency characterization within the complete component `K_q` of
`disjointReplicatePlusComplete`. -/
@[simp]
theorem disjointReplicatePlusComplete_adj_inr_inr {n : ℕ} (G : SimpleGraph (Fin n)) (k q : ℕ)
    (a b : Fin q) :
    (disjointReplicatePlusComplete G k q).Adj (Sum.inr a) (Sum.inr b) ↔ a ≠ b :=
  Iff.rfl

/-- No edges join the `k`-replicate part and the `K_q` part of `disjointReplicatePlusComplete`. -/
@[simp]
theorem not_disjointReplicatePlusComplete_adj_inl_inr {n : ℕ} (G : SimpleGraph (Fin n))
    (k q : ℕ) (p : Fin k × Fin n) (a : Fin q) :
    ¬ (disjointReplicatePlusComplete G k q).Adj (Sum.inl p) (Sum.inr a) :=
  id

/-- No edges join the `K_q` part and the `k`-replicate part of `disjointReplicatePlusComplete`. -/
@[simp]
theorem not_disjointReplicatePlusComplete_adj_inr_inl {n : ℕ} (G : SimpleGraph (Fin n))
    (k q : ℕ) (a : Fin q) (p : Fin k × Fin n) :
    ¬ (disjointReplicatePlusComplete G k q).Adj (Sum.inr a) (Sum.inl p) :=
  id

/-- Decidability of adjacency in `disjointReplicatePlusComplete G k q` from that of `G`. -/
instance instDecidableRelDisjointReplicatePlusCompleteAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k q : ℕ) :
    DecidableRel (disjointReplicatePlusComplete G k q).Adj :=
  fun u v ↦ match u, v with
    | Sum.inl (i, x), Sum.inl (j, y) =>
        decidable_of_iff (i = j ∧ G.Adj x y)
          (disjointReplicatePlusComplete_adj_inl_inl G k q i j x y).symm
    | Sum.inl p, Sum.inr a =>
        decidable_of_iff False ⟨fun h ↦ h.elim,
          (not_disjointReplicatePlusComplete_adj_inl_inr G k q p a).elim⟩
    | Sum.inr a, Sum.inl p =>
        decidable_of_iff False ⟨fun h ↦ h.elim,
          (not_disjointReplicatePlusComplete_adj_inr_inl G k q a p).elim⟩
    | Sum.inr a, Sum.inr b =>
        decidable_of_iff (a ≠ b) (disjointReplicatePlusComplete_adj_inr_inr G k q a b).symm

private lemma completeGraph_adjMatrix_add_smul_one {q : ℕ} (μ : ℝ) :
    let K : SimpleGraph (Fin q) := SimpleGraph.completeGraph (Fin q)
    let MK : Matrix (Fin q) (Fin q) ℝ := K.adjMatrix ℝ + μ • 1
    MK = allOnesMatrix (Fin q) + (μ - 1) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  intro K MK
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [MK, K, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.irrefl, ↓reduceIte, Matrix.one_apply_eq, allOnesMatrix_apply, smul_eq_mul,
      mul_one, zero_add]
    ring
  · simp [MK, K, hab]

/-- Matrix, rank, range, and positivity properties of `disjointReplicatePlusComplete G k q` for
`1 < μ`. -/
theorem disjointReplicatePlusComplete_spectral_props {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {μ : ℝ} (hμ : 1 < μ)
    (hpsd : (G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hmem : allOnes (Fin n) ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec)
    (k q : ℕ) :
    let H := disjointReplicatePlusComplete G k q
    let MH : Matrix ((Fin k × Fin n) ⊕ Fin q) ((Fin k × Fin n) ⊕ Fin q) ℝ := H.adjMatrix ℝ + μ • 1
    let MG : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ + μ • 1
    MH.PosSemidef ∧
      allOnes ((Fin k × Fin n) ⊕ Fin q) ∈ Set.range MH.mulVec ∧
      MH.rank = k * MG.rank + q := by
  classical
  intro H MH MG
  let eL : Fin k × Fin n ≃ Σ _ : Fin k, Fin n := (Equiv.sigmaEquivProd (Fin k) (Fin n)).symm
  let e : ((Fin k × Fin n) ⊕ Fin q) ≃ (Σ _ : Fin k, Fin n) ⊕ Fin q :=
    Equiv.sumCongr eL (Equiv.refl (Fin q))
  let MRep : Matrix (Σ _ : Fin k, Fin n) (Σ _ : Fin k, Fin n) ℝ :=
    Matrix.blockDiagonal' (fun _ : Fin k ↦ MG)
  let K : SimpleGraph (Fin q) := SimpleGraph.completeGraph (Fin q)
  let MK : Matrix (Fin q) (Fin q) ℝ := K.adjMatrix ℝ + μ • 1
  have hMH_re : MH.reindex e e = Matrix.fromBlocks MRep 0 0 MK := by
    ext (⟨i, x⟩ | a) (⟨j, y⟩ | b)
    · have hinl : e.symm (Sum.inl ⟨i, x⟩) = Sum.inl (i, x) := rfl
      have hjl : e.symm (Sum.inl ⟨j, y⟩) = Sum.inl (j, y) := rfl
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hinl, hjl,
        Matrix.fromBlocks_apply₁₁]
      by_cases hij : i = j
      · subst hij
        by_cases hxy : x = y
        · subst hxy
          simp [MH, H, MRep, MG]
        · have hne : (Sum.inl (i, x) : (Fin k × Fin n) ⊕ Fin q) ≠ Sum.inl (i, y) := fun h ↦
            hxy (congrArg Prod.snd (Sum.inl.inj h))
          simp [MH, H, MRep, MG, hxy, hne]
      · have hne : (Sum.inl (i, x) : (Fin k × Fin n) ⊕ Fin q) ≠ Sum.inl (j, y) := fun h ↦
          hij (congrArg Prod.fst (Sum.inl.inj h))
        simp [MH, H, MRep, MG, hij, hne, Matrix.blockDiagonal'_apply_ne]
    · have hinl : e.symm (Sum.inl ⟨i, x⟩) = Sum.inl (i, x) := rfl
      have hbr : e.symm (Sum.inr b) = Sum.inr b := rfl
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hinl, hbr,
        Matrix.fromBlocks_apply₁₂]
      simp [MH, H]
    · have har : e.symm (Sum.inr a) = Sum.inr a := rfl
      have hjl : e.symm (Sum.inl ⟨j, y⟩) = Sum.inl (j, y) := rfl
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, har, hjl,
        Matrix.fromBlocks_apply₂₁]
      simp [MH, H]
    · have har : e.symm (Sum.inr a) = Sum.inr a := rfl
      have hbr : e.symm (Sum.inr b) = Sum.inr b := rfl
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, har, hbr,
        Matrix.fromBlocks_apply₂₂]
      by_cases hab : a = b
      · subst hab; simp [MH, H, MK, K]
      · have hne : (Sum.inr a : (Fin k × Fin n) ⊕ Fin q) ≠ Sum.inr b := fun h ↦
          hab (Sum.inr.inj h)
        simp [MH, H, MK, K, hab, hne]
  have hMRep_psd : MRep.PosSemidef := posSemidef_blockDiagonal' fun _ ↦ hpsd
  have hMK_eq : MK = allOnesMatrix (Fin q) + (μ - 1) • (1 : Matrix (Fin q) (Fin q) ℝ) :=
    completeGraph_adjMatrix_add_smul_one μ
  have hMK_pd : MK.PosDef := by
    rw [hMK_eq, add_comm]
    have h1_psd : (allOnesMatrix (Fin q)).PosSemidef := by
      rw [← vecMulVec_allOnes]
      simpa [Pi.star_def, star_trivial] using
        Matrix.posSemidef_vecMulVec_self_star (allOnes (Fin q))
    have h2_pd : ((μ - 1) • (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (sub_pos.mpr hμ)
    exact h2_pd.add_posSemidef h1_psd
  have hMK_psd : MK.PosSemidef := hMK_pd.posSemidef
  have hMK_unit : IsUnit MK := hMK_pd.isUnit
  have hMK_rank : MK.rank = q := by
    rw [Matrix.rank_of_isUnit MK hMK_unit, Fintype.card_fin]
  have hblk_psd :
      (Matrix.fromBlocks MRep (0 : Matrix _ (Fin q) ℝ) (0 : Matrix (Fin q) _ ℝ) MK).PosSemidef :=
    posSemidef_fromBlocks_zero hMRep_psd hMK_psd
  have hMH_psd : MH.PosSemidef := by
    have hsub : (MH.reindex e e).submatrix e e = MH := by
      ext u v; simp [Matrix.reindex_apply]
    rw [← hsub]
    exact (hMH_re ▸ hblk_psd).submatrix e
  have hMRep_mem : allOnes (Σ _ : Fin k, Fin n) ∈ Set.range MRep.mulVec := by
    rw [mem_range_blockDiagonal'_mulVec_iff]
    intro _
    exact hmem
  have hMK_mem : allOnes (Fin q) ∈ Set.range MK.mulVec := by
    refine ⟨MK⁻¹ *ᵥ allOnes (Fin q), ?_⟩
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv MK ((Matrix.isUnit_iff_isUnit_det MK).mp hMK_unit),
      Matrix.one_mulVec]
  have hblk_mem : allOnes ((Σ _ : Fin k, Fin n) ⊕ Fin q) ∈ Set.range
      (Matrix.fromBlocks MRep (0 : Matrix _ (Fin q) ℝ) (0 : Matrix (Fin q) _ ℝ) MK).mulVec := by
    rcases hMRep_mem with ⟨x₁, hx₁⟩
    rcases hMK_mem with ⟨x₂, hx₂⟩
    refine ⟨Sum.elim x₁ x₂, ?_⟩
    rw [Matrix.fromBlocks_mulVec]
    ext (p | a)
    · simpa [Function.comp_def] using congrFun hx₁ p
    · simpa [Function.comp_def] using congrFun hx₂ a
  have hMH_mem : allOnes ((Fin k × Fin n) ⊕ Fin q) ∈ Set.range MH.mulVec := by
    rw [← hMH_re] at hblk_mem
    rcases hblk_mem with ⟨y, hy⟩
    refine ⟨y ∘ e, funext fun u ↦ ?_⟩
    have hu := congrFun hy (e u)
    have hsum : (MH.reindex e e *ᵥ y) (e u) = (MH *ᵥ (y ∘ e)) u := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply, Equiv.symm_apply_apply]
      exact Fintype.sum_equiv e.symm (fun i ↦ MH u (e.symm i) * y i)
        (fun j ↦ MH u j * y (e j)) (fun i ↦ by simp)
    rw [← hsum]
    exact hu.trans (allOnes_apply _ _)
  have hMH_rank : MH.rank = k * MG.rank + q := by
    have hre : (MH.reindex e e).rank = MH.rank := by
      rw [Matrix.reindex_apply]
      exact Matrix.rank_submatrix MH e.symm e.symm
    rw [← hre, hMH_re, Matrix.rank_fromBlocks_zero, rank_blockDiagonal', Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hMK_rank]
  exact ⟨hMH_psd, hMH_mem, hMH_rank⟩

/-- Equivalence between `V` and the disjoint union of vertex subtypes over all connected
components of `G`, reindexing `G.adjMatrix ℝ + μ • 1` to the block-diagonal matrix of component
matrices `(G.induce c.supp).adjMatrix ℝ + μ • 1`. -/
theorem adjMatrix_add_smul_one_eq_blockDiagonal' {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ)
    [DecidableEq G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, DecidableRel (G.induce c.supp).Adj] :
    let e := G.verticesEquivSigmaConnectedComponent
    let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
    let Mcomp : ∀ c : G.ConnectedComponent, Matrix c c ℝ :=
      fun c ↦ (G.induce c.supp).adjMatrix ℝ + μ • 1
    M.reindex e e = Matrix.blockDiagonal' Mcomp := by
  intro e M Mcomp
  ext ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have he_symm : ∀ (c : G.ConnectedComponent) (u : c), e.symm ⟨c, u⟩ = u.1 := fun _ _ ↦ rfl
  rw [he_symm c₁ u₁, he_symm c₂ u₂]
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases hu : u₁ = u₂
    · subst hu
      simp [M, Mcomp]
    · have hu_val : u₁.1 ≠ u₂.1 := fun h ↦ hu (Subtype.ext h)
      simp [M, Mcomp, hu, hu_val]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc]
    have hne : u₁.1 ≠ u₂.1 := by
      intro heq
      have hc1 : G.connectedComponentMk u₁.1 = c₁ := u₁.2
      have hc2 : G.connectedComponentMk u₂.1 = c₂ := u₂.2
      rw [heq, hc2] at hc1
      exact hc hc1.symm
    have hnadj : ¬ G.Adj u₁.1 u₂.1 := by
      intro hadj
      have hsame := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      have hc1 : G.connectedComponentMk u₁.1 = c₁ := u₁.2
      have hc2 : G.connectedComponentMk u₂.1 = c₂ := u₂.2
      rw [hc1, hc2] at hsame
      exact hc hsame
    simp [M, hne, hnadj]

end DisjointSumsAndComponents

/-! ### 3. Polynomial Finiteness Bound -/

section PolynomialFinitenessBound

/-- General finiteness bound: any finite graph `G` with `(G.adjMatrix ℝ + μ • 1).PosSemidef`,
`1 < μ`, and rank at most `r` has at most `1 + r + r * r` vertices. -/
theorem card_le_of_posSemidef_rank_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : 1 < μ) {r : ℕ}
    (hpsd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (hr : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank ≤ r) :
    Fintype.card V ≤ 1 + r + r * r := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  let B : Matrix V V ℝ := μ⁻¹ • (G.adjMatrix ℝ + μ • 1)
  have hB_psd : B.PosSemidef := hpsd.smul (inv_pos.mpr hμ_pos).le
  have hB_rank : B.rank ≤ r := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hμ_pos.ne'))]
    exact hr
  have hdiag : ∀ v : V, B v v = 1 := fun v ↦ by
    simp [B, hμ_pos.ne']
  have hoff : ∀ u v : V, u ≠ v → B u v = μ⁻¹ ∨ B u v = 0 := fun u v huv ↦ by
    simp only [B, Matrix.smul_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
      Matrix.one_apply_ne huv, smul_eq_mul, mul_zero, add_zero]
    split_ifs <;> simp
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  obtain ⟨S, _, hS_code, hS_card, _⟩ :=
    exists_isSphericalCode_of_posSemidef hinv_lt zero_lt_one B hB_psd hB_rank hdiag hoff
  rw [← hS_card]
  exact card_le_of_isSphericalCode hinv_lt zero_lt_one hS_code

end PolynomialFinitenessBound

/-! ### 4. Connected Induced Subgraphs of Every Valid Size -/

section ConnectedInduce

/-- Every finite connected graph on `V` admits, for every `1 ≤ m ≤ Fintype.card V`, a vertex
subset `S : Finset V` of cardinality `m` whose induced subgraph `G.induce (S : Set V)` is
connected. -/
theorem exists_connected_induce_card_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Connected := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  clear hm1
  induction k with
  | zero =>
    obtain ⟨v₀⟩ := hG.nonempty
    refine ⟨{v₀}, Finset.card_singleton v₀, ?_⟩
    exact @SimpleGraph.Connected.of_subsingleton _ _
      ⟨⟨v₀, Finset.mem_singleton_self v₀⟩⟩
      ⟨fun a b ↦ Subtype.ext
        ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  | succ k ih =>
    obtain ⟨S, hS_card, hS_conn⟩ := ih (by omega)
    have hlt : S.card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, hS_card]; exact hm2
    have hnot_univ : S ≠ Finset.univ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    obtain ⟨v, hv_not⟩ : ∃ v : V, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨⟨u, hu⟩⟩ := hS_conn.nonempty
    obtain ⟨p, _⟩ := hG.exists_isPath v u
    have hex : ∃ i : ℕ, i < p.length ∧ p.getVert i ∉ S ∧ p.getVert (i + 1) ∈ S := by
      let f : ℕ → Bool := fun i ↦ decide (p.getVert i ∈ S)
      have hf0 : f 0 = false := by simp [f, p.getVert_zero, hv_not]
      have hflen : f p.length = true := by simpa [f, p.getVert_length] using hu
      have hstep :
          ∀ n : ℕ, (n ≤ p.length → f n = true →
            ∃ i < n, f i = false ∧ f (i + 1) = true) := by
        intro n
        induction n with
        | zero => intro _ hz; rw [hf0] at hz; exact (Bool.false_ne_true hz).elim
        | succ n ihn =>
          intro hle hsn
          by_cases hfn : f n = false
          · exact ⟨n, Nat.lt_succ_self n, hfn, hsn⟩
          · have hfn_true : f n = true := Bool.eq_true_of_not_eq_false hfn
            obtain ⟨i, hi_lt, hi1, hi2⟩ := ihn (Nat.le_of_succ_le hle) hfn_true
            exact ⟨i, hi_lt.trans (Nat.lt_succ_self n), hi1, hi2⟩
      obtain ⟨i, hi_lt, hi1, hi2⟩ := hstep p.length le_rfl hflen
      exact ⟨i, hi_lt, by simpa [f] using hi1, by simpa [f] using hi2⟩
    obtain ⟨i, hi_lt, hvi_not, hvi1_mem⟩ := hex
    let w := p.getVert i
    let z := p.getVert (i + 1)
    have hadj : G.Adj w z := p.adj_getVert_succ hi_lt
    refine ⟨insert w S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvi_not, hS_card]
    · rw [SimpleGraph.connected_iff]
      refine ⟨?_, ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self w S)⟩⟩⟩
      intro ⟨a, ha⟩ ⟨b, hb⟩
      have hreach_z : ∀ c (hc : c ∈ (insert w S : Finset V)),
          (G.induce ((insert w S : Finset V) : Set V)).Reachable ⟨c, Finset.mem_coe.mpr hc⟩
            ⟨z, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hvi1_mem)⟩ := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcS
        · exact SimpleGraph.Adj.reachable hadj
        · have hr : (G.induce (S : Set V)).Reachable ⟨c, hcS⟩ ⟨z, hvi1_mem⟩ :=
            hS_conn.preconnected ⟨c, hcS⟩ ⟨z, hvi1_mem⟩
          let incl : G.induce (S : Set V) →g G.induce ((insert w S : Finset V) : Set V) :=
            { toFun := fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem x.2)⟩
              map_rel' := id }
          exact hr.map incl
      exact (hreach_z a (Finset.mem_coe.mp ha)).trans (hreach_z b (Finset.mem_coe.mp hb)).symm

end ConnectedInduce

/-! ### 5. Spectral Graph Family `𝒢_{μ, r}` and Extremal Sizes `N(r, p, μ)`, `N*(r, p, μ)` -/

section Section5Defs

/-- Membership in the spectral graph family `𝒢_{μ, r}`: a graph `G` is connected, `A_G + μ I` is
positive semidefinite, `allOnes V ∈ Set.range (A_G + μ I).mulVec`, and
`rank (A_G + μ I) ≤ r`. -/
def IsInSpectralFamily {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (r : ℕ) : Prop :=
  G.Connected ∧
    (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef ∧
    allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec ∧
    (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank ≤ r

/-- Definitional characterization of `IsInSpectralFamily`. -/
theorem isInSpectralFamily_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (r : ℕ) :
    IsInSpectralFamily G μ r ↔
      G.Connected ∧
        (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef ∧
        allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec ∧
        (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank ≤ r :=
  Iff.rfl

private lemma adjMatrix_add_smul_one_reindex {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (μ : ℝ) :
    (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).reindex e.toEquiv e.toEquiv =
      H.adjMatrix ℝ + μ • (1 : Matrix W W ℝ) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
    have hadj : G.Adj (e.symm u) (e.symm v) ↔ H.Adj u v := e.symm.map_rel_iff
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul]
    have h1_lhs : (1 : Matrix V V ℝ) (e.symm u) (e.symm v) = 0 := Matrix.one_apply_ne huv'
    have h1_rhs : (1 : Matrix W W ℝ) u v = 0 := Matrix.one_apply_ne huv
    change (if G.Adj (e.symm u) (e.symm v) then 1 else 0) +
        μ * (1 : Matrix V V ℝ) (e.symm u) (e.symm v) =
      (if H.Adj u v then 1 else 0) + μ * (1 : Matrix W W ℝ) u v
    rw [h1_lhs, h1_rhs, mul_zero, add_zero, add_zero]
    simp only [hadj]

/-- Graph isomorphism invariance for `PosSemidef`, column-space membership of `allOnes`, rank,
and quadratic form of `drazinInverse` for `A_G + μ I`. -/
theorem adjMatrix_add_smul_one_transfer {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) :
    let MG : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
    let MH : Matrix W W ℝ := H.adjMatrix ℝ + μ • 1
    (MG.PosSemidef ↔ MH.PosSemidef) ∧
      (allOnes V ∈ Set.range MG.mulVec ↔ allOnes W ∈ Set.range MH.mulVec) ∧
      MG.rank = MH.rank ∧
      allOnes V ⬝ᵥ (drazinInverse MG *ᵥ allOnes V) =
        allOnes W ⬝ᵥ (drazinInverse MH *ᵥ allOnes W) := by
  intro MG MH
  have hre : MG.reindex e.toEquiv e.toEquiv = MH := adjMatrix_add_smul_one_reindex e μ
  have hre_symm : MH.reindex e.toEquiv.symm e.toEquiv.symm = MG :=
    adjMatrix_add_smul_one_reindex e.symm μ
  have hpsd : MG.PosSemidef ↔ MH.PosSemidef := by
    constructor
    · intro h
      rw [← hre]
      exact h.submatrix e.symm
    · intro h
      rw [← hre_symm]
      exact h.submatrix e.toEquiv
  have hmem : allOnes V ∈ Set.range MG.mulVec ↔ allOnes W ∈ Set.range MH.mulVec := by
    constructor
    · rintro ⟨y, hy⟩
      rw [← hre]
      refine ⟨y ∘ e.symm, funext fun w ↦ ?_⟩
      have hsum : (MG.reindex e.toEquiv e.toEquiv *ᵥ (y ∘ e.symm)) w = (MG *ᵥ y) (e.symm w) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply]
        exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      rw [hsum, congrFun hy (e.symm w)]
      rfl
    · rintro ⟨y, hy⟩
      rw [← hre_symm]
      refine ⟨y ∘ e.toEquiv, funext fun v ↦ ?_⟩
      have hsum : (MH.reindex e.toEquiv.symm e.toEquiv.symm *ᵥ (y ∘ e.toEquiv)) v =
          (MH *ᵥ y) (e v) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply]
        exact Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl
      rw [hsum, congrFun hy (e v)]
      rfl
  have hrk : MG.rank = MH.rank := by
    rw [← hre, Matrix.reindex_apply, Matrix.rank_submatrix]
  have hquad : allOnes V ⬝ᵥ (drazinInverse MG *ᵥ allOnes V) =
      allOnes W ⬝ᵥ (drazinInverse MH *ᵥ allOnes W) := by
    rw [← hre, drazinInverse_reindex]
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      allOnes_apply, one_mul, mul_one]
    symm
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
  exact ⟨hpsd, hmem, hrk, hquad⟩

/-- Invariance of `IsInSpectralFamily` under graph isomorphism. -/
theorem Iso.isInSpectralFamily_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) (r : ℕ) :
    IsInSpectralFamily G μ r ↔ IsInSpectralFamily H μ r := by
  obtain ⟨hpsd, hmem, hrk, _⟩ := adjMatrix_add_smul_one_transfer e μ
  simp only [isInSpectralFamily_def, e.connected_iff, hpsd, hmem, hrk]

/-- Extremal graph size `N(r, p, μ)`: maximum number of vertices of a finite graph `G` with
`A_G + μ I` positive semidefinite, `allOnes ∈ Set.range (A_G + μ I).mulVec`,
`rank (A_G + μ I) ≤ r`, and `allOnes ⬝ᵥ (drazinInverse (A_G + μ I) *ᵥ allOnes) < p`. -/
noncomputable def maxSpectralSize (r : ℕ) (p μ : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
    let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
    M.PosSemidef ∧
      allOnes (Fin n) ∈ Set.range M.mulVec ∧
      M.rank ≤ r ∧
      allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p}

/-- Extremal graph size `N*(r, p, μ)`: maximum number of vertices of a finite graph `G` with
`A_G + μ I` positive semidefinite, `allOnes ∈ Set.range (A_G + μ I).mulVec`,
`rank (A_G + μ I) ≤ r`, and `allOnes ⬝ᵥ (drazinInverse (A_G + μ I) *ᵥ allOnes) = p`. -/
noncomputable def maxSpectralSizeEq (r : ℕ) (p μ : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
    let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
    M.PosSemidef ∧
      allOnes (Fin n) ∈ Set.range M.mulVec ∧
      M.rank ≤ r ∧
      allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) = p}

/-- Definitional expansion of `maxSpectralSize`. -/
theorem maxSpectralSize_def (r : ℕ) (p μ : ℝ) :
    maxSpectralSize r p μ =
      sSup {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
        M.PosSemidef ∧
          allOnes (Fin n) ∈ Set.range M.mulVec ∧
          M.rank ≤ r ∧
          allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p} :=
  rfl

/-- Definitional expansion of `maxSpectralSizeEq`. -/
theorem maxSpectralSizeEq_def (r : ℕ) (p μ : ℝ) :
    maxSpectralSizeEq r p μ =
      sSup {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
        M.PosSemidef ∧
          allOnes (Fin n) ∈ Set.range M.mulVec ∧
          M.rank ≤ r ∧
          allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) = p} :=
  rfl

/-- Boundedness above of the defining vertex-count set for `maxSpectralSize` when `1 < μ`. -/
theorem bddAbove_maxSpectralSize (r : ℕ) (p : ℝ) {μ : ℝ} (hμ : 1 < μ) :
    BddAbove {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
      M.PosSemidef ∧
        allOnes (Fin n) ∈ Set.range M.mulVec ∧
        M.rank ≤ r ∧
        allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p} := by
  refine ⟨1 + r + r * r, ?_⟩
  rintro n ⟨G, instG, hpsd, _, hr, _⟩
  simpa using card_le_of_posSemidef_rank_le G hμ hpsd hr

/-- Boundedness above of the defining vertex-count set for `maxSpectralSizeEq` when `1 < μ`. -/
theorem bddAbove_maxSpectralSizeEq (r : ℕ) (p : ℝ) {μ : ℝ} (hμ : 1 < μ) :
    BddAbove {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
      M.PosSemidef ∧
        allOnes (Fin n) ∈ Set.range M.mulVec ∧
        M.rank ≤ r ∧
        allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) = p} := by
  refine ⟨1 + r + r * r, ?_⟩
  rintro n ⟨G, instG, hpsd, _, hr, _⟩
  simpa using card_le_of_posSemidef_rank_le G hμ hpsd hr

/-- Any finite graph satisfying the strict quadratic-form spectral conditions has cardinality at
most `maxSpectralSize r p μ`. -/
theorem card_le_maxSpectralSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} {p μ : ℝ} (hμ : 1 < μ)
    (hpsd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (hmem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (hr : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank ≤ r)
    (hdot : allOnes V ⬝ᵥ
      (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) < p) :
    Fintype.card V ≤ maxSpectralSize r p μ := by
  classical
  rw [maxSpectralSize_def]
  refine le_csSup (bddAbove_maxSpectralSize r p hμ) ?_
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change (G.map e.toEmbedding).Adj (e u) (e v) ↔ G.Adj u v
        rw [SimpleGraph.map_adj]
        exact ⟨by rintro ⟨x, y, hxy, hx, hy⟩; rw [← e.injective hx, ← e.injective hy]; exact hxy,
          fun h ↦ ⟨u, v, h, rfl, rfl⟩⟩ }
  obtain ⟨hpsd', hmem', hrk', hquad'⟩ := adjMatrix_add_smul_one_transfer iso μ
  have hpsd'' := hpsd'.mp hpsd
  have hmem'' := hmem'.mp hmem
  have hr'' : (H.adjMatrix ℝ + μ • (1 : Matrix _ _ ℝ)).rank ≤ r := hrk' ▸ hr
  have hdot'' :
      allOnes _ ⬝ᵥ (drazinInverse (H.adjMatrix ℝ + μ • (1 : Matrix _ _ ℝ)) *ᵥ allOnes _) < p :=
    hquad' ▸ hdot
  exact ⟨H, inferInstance, hpsd'', hmem'', hr'', hdot''⟩

/-- Any finite graph satisfying the equality quadratic-form spectral conditions has cardinality at
most `maxSpectralSizeEq r p μ`. -/
theorem card_le_maxSpectralSizeEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} {p μ : ℝ} (hμ : 1 < μ)
    (hpsd : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef)
    (hmem : allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec)
    (hr : (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank ≤ r)
    (hdot : allOnes V ⬝ᵥ
      (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)) *ᵥ allOnes V) = p) :
    Fintype.card V ≤ maxSpectralSizeEq r p μ := by
  classical
  rw [maxSpectralSizeEq_def]
  refine le_csSup (bddAbove_maxSpectralSizeEq r p hμ) ?_
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change (G.map e.toEmbedding).Adj (e u) (e v) ↔ G.Adj u v
        rw [SimpleGraph.map_adj]
        exact ⟨by rintro ⟨x, y, hxy, hx, hy⟩; rw [← e.injective hx, ← e.injective hy]; exact hxy,
          fun h ↦ ⟨u, v, h, rfl, rfl⟩⟩ }
  obtain ⟨hpsd', hmem', hrk', hquad'⟩ := adjMatrix_add_smul_one_transfer iso μ
  have hpsd'' := hpsd'.mp hpsd
  have hmem'' := hmem'.mp hmem
  have hr'' : (H.adjMatrix ℝ + μ • (1 : Matrix _ _ ℝ)).rank ≤ r := hrk' ▸ hr
  have hdot'' :
      allOnes _ ⬝ᵥ (drazinInverse (H.adjMatrix ℝ + μ • (1 : Matrix _ _ ℝ)) *ᵥ allOnes _) = p :=
    hquad' ▸ hdot
  exact ⟨H, inferInstance, hpsd'', hmem'', hr'', hdot''⟩

private lemma bot_fin_zero_spectral_witness (r : ℕ) {p μ : ℝ} (hp : 0 < p) :
    let G : SimpleGraph (Fin 0) := ⊥
    let M : Matrix (Fin 0) (Fin 0) ℝ := G.adjMatrix ℝ + μ • 1
    M.PosSemidef ∧ allOnes (Fin 0) ∈ Set.range M.mulVec ∧ M.rank ≤ r ∧
      allOnes (Fin 0) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin 0)) < p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_adjMatrix_add_smul_one ⊥ μ) fun z ↦ ?_
    simp [Subsingleton.elim z 0]
  · exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
  · rw [Subsingleton.elim ((⊥ : SimpleGraph (Fin 0)).adjMatrix ℝ + μ • 1)
      (0 : Matrix (Fin 0) (Fin 0) ℝ), Matrix.rank_zero]
    exact Nat.zero_le r
  · simpa using hp

/-- Monotonicity of `maxSpectralSize r p μ` in the rank bound `r`. -/
theorem maxSpectralSize_mono_left {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (p : ℝ) {μ : ℝ} (hμ : 1 < μ) :
    maxSpectralSize r₁ p μ ≤ maxSpectralSize r₂ p μ := by
  by_cases hp : 0 < p
  · have hne : {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
        M.PosSemidef ∧
          allOnes (Fin n) ∈ Set.range M.mulVec ∧
          M.rank ≤ r₁ ∧
          allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p}.Nonempty :=
      ⟨0, ⊥, inferInstance, bot_fin_zero_spectral_witness r₁ hp⟩
    rw [maxSpectralSize_def, maxSpectralSize_def]
    refine csSup_le_csSup (bddAbove_maxSpectralSize r₂ p hμ) hne ?_
    rintro n ⟨G, instG, h1, h2, h3, h4⟩
    exact ⟨G, instG, h1, h2, h3.trans hr, h4⟩
  · have h_empty : {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
        M.PosSemidef ∧
          allOnes (Fin n) ∈ Set.range M.mulVec ∧
          M.rank ≤ r₁ ∧
          allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro G instG hpsd _ _ hlt
      have hnn := hpsd.dotProduct_drazinInverse_mulVec_nonneg (allOnes (Fin n))
      linarith
    rw [maxSpectralSize_def, h_empty, csSup_empty]
    exact Nat.zero_le _

/-- Monotonicity of `maxSpectralSize r p μ` in the quadratic-form bound `p`. -/
theorem maxSpectralSize_mono_right (r : ℕ) {p₁ p₂ μ : ℝ} (hp : p₁ ≤ p₂) (hμ : 1 < μ) :
    maxSpectralSize r p₁ μ ≤ maxSpectralSize r p₂ μ := by
  by_cases hp1 : 0 < p₁
  · have hne : {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
        M.PosSemidef ∧
          allOnes (Fin n) ∈ Set.range M.mulVec ∧
          M.rank ≤ r ∧
          allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p₁}.Nonempty :=
      ⟨0, ⊥, inferInstance, bot_fin_zero_spectral_witness r hp1⟩
    rw [maxSpectralSize_def, maxSpectralSize_def]
    refine csSup_le_csSup (bddAbove_maxSpectralSize r p₂ hμ) hne ?_
    rintro n ⟨G, instG, h1, h2, h3, h4⟩
    exact ⟨G, instG, h1, h2, h3, h4.trans_le hp⟩
  · have h_empty : {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
        M.PosSemidef ∧
          allOnes (Fin n) ∈ Set.range M.mulVec ∧
          M.rank ≤ r ∧
          allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p₁} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro G instG hpsd _ _ hlt
      have hnn := hpsd.dotProduct_drazinInverse_mulVec_nonneg (allOnes (Fin n))
      linarith
    rw [maxSpectralSize_def, h_empty, csSup_empty]
    exact Nat.zero_le _

/-- Monotonicity of `maxSpectralSizeEq r p μ` in the rank bound `r`. -/
theorem maxSpectralSizeEq_mono_left {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (p : ℝ) {μ : ℝ} (hμ : 1 < μ) :
    maxSpectralSizeEq r₁ p μ ≤ maxSpectralSizeEq r₂ p μ := by
  by_cases hne : ({n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
      M.PosSemidef ∧
        allOnes (Fin n) ∈ Set.range M.mulVec ∧
        M.rank ≤ r₁ ∧
        allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) = p}).Nonempty
  · rw [maxSpectralSizeEq_def, maxSpectralSizeEq_def]
    refine csSup_le_csSup (bddAbove_maxSpectralSizeEq r₂ p hμ) hne ?_
    rintro n ⟨G, instG, h1, h2, h3, h4⟩
    exact ⟨G, instG, h1, h2, h3.trans hr, h4⟩
  · rw [maxSpectralSizeEq_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

private lemma card_eq_zero_of_adjMatrix_add_smul_one_rank_le_zero {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {μ : ℝ} (hμ : 1 < μ)
    (hr : (G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank ≤ 0) : n = 0 := by
  have h0 : (G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank = 0 :=
    Nat.eq_zero_of_le_zero hr
  have hM0 : G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    ext i j
    have hi : ((G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin) (Pi.single j 1) =
        0 := by
      rw [h0]
      rfl
    have hii := congrFun hi i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply,
      eq_comm] using hii
  by_contra hpos
  have hn : 0 < n := Nat.pos_of_ne_zero hpos
  have hdiag := congrFun (congrFun hM0 ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.irrefl, ↓reduceIte, Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_add,
    Matrix.zero_apply] at hdiag
  linarith

/-- At rank bound `0`, `maxSpectralSize 0 p μ = 0` for `1 < μ`. -/
@[simp]
theorem maxSpectralSize_zero (p : ℝ) {μ : ℝ} (hμ : 1 < μ) : maxSpectralSize 0 p μ = 0 := by
  have hle : maxSpectralSize 0 p μ ≤ 0 := by
    rw [maxSpectralSize_def]
    by_cases hne : ({n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
        M.PosSemidef ∧
          allOnes (Fin n) ∈ Set.range M.mulVec ∧
          M.rank ≤ 0 ∧
          allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p}).Nonempty
    · refine csSup_le hne ?_
      rintro n ⟨G, instG, _, _, hr, _⟩
      exact (card_eq_zero_of_adjMatrix_add_smul_one_rank_le_zero G hμ hr).le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact le_rfl
  exact Nat.eq_zero_of_le_zero hle

/-- At rank bound `0`, `maxSpectralSizeEq 0 p μ = 0` for `1 < μ`. -/
@[simp]
theorem maxSpectralSizeEq_zero (p : ℝ) {μ : ℝ} (hμ : 1 < μ) : maxSpectralSizeEq 0 p μ = 0 := by
  have hle : maxSpectralSizeEq 0 p μ ≤ 0 := by
    rw [maxSpectralSizeEq_def]
    by_cases hne : ({n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
        M.PosSemidef ∧
          allOnes (Fin n) ∈ Set.range M.mulVec ∧
          M.rank ≤ 0 ∧
          allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) = p}).Nonempty
    · refine csSup_le hne ?_
      rintro n ⟨G, instG, _, _, hr, _⟩
      exact (card_eq_zero_of_adjMatrix_add_smul_one_rank_le_zero G hμ hr).le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact le_rfl
  exact Nat.eq_zero_of_le_zero hle

/-- Attainment of `maxSpectralSize r p μ` by a concrete finite graph on
`Fin (maxSpectralSize r p μ)` when `0 < p` and `1 < μ`. -/
theorem exists_graph_card_eq_maxSpectralSize {r : ℕ} {p μ : ℝ} (hp : 0 < p) (hμ : 1 < μ) :
    ∃ (G : SimpleGraph (Fin (maxSpectralSize r p μ))) (inst : DecidableRel G.Adj),
      let M : Matrix (Fin (maxSpectralSize r p μ)) (Fin (maxSpectralSize r p μ)) ℝ :=
        @SimpleGraph.adjMatrix ℝ (Fin (maxSpectralSize r p μ)) G inst _ _ + μ • 1
      M.PosSemidef ∧
        allOnes (Fin (maxSpectralSize r p μ)) ∈ Set.range M.mulVec ∧
        M.rank ≤ r ∧
        allOnes (Fin (maxSpectralSize r p μ)) ⬝ᵥ
          (drazinInverse M *ᵥ allOnes (Fin (maxSpectralSize r p μ))) < p := by
  have hne : ({n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
      M.PosSemidef ∧
        allOnes (Fin n) ∈ Set.range M.mulVec ∧
        M.rank ≤ r ∧
        allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < p}).Nonempty :=
    ⟨0, ⊥, inferInstance, bot_fin_zero_spectral_witness r hp⟩
  have hmem := Nat.sSup_mem hne (bddAbove_maxSpectralSize r p hμ)
  rw [← maxSpectralSize_def r p μ] at hmem
  exact hmem

/-- Attainment of `maxSpectralSizeEq r p μ` by a concrete finite graph on
`Fin (maxSpectralSizeEq r p μ)` when `1 < μ` and `0 < maxSpectralSizeEq r p μ`. -/
theorem exists_graph_card_eq_maxSpectralSizeEq {r : ℕ} {p μ : ℝ} (hμ : 1 < μ)
    (hpos : 0 < maxSpectralSizeEq r p μ) :
    ∃ (G : SimpleGraph (Fin (maxSpectralSizeEq r p μ))) (inst : DecidableRel G.Adj),
      let M : Matrix (Fin (maxSpectralSizeEq r p μ)) (Fin (maxSpectralSizeEq r p μ)) ℝ :=
        @SimpleGraph.adjMatrix ℝ (Fin (maxSpectralSizeEq r p μ)) G inst _ _ + μ • 1
      M.PosSemidef ∧
        allOnes (Fin (maxSpectralSizeEq r p μ)) ∈ Set.range M.mulVec ∧
        M.rank ≤ r ∧
        allOnes (Fin (maxSpectralSizeEq r p μ)) ⬝ᵥ
          (drazinInverse M *ᵥ allOnes (Fin (maxSpectralSizeEq r p μ))) = p := by
  have hne : ({n : ℕ | ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      let M : Matrix (Fin n) (Fin n) ℝ := @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1
      M.PosSemidef ∧
        allOnes (Fin n) ∈ Set.range M.mulVec ∧
        M.rank ≤ r ∧
        allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) = p}).Nonempty := by
    by_contra hempty
    rw [maxSpectralSizeEq_def, Set.not_nonempty_iff_eq_empty.mp hempty, csSup_empty] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hmem := Nat.sSup_mem hne (bddAbove_maxSpectralSizeEq r p hμ)
  rw [← maxSpectralSizeEq_def r p μ] at hmem
  exact hmem

end Section5Defs

end Papers.arxiv_2402_11787
