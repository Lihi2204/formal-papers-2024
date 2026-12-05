module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Neuberger, Nándor Sieben, James W.
   Swift, "Invariant Polydiagonal Subspaces of Matrices and Constraint Programming",
   arXiv:2411.10904, https://arxiv.org/abs/2411.10904. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2411_10904.Defs
public import Papers.arxiv_2411_10904.PolydiagonalBasis
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Automorphism Action and Path Graph Examples

This module formalizes the general signed graph-automorphism action $\Gamma = \mathrm{Aut}(G)
\times \mathbb{Z}^*$ on $M$-invariant polydiagonal subspaces, point stabilizers, fixed point
subspaces, and the path-graph example $P_{100}$ (including its automorphism group $\Gamma \cong
\mathbb{Z}_2 \times \mathbb{Z}_2$, four fixed-point coloring vectors, two anomalous invariant
subspaces, and closed-form cosine eigenvectors of the path Laplacian) from Neuberger, Sieben, and
Swift, *Invariant Polydiagonal Subspaces of Matrices and Constraint Programming*
(`arXiv:2411.10904`).

## Main declarations

- `Papers.arxiv_2411_10904.signedAutAct_adjMatrix_comm`,
  `Papers.arxiv_2411_10904.signedAutAct_lapMatrix_comm`: equivariance of the adjacency and
  Laplacian matrices under $\Gamma = \mathrm{Aut}(G) \times \mathbb{Z}^*$.
- `Papers.arxiv_2411_10904.isMatrixInvariant_signedAutSubmodule_adjMatrix`,
  `Papers.arxiv_2411_10904.isMatrixInvariant_signedAutSubmodule_lapMatrix`,
  `Papers.arxiv_2411_10904.isPolydiagonalSubspace_signedAutSubmodule`: preservation of matrix
  invariance and polydiagonal subspaces under the $\Gamma$ action.
- `Papers.arxiv_2411_10904.pStab_one_mem`, `Papers.arxiv_2411_10904.pStab_mul_mem`,
  `Papers.arxiv_2411_10904.pStab_inv_mem`, `Papers.arxiv_2411_10904.le_fixSubspace_pStab`,
  `Papers.arxiv_2411_10904.pStab_fixSubspace_pStab`,
  `Papers.arxiv_2411_10904.fixSubspace_isMaximal_of_pStab`,
  `Papers.arxiv_2411_10904.isMatrixInvariant_adjMatrix_fixSubspace`,
  `Papers.arxiv_2411_10904.isMatrixInvariant_lapMatrix_fixSubspace`: subgroup, maximality, and
  matrix-invariance properties of $\mathrm{pStab}$ and $\mathrm{Fix}$.
- `Papers.arxiv_2411_10904.pathGraph_aut_eq_one_or_rev`,
  `Papers.arxiv_2411_10904.signedAut_pathGraph_mulEquiv`,
  `Papers.arxiv_2411_10904.card_signedAut_pathGraph`: classification of
  $\mathrm{Aut}(P_n)$ and $\Gamma(P_n) \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ for $n \ge 2$.
- `Papers.arxiv_2411_10904.pathZeroCol`, `Papers.arxiv_2411_10904.pathAntiSymCol`,
  `Papers.arxiv_2411_10904.pathSymCol`, `Papers.arxiv_2411_10904.pathFullCol`: the four
  fixed-point coloring vectors of the path Laplacian on $P_{100}$.
- `Papers.arxiv_2411_10904.pathAIS1`, `Papers.arxiv_2411_10904.pathAIS2`,
  `Papers.arxiv_2411_10904.isAnomalousInvariantSubspace_pathAIS1`,
  `Papers.arxiv_2411_10904.isAnomalousInvariantSubspace_pathAIS2`: two anomalous invariant
  subspaces of the path Laplacian on $P_{100}$.
- `Papers.arxiv_2411_10904.pathLapEigenvector`,
  `Papers.arxiv_2411_10904.pathLapMatrix_mulVec_eigenvector`,
  `Papers.arxiv_2411_10904.path100_lapMatrix_mulVec_eigenvector`: closed-form cosine
  eigenvectors of the path Laplacian on $P_n$ and $P_{100}$.

## Source correspondence

- Section 7 general $\Gamma$ action, point stabilizer, fixed point subspace, and AIS
  (`poly.tex:653-671`): `signedAutAct_adjMatrix_comm`, `signedAutAct_lapMatrix_comm`,
  `isMatrixInvariant_signedAutSubmodule_adjMatrix`,
  `isMatrixInvariant_signedAutSubmodule_lapMatrix`, `signedAutSubmodule_colorPolydiagonalSubspace`,
  `isPolydiagonalSubspace_signedAutSubmodule`, `pStab_one_mem`, `pStab_mul_mem`, `pStab_inv_mem`,
  `le_fixSubspace_pStab`, `pStab_fixSubspace_pStab`, `isMatrixInvariant_adjMatrix_fixSubspace`,
  `isMatrixInvariant_lapMatrix_fixSubspace`, `fixSubspace_isMaximal_of_pStab`
- Example 7.2 path graph $P_{100}$, $\Gamma \cong \mathbb{Z}_2 \times \mathbb{Z}_2$, four
  fixed-point coloring vectors, two AIS coloring vectors, and closed-form cosine eigenvectors
  (`poly.tex:680-701`): `pathGraph_aut_eq_one_or_rev`, `signedAut_pathGraph_mulEquiv`,
  `card_signedAut_pathGraph`, `pathZeroCol`, `pathAntiSymCol`, `pathSymCol`, `pathFullCol`,
  `pathAIS1`, `pathAIS2`, `isAnomalousInvariantSubspace_pathAIS1`,
  `isAnomalousInvariantSubspace_pathAIS2`, `pathLapEigenvector`,
  `pathLapMatrix_mulVec_eigenvector`, `path100_lapMatrix_mulVec_eigenvector`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10904

open Matrix SimpleGraph

variable {n : ℕ}

/-! ### General signed automorphism action, point stabilizers, and fixed point subspaces -/

/-- The identity element of the signed automorphism group acts trivially on vectors. -/
@[simp]
theorem signedAutAct_one (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    signedAutAct (1 : SignedAut G) x = x := by
  ext i
  simp [signedAutAct_apply]

/-- Multiplication in the signed automorphism group composes the linear action contravariantly. -/
theorem signedAutAct_mul {G : SimpleGraph (Fin n)} (g₁ g₂ : SignedAut G) (x : Fin n → ℝ) :
    signedAutAct (g₁ * g₂) x = signedAutAct g₂ (signedAutAct g₁ x) := by
  ext i
  simp only [signedAutAct_apply, Prod.snd_mul, Prod.fst_mul, Units.val_mul, Int.cast_mul,
    RelIso.mul_apply]
  ring

/-- Applying a signed automorphism followed by its inverse recovers the original vector. -/
@[simp]
theorem signedAutAct_inv_left {G : SimpleGraph (Fin n)} (g : SignedAut G) (x : Fin n → ℝ) :
    signedAutAct g⁻¹ (signedAutAct g x) = x := by
  rw [← signedAutAct_mul, mul_inv_cancel, signedAutAct_one]

/-- Applying the inverse of a signed automorphism followed by the element recovers the vector. -/
@[simp]
theorem signedAutAct_inv_right {G : SimpleGraph (Fin n)} (g : SignedAut G) (x : Fin n → ℝ) :
    signedAutAct g (signedAutAct g⁻¹ x) = x := by
  rw [← signedAutAct_mul, inv_mul_cancel, signedAutAct_one]

private theorem sum_neighborFinset_iso {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (φ : G ≃g G) (i : Fin n) (f : Fin n → ℝ) :
    ∑ u ∈ G.neighborFinset i, f (φ u) = ∑ v ∈ G.neighborFinset (φ i), f v := by
  refine Finset.sum_nbij (fun u ↦ φ u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact φ.map_adj_iff.mpr hu
  · intro u₁ _ u₂ _ h
    exact φ.injective h
  · intro v hv
    refine ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv ⊢
    exact φ.map_adj_iff.mp (by simpa [RelIso.apply_symm_apply] using hv)
  · intro _ _
    rfl

/-- Every signed graph automorphism commutes with multiplication by the adjacency matrix. -/
theorem signedAutAct_adjMatrix_comm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : SignedAut G) (x : Fin n → ℝ) :
    (G.adjMatrix ℝ).mulVec (signedAutAct g x) = signedAutAct g ((G.adjMatrix ℝ).mulVec x) := by
  ext i
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  conv_rhs => rw [signedAutAct_apply, SimpleGraph.adjMatrix_mulVec_apply]
  simp only [signedAutAct_apply, ← Finset.mul_sum]
  rw [sum_neighborFinset_iso g.1 i x]

/-- Every signed graph automorphism commutes with multiplication by the graph Laplacian matrix. -/
theorem signedAutAct_lapMatrix_comm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : SignedAut G) (x : Fin n → ℝ) :
    (G.lapMatrix ℝ).mulVec (signedAutAct g x) = signedAutAct g ((G.lapMatrix ℝ).mulVec x) := by
  ext i
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  conv_rhs => rw [signedAutAct_apply, SimpleGraph.lapMatrix_mulVec_apply']
  simp only [signedAutAct_apply, ← mul_sub, ← Finset.mul_sum]
  rw [sum_neighborFinset_iso g.1 i (fun v ↦ x (g.1 i) - x v)]

/-- The signed automorphism action preserves invariance under the adjacency matrix. -/
theorem isMatrixInvariant_signedAutSubmodule_adjMatrix (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (g : SignedAut G) {V : Submodule ℝ (Fin n → ℝ)}
    (hV : IsMatrixInvariant (G.adjMatrix ℝ) V) :
    IsMatrixInvariant (G.adjMatrix ℝ) (signedAutSubmodule g V) := by
  rw [isMatrixInvariant_iff] at hV ⊢
  intro y hy
  rw [mem_signedAutSubmodule_iff] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨(G.adjMatrix ℝ).mulVec x, hV x hx, (signedAutAct_adjMatrix_comm G g x).symm⟩

/-- The signed automorphism action preserves invariance under the graph Laplacian matrix. -/
theorem isMatrixInvariant_signedAutSubmodule_lapMatrix (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (g : SignedAut G) {V : Submodule ℝ (Fin n → ℝ)}
    (hV : IsMatrixInvariant (G.lapMatrix ℝ) V) :
    IsMatrixInvariant (G.lapMatrix ℝ) (signedAutSubmodule g V) := by
  rw [isMatrixInvariant_iff] at hV ⊢
  intro y hy
  rw [mem_signedAutSubmodule_iff] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨(G.lapMatrix ℝ).mulVec x, hV x hx, (signedAutAct_lapMatrix_comm G g x).symm⟩

/-- The signed automorphism image of the polydiagonal subspace of a vector $c$ is the
polydiagonal subspace of $c \circ \phi$. -/
theorem signedAutSubmodule_colorPolydiagonalSubspace {G : SimpleGraph (Fin n)}
    (g : SignedAut G) (c : Fin n → ℤ) :
    signedAutSubmodule g (colorPolydiagonalSubspace c) =
      colorPolydiagonalSubspace (fun i ↦ c (g.1 i)) := by
  ext y
  rw [mem_signedAutSubmodule_iff, mem_colorPolydiagonalSubspace_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_colorPolydiagonalSubspace_iff] at hx
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [signedAutAct_apply, hx.1 (g.1 i) (g.1 j) hij]
    · simp only [signedAutAct_apply, hx.2 (g.1 i) (g.1 j) hij]
      ring
  · rintro ⟨hy1, hy2⟩
    refine ⟨signedAutAct g⁻¹ y, ?_, signedAutAct_inv_right g y⟩
    rw [mem_colorPolydiagonalSubspace_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hij' : c (g.1 (g.1⁻¹ i)) = c (g.1 (g.1⁻¹ j)) := by
        simpa [RelIso.apply_symm_apply] using hij
      simp only [signedAutAct_apply, Prod.fst_inv, hy1 (g.1⁻¹ i) (g.1⁻¹ j) hij']
    · have hij' : c (g.1 (g.1⁻¹ i)) = -c (g.1 (g.1⁻¹ j)) := by
        simpa [RelIso.apply_symm_apply] using hij
      simp only [signedAutAct_apply, Prod.fst_inv, hy2 (g.1⁻¹ i) (g.1⁻¹ j) hij']
      ring

private def pullbackTaggedPartition (φ : Fin n ≃ Fin n) (P : TaggedPartition n) :
    TaggedPartition n where
  parts := (fun A : Set (Fin n) ↦ φ ⁻¹' A) '' P.parts
  isPartition := by
    refine ⟨?_, ?_⟩
    · rintro ⟨A, hA, hpre⟩
      have hne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h ↦ P.isPartition.1 (h ▸ hA))
      obtain ⟨a, ha⟩ := hne
      have hmem : φ.symm a ∈ (∅ : Set (Fin n)) := by
        rw [← hpre]
        simpa using ha
      exact Set.notMem_empty _ hmem
    · intro i
      obtain ⟨A, ⟨hA, hiA⟩, huniq⟩ := P.isPartition.2 (φ i)
      refine ⟨φ ⁻¹' A, ⟨⟨A, hA, rfl⟩, hiA⟩, ?_⟩
      rintro B ⟨⟨C, hC, rfl⟩, hiC⟩
      have hCA : C = A := huniq C ⟨hC, hiC⟩
      rw [hCA]
  dom := (fun A : Set (Fin n) ↦ φ ⁻¹' A) '' P.dom
  dom_subset := Set.image_mono P.dom_subset
  star B := φ ⁻¹' P.star (φ '' B)
  star_mem := by
    rintro B ⟨A, hA, rfl⟩
    rw [Equiv.image_preimage]
    exact ⟨P.star A, P.star_mem A hA, rfl⟩
  star_involutive := by
    rintro B ⟨A, hA, rfl⟩
    rw [Equiv.image_preimage, Equiv.image_preimage, P.star_involutive A hA]
  star_outside := by
    intro B hB
    have hnot : φ '' B ∉ P.dom := by
      intro hmem
      exact hB ⟨φ '' B, hmem, Equiv.preimage_image φ B⟩
    rw [P.star_outside (φ '' B) hnot, Set.preimage_empty]
  at_most_one_fixed := by
    rintro B₁ ⟨A₁, hA₁, rfl⟩ B₂ ⟨A₂, hA₂, rfl⟩ hfix₁ hfix₂
    rw [Equiv.image_preimage] at hfix₁ hfix₂
    have h1 : P.star A₁ = A₁ := by
      have := congrArg (fun S ↦ φ '' S) hfix₁
      simpa [Equiv.image_preimage] using this
    have h2 : P.star A₂ = A₂ := by
      have := congrArg (fun S ↦ φ '' S) hfix₂
      simpa [Equiv.image_preimage] using this
    rw [P.at_most_one_fixed A₁ hA₁ A₂ hA₂ h1 h2]

private theorem pullbackTaggedPartition_classOf (φ : Fin n ≃ Fin n) (P : TaggedPartition n)
    (i : Fin n) :
    (pullbackTaggedPartition φ P).classOf i = φ ⁻¹' P.classOf (φ i) := by
  apply (pullbackTaggedPartition φ P).classOf_eq_of_mem
  · exact ⟨P.classOf (φ i), P.classOf_mem_parts (φ i), rfl⟩
  · exact P.mem_classOf_self (φ i)

/-- The signed automorphism action maps every polydiagonal subspace to a polydiagonal subspace. -/
theorem isPolydiagonalSubspace_signedAutSubmodule {G : SimpleGraph (Fin n)} (g : SignedAut G)
    {V : Submodule ℝ (Fin n → ℝ)} (hV : IsPolydiagonalSubspace V) :
    IsPolydiagonalSubspace (signedAutSubmodule g V) := by
  rw [isPolydiagonalSubspace_iff] at hV ⊢
  obtain ⟨P, rfl⟩ := hV
  refine ⟨pullbackTaggedPartition g.1.toEquiv P, ?_⟩
  ext y
  rw [mem_signedAutSubmodule_iff, mem_polydiagonalSubspace_iff]
  have hclassEq : ∀ i j : Fin n,
      (pullbackTaggedPartition g.1.toEquiv P).classOf i =
        (pullbackTaggedPartition g.1.toEquiv P).classOf j ↔
      P.classOf (g.1 i) = P.classOf (g.1 j) := by
    intro i j
    rw [pullbackTaggedPartition_classOf, pullbackTaggedPartition_classOf]
    exact g.1.toEquiv.surjective.preimage_injective.eq_iff
  have hstarEq : ∀ i j : Fin n,
      (pullbackTaggedPartition g.1.toEquiv P).star
          ((pullbackTaggedPartition g.1.toEquiv P).classOf i) =
        (pullbackTaggedPartition g.1.toEquiv P).classOf j ↔
      P.star (P.classOf (g.1 i)) = P.classOf (g.1 j) := by
    intro i j
    change g.1.toEquiv ⁻¹' P.star (g.1.toEquiv '' (pullbackTaggedPartition g.1.toEquiv P).classOf i)
      = (pullbackTaggedPartition g.1.toEquiv P).classOf j ↔ _
    rw [pullbackTaggedPartition_classOf, pullbackTaggedPartition_classOf, Equiv.image_preimage]
    exact g.1.toEquiv.surjective.preimage_injective.eq_iff
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_polydiagonalSubspace_iff] at hx
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hclassEq] at hij
      simp only [signedAutAct_apply, hx.1 (g.1 i) (g.1 j) hij]
    · rw [hstarEq] at hij
      simp only [signedAutAct_apply, hx.2 (g.1 i) (g.1 j) hij]
      ring
  · rintro ⟨hy1, hy2⟩
    refine ⟨signedAutAct g⁻¹ y, ?_, signedAutAct_inv_right g y⟩
    rw [mem_polydiagonalSubspace_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hij' : P.classOf (g.1 (g.1⁻¹ i)) = P.classOf (g.1 (g.1⁻¹ j)) := by
        simpa [RelIso.apply_symm_apply] using hij
      simp only [signedAutAct_apply, Prod.fst_inv,
        hy1 (g.1⁻¹ i) (g.1⁻¹ j) ((hclassEq _ _).mpr hij')]
    · have hij' : P.star (P.classOf (g.1 (g.1⁻¹ i))) = P.classOf (g.1 (g.1⁻¹ j)) := by
        simpa [RelIso.apply_symm_apply] using hij
      simp only [signedAutAct_apply, Prod.fst_inv,
        hy2 (g.1⁻¹ i) (g.1⁻¹ j) ((hstarEq _ _).mpr hij')]
      ring

/-- The identity belongs to the point stabilizer of every subspace. -/
theorem pStab_one_mem (G : SimpleGraph (Fin n)) (V : Submodule ℝ (Fin n → ℝ)) :
    (1 : SignedAut G) ∈ pStab G V := by
  rw [mem_pStab_iff]
  intro x _
  exact signedAutAct_one G x

/-- The point stabilizer of a subspace is closed under group multiplication. -/
theorem pStab_mul_mem {G : SimpleGraph (Fin n)} {V : Submodule ℝ (Fin n → ℝ)}
    {g₁ g₂ : SignedAut G} (h₁ : g₁ ∈ pStab G V) (h₂ : g₂ ∈ pStab G V) :
    g₁ * g₂ ∈ pStab G V := by
  rw [mem_pStab_iff] at h₁ h₂ ⊢
  intro x hx
  rw [signedAutAct_mul, h₁ x hx, h₂ x hx]

/-- The point stabilizer of a subspace is closed under group inversion. -/
theorem pStab_inv_mem {G : SimpleGraph (Fin n)} {V : Submodule ℝ (Fin n → ℝ)}
    {g : SignedAut G} (hg : g ∈ pStab G V) :
    g⁻¹ ∈ pStab G V := by
  rw [mem_pStab_iff] at hg ⊢
  intro x hx
  calc
    signedAutAct g⁻¹ x = signedAutAct g⁻¹ (signedAutAct g x) := by rw [hg x hx]
    _ = x := signedAutAct_inv_left g x

/-- Every subspace is contained in the fixed point subspace of its point stabilizer. -/
theorem le_fixSubspace_pStab (G : SimpleGraph (Fin n)) (V : Submodule ℝ (Fin n → ℝ)) :
    V ≤ fixSubspace G (pStab G V) := by
  intro x hx
  rw [mem_fixSubspace_iff]
  intro g hg
  rw [mem_pStab_iff] at hg
  exact hg x hx

/-- The point stabilizer of the fixed point subspace of $\mathrm{pStab}(V)$ equals
$\mathrm{pStab}(V)$. -/
theorem pStab_fixSubspace_pStab (G : SimpleGraph (Fin n)) (V : Submodule ℝ (Fin n → ℝ)) :
    pStab G (fixSubspace G (pStab G V)) = pStab G V := by
  ext g
  simp only [mem_pStab_iff, mem_fixSubspace_iff]
  constructor
  · intro hg x hx
    have hx' := le_fixSubspace_pStab G V hx
    rw [mem_fixSubspace_iff] at hx'
    exact hg x (fun g' hg' ↦ hx' g' ((mem_pStab_iff G V g').mpr hg'))
  · intro hg x hx
    exact hx g hg

/-- Every fixed point subspace of a subset of $\Gamma$ is invariant under the adjacency matrix. -/
theorem isMatrixInvariant_adjMatrix_fixSubspace (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Θ : Set (SignedAut G)) :
    IsMatrixInvariant (G.adjMatrix ℝ) (fixSubspace G Θ) := by
  rw [isMatrixInvariant_iff]
  intro x hx
  rw [mem_fixSubspace_iff] at hx ⊢
  intro g hg
  rw [← signedAutAct_adjMatrix_comm G g x, hx g hg]

/-- Every fixed point subspace of a subset of $\Gamma$ is invariant under the graph Laplacian. -/
theorem isMatrixInvariant_lapMatrix_fixSubspace (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Θ : Set (SignedAut G)) :
    IsMatrixInvariant (G.lapMatrix ℝ) (fixSubspace G Θ) := by
  rw [isMatrixInvariant_iff]
  intro x hx
  rw [mem_fixSubspace_iff] at hx ⊢
  intro g hg
  rw [← signedAutAct_lapMatrix_comm G g x, hx g hg]

/-- Maximality of $\mathrm{Fix}(\mathrm{pStab}(V))$: every subspace whose point stabilizer
contains $\mathrm{pStab}(V)$ is contained in $\mathrm{Fix}(\mathrm{pStab}(V))$. -/
theorem fixSubspace_isMaximal_of_pStab (G : SimpleGraph (Fin n))
    {V W : Submodule ℝ (Fin n → ℝ)} (h : pStab G V ⊆ pStab G W) :
    W ≤ fixSubspace G (pStab G V) := by
  intro x hx
  rw [mem_fixSubspace_iff]
  intro g hg
  exact (mem_pStab_iff G W g).mp (h hg) x hx

/-! ### Automorphism group and Laplacian formula of the path graph $P_n$ -/

private theorem pathGraph_adj_zero_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (SimpleGraph.pathGraph n).Adj ⟨0, by omega⟩ v ↔ v = ⟨1, by omega⟩ := by
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · rintro (h | h)
    · exact Fin.ext (by dsimp at h ⊢; omega)
    · dsimp at h; omega
  · rintro rfl
    exact Or.inl rfl

private theorem pathGraph_adj_last_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (SimpleGraph.pathGraph n).Adj ⟨n - 1, by omega⟩ v ↔ v = ⟨n - 2, by omega⟩ := by
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · rintro (h | h)
    · dsimp at h; omega
    · exact Fin.ext (by dsimp at h ⊢; omega)
  · rintro rfl
    exact Or.inr (by dsimp; omega)

private theorem pathGraph_adj_interior_iff {n : ℕ} (i : Fin n) (h0 : 0 < i.val)
    (h1 : i.val + 1 < n) (v : Fin n) :
    (SimpleGraph.pathGraph n).Adj i v ↔
      v = ⟨i.val - 1, by omega⟩ ∨ v = ⟨i.val + 1, by omega⟩ := by
  rw [SimpleGraph.pathGraph_adj]
  constructor
  · rintro (h | h)
    · exact Or.inr (Fin.ext (by dsimp; omega))
    · exact Or.inl (Fin.ext (by dsimp; omega))
  · rintro (rfl | rfl)
    · exact Or.inr (by dsimp; omega)
    · exact Or.inl rfl

/-- The path-reversal automorphism is an involution in $\mathrm{Aut}(P_n)$. -/
theorem pathGraphRevIso_mul_self (n : ℕ) :
    TauCeti.pathGraphRevIso n * TauCeti.pathGraphRevIso n = 1 := by
  ext i
  simp [RelIso.mul_apply, TauCeti.pathGraphRevIso_apply, Fin.rev_rev]

/-- For $n \ge 2$, the path-reversal automorphism of $P_n$ is distinct from the identity. -/
theorem pathGraphRevIso_ne_one {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.pathGraphRevIso n ≠ 1 := by
  intro h
  have h0 := congrArg (fun φ : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n ↦
    (φ ⟨0, by omega⟩).val) h
  simp only [TauCeti.pathGraphRevIso_apply, Fin.val_rev, RelIso.coe_one, id_eq] at h0
  omega

private theorem pathGraph_aut_eq_one_of_fix_zero {n : ℕ} (hn : 2 ≤ n)
    (φ : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n)
    (h0 : (φ ⟨0, by omega⟩).val = 0) : φ = 1 := by
  have hval : ∀ k (hk : k < n), (φ ⟨k, hk⟩).val = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => exact h0
      | 1 =>
        have hadj : (SimpleGraph.pathGraph n).Adj (φ ⟨0, by omega⟩) (φ ⟨1, hk⟩) :=
          φ.map_adj_iff.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
        have hφ0 : φ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0
        rw [hφ0, pathGraph_adj_zero_iff hn] at hadj
        simpa using congrArg Fin.val hadj
      | m + 2 =>
        have hprev : (φ ⟨m + 1, by omega⟩).val = m + 1 := ih (m + 1) (by omega) (by omega)
        have hprev2 : (φ ⟨m, by omega⟩).val = m := ih m (by omega) (by omega)
        have hadj : (SimpleGraph.pathGraph n).Adj (φ ⟨m + 1, by omega⟩) (φ ⟨m + 2, hk⟩) :=
          φ.map_adj_iff.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
        rw [SimpleGraph.pathGraph_adj, hprev] at hadj
        rcases hadj with hinc | hdec
        · omega
        · exfalso
          have heq : φ ⟨m + 2, hk⟩ = φ ⟨m, by omega⟩ := by
            apply Fin.ext
            omega
          have hfin := congrArg Fin.val (φ.injective heq)
          dsimp at hfin
          omega
  ext i
  exact hval i.val i.isLt

/-- For $n \ge 2$, every graph automorphism of the path graph $P_n$ is either the identity or the
path reversal. -/
theorem pathGraph_aut_eq_one_or_rev {n : ℕ} (hn : 2 ≤ n)
    (φ : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n) :
    φ = 1 ∨ φ = TauCeti.pathGraphRevIso n := by
  have hend : (φ ⟨0, by omega⟩).val = 0 ∨ (φ ⟨0, by omega⟩).val = n - 1 := by
    by_contra hnot
    push Not at hnot
    have hpos : 0 < (φ ⟨0, by omega⟩).val := Nat.pos_of_ne_zero hnot.1
    have hlt : (φ ⟨0, by omega⟩).val + 1 < n := by
      have := (φ ⟨0, by omega⟩).isLt
      omega
    let u₁ : Fin n := ⟨(φ ⟨0, by omega⟩).val - 1, by omega⟩
    let u₂ : Fin n := ⟨(φ ⟨0, by omega⟩).val + 1, by omega⟩
    have hadj₁ : (SimpleGraph.pathGraph n).Adj (φ ⟨0, by omega⟩) u₁ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [u₁]; omega))
    have hadj₂ : (SimpleGraph.pathGraph n).Adj (φ ⟨0, by omega⟩) u₂ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have hp₁ : (SimpleGraph.pathGraph n).Adj ⟨0, by omega⟩ (φ.symm u₁) := by
      exact φ.map_adj_iff.mp (by simpa [RelIso.apply_symm_apply] using hadj₁)
    have hp₂ : (SimpleGraph.pathGraph n).Adj ⟨0, by omega⟩ (φ.symm u₂) := by
      exact φ.map_adj_iff.mp (by simpa [RelIso.apply_symm_apply] using hadj₂)
    rw [pathGraph_adj_zero_iff hn] at hp₁ hp₂
    have heq : u₁ = u₂ := φ.symm.injective (hp₁.trans hp₂.symm)
    have hval := congrArg Fin.val heq
    dsimp [u₁, u₂] at hval
    omega
  rcases hend with h0 | hlast
  · exact Or.inl (pathGraph_aut_eq_one_of_fix_zero hn φ h0)
  · right
    have hprod : TauCeti.pathGraphRevIso n * φ = 1 := by
      apply pathGraph_aut_eq_one_of_fix_zero hn
      simp only [RelIso.mul_apply, TauCeti.pathGraphRevIso_apply, Fin.val_rev, hlast]
      omega
    calc
      φ = 1 * φ := (one_mul φ).symm
      _ = (TauCeti.pathGraphRevIso n * TauCeti.pathGraphRevIso n) * φ := by
        rw [pathGraphRevIso_mul_self]
      _ = TauCeti.pathGraphRevIso n * (TauCeti.pathGraphRevIso n * φ) := mul_assoc _ _ _
      _ = TauCeti.pathGraphRevIso n := by rw [hprod, mul_one]

/-- For $n \ge 2$, the signed automorphism group $\Gamma(P_n) = \mathrm{Aut}(P_n) \times
\mathbb{Z}^*$ is isomorphic to $\mathbb{Z}^* \times \mathbb{Z}^* \cong \mathbb{Z}_2 \times
\mathbb{Z}_2$. -/
noncomputable def signedAut_pathGraph_mulEquiv {n : ℕ} (hn : 2 ≤ n) :
    SignedAut (SimpleGraph.pathGraph n) ≃* ℤˣ × ℤˣ where
  toFun g := (if g.1 = 1 then (1 : ℤˣ) else (-1 : ℤˣ), g.2)
  invFun p := (if p.1 = 1 then (1 : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n)
    else TauCeti.pathGraphRevIso n, p.2)
  left_inv g := by
    rcases pathGraph_aut_eq_one_or_rev hn g.1 with h | h
    · ext1
      · simp [h]
      · rfl
    · ext1
      · simp [h, pathGraphRevIso_ne_one hn]
      · rfl
  right_inv p := by
    rcases Int.units_eq_one_or p.1 with h | h
    · ext1
      · simp [h]
      · rfl
    · ext1
      · simp [h, pathGraphRevIso_ne_one hn]
      · rfl
  map_mul' g₁ g₂ := by
    rcases pathGraph_aut_eq_one_or_rev hn g₁.1 with h₁ | h₁ <;>
      rcases pathGraph_aut_eq_one_or_rev hn g₂.1 with h₂ | h₂
    · ext1
      · simp [h₁, h₂]
      · rfl
    · ext1
      · simp [h₁, h₂, pathGraphRevIso_ne_one hn]
      · rfl
    · ext1
      · simp [h₁, h₂, pathGraphRevIso_ne_one hn]
      · rfl
    · ext1
      · simp [h₁, h₂, pathGraphRevIso_mul_self, pathGraphRevIso_ne_one hn]
      · rfl

/-- For $n \ge 2$, the signed automorphism group $\Gamma(P_n)$ has cardinality $4$. -/
theorem card_signedAut_pathGraph {n : ℕ} (hn : 2 ≤ n)
    [Fintype (SignedAut (SimpleGraph.pathGraph n))] :
    Fintype.card (SignedAut (SimpleGraph.pathGraph n)) = 4 := by
  rw [Fintype.card_congr (signedAut_pathGraph_mulEquiv hn).toEquiv, Fintype.card_prod]
  decide

/-- For $n \ge 2$, the natural cardinality of $\Gamma(P_n)$ equals $4$. -/
theorem natCard_signedAut_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (SignedAut (SimpleGraph.pathGraph n)) = 4 := by
  rw [Nat.card_congr (signedAut_pathGraph_mulEquiv hn).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_prod]
  decide

private theorem pathGraph_neighborFinset_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, pathGraph_adj_zero_iff hn]

private theorem pathGraph_neighborFinset_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, pathGraph_adj_last_iff hn]

private theorem pathGraph_neighborFinset_interior {n : ℕ} (i : Fin n) (h0 : 0 < i.val)
    (h1 : i.val + 1 < n) :
    (SimpleGraph.pathGraph n).neighborFinset i =
      {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
    pathGraph_adj_interior_iff i h0 h1]

private theorem pathGraph_lapMatrix_mulVec_one_vertex (x : Fin 1 → ℝ) (i : Fin 1) :
    ((SimpleGraph.pathGraph 1).lapMatrix ℝ).mulVec x i = 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  have hempty : (SimpleGraph.pathGraph 1).neighborFinset i = ∅ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.notMem_empty,
      iff_false]
    omega
  rw [hempty, Finset.sum_empty]

private theorem pathGraph_lapMatrix_mulVec_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    ((SimpleGraph.pathGraph n).lapMatrix ℝ).mulVec x ⟨0, by omega⟩ =
      x ⟨0, by omega⟩ - x ⟨1, by omega⟩ := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', pathGraph_neighborFinset_zero hn, Finset.sum_singleton]

private theorem pathGraph_lapMatrix_mulVec_last {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    ((SimpleGraph.pathGraph n).lapMatrix ℝ).mulVec x ⟨n - 1, by omega⟩ =
      x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩ := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', pathGraph_neighborFinset_last hn, Finset.sum_singleton]

private theorem pathGraph_lapMatrix_mulVec_interior {n : ℕ} (x : Fin n → ℝ) (i : Fin n)
    (h0 : 0 < i.val) (h1 : i.val + 1 < n) :
    ((SimpleGraph.pathGraph n).lapMatrix ℝ).mulVec x i =
      2 * x i - x ⟨i.val - 1, by omega⟩ - x ⟨i.val + 1, by omega⟩ := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', pathGraph_neighborFinset_interior i h0 h1]
  have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  rw [Finset.sum_pair hne]
  ring

/-! ### Fixed-point coloring vectors of the path Laplacian on $P_{100}$ -/

/-- The zero fixed-point coloring vector $(0, \ldots, 0) \in \mathbb{Z}^{100}$ for $P_{100}$. -/
def pathZeroCol : Fin 100 → ℤ :=
  fun _ ↦ 0

theorem pathZeroCol_def : pathZeroCol = fun _ ↦ 0 := by
  rfl

@[simp]
theorem pathZeroCol_apply (i : Fin 100) : pathZeroCol i = 0 := by
  rfl

/-- The antisymmetric fixed-point coloring vector $(1, \ldots, 50, -50, \ldots, -1) \in
\mathbb{Z}^{100}$ for $P_{100}$. -/
def pathAntiSymCol : Fin 100 → ℤ :=
  fun i ↦ if i.val < 50 then (i.val : ℤ) + 1 else -((100 - i.val : ℕ) : ℤ)

theorem pathAntiSymCol_def :
    pathAntiSymCol = fun i ↦ if i.val < 50 then (i.val : ℤ) + 1 else -((100 - i.val : ℕ) : ℤ) := by
  rfl

@[simp]
theorem pathAntiSymCol_apply (i : Fin 100) :
    pathAntiSymCol i = if i.val < 50 then (i.val : ℤ) + 1 else -((100 - i.val : ℕ) : ℤ) := by
  rfl

/-- The symmetric fixed-point coloring vector $(1, \ldots, 50, 50, \ldots, 1) \in \mathbb{Z}^{100}$
for $P_{100}$. -/
def pathSymCol : Fin 100 → ℤ :=
  fun i ↦ if i.val < 50 then (i.val : ℤ) + 1 else ((100 - i.val : ℕ) : ℤ)

theorem pathSymCol_def :
    pathSymCol = fun i ↦ if i.val < 50 then (i.val : ℤ) + 1 else ((100 - i.val : ℕ) : ℤ) := by
  rfl

@[simp]
theorem pathSymCol_apply (i : Fin 100) :
    pathSymCol i = if i.val < 50 then (i.val : ℤ) + 1 else ((100 - i.val : ℕ) : ℤ) := by
  rfl

/-- The full-space fixed-point coloring vector $(1, \ldots, 100) \in \mathbb{Z}^{100}$ for
$P_{100}$. -/
def pathFullCol : Fin 100 → ℤ :=
  fun i ↦ (i.val : ℤ) + 1

theorem pathFullCol_def : pathFullCol = fun i ↦ (i.val : ℤ) + 1 := by
  rfl

@[simp]
theorem pathFullCol_apply (i : Fin 100) : pathFullCol i = (i.val : ℤ) + 1 := by
  rfl

/-- $(0, \ldots, 0)$ is a coloring vector. -/
theorem isColoringVec_pathZeroCol : IsColoringVec pathZeroCol := by
  rw [isColoringVec_iff]
  refine ⟨fun _ _ ↦ Or.inl rfl, fun i hi ↦ ?_⟩
  have h0 : (0 : ℤ) ≤ prefixMax pathZeroCol i hi := by
    exact le_prefixMax hi (j := ⟨0, by omega⟩) hi
  simp only [pathZeroCol_apply]
  omega

/-- $(1, \ldots, 50, -50, \ldots, -1)$ is a coloring vector. -/
theorem isColoringVec_pathAntiSymCol : IsColoringVec pathAntiSymCol := by
  rw [isColoringVec_iff]
  refine ⟨fun i hi ↦ Or.inr (by simp [pathAntiSymCol_apply, hi]), fun i hi ↦ ?_⟩
  by_cases hlt : i.val < 50
  · have hprev : pathAntiSymCol ⟨i.val - 1, by omega⟩ ≤ prefixMax pathAntiSymCol i hi :=
      le_prefixMax hi (by change i.val - 1 < i.val; omega)
    simp only [pathAntiSymCol_apply, hlt, ↓reduceIte] at hprev ⊢
    have hprev_lt : i.val - 1 < 50 := by omega
    simp only [hprev_lt, ↓reduceIte] at hprev
    omega
  · have h49 : pathAntiSymCol ⟨49, by omega⟩ ≤ prefixMax pathAntiSymCol i hi :=
      le_prefixMax hi (by change 49 < i.val; omega)
    simp only [pathAntiSymCol_apply, hlt, ↓reduceIte] at h49 ⊢
    norm_num at h49
    omega

/-- $(1, \ldots, 50, 50, \ldots, 1)$ is a coloring vector. -/
theorem isColoringVec_pathSymCol : IsColoringVec pathSymCol := by
  rw [isColoringVec_iff]
  refine ⟨fun i hi ↦ Or.inr (by simp [pathSymCol_apply, hi]), fun i hi ↦ ?_⟩
  by_cases hlt : i.val < 50
  · have hprev : pathSymCol ⟨i.val - 1, by omega⟩ ≤ prefixMax pathSymCol i hi :=
      le_prefixMax hi (by change i.val - 1 < i.val; omega)
    simp only [pathSymCol_apply, hlt, ↓reduceIte] at hprev ⊢
    have hprev_lt : i.val - 1 < 50 := by omega
    simp only [hprev_lt, ↓reduceIte] at hprev
    omega
  · have h49 : pathSymCol ⟨49, by omega⟩ ≤ prefixMax pathSymCol i hi :=
      le_prefixMax hi (by change 49 < i.val; omega)
    simp only [pathSymCol_apply, hlt, ↓reduceIte] at h49 ⊢
    norm_num at h49
    omega

/-- $(1, \ldots, 100)$ is a coloring vector. -/
theorem isColoringVec_pathFullCol : IsColoringVec pathFullCol := by
  rw [isColoringVec_iff]
  refine ⟨fun i hi ↦ Or.inr (by simp [pathFullCol_apply, hi]), fun i hi ↦ ?_⟩
  have hprev : pathFullCol ⟨i.val - 1, by omega⟩ ≤ prefixMax pathFullCol i hi :=
    le_prefixMax hi (by change i.val - 1 < i.val; omega)
  simp only [pathFullCol_apply] at hprev ⊢
  omega

/-- The subspace of `pathZeroCol` is a fixed point subspace of $\Gamma(P_{100})$. -/
theorem fixSubspace_pStab_pathZeroCol :
    fixSubspace (SimpleGraph.pathGraph 100)
        (pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathZeroCol)) =
      colorPolydiagonalSubspace pathZeroCol := by
  apply le_antisymm _ (le_fixSubspace_pStab _ _)
  intro x hx
  rw [mem_fixSubspace_iff] at hx
  have hneg : ((1 : SimpleGraph.pathGraph 100 ≃g SimpleGraph.pathGraph 100), (-1 : ℤˣ)) ∈
      pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathZeroCol) := by
    rw [mem_pStab_iff]
    intro y hy
    rw [mem_colorPolydiagonalSubspace_iff] at hy
    ext i
    have hyi : y i = 0 := by
      have := hy.2 i i (by simp)
      linarith
    simp [signedAutAct_apply, hyi]
  have hx0 : ∀ i : Fin 100, x i = 0 := by
    intro i
    have hfix := congrFun (hx _ hneg) i
    simp only [signedAutAct_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      RelIso.coe_one, id_eq, neg_one_mul] at hfix
    linarith
  rw [mem_colorPolydiagonalSubspace_iff]
  exact ⟨fun i j _ ↦ by rw [hx0 i, hx0 j], fun i j _ ↦ by rw [hx0 i, hx0 j, neg_zero]⟩

/-- The subspace of `pathZeroCol` is invariant under the Laplacian of $P_{100}$. -/
theorem isMatrixInvariant_lapMatrix_pathZeroCol :
    IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ)
      (colorPolydiagonalSubspace pathZeroCol) := by
  rw [← fixSubspace_pStab_pathZeroCol]
  exact isMatrixInvariant_lapMatrix_fixSubspace _ _

private theorem mem_pathAntiSymCol_iff (x : Fin 100 → ℝ) :
    x ∈ colorPolydiagonalSubspace pathAntiSymCol ↔ ∀ i : Fin 100, x i.rev = -x i := by
  rw [mem_colorPolydiagonalSubspace_iff]
  constructor
  · intro hx i
    apply hx.2 i.rev i
    simp only [pathAntiSymCol_apply, Fin.val_rev]
    split_ifs <;> omega
  · intro hx
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hij' : i = j := by
        apply Fin.ext
        simp only [pathAntiSymCol_apply] at hij
        split_ifs at hij <;> omega
      rw [hij']
    · have hij' : i = j.rev := by
        apply Fin.ext
        simp only [pathAntiSymCol_apply] at hij
        simp only [Fin.val_rev]
        split_ifs at hij <;> omega
      rw [hij', hx j]

/-- The subspace of `pathAntiSymCol` is a fixed point subspace of $\Gamma(P_{100})$. -/
theorem fixSubspace_pStab_pathAntiSymCol :
    fixSubspace (SimpleGraph.pathGraph 100)
        (pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathAntiSymCol)) =
      colorPolydiagonalSubspace pathAntiSymCol := by
  apply le_antisymm _ (le_fixSubspace_pStab _ _)
  intro x hx
  rw [mem_fixSubspace_iff] at hx
  have hrev : (TauCeti.pathGraphRevIso 100, (-1 : ℤˣ)) ∈
      pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathAntiSymCol) := by
    rw [mem_pStab_iff]
    intro y hy
    rw [mem_pathAntiSymCol_iff] at hy
    ext i
    simp [signedAutAct_apply, TauCeti.pathGraphRevIso_apply, hy i]
  rw [mem_pathAntiSymCol_iff]
  intro i
  have hfix := congrFun (hx _ hrev) i
  simp only [signedAutAct_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    TauCeti.pathGraphRevIso_apply, neg_one_mul] at hfix
  linarith

/-- The subspace of `pathAntiSymCol` is invariant under the Laplacian of $P_{100}$. -/
theorem isMatrixInvariant_lapMatrix_pathAntiSymCol :
    IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ)
      (colorPolydiagonalSubspace pathAntiSymCol) := by
  rw [← fixSubspace_pStab_pathAntiSymCol]
  exact isMatrixInvariant_lapMatrix_fixSubspace _ _

private theorem mem_pathSymCol_iff (x : Fin 100 → ℝ) :
    x ∈ colorPolydiagonalSubspace pathSymCol ↔ ∀ i : Fin 100, x i.rev = x i := by
  rw [mem_colorPolydiagonalSubspace_iff]
  constructor
  · intro hx i
    apply hx.1 i.rev i
    simp only [pathSymCol_apply, Fin.val_rev]
    split_ifs <;> omega
  · intro hx
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hij' : i = j ∨ i = j.rev := by
        simp only [pathSymCol_apply] at hij
        by_cases h : i.val = j.val
        · exact Or.inl (Fin.ext h)
        · right
          apply Fin.ext
          simp only [Fin.val_rev]
          split_ifs at hij <;> omega
      rcases hij' with rfl | rfl
      · rfl
      · exact hx j
    · exfalso
      simp only [pathSymCol_apply] at hij
      split_ifs at hij <;> omega

/-- The subspace of `pathSymCol` is a fixed point subspace of $\Gamma(P_{100})$. -/
theorem fixSubspace_pStab_pathSymCol :
    fixSubspace (SimpleGraph.pathGraph 100)
        (pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathSymCol)) =
      colorPolydiagonalSubspace pathSymCol := by
  apply le_antisymm _ (le_fixSubspace_pStab _ _)
  intro x hx
  rw [mem_fixSubspace_iff] at hx
  have hrev : (TauCeti.pathGraphRevIso 100, (1 : ℤˣ)) ∈
      pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathSymCol) := by
    rw [mem_pStab_iff]
    intro y hy
    rw [mem_pathSymCol_iff] at hy
    ext i
    simp [signedAutAct_apply, TauCeti.pathGraphRevIso_apply, hy i]
  rw [mem_pathSymCol_iff]
  intro i
  have hfix := congrFun (hx _ hrev) i
  simp only [signedAutAct_apply, Units.val_one, Int.cast_one, TauCeti.pathGraphRevIso_apply,
    one_mul] at hfix
  exact hfix

/-- The subspace of `pathSymCol` is invariant under the Laplacian of $P_{100}$. -/
theorem isMatrixInvariant_lapMatrix_pathSymCol :
    IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ)
      (colorPolydiagonalSubspace pathSymCol) := by
  rw [← fixSubspace_pStab_pathSymCol]
  exact isMatrixInvariant_lapMatrix_fixSubspace _ _

/-- The subspace of `pathFullCol` is the full ambient space $\mathbb{R}^{100}$. -/
theorem colorPolydiagonalSubspace_pathFullCol_eq_top :
    colorPolydiagonalSubspace pathFullCol = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_colorPolydiagonalSubspace_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have : i = j := Fin.ext (by simp only [pathFullCol_apply] at hij; omega)
    rw [this]
  · exfalso
    simp only [pathFullCol_apply] at hij
    omega

/-- The subspace of `pathFullCol` is a fixed point subspace of $\Gamma(P_{100})$. -/
theorem fixSubspace_pStab_pathFullCol :
    fixSubspace (SimpleGraph.pathGraph 100)
        (pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathFullCol)) =
      colorPolydiagonalSubspace pathFullCol := by
  rw [colorPolydiagonalSubspace_pathFullCol_eq_top]
  exact top_unique (le_fixSubspace_pStab _ _)

/-- The subspace of `pathFullCol` is invariant under the Laplacian of $P_{100}$. -/
theorem isMatrixInvariant_lapMatrix_pathFullCol :
    IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ)
      (colorPolydiagonalSubspace pathFullCol) := by
  rw [← fixSubspace_pStab_pathFullCol]
  exact isMatrixInvariant_lapMatrix_fixSubspace _ _

/-! ### Anomalous invariant subspaces of the path Laplacian on $P_{100}$ -/

/-- First anomalous invariant subspace coloring vector $(1, -1, -1, 1, \ldots, 1, -1, -1, 1) \in
\mathbb{Z}^{100}$ for $P_{100}$. -/
def pathAIS1 : Fin 100 → ℤ :=
  fun i ↦ if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else -1

theorem pathAIS1_def :
    pathAIS1 = fun i ↦ if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else -1 := by
  rfl

@[simp]
theorem pathAIS1_apply (i : Fin 100) :
    pathAIS1 i = if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else -1 := by
  rfl

/-- Second anomalous invariant subspace coloring vector $(1, 2, 2, 1, \ldots, 1, 2, 2, 1) \in
\mathbb{Z}^{100}$ for $P_{100}$. -/
def pathAIS2 : Fin 100 → ℤ :=
  fun i ↦ if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else 2

theorem pathAIS2_def :
    pathAIS2 = fun i ↦ if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else 2 := by
  rfl

@[simp]
theorem pathAIS2_apply (i : Fin 100) :
    pathAIS2 i = if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else 2 := by
  rfl

/-- $(1, -1, -1, 1, \ldots, 1, -1, -1, 1)$ is a coloring vector. -/
theorem isColoringVec_pathAIS1 : IsColoringVec pathAIS1 := by
  rw [isColoringVec_iff]
  refine ⟨fun i hi ↦ Or.inr (by simp [pathAIS1_apply, hi]), fun i hi ↦ ?_⟩
  have h0 : pathAIS1 ⟨0, by omega⟩ ≤ prefixMax pathAIS1 i hi :=
    le_prefixMax hi (j := ⟨0, by omega⟩) hi
  simp only [pathAIS1_apply] at h0 ⊢
  norm_num at h0
  split_ifs <;> omega

/-- $(1, 2, 2, 1, \ldots, 1, 2, 2, 1)$ is a coloring vector. -/
theorem isColoringVec_pathAIS2 : IsColoringVec pathAIS2 := by
  rw [isColoringVec_iff]
  refine ⟨fun i hi ↦ Or.inr (by simp [pathAIS2_apply, hi]), fun i hi ↦ ?_⟩
  have h0 : pathAIS2 ⟨0, by omega⟩ ≤ prefixMax pathAIS2 i hi :=
    le_prefixMax hi (j := ⟨0, by omega⟩) hi
  simp only [pathAIS2_apply] at h0 ⊢
  norm_num at h0
  split_ifs <;> omega

private theorem mem_pathAIS1_apply {x : Fin 100 → ℝ}
    (hx : x ∈ colorPolydiagonalSubspace pathAIS1) (i : Fin 100) :
    x i = if i.val % 4 = 0 ∨ i.val % 4 = 3 then x ⟨0, by omega⟩ else -x ⟨0, by omega⟩ := by
  rw [mem_colorPolydiagonalSubspace_iff] at hx
  split_ifs with h
  · exact hx.1 i ⟨0, by omega⟩ (by simp [pathAIS1_apply, h])
  · exact hx.2 i ⟨0, by omega⟩ (by simp [pathAIS1_apply, h])

/-- Every vector in the `pathAIS1` polydiagonal subspace is an eigenvector of the $P_{100}$
Laplacian with eigenvalue $2$, so the subspace is Laplacian-invariant. -/
theorem isMatrixInvariant_lapMatrix_pathAIS1 :
    IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ)
      (colorPolydiagonalSubspace pathAIS1) := by
  rw [isMatrixInvariant_iff]
  intro x hx
  have heig : ((SimpleGraph.pathGraph 100).lapMatrix ℝ).mulVec x = (2 : ℝ) • x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, pathGraph_lapMatrix_mulVec_zero (by omega)]
      rw [mem_pathAIS1_apply hx ⟨1, by omega⟩]
      norm_num
      ring
    · by_cases hi99 : i.val = 99
      · have hi : i = ⟨99, by omega⟩ := Fin.ext hi99
        rw [hi, pathGraph_lapMatrix_mulVec_last (by omega)]
        rw [mem_pathAIS1_apply hx ⟨100 - 1, by omega⟩, mem_pathAIS1_apply hx ⟨100 - 2, by omega⟩]
        norm_num
        ring
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hlt : i.val + 1 < 100 := by omega
        rw [pathGraph_lapMatrix_mulVec_interior x i hpos hlt]
        have hi_eq := mem_pathAIS1_apply hx i
        have hprev := mem_pathAIS1_apply hx ⟨i.val - 1, by omega⟩
        have hnext := mem_pathAIS1_apply hx ⟨i.val + 1, by omega⟩
        dsimp only at hprev hnext
        have hmod : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
        rcases hmod with hm | hm | hm | hm
        · have hp : (i.val - 1) % 4 = 3 := by omega
          have hn : (i.val + 1) % 4 = 1 := by omega
          simp [hm, hp, hn] at hi_eq hprev hnext
          linarith
        · have hp : (i.val - 1) % 4 = 0 := by omega
          have hn : (i.val + 1) % 4 = 2 := by omega
          simp [hm, hp, hn] at hi_eq hprev hnext
          linarith
        · have hp : (i.val - 1) % 4 = 1 := by omega
          have hn : (i.val + 1) % 4 = 3 := by omega
          simp [hm, hp, hn] at hi_eq hprev hnext
          linarith
        · have hp : (i.val - 1) % 4 = 2 := by omega
          have hn : (i.val + 1) % 4 = 0 := by omega
          simp [hm, hp, hn] at hi_eq hprev hnext
          linarith
  rw [heig]
  exact Submodule.smul_mem _ 2 hx

private theorem mem_pathAIS2_apply {x : Fin 100 → ℝ}
    (hx : x ∈ colorPolydiagonalSubspace pathAIS2) (i : Fin 100) :
    x i = if i.val % 4 = 0 ∨ i.val % 4 = 3 then x ⟨0, by omega⟩ else x ⟨1, by omega⟩ := by
  rw [mem_colorPolydiagonalSubspace_iff] at hx
  split_ifs with h
  · exact hx.1 i ⟨0, by omega⟩ (by simp [pathAIS2_apply, h])
  · exact hx.1 i ⟨1, by omega⟩ (by simp [pathAIS2_apply, h])

/-- The `pathAIS2` polydiagonal subspace is invariant under the Laplacian of $P_{100}$. -/
theorem isMatrixInvariant_lapMatrix_pathAIS2 :
    IsMatrixInvariant ((SimpleGraph.pathGraph 100).lapMatrix ℝ)
      (colorPolydiagonalSubspace pathAIS2) := by
  rw [isMatrixInvariant_iff]
  intro x hx
  have hformula : ∀ i : Fin 100,
      ((SimpleGraph.pathGraph 100).lapMatrix ℝ).mulVec x i =
        if i.val % 4 = 0 ∨ i.val % 4 = 3 then x ⟨0, by omega⟩ - x ⟨1, by omega⟩
        else x ⟨1, by omega⟩ - x ⟨0, by omega⟩ := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, pathGraph_lapMatrix_mulVec_zero (by omega)]
      simp
    · by_cases hi99 : i.val = 99
      · have hi : i = ⟨99, by omega⟩ := Fin.ext hi99
        rw [hi, pathGraph_lapMatrix_mulVec_last (by omega)]
        rw [mem_pathAIS2_apply hx ⟨100 - 1, by omega⟩, mem_pathAIS2_apply hx ⟨100 - 2, by omega⟩]
        norm_num
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hlt : i.val + 1 < 100 := by omega
        rw [pathGraph_lapMatrix_mulVec_interior x i hpos hlt]
        have hi_eq := mem_pathAIS2_apply hx i
        have hprev := mem_pathAIS2_apply hx ⟨i.val - 1, by omega⟩
        have hnext := mem_pathAIS2_apply hx ⟨i.val + 1, by omega⟩
        dsimp only at hprev hnext
        have hmod : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
        rcases hmod with hm | hm | hm | hm
        · have hp : (i.val - 1) % 4 = 3 := by omega
          have hn : (i.val + 1) % 4 = 1 := by omega
          simp [hm, hp, hn] at hi_eq hprev hnext ⊢
          linarith
        · have hp : (i.val - 1) % 4 = 0 := by omega
          have hn : (i.val + 1) % 4 = 2 := by omega
          simp [hm, hp, hn] at hi_eq hprev hnext ⊢
          linarith
        · have hp : (i.val - 1) % 4 = 1 := by omega
          have hn : (i.val + 1) % 4 = 3 := by omega
          simp [hm, hp, hn] at hi_eq hprev hnext ⊢
          linarith
        · have hp : (i.val - 1) % 4 = 2 := by omega
          have hn : (i.val + 1) % 4 = 0 := by omega
          simp [hm, hp, hn] at hi_eq hprev hnext ⊢
          linarith
  rw [mem_colorPolydiagonalSubspace_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hformula i, hformula j]
    simp only [pathAIS2_apply] at hij
    split_ifs at hij ⊢
    · rfl
    · omega
    · omega
    · rfl
  · exfalso
    simp only [pathAIS2_apply] at hij
    split_ifs at hij

private theorem rev_mod_four_iff (i : Fin 100) :
    (i.rev.val % 4 = 0 ∨ i.rev.val % 4 = 3) ↔ (i.val % 4 = 0 ∨ i.val % 4 = 3) := by
  simp only [Fin.val_rev]
  omega

/-- The point stabilizer of `colorPolydiagonalSubspace pathAIS1` in $\Gamma(P_{100})$ is
$\{(1, 1), (\mathrm{rev}, 1)\}$. -/
theorem pStab_pathAIS1 :
    pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathAIS1) =
      {(1 : SignedAut (SimpleGraph.pathGraph 100)), (TauCeti.pathGraphRevIso 100, 1)} := by
  ext g
  simp only [mem_pStab_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hg
    rcases pathGraph_aut_eq_one_or_rev (by omega) g.1 with hφ | hφ <;>
      rcases Int.units_eq_one_or g.2 with hσ | hσ
    · exact Or.inl (Prod.ext hφ hσ)
    · exfalso
      have hv : basisVec pathAIS1 1 ∈ colorPolydiagonalSubspace pathAIS1 :=
        basisVec_mem_colorPolydiagonalSubspace pathAIS1 (by norm_num)
      have h0 := congrFun (hg _ hv) ⟨0, by omega⟩
      simp only [signedAutAct_apply, hφ, hσ, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, RelIso.coe_one, id_eq, neg_one_mul, basisVec_apply, signedDelta_def,
        pathAIS1_apply] at h0
      norm_num at h0
    · exact Or.inr (Prod.ext hφ hσ)
    · exfalso
      have hv : basisVec pathAIS1 1 ∈ colorPolydiagonalSubspace pathAIS1 :=
        basisVec_mem_colorPolydiagonalSubspace pathAIS1 (by norm_num)
      have h0 := congrFun (hg _ hv) ⟨0, by omega⟩
      simp only [signedAutAct_apply, hφ, hσ, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, TauCeti.pathGraphRevIso_apply, neg_one_mul, basisVec_apply, signedDelta_def,
        pathAIS1_apply, Fin.val_rev] at h0
      norm_num at h0
  · rintro (rfl | rfl)
    · intro x _
      exact signedAutAct_one _ x
    · intro x hx
      ext i
      simp only [signedAutAct_apply, Units.val_one, Int.cast_one, one_mul,
        TauCeti.pathGraphRevIso_apply]
      rw [mem_pathAIS1_apply hx i.rev, mem_pathAIS1_apply hx i]
      simp only [rev_mod_four_iff]

/-- The point stabilizer of `colorPolydiagonalSubspace pathAIS2` in $\Gamma(P_{100})$ is
$\{(1, 1), (\mathrm{rev}, 1)\}$. -/
theorem pStab_pathAIS2 :
    pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathAIS2) =
      {(1 : SignedAut (SimpleGraph.pathGraph 100)), (TauCeti.pathGraphRevIso 100, 1)} := by
  ext g
  simp only [mem_pStab_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hg
    have hone : (fun _ : Fin 100 ↦ (1 : ℝ)) ∈ colorPolydiagonalSubspace pathAIS2 := by
      rw [mem_colorPolydiagonalSubspace_iff]
      refine ⟨fun _ _ _ ↦ rfl, fun i j hij ↦ ?_⟩
      exfalso
      simp only [pathAIS2_apply] at hij
      split_ifs at hij
    rcases pathGraph_aut_eq_one_or_rev (by omega) g.1 with hφ | hφ <;>
      rcases Int.units_eq_one_or g.2 with hσ | hσ
    · exact Or.inl (Prod.ext hφ hσ)
    · exfalso
      have h0 := congrFun (hg _ hone) ⟨0, by omega⟩
      simp only [signedAutAct_apply, hσ, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one] at h0
      norm_num at h0
    · exact Or.inr (Prod.ext hφ hσ)
    · exfalso
      have h0 := congrFun (hg _ hone) ⟨0, by omega⟩
      simp only [signedAutAct_apply, hσ, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one] at h0
      norm_num at h0
  · rintro (rfl | rfl)
    · intro x _
      exact signedAutAct_one _ x
    · intro x hx
      ext i
      simp only [signedAutAct_apply, Units.val_one, Int.cast_one, one_mul,
        TauCeti.pathGraphRevIso_apply]
      rw [mem_pathAIS2_apply hx i.rev, mem_pathAIS2_apply hx i]
      simp only [rev_mod_four_iff]

/-- The polydiagonal subspace of `pathAIS1` is an anomalous invariant subspace of the $P_{100}$
Laplacian. -/
theorem isAnomalousInvariantSubspace_pathAIS1 :
    IsAnomalousInvariantSubspace (SimpleGraph.pathGraph 100)
      ((SimpleGraph.pathGraph 100).lapMatrix ℝ) (colorPolydiagonalSubspace pathAIS1) := by
  rw [isAnomalousInvariantSubspace_iff, isPolydiagonalSubspace_iff]
  refine ⟨⟨taggedPartitionOfVec pathAIS1, (polydiagonalSubspace_taggedPartitionOfVec _).symm⟩,
    isMatrixInvariant_lapMatrix_pathAIS1, ?_⟩
  intro heq
  let w : Fin 100 → ℝ := fun i ↦ if i.val = 0 ∨ i.val = 99 then 1 else 0
  have hwFix : w ∈ fixSubspace (SimpleGraph.pathGraph 100)
      (pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathAIS1)) := by
    rw [pStab_pathAIS1, mem_fixSubspace_iff]
    intro g hg
    rcases hg with rfl | rfl
    · exact signedAutAct_one _ w
    · ext i
      simp only [signedAutAct_apply, Units.val_one, Int.cast_one, one_mul,
        TauCeti.pathGraphRevIso_apply, w, Fin.val_rev]
      have hiff : (99 - i.val = 0 ∨ 99 - i.val = 99) ↔ (i.val = 0 ∨ i.val = 99) := by omega
      simp [hiff]
  rw [heq, mem_colorPolydiagonalSubspace_iff] at hwFix
  have h03 := hwFix.1 ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [pathAIS1_apply])
  dsimp [w] at h03
  norm_num at h03

/-- The polydiagonal subspace of `pathAIS2` is an anomalous invariant subspace of the $P_{100}$
Laplacian. -/
theorem isAnomalousInvariantSubspace_pathAIS2 :
    IsAnomalousInvariantSubspace (SimpleGraph.pathGraph 100)
      ((SimpleGraph.pathGraph 100).lapMatrix ℝ) (colorPolydiagonalSubspace pathAIS2) := by
  rw [isAnomalousInvariantSubspace_iff, isPolydiagonalSubspace_iff]
  refine ⟨⟨taggedPartitionOfVec pathAIS2, (polydiagonalSubspace_taggedPartitionOfVec _).symm⟩,
    isMatrixInvariant_lapMatrix_pathAIS2, ?_⟩
  intro heq
  let w : Fin 100 → ℝ := fun i ↦ if i.val = 0 ∨ i.val = 99 then 1 else 0
  have hwFix : w ∈ fixSubspace (SimpleGraph.pathGraph 100)
      (pStab (SimpleGraph.pathGraph 100) (colorPolydiagonalSubspace pathAIS2)) := by
    rw [pStab_pathAIS2, mem_fixSubspace_iff]
    intro g hg
    rcases hg with rfl | rfl
    · exact signedAutAct_one _ w
    · ext i
      simp only [signedAutAct_apply, Units.val_one, Int.cast_one, one_mul,
        TauCeti.pathGraphRevIso_apply, w, Fin.val_rev]
      have hiff : (99 - i.val = 0 ∨ 99 - i.val = 99) ↔ (i.val = 0 ∨ i.val = 99) := by omega
      simp [hiff]
  rw [heq, mem_colorPolydiagonalSubspace_iff] at hwFix
  have h03 := hwFix.1 ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp [pathAIS2_apply])
  dsimp [w] at h03
  norm_num at h03

/-! ### Closed-form cosine eigenvectors of the path graph Laplacian -/

/-- The $k$-th closed-form cosine eigenvector of the path graph Laplacian on $P_n$ with components
$(v_k)_i = \cos\!\bigl((i + \tfrac{1}{2}) k \pi / n\bigr)$ in 0-based indexing (matching
$\cos\!\bigl((i - \tfrac{1}{2}) k \pi / n\bigr)$ in 1-based indexing). -/
noncomputable def pathLapEigenvector (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ Real.cos (((i.val : ℝ) + 1 / 2) * (k : ℝ) * Real.pi / (n : ℝ))

theorem pathLapEigenvector_def (n k : ℕ) :
    pathLapEigenvector n k =
      fun i ↦ Real.cos (((i.val : ℝ) + 1 / 2) * (k : ℝ) * Real.pi / (n : ℝ)) := by
  rfl

@[simp]
theorem pathLapEigenvector_apply (n k : ℕ) (i : Fin n) :
    pathLapEigenvector n k i =
      Real.cos (((i.val : ℝ) + 1 / 2) * (k : ℝ) * Real.pi / (n : ℝ)) := by
  rfl

private theorem cos_two_mul_sub_add (θ α : ℝ) :
    (2 - 2 * Real.cos α) * Real.cos θ =
      2 * Real.cos θ - Real.cos (θ - α) - Real.cos (θ + α) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private theorem cos_nat_mul_pi_add_eq_sub (k : ℕ) (x : ℝ) :
    Real.cos ((k : ℝ) * Real.pi + x) = Real.cos ((k : ℝ) * Real.pi - x) := by
  rw [Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
  ring

/-- For every $n \ge 1$ and $k \in \mathbb{N}$, the cosine vector `pathLapEigenvector n k` is an
eigenvector of the path graph Laplacian $L(P_n)$ with eigenvalue
$2 - 2 \cos(k \pi / n)$. -/
theorem pathLapMatrix_mulVec_eigenvector (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ((SimpleGraph.pathGraph n).lapMatrix ℝ).mulVec (pathLapEigenvector n k) =
      (2 - 2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ))) • pathLapEigenvector n k := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · ext i
    rw [pathGraph_lapMatrix_mulVec_one_vertex, Pi.smul_apply, smul_eq_mul,
      pathLapEigenvector_apply]
    have hi0 : i.val = 0 := by omega
    simp only [hi0, Nat.cast_zero, zero_add, Nat.cast_one, div_one]
    have hmul := cos_two_mul_sub_add (1 / 2 * (k : ℝ) * Real.pi) ((k : ℝ) * Real.pi)
    rw [hmul]
    have hsub : 1 / 2 * (k : ℝ) * Real.pi - (k : ℝ) * Real.pi =
        -(1 / 2 * (k : ℝ) * Real.pi) := by ring
    have hadd : 1 / 2 * (k : ℝ) * Real.pi + (k : ℝ) * Real.pi =
        (k : ℝ) * Real.pi + 1 / 2 * (k : ℝ) * Real.pi := by ring
    have hsub' : (k : ℝ) * Real.pi - 1 / 2 * (k : ℝ) * Real.pi =
        1 / 2 * (k : ℝ) * Real.pi := by ring
    rw [hsub, Real.cos_neg, hadd, cos_nat_mul_pi_add_eq_sub, hsub']
    ring
  · have hn2 : 2 ≤ n := hgt
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, pathLapEigenvector_apply]
    set α : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
    have hθ : ∀ j : ℕ, ((j : ℝ) + 1 / 2) * (k : ℝ) * Real.pi / (n : ℝ) =
        ((j : ℝ) + 1 / 2) * α := by
      intro j
      dsimp [α]
      ring
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, pathGraph_lapMatrix_mulVec_zero hn2]
      simp only [pathLapEigenvector_apply, hθ]
      rw [cos_two_mul_sub_add ((((0 : ℕ) : ℝ) + 1 / 2) * α) α]
      have h1 : (((0 : ℕ) : ℝ) + 1 / 2) * α - α = -((((0 : ℕ) : ℝ) + 1 / 2) * α) := by
        push_cast
        ring
      have h2 : (((0 : ℕ) : ℝ) + 1 / 2) * α + α = (((1 : ℕ) : ℝ) + 1 / 2) * α := by
        push_cast
        ring
      rw [h1, Real.cos_neg, h2]
      ring
    · by_cases hilast : i.val = n - 1
      · have hi : i = ⟨n - 1, by omega⟩ := Fin.ext hilast
        rw [hi, pathGraph_lapMatrix_mulVec_last hn2]
        simp only [pathLapEigenvector_apply, hθ]
        rw [cos_two_mul_sub_add ((((n - 1 : ℕ) : ℝ) + 1 / 2) * α) α]
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hn2' : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
        have hsub : (((n - 1 : ℕ) : ℝ) + 1 / 2) * α - α =
            (((n - 2 : ℕ) : ℝ) + 1 / 2) * α := by
          rw [hn1, hn2']
          ring
        have hadd : (((n - 1 : ℕ) : ℝ) + 1 / 2) * α + α =
            (k : ℝ) * Real.pi + (1 / 2) * α := by
          rw [hn1]
          dsimp [α]
          field_simp [hn0]
          ring
        have hback : (k : ℝ) * Real.pi - (1 / 2) * α =
            (((n - 1 : ℕ) : ℝ) + 1 / 2) * α := by
          rw [hn1]
          dsimp [α]
          field_simp [hn0]
          ring
        rw [hsub, hadd, cos_nat_mul_pi_add_eq_sub, hback]
        ring
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hlt : i.val + 1 < n := by omega
        rw [pathGraph_lapMatrix_mulVec_interior _ i hpos hlt]
        simp only [pathLapEigenvector_apply, hθ]
        rw [cos_two_mul_sub_add (((i.val : ℝ) + 1 / 2) * α) α]
        have hm1 : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]
        have hp1 : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by
          push_cast
          ring
        rw [hm1, hp1]
        have h1 : ((i.val : ℝ) + 1 / 2) * α - α = ((i.val : ℝ) - 1 + 1 / 2) * α := by ring
        have h2 : ((i.val : ℝ) + 1 / 2) * α + α = ((i.val : ℝ) + 1 + 1 / 2) * α := by ring
        rw [h1, h2]

/-- For every $n \ge 1$ and $k \in \{0, \ldots, n - 1\}$, the cosine eigenvector
`pathLapEigenvector n k` is nonzero (its $0$-th component is $\cos(k \pi / (2n)) > 0$). -/
theorem pathLapEigenvector_ne_zero {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    pathLapEigenvector n k ≠ 0 := by
  intro hzero
  have h0 := congrFun hzero ⟨0, by omega⟩
  rw [pathLapEigenvector_apply, Pi.zero_apply] at h0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have harg_nonneg : 0 ≤ (((0 : ℕ) : ℝ) + 1 / 2) * (k : ℝ) * Real.pi / (n : ℝ) := by positivity
  have harg_lt : (((0 : ℕ) : ℝ) + 1 / 2) * (k : ℝ) * Real.pi / (n : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [Nat.cast_zero, zero_add]
    nlinarith
  have hpos : 0 < Real.cos ((((0 : ℕ) : ℝ) + 1 / 2) * (k : ℝ) * Real.pi / (n : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩
  linarith

/-- Specialization of `pathLapMatrix_mulVec_eigenvector` to the $100$-vertex path graph $P_{100}$.
-/
theorem path100_lapMatrix_mulVec_eigenvector (k : ℕ) :
    ((SimpleGraph.pathGraph 100).lapMatrix ℝ).mulVec (pathLapEigenvector 100 k) =
      (2 - 2 * Real.cos ((k : ℝ) * Real.pi / 100)) • pathLapEigenvector 100 k := by
  simpa using pathLapMatrix_mulVec_eigenvector 100 (by omega) k

/-- For every $k \in \{0, \ldots, 99\}$, the $k$-th cosine eigenvector of $L(P_{100})$ is nonzero.
-/
theorem path100_lapEigenvector_ne_zero {k : ℕ} (hk : k < 100) :
    pathLapEigenvector 100 k ≠ 0 :=
  pathLapEigenvector_ne_zero (by omega) hk

end Papers.arxiv_2411_10904
