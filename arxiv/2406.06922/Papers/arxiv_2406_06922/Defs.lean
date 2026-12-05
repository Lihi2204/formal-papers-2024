module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aniruddha Samanta, Deepshikha, Kinkar Chandra Das, "Unifying adjacency, Laplacian, and signless
Laplacian theories", arXiv:2406.06922 (2024-06-10), https://arxiv.org/abs/2406.06922. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian

import PaperLib.Analysis.Matrix.SymmetricAdjoint
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# The $B_\alpha$-Matrix and Sorted Graph Spectra

This module defines the $B_\alpha$-matrix `bAlphaMatrix`
($B_\alpha(G) = \alpha A(G) + (1 - \alpha) L(G)$) of a finite simple graph `G`, develops its
algebraic decompositions, specializations to $L(G)$, $D(G)$, $Q(G)$, and $A(G)$, characteristic
polynomial, real spectrum multiset, sorted real eigenvalues `bAlphaEigenvalues` and
`signlessLapEigenvalues`, graph-isomorphism invariance, and a concrete $K_2$ witness.

## Main declarations

- **$B_\alpha$-matrix and algebraic properties (`Papers.arxiv_2406_06922`)**:
  `bAlphaMatrix`, `bAlphaMatrix_def`, `bAlphaMatrix_apply_self`, `bAlphaMatrix_apply_ne`,
  `bAlphaMatrix_apply_of_adj`, `bAlphaMatrix_apply_of_ne_not_adj`, `bAlphaMatrix_bot`,
  `bAlphaMatrix_zero`, `bAlphaMatrix_one`, `two_smul_bAlphaMatrix_half`, `bAlphaMatrix_half`,
  `three_smul_bAlphaMatrix_two_thirds`, `bAlphaMatrix_two_thirds`, `bAlphaMatrix_eq_adj_add_deg`,
  `bAlphaMatrix_eq_lap_add_deg`, `smul_convexAdjMatrix_eq_bAlphaMatrix`,
  `bAlphaMatrix_mulVec_apply`, `isSymm_bAlphaMatrix`, `isHermitian_bAlphaMatrix`,
  `bAlphaMatrix_map`, `iso_reindex_bAlphaMatrix`.
- **Characteristic polynomials and sorted real spectra (`Papers.arxiv_2406_06922`)**:
  `bAlphaCharpoly`, `bAlphaCharpoly_def`, `monic_bAlphaCharpoly`, `map_bAlphaCharpoly`,
  `splits_bAlphaCharpoly`, `bAlphaSpectrum`, `bAlphaSpectrum_def`, `card_bAlphaSpectrum`,
  `iso_bAlphaCharpoly_eq`, `iso_bAlphaSpectrum_eq`, `bAlphaEigenvalues`, `bAlphaEigenvalues_def`,
  `bAlphaEigenvalues_apply`, `bAlphaEigenvalues_antitone`,
  `bAlphaSpectrum_eq_map_univ_bAlphaEigenvalues`, `iso_bAlphaEigenvalues_eq`,
  `signlessLapEigenvalues`, `signlessLapEigenvalues_def`, `signlessLapEigenvalues_apply`,
  `signlessLapEigenvalues_antitone`, `signlessLapEigenvalues_nonneg`,
  `bAlphaEigenvalues_zero_eq_lapMatrixEigenvalues`, `bAlphaEigenvalues_one_eq_adjEigenvalues`,
  `three_mul_bAlphaEigenvalues_two_thirds_eq_signlessLapEigenvalues`,
  `isReal_of_mem_spectrum_bAlphaMatrix_complex`, `mem_bAlphaSpectrum_iff_exists_mulVec_eq_smul`,
  `mem_range_bAlphaEigenvalues_iff`, `bAlphaCharpoly_completeGraph_fin_two`,
  `bAlphaSpectrum_completeGraph_fin_two`.

## Source correspondence

Corresponds to `arXiv:2406.06922v1`:
- Section 1, Definition 1.1: `bAlphaMatrix`, `bAlphaMatrix_def`.
- Section 1, Remark 1.1: `bAlphaMatrix_zero`, `bAlphaMatrix_one`,
  `two_smul_bAlphaMatrix_half`, `bAlphaMatrix_half`, `three_smul_bAlphaMatrix_two_thirds`,
  `bAlphaMatrix_two_thirds`.
- Section 2, equation `\label{eq1.1}`: `bAlphaEigenvalues`, `bAlphaEigenvalues_antitone`,
  `signlessLapEigenvalues`, and `SimpleGraph.lapMatrixEigenvalues`.
- Section 3, matrix decompositions: `bAlphaMatrix_eq_adj_add_deg`,
  `bAlphaMatrix_eq_lap_add_deg`.
- Section 3, Proposition 3.1: `isReal_of_mem_spectrum_bAlphaMatrix_complex`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph

/-- The sorted real eigenvalues `μ₁(G) ≥ ⋯ ≥ μₙ(G)` of `G.lapMatrix ℝ`, indexed in nonincreasing
order by `Fin (Fintype.card V)`. -/
noncomputable def lapMatrixEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀

/-- Definitional expansion of `SimpleGraph.lapMatrixEigenvalues`. -/
theorem lapMatrixEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrixEigenvalues = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ := by
  rfl

/-- Every sorted Laplacian eigenvalue of a finite simple graph is nonnegative. -/
theorem lapMatrixEigenvalues_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    0 ≤ G.lapMatrixEigenvalues i := by
  rw [lapMatrixEigenvalues_def]
  exact (G.posSemidef_lapMatrix ℝ).eigenvalues₀_nonneg i

/-- The smallest sorted Laplacian eigenvalue of a finite simple graph on a nonempty vertex type is
`0`. -/
theorem last_lapEigenvalue_eq_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrixEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  refine le_antisymm ?_ (G.lapMatrixEigenvalues_nonneg _)
  have hzero : (0 : ℝ) ∈ (G.lapMatrix ℝ).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary V)), ?_⟩
    rw [zero_smul]
    ext v
    simp [SimpleGraph.lapMatrix_mulVec_apply']
  rw [(G.isHermitian_lapMatrix ℝ).roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hzero
  obtain ⟨i, _, hi⟩ := hzero
  rw [lapMatrixEigenvalues_def, ← hi]
  exact (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))

end SimpleGraph

namespace Papers.arxiv_2406_06922

open SimpleGraph Matrix
open scoped Matrix Polynomial

/-! ### 1. The $B_\alpha$-Matrix and Its Algebraic Properties -/

section MatrixDefs

variable {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]

/-- The **$B_\alpha$-matrix** $B_\alpha(G) = \alpha A(G) + (1 - \alpha) L(G)$ of a finite simple
graph `G` over a ring `R`. -/
def bAlphaMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) : Matrix V V R :=
  α • G.adjMatrix R + (1 - α) • G.lapMatrix R

/-- Definitional expansion of `bAlphaMatrix`. -/
theorem bAlphaMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    bAlphaMatrix G α = α • G.adjMatrix R + (1 - α) • G.lapMatrix R := by
  rfl

/-- Diagonal entry of `bAlphaMatrix G α`: equals `(1 - α) * G.degree v`. -/
@[simp, grind =]
theorem bAlphaMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (v : V) :
    bAlphaMatrix G α v v = (1 - α) * (G.degree v : R) := by
  simp [bAlphaMatrix_def, lapMatrix, degMatrix, adjMatrix_apply]

/-- Off-diagonal entry (`u ≠ v`) of `bAlphaMatrix G α`: `2 * α - 1` if `G.Adj u v`, else `0`. -/
@[simp, grind =]
theorem bAlphaMatrix_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) {u v : V}
    (h : u ≠ v) :
    bAlphaMatrix G α u v = if G.Adj u v then 2 * α - 1 else 0 := by
  simp only [bAlphaMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lapMatrix,
    Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ h, adjMatrix_apply, zero_sub]
  split_ifs
  · rw [mul_one, mul_neg, mul_one, two_mul]
    abel
  · simp

/-- Entry of `bAlphaMatrix G α` at an adjacent pair `G.Adj u v`. -/
theorem bAlphaMatrix_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] (α : R) {u v : V}
    (h : G.Adj u v) : bAlphaMatrix G α u v = 2 * α - 1 := by
  simp [bAlphaMatrix_apply_ne G α (G.ne_of_adj h), h]

/-- Entry of `bAlphaMatrix G α` at distinct non-adjacent vertices. -/
theorem bAlphaMatrix_apply_of_ne_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] (α : R)
    {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) : bAlphaMatrix G α u v = 0 := by
  simp [bAlphaMatrix_apply_ne G α hne, hn]

/-- The $B_\alpha$-matrix of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem bAlphaMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (α : R) :
    bAlphaMatrix (⊥ : SimpleGraph V) α = 0 := by
  ext u v
  by_cases h : u = v <;> simp [h]

/-- At `α = 0`, `bAlphaMatrix G 0` equals the Laplacian matrix `G.lapMatrix R`. -/
@[simp]
theorem bAlphaMatrix_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    bAlphaMatrix G (0 : R) = G.lapMatrix R := by
  simp [bAlphaMatrix_def]

/-- At `α = 1`, `bAlphaMatrix G 1` equals the adjacency matrix `G.adjMatrix R`. -/
@[simp]
theorem bAlphaMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    bAlphaMatrix G (1 : R) = G.adjMatrix R := by
  simp [bAlphaMatrix_def]

/-- Equivalent decomposition $B_\alpha(G) = (2\alpha - 1) A(G) + (1 - \alpha) D(G)$ over any ring
`R`. -/
theorem bAlphaMatrix_eq_adj_add_deg (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    bAlphaMatrix G α = (2 * α - 1) • G.adjMatrix R + (1 - α) • G.degMatrix R := by
  ext u v
  by_cases h : u = v
  · subst h
    simp [degMatrix, adjMatrix_apply]
  · simp only [bAlphaMatrix_apply_ne G α h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_ne _ h, mul_zero, add_zero, adjMatrix_apply]
    split_ifs <;> simp

/-- Equivalent decomposition $B_\alpha(G) = (1 - 2\alpha) L(G) + \alpha D(G)$ over any ring `R`. -/
theorem bAlphaMatrix_eq_lap_add_deg (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    bAlphaMatrix G α = (1 - 2 * α) • G.lapMatrix R + α • G.degMatrix R := by
  ext u v
  by_cases h : u = v
  · subst h
    simp only [bAlphaMatrix_apply_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply,
      G.loopless.irrefl u, ↓reduceIte, sub_zero]
    rw [← add_mul, two_mul]
    congr 1
    abel
  · simp only [bAlphaMatrix_apply_ne G α h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ h, adjMatrix_apply,
      zero_sub, mul_zero, add_zero]
    split_ifs
    · rw [mul_neg, mul_one, neg_sub]
    · simp

/-- Matrix-vector action of `bAlphaMatrix G α`. -/
theorem bAlphaMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (v : V)
    (x : V → R) :
    (bAlphaMatrix G α *ᵥ x) v =
      (1 - α) * (G.degree v : R) * x v + (2 * α - 1) * ∑ u ∈ G.neighborFinset v, x u := by
  rw [bAlphaMatrix_eq_adj_add_deg G α]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    degMatrix_mulVec_apply, adjMatrix_mulVec_apply, mul_assoc, add_comm]

/-- `bAlphaMatrix G α` is symmetric over any ring `R`. -/
theorem isSymm_bAlphaMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (bAlphaMatrix G α).IsSymm := by
  ext u v
  by_cases h : u = v
  · subst h
    simp
  · simp [Matrix.transpose_apply, h, Ne.symm h, G.adj_comm]

/-- Ring-homomorphism functoriality for `bAlphaMatrix G α`. -/
theorem bAlphaMatrix_map {S : Type*} [Ring S] (G : SimpleGraph V) [DecidableRel G.Adj] (α : R)
    (f : R →+* S) : (bAlphaMatrix G α).map f = bAlphaMatrix G (f α) := by
  ext u v
  by_cases h : u = v
  · subst h
    simp
  · simp only [Matrix.map_apply, bAlphaMatrix_apply_ne G _ h]
    split_ifs <;> simp [map_ofNat]

end MatrixDefs

section FieldAndRealSpecializations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Over a field `K` and for `α ≠ 0`, rescaling Nikiforov's convex adjacency matrix at
`(1 - α) / α` recovers `bAlphaMatrix G α`:
`α • G.convexAdjMatrix ((1 - α) / α) = bAlphaMatrix G α`. -/
theorem smul_convexAdjMatrix_eq_bAlphaMatrix {K : Type*} [Field K] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : K} (hα : α ≠ 0) :
    α • G.convexAdjMatrix ((1 - α) / α) = bAlphaMatrix G α := by
  ext u v
  by_cases h : u = v
  · subst h
    simp only [Matrix.smul_apply, smul_eq_mul, convexAdjMatrix_apply_self, bAlphaMatrix_apply_self]
    rw [← mul_assoc, mul_div_cancel₀ _ hα]
  · simp only [Matrix.smul_apply, smul_eq_mul, convexAdjMatrix_apply_ne G _ h,
      bAlphaMatrix_apply_ne G _ h]
    split_ifs
    · field_simp [hα]
      ring
    · simp

/-- Over `ℝ`, `bAlphaMatrix G α` is Hermitian. -/
theorem isHermitian_bAlphaMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (bAlphaMatrix G α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_bAlphaMatrix G α)

/-- Over `ℝ`, `2 • bAlphaMatrix G (1 / 2)` equals the degree matrix `G.degMatrix ℝ`. -/
theorem two_smul_bAlphaMatrix_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 : ℝ) • bAlphaMatrix G (1 / 2 : ℝ) = G.degMatrix ℝ := by
  ext u v
  by_cases h : u = v
  · subst h
    simp only [Matrix.smul_apply, smul_eq_mul, bAlphaMatrix_apply_self, degMatrix,
      Matrix.diagonal_apply_eq]
    ring
  · simp only [Matrix.smul_apply, smul_eq_mul, bAlphaMatrix_apply_ne G _ h, degMatrix,
      Matrix.diagonal_apply_ne _ h]
    split_ifs <;> norm_num

/-- Over `ℝ`, `bAlphaMatrix G (1 / 2)` equals `(1 / 2) • G.degMatrix ℝ`. -/
theorem bAlphaMatrix_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    bAlphaMatrix G (1 / 2 : ℝ) = (1 / 2 : ℝ) • G.degMatrix ℝ := by
  rw [← two_smul_bAlphaMatrix_half G, smul_smul]
  norm_num

/-- Over `ℝ`, `3 • bAlphaMatrix G (2 / 3)` equals the signless Laplacian matrix
`G.signlessLapMatrix ℝ`. -/
theorem three_smul_bAlphaMatrix_two_thirds (G : SimpleGraph V) [DecidableRel G.Adj] :
    (3 : ℝ) • bAlphaMatrix G (2 / 3 : ℝ) = G.signlessLapMatrix ℝ := by
  ext u v
  by_cases h : u = v
  · subst h
    simp only [Matrix.smul_apply, smul_eq_mul, bAlphaMatrix_apply_self, signlessLapMatrix_apply_eq]
    ring
  · simp only [Matrix.smul_apply, smul_eq_mul, bAlphaMatrix_apply_ne G _ h,
      signlessLapMatrix_apply_ne G ℝ h]
    split_ifs <;> norm_num

/-- Over `ℝ`, `bAlphaMatrix G (2 / 3)` equals `(1 / 3) • G.signlessLapMatrix ℝ`. -/
theorem bAlphaMatrix_two_thirds (G : SimpleGraph V) [DecidableRel G.Adj] :
    bAlphaMatrix G (2 / 3 : ℝ) = (1 / 3 : ℝ) • G.signlessLapMatrix ℝ := by
  rw [← three_smul_bAlphaMatrix_two_thirds G, smul_smul]
  norm_num

end FieldAndRealSpecializations

/-! ### 2. Characteristic Polynomials, Real Spectra, and Sorted Eigenvalues -/

section Charpoly

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- The monic characteristic polynomial $\det(x I - B_\alpha(G))$ of `bAlphaMatrix G α` over a
commutative ring `R`. -/
noncomputable def bAlphaCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) : R[X] :=
  (bAlphaMatrix G α).charpoly

/-- Definitional expansion of `bAlphaCharpoly`. -/
theorem bAlphaCharpoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    bAlphaCharpoly G α = (bAlphaMatrix G α).charpoly := by
  rfl

/-- `bAlphaCharpoly G α` is monic. -/
theorem monic_bAlphaCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (bAlphaCharpoly G α).Monic :=
  Matrix.charpoly_monic _

/-- Ring-homomorphism functoriality for `bAlphaCharpoly G α`. -/
theorem map_bAlphaCharpoly {S : Type*} [CommRing S] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : R) (f : R →+* S) : (bAlphaCharpoly G α).map f = bAlphaCharpoly G (f α) := by
  rw [bAlphaCharpoly_def, bAlphaCharpoly_def, ← Matrix.charpoly_map, bAlphaMatrix_map]

end Charpoly

section RealSpectra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Over `ℝ`, `bAlphaCharpoly G α` splits into linear factors. -/
theorem splits_bAlphaCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (bAlphaCharpoly G α).Splits :=
  (isHermitian_bAlphaMatrix G α).splits_charpoly

/-- The real $B_\alpha$-spectrum multiset of `G`, defined as `(bAlphaCharpoly G α).roots`. -/
noncomputable def bAlphaSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Multiset ℝ :=
  (bAlphaCharpoly G α).roots

/-- Definitional expansion of `bAlphaSpectrum`. -/
theorem bAlphaSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    bAlphaSpectrum G α = (bAlphaCharpoly G α).roots := by
  rfl

/-- The sorted real eigenvalues $\lambda_1(B_\alpha) \ge \cdots \ge \lambda_n(B_\alpha)$ of
`bAlphaMatrix G α`, indexed in nonincreasing order by `Fin (Fintype.card V)`. -/
noncomputable def bAlphaEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Fin (Fintype.card V) → ℝ :=
  (isHermitian_bAlphaMatrix G α).eigenvalues₀

/-- Definitional expansion of `bAlphaEigenvalues`. -/
theorem bAlphaEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    bAlphaEigenvalues G α = (isHermitian_bAlphaMatrix G α).eigenvalues₀ := by
  rfl

/-- Entrywise expansion of `bAlphaEigenvalues`. -/
@[simp]
theorem bAlphaEigenvalues_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (i : Fin (Fintype.card V)) :
    bAlphaEigenvalues G α i = (isHermitian_bAlphaMatrix G α).eigenvalues₀ i := by
  rfl

/-- The sorted $B_\alpha$-eigenvalues `bAlphaEigenvalues G α` are antitone (nonincreasing). -/
theorem bAlphaEigenvalues_antitone (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Antitone (bAlphaEigenvalues G α) :=
  (isHermitian_bAlphaMatrix G α).eigenvalues₀_antitone

/-- The $B_\alpha$-spectrum multiset equals the multiset of entries of
`bAlphaEigenvalues G α`. -/
theorem bAlphaSpectrum_eq_map_univ_bAlphaEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    bAlphaSpectrum G α = Multiset.map (bAlphaEigenvalues G α) Finset.univ.val := by
  simpa [bAlphaSpectrum_def, bAlphaCharpoly_def, bAlphaEigenvalues_def] using
    (isHermitian_bAlphaMatrix G α).roots_charpoly_eq_eigenvalues₀

/-- The real $B_\alpha$-spectrum multiset has cardinality `Fintype.card V`. -/
@[simp]
theorem card_bAlphaSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (bAlphaSpectrum G α).card = Fintype.card V := by
  rw [bAlphaSpectrum_eq_map_univ_bAlphaEigenvalues, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- The sorted real signless Laplacian eigenvalues $q_1(G) \ge \cdots \ge q_n(G)$ of
`G.signlessLapMatrix ℝ`, indexed in nonincreasing order by `Fin (Fintype.card V)`. -/
noncomputable def signlessLapEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀

/-- Definitional expansion of `signlessLapEigenvalues`. -/
theorem signlessLapEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    signlessLapEigenvalues G = (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ := by
  rfl

/-- Entrywise expansion of `signlessLapEigenvalues`. -/
@[simp]
theorem signlessLapEigenvalues_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    signlessLapEigenvalues G i = (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ i := by
  rfl

/-- The sorted signless Laplacian eigenvalues `signlessLapEigenvalues G` are antitone
(nonincreasing). -/
theorem signlessLapEigenvalues_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (signlessLapEigenvalues G) :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_antitone

/-- Every sorted signless Laplacian eigenvalue of a finite simple graph is nonnegative. -/
theorem signlessLapEigenvalues_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    0 ≤ signlessLapEigenvalues G i := by
  rw [signlessLapEigenvalues_apply]
  exact G.posSemidef_signlessLapMatrix.eigenvalues₀_nonneg i

/-- At `α = 0`, the sorted $B_\alpha$-eigenvalues coincide with `G.lapMatrixEigenvalues`. -/
theorem bAlphaEigenvalues_zero_eq_lapMatrixEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    bAlphaEigenvalues G 0 = G.lapMatrixEigenvalues := by
  funext i
  rw [bAlphaEigenvalues_apply, lapMatrixEigenvalues_def]
  have h : bAlphaMatrix G (0 : ℝ) = G.lapMatrix ℝ := bAlphaMatrix_zero G
  congr!

/-- At `α = 1`, the sorted $B_\alpha$-eigenvalues coincide with `G.adjEigenvalues`. -/
theorem bAlphaEigenvalues_one_eq_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    bAlphaEigenvalues G 1 = G.adjEigenvalues := by
  funext i
  rw [bAlphaEigenvalues_apply, adjEigenvalues_def]
  have h : bAlphaMatrix G (1 : ℝ) = G.adjMatrix ℝ := bAlphaMatrix_one G
  congr!

/-- At `α = 2 / 3`, scaling `bAlphaEigenvalues G (2 / 3)` by `3` yields
`signlessLapEigenvalues G`. -/
theorem three_mul_bAlphaEigenvalues_two_thirds_eq_signlessLapEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    3 * bAlphaEigenvalues G (2 / 3) i = signlessLapEigenvalues G i := by
  rw [bAlphaEigenvalues_apply, signlessLapEigenvalues_apply,
    ← Matrix.eigenvalues₀_smul_of_nonneg (isHermitian_bAlphaMatrix G (2 / 3)) (by norm_num) i]
  have h : (3 : ℝ) • bAlphaMatrix G (2 / 3 : ℝ) = G.signlessLapMatrix ℝ :=
    three_smul_bAlphaMatrix_two_thirds G
  congr!

/-- Every complex eigenvalue of `(bAlphaMatrix G α).map Complex.ofRealHom` is real (has zero
imaginary part). -/
theorem isReal_of_mem_spectrum_bAlphaMatrix_complex (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) {z : ℂ} (hz : z ∈ spectrum ℂ ((bAlphaMatrix G α).map Complex.ofRealHom)) :
    ∃ r : ℝ, z = (r : ℂ) := by
  have hroot : ((bAlphaMatrix G α).map Complex.ofRealHom).charpoly.IsRoot z :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  rw [Polynomial.IsRoot, Matrix.charpoly_map, (isHermitian_bAlphaMatrix G α).charpoly_eq,
    Polynomial.map_prod] at hroot
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and] at hroot
  obtain ⟨i, hi⟩ := hroot
  exact ⟨(isHermitian_bAlphaMatrix G α).eigenvalues i, sub_eq_zero.mp hi⟩

/-- A real number `μ` belongs to `bAlphaSpectrum G α` if and only if `bAlphaMatrix G α` admits a
nonzero real eigenvector with eigenvalue `μ`. -/
theorem mem_bAlphaSpectrum_iff_exists_mulVec_eq_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (α μ : ℝ) :
    μ ∈ bAlphaSpectrum G α ↔ ∃ v : V → ℝ, v ≠ 0 ∧ bAlphaMatrix G α *ᵥ v = μ • v := by
  rw [bAlphaSpectrum_def, bAlphaCharpoly_def,
    Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]

/-- A real number `μ` lies in the range of `bAlphaEigenvalues G α` if and only if
`μ ∈ bAlphaSpectrum G α`. -/
theorem mem_range_bAlphaEigenvalues_iff (G : SimpleGraph V) [DecidableRel G.Adj] (α μ : ℝ) :
    μ ∈ Set.range (bAlphaEigenvalues G α) ↔ μ ∈ bAlphaSpectrum G α := by
  rw [bAlphaSpectrum_eq_map_univ_bAlphaEigenvalues]
  simp only [Set.mem_range, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]

end RealSpectra

/-! ### 3. Graph Isomorphism Invariance -/

private lemma iso_degree_eq_symm {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : W) :
    G.degree (e.symm w) = H.degree w := by
  have h := (e.degree_eq (e.symm w)).symm
  rwa [e.apply_symm_apply] at h

section IsoInvariance

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Reindexing `bAlphaMatrix G α` along `e : G ≃g H` yields `bAlphaMatrix H α`. -/
theorem iso_reindex_bAlphaMatrix {R : Type*} [Ring R] (e : G ≃g H) (α : R) :
    (bAlphaMatrix G α).reindex e e = bAlphaMatrix H α := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change bAlphaMatrix G α (e.symm u) (e.symm v) = bAlphaMatrix H α u v
  by_cases huv : u = v
  · subst huv
    rw [bAlphaMatrix_apply_self, bAlphaMatrix_apply_self, iso_degree_eq_symm e u]
  · have hne : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
    have hadj : G.Adj (e.symm u) (e.symm v) ↔ H.Adj u v := e.symm.map_adj_iff
    rw [bAlphaMatrix_apply_ne G α hne, bAlphaMatrix_apply_ne H α huv]
    simp only [hadj]

/-- Isomorphic finite simple graphs have equal $B_\alpha$-characteristic polynomials. -/
theorem iso_bAlphaCharpoly_eq {R : Type*} [CommRing R] (e : G ≃g H) (α : R) :
    bAlphaCharpoly G α = bAlphaCharpoly H α := by
  rw [bAlphaCharpoly_def, bAlphaCharpoly_def, ← iso_reindex_bAlphaMatrix e α,
    Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal real $B_\alpha$-spectra. -/
theorem iso_bAlphaSpectrum_eq (e : G ≃g H) (α : ℝ) :
    bAlphaSpectrum G α = bAlphaSpectrum H α := by
  rw [bAlphaSpectrum_def, bAlphaSpectrum_def, iso_bAlphaCharpoly_eq e α]

/-- Isomorphic finite simple graphs have equal sorted real $B_\alpha$-eigenvalues up to `finCongr`
along the cardinality equivalence. -/
theorem iso_bAlphaEigenvalues_eq (e : G ≃g H) (α : ℝ) :
    bAlphaEigenvalues G α =
      bAlphaEigenvalues H α ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn (bAlphaEigenvalues G α) = List.ofFn (bAlphaEigenvalues H α) := by
    rw [bAlphaEigenvalues_def, bAlphaEigenvalues_def,
      ← (isHermitian_bAlphaMatrix G α).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_bAlphaMatrix H α).sort_roots_charpoly_eq_eigenvalues₀,
      ← bAlphaCharpoly_def, ← bAlphaCharpoly_def, iso_bAlphaCharpoly_eq e α]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (bAlphaEigenvalues H α) (Fin.ext rfl))

end IsoInvariance

/-! ### 4. Concrete `[Nontrivial]` Witness: $K_2$ -/

section Witnesses

/-- For the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`), the $B_\alpha$-characteristic
polynomial over any commutative ring `R` is `(X - α) * (X - (2 - 3 * α))`. -/
theorem bAlphaCharpoly_completeGraph_fin_two {R : Type*} [CommRing R] (α : R) :
    bAlphaCharpoly (⊤ : SimpleGraph (Fin 2)) α =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (2 - 3 * α)) := by
  rw [bAlphaCharpoly_def, Matrix.charpoly, Matrix.det_fin_two]
  have h00 : bAlphaMatrix (⊤ : SimpleGraph (Fin 2)) α 0 0 = 1 - α := by
    simp [bAlphaMatrix_apply_self]
  have h11 : bAlphaMatrix (⊤ : SimpleGraph (Fin 2)) α 1 1 = 1 - α := by
    simp [bAlphaMatrix_apply_self]
  have h01 : bAlphaMatrix (⊤ : SimpleGraph (Fin 2)) α 0 1 = 2 * α - 1 := by
    rw [bAlphaMatrix_apply_of_adj α (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)]
  have h10 : bAlphaMatrix (⊤ : SimpleGraph (Fin 2)) α 1 0 = 2 * α - 1 := by
    rw [bAlphaMatrix_apply_of_adj α (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 1 0)]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    h00, h11, h01, h10, map_sub, map_one, map_mul, map_ofNat]
  ring

/-- For the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`), the real $B_\alpha$-spectrum multiset
is `{α, 2 - 3 * α}`. -/
theorem bAlphaSpectrum_completeGraph_fin_two (α : ℝ) :
    bAlphaSpectrum (⊤ : SimpleGraph (Fin 2)) α = {α, 2 - 3 * α} := by
  have hne : (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (2 - 3 * α)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [bAlphaSpectrum_def, bAlphaCharpoly_completeGraph_fin_two, Polynomial.roots_mul hne,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

end Witnesses

end Papers.arxiv_2406_06922
