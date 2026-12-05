module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness

/-!
# Spectral Anticommutator Identities, Polyhedral Kernel Simplices, and Positive Gram Perturbations

This module formalizes the spectral, polyhedral, rank-one symmetric basis, and positive Gram
factorization machinery from Appendix A and Section 3 of O. I. Kostyukova, *Properties of the
complementarity set for the cone of copositive matrices* (`arXiv:2404.17375v1`), working over
arbitrary finite index types `P` so that all results specialize uniformly both to `Fin p` and to
block sub-index types:

1. **Anticommuting symmetric matrices with positive-definite sum**: if symmetric matrices `U, X`
   satisfy `U * X + X * U = 0` and `(X + U).PosDef`, then both `X` and `U` are positive
   semidefinite and `U * X = 0 = X * U`.
2. **Perturbed anticommutators on orthogonal positive semidefinite blocks**: for positive
   semidefinite `X, W` with `W * X = 0` and symmetric `Y` satisfying `X * Y + Y * X = 0`, the
   symmetric matrix `Z = Y * W + W * Y` satisfies `X * Z = 0`, and if `(X + W).PosDef` and
   `Z = 0` then `Y = 0`.
3. **Polyhedral extreme-point finiteness and kernel-simplex vertices**: every polyhedron defined by
   finitely many linear inequalities has finitely many extreme points; for any matrix `X` whose
   kernel `kerSubspace X` contains a strictly positive vector, the extreme points of the compact
   polytope `kerSimplex X` span `kerSubspace X`.
4. **Upper-triangular index pairs, Dickinson linear independence, and kernel rank-one spanning**:
   polymorphic upper-triangular pairs `upperPairs I` of cardinality `|I|(|I| + 1) / 2`, linear
   independence of `(τ i + τ j)(τ i + τ j)ᵀ` for `(i, j) ∈ upperPairs I` when `{τ j : j ∈ I}` is
   linearly independent, and representation of any symmetric `Z` satisfying `X * Z = 0` in the
   span of `(τ i + τ j)(τ i + τ j)ᵀ` over a spanning set or basis of `kerSubspace X`.
5. **Orthogonal equivalence of Gram factors and positive factor perturbation**: real rectangular
   matrices `L, M` satisfy `L * Lᵀ = M * Mᵀ` iff `L * Ω = M` (`L = M * Ωᵀ`) for an orthogonal
   matrix `Ω`, and strictly positive Gram factorizations `W₀ = M₀ * M₀ᵀ` persist continuously for
   positive semidefinite perturbations `W(ε) → W₀`.

## Main declarations

- `Papers.arxiv_2404_17375.posSemidef_and_mul_eq_zero_of_anticomm_of_add_posDef`,
  `Papers.arxiv_2404_17375.mem_psdCone_and_mul_eq_zero_of_anticomm_of_add_mem_interior`.
- `Papers.arxiv_2404_17375.isSymm_mul_add_mul_comm`,
  `Papers.arxiv_2404_17375.mul_anticomm_eq_zero_of_posSemidef`,
  `Papers.arxiv_2404_17375.eq_zero_of_isSymm_of_anticomm_posDef`,
  `Papers.arxiv_2404_17375.anticomm_orthog_and_vanishing_of_posSemidef`,
  `Papers.arxiv_2404_17375.anticomm_orthog_and_vanishing_of_mem_psdCone`.
- `Papers.arxiv_2404_17375.finite_extremePoints_polyhedron`,
  `Papers.arxiv_2404_17375.convexHull_extremePoints_polyhedron_of_isCompact`,
  `Papers.arxiv_2404_17375.kerSubspace`, `Papers.arxiv_2404_17375.kerSimplex`,
  `Papers.arxiv_2404_17375.posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero`,
  `Papers.arxiv_2404_17375.finite_extremePoints_kerSimplex`,
  `Papers.arxiv_2404_17375.convexHull_extremePoints_kerSimplex`,
  `Papers.arxiv_2404_17375.span_extremePoints_kerSimplex_eq_kerSubspace`,
  `Papers.arxiv_2404_17375.span_extremePoints_kerSimplex_eq_kerSubspace_of_posSemidef`.
- `Papers.arxiv_2404_17375.upperPairs`, `Papers.arxiv_2404_17375.card_upperPairs`,
  `Papers.arxiv_2404_17375.linearIndependent_upperPairs_vecMulVec_add`,
  `Papers.arxiv_2404_17375.linearIndependent_upperPairs_outerSelf_add`,
  `Papers.arxiv_2404_17375.exists_sum_upperPairs_of_span_kerSubspace`,
  `Papers.arxiv_2404_17375.exists_sum_upperPairs_of_basis_kerSubspace`,
  `Papers.arxiv_2404_17375.exists_sum_upperPairs_outerSelf_of_span_kerSubspace`.
- `Papers.arxiv_2404_17375.mul_transpose_self_eq_iff_exists_orthogonal`,
  `Papers.arxiv_2404_17375.exists_pos_gram_factor_of_le`,
  `Papers.arxiv_2404_17375.exists_nhds_pos_gram_factor_of_card_le`,
  `Papers.arxiv_2404_17375.exists_pos_gram_perturbation_of_card_le`,
  `Papers.arxiv_2404_17375.exists_pos_gram_perturbation`.

## Source correspondence

- `\label{P-23-101}` (Appendix A, Proposition A.1):
  `posSemidef_and_mul_eq_zero_of_anticomm_of_add_posDef`,
  `mem_psdCone_and_mul_eq_zero_of_anticomm_of_add_mem_interior`.
- `\label{PPA1}`, `\label{a-1}` (Appendix A, Proposition A.2):
  `isSymm_mul_add_mul_comm`, `mul_anticomm_eq_zero_of_posSemidef`,
  `eq_zero_of_isSymm_of_anticomm_posDef`, `eq_zero_of_anticomm_eq_zero_of_add_posDef`,
  `anticomm_orthog_and_vanishing_of_posSemidef`, `anticomm_orthog_and_vanishing_of_mem_psdCone`.
- `\label{P01}` (Appendix A, Proposition A.3):
  `kerSubspace`, `kerSimplex`, `posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero`,
  `finite_extremePoints_polyhedron`, `convexHull_extremePoints_polyhedron_of_isCompact`,
  `finite_extremePoints_kerSimplex`, `convexHull_extremePoints_kerSimplex`,
  `span_extremePoints_kerSimplex_eq_kerSubspace`,
  `span_extremePoints_kerSimplex_eq_kerSubspace_of_posSemidef`.
- Section 3 (`V(I)` and Dickinson rank-one independence) and `\label{PPA2}`,
  `\label{401}` (Appendix A, Proposition A.4):
  `upperPairs`, `card_upperPairs`, `linearIndependent_upperPairs_vecMulVec_add`,
  `linearIndependent_upperPairs_outerSelf_add`, `exists_sum_upperPairs_of_span_kerSubspace`,
  `exists_sum_upperPairs_of_basis_kerSubspace`,
  `exists_sum_upperPairs_outerSelf_of_span_kerSubspace`.
- `\label{dur}` (Section 3, Lemma 3.4) and `\label{P-F}`, `\label{11}` (Section 3,
  Proposition 3.5):
  `mul_transpose_self_eq_iff_exists_orthogonal`, `exists_pos_gram_factor_of_le`,
  `exists_nhds_pos_gram_factor_of_card_le`, `exists_pos_gram_perturbation_of_card_le`,
  `exists_pos_gram_perturbation`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2404_17375

/-! ### 1. Anticommuting symmetric matrices with positive-definite sum -/

section SpectralAnticomm
variable {P : Type*} [Fintype P]

private lemma dotProduct_isSymm_mulVec_comm {A : Matrix P P ℝ} (hA : A.IsSymm) (x y : P → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

private lemma dotProduct_anticomm_eigenvector {A B : Matrix P P ℝ} (hA : A.IsSymm)
    {v : P → ℝ} {μ : ℝ} (hv : A *ᵥ v = μ • v) :
    v ⬝ᵥ ((A * B + B * A) *ᵥ v) = 2 * μ * (v ⬝ᵥ (B *ᵥ v)) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_isSymm_mulVec_comm hA v (B *ᵥ v), hv, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

private lemma posSemidef_of_anticomm_of_add_posDef {U X : Matrix P P ℝ}
    (hU : U.IsSymm) (hUX : U * X + X * U = 0) (hXU : (X + U).PosDef) :
    U.PosSemidef := by
  classical
  have hUh : U.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hU
  rw [hUh.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  intro i
  change 0 ≤ hUh.eigenvalues i
  set v : P → ℝ := ⇑(hUh.eigenvectorBasis i)
  set μ : ℝ := hUh.eigenvalues i
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hUh.eigenvectorBasis.orthonormal.ne_zero i)
  have hv_eig : U *ᵥ v = μ • v := hUh.mulVec_eigenvectorBasis i
  have hvU : v ⬝ᵥ (U *ᵥ v) = μ := by
    simpa only [RCLike.re_to_real, star_trivial] using (hUh.eigenvalues_eq i).symm
  have hanti : 2 * μ * (v ⬝ᵥ (X *ᵥ v)) = 0 := by
    have h0 := dotProduct_anticomm_eigenvector hU hv_eig (B := X)
    rw [hUX, Matrix.zero_mulVec, dotProduct_zero] at h0
    exact h0.symm
  have hpos : 0 < v ⬝ᵥ (X *ᵥ v) + μ := by
    have hp := hXU.dotProduct_mulVec_pos hv_ne
    rwa [star_trivial, Matrix.add_mulVec, dotProduct_add, hvU] at hp
  by_contra! hμ
  have hXpos : 0 < v ⬝ᵥ (X *ᵥ v) := by linarith
  nlinarith

/-- If symmetric real matrices `U` and `X` anticommute (`U * X + X * U = 0`) and `X + U` is
positive definite, then both `X` and `U` are positive semidefinite and their products `U * X` and
`X * U` vanish. -/
theorem posSemidef_and_mul_eq_zero_of_anticomm_of_add_posDef {U X : Matrix P P ℝ}
    (hU : U.IsSymm) (hX : X.IsSymm) (hUX : U * X + X * U = 0) (hXU : (X + U).PosDef) :
    X.PosSemidef ∧ U.PosSemidef ∧ U * X = 0 ∧ X * U = 0 := by
  have hUp : U.PosSemidef := posSemidef_of_anticomm_of_add_posDef hU hUX hXU
  have hXp : X.PosSemidef := posSemidef_of_anticomm_of_add_posDef hX
    (by rw [add_comm]; exact hUX) (by rw [add_comm]; exact hXU)
  have htr : (U * X).trace = 0 := by
    have hsum : (U * X + X * U).trace = 0 := by rw [hUX, Matrix.trace_zero]
    rw [Matrix.trace_add, Matrix.trace_mul_comm X U] at hsum
    linarith
  have hUX0 : U * X = 0 := (hUp.trace_mul_eq_zero_iff hXp).mp htr
  exact ⟨hXp, hUp, hUX0, (hUp.mul_eq_zero_comm hXp).mp hUX0⟩

/-- Cone-bundled form of `posSemidef_and_mul_eq_zero_of_anticomm_of_add_posDef` on
`Matrix.SymmFrobenius P`: if `U.toMatrix * X.toMatrix + X.toMatrix * U.toMatrix = 0` and `X + U`
lies in the interior of `ProperCone.psdCone P`, then `X, U ∈ ProperCone.psdCone P` and
`U.toMatrix * X.toMatrix = 0 = X.toMatrix * U.toMatrix`. -/
theorem mem_psdCone_and_mul_eq_zero_of_anticomm_of_add_mem_interior
    {U X : Matrix.SymmFrobenius P}
    (hUX : U.toMatrix * X.toMatrix + X.toMatrix * U.toMatrix = 0)
    (hXU : X + U ∈ interior (ProperCone.psdCone P : Set (Matrix.SymmFrobenius P))) :
    X ∈ ProperCone.psdCone P ∧ U ∈ ProperCone.psdCone P ∧
      U.toMatrix * X.toMatrix = 0 ∧ X.toMatrix * U.toMatrix = 0 := by
  rw [ProperCone.mem_interior_psdCone_iff, map_add] at hXU
  simpa only [ProperCone.mem_psdCone_iff] using
    posSemidef_and_mul_eq_zero_of_anticomm_of_add_posDef U.isSymm_toMatrix X.isSymm_toMatrix
      hUX hXU

/-! ### 2. Perturbed anticommutators on orthogonal positive semidefinite blocks -/

/-- The Jordan anticommutator `Y * W + W * Y` of two symmetric matrices is symmetric. -/
theorem isSymm_mul_add_mul_comm {Y W : Matrix P P ℝ} (hY : Y.IsSymm) (hW : W.IsSymm) :
    (Y * W + W * Y).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hY.eq,
    hW.eq, add_comm]

/-- If positive semidefinite matrices `X` and `W` satisfy `W * X = 0` and a matrix `Y` satisfies
`X * Y + Y * X = 0`, then `X * (Y * W + W * Y) = 0`. -/
theorem mul_anticomm_eq_zero_of_posSemidef {X W Y : Matrix P P ℝ}
    (hX : X.PosSemidef) (hW : W.PosSemidef) (hWX : W * X = 0) (hXY : X * Y + Y * X = 0) :
    X * (Y * W + W * Y) = 0 := by
  have hXW : X * W = 0 := (hW.mul_eq_zero_comm hX).mp hWX
  have hXY' : X * Y = -(Y * X) := eq_neg_of_add_eq_zero_left hXY
  calc X * (Y * W + W * Y)
    _ = (X * Y) * W + (X * W) * Y := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = -(Y * (X * W)) + 0 * Y := by rw [hXY', Matrix.neg_mul, Matrix.mul_assoc, hXW]
    _ = 0 := by simp [hXW]

/-- Any symmetric real matrix `Y` that anticommutes (`A * Y + Y * A = 0`) with a positive definite
matrix `A` vanishes. -/
theorem eq_zero_of_isSymm_of_anticomm_posDef {A Y : Matrix P P ℝ}
    (hY : Y.IsSymm) (hA : A.PosDef) (hAY : A * Y + Y * A = 0) :
    Y = 0 := by
  by_contra hY_ne
  have hYh : Y.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hY
  obtain ⟨v, μ, hμ, hv, hv_eig⟩ := hYh.exists_eigenvector_of_ne_zero hY_ne
  have hanti : 2 * μ * (v ⬝ᵥ (A *ᵥ v)) = 0 := by
    have h0 := dotProduct_anticomm_eigenvector hY hv_eig (B := A)
    rw [add_comm (Y * A) (A * Y), hAY, Matrix.zero_mulVec, dotProduct_zero] at h0
    exact h0.symm
  have hpos : 0 < v ⬝ᵥ (A *ᵥ v) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
  rcases mul_eq_zero.mp hanti with h2μ | hAv
  · exact hμ (by linarith)
  · linarith

/-- If a symmetric real matrix `Y` anticommutes with both `X` and `W` (`X * Y + Y * X = 0` and
`Y * W + W * Y = 0`) and `X + W` is positive definite, then `Y = 0`. -/
theorem eq_zero_of_anticomm_eq_zero_of_add_posDef {X W Y : Matrix P P ℝ}
    (hY : Y.IsSymm) (hXY : X * Y + Y * X = 0) (hXW : (X + W).PosDef)
    (hYW : Y * W + W * Y = 0) :
    Y = 0 := by
  refine eq_zero_of_isSymm_of_anticomm_posDef hY hXW ?_
  calc (X + W) * Y + Y * (X + W)
    _ = (X * Y + Y * X) + (Y * W + W * Y) := by
        rw [Matrix.add_mul, Matrix.mul_add]
        abel
    _ = 0 := by rw [hXY, hYW, add_zero]

/-- Combined anticommutator orthogonality and vanishing properties for `X, W` positive semidefinite
with `W * X = 0` and symmetric `Y` with `X * Y + Y * X = 0`: the matrix `Z = Y * W + W * Y` is
symmetric, satisfies `X * Z = 0`, and whenever `(X + W).PosDef` and `Z = 0` one has `Y = 0`. -/
theorem anticomm_orthog_and_vanishing_of_posSemidef {X W Y : Matrix P P ℝ}
    (hX : X.PosSemidef) (hW : W.PosSemidef) (hY : Y.IsSymm)
    (hWX : W * X = 0) (hXY : X * Y + Y * X = 0) :
    (Y * W + W * Y).IsSymm ∧ X * (Y * W + W * Y) = 0 ∧
      ((X + W).PosDef → Y * W + W * Y = 0 → Y = 0) :=
  ⟨isSymm_mul_add_mul_comm hY (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian),
    mul_anticomm_eq_zero_of_posSemidef hX hW hWX hXY,
    fun hXW hYW ↦ eq_zero_of_anticomm_eq_zero_of_add_posDef hY hXY hXW hYW⟩

/-- Cone-bundled form of `anticomm_orthog_and_vanishing_of_posSemidef` on
`Matrix.SymmFrobenius P` and `ProperCone.psdCone P`. -/
theorem anticomm_orthog_and_vanishing_of_mem_psdCone {X W Y : Matrix.SymmFrobenius P}
    (hX : X ∈ ProperCone.psdCone P) (hW : W ∈ ProperCone.psdCone P)
    (hWX : W.toMatrix * X.toMatrix = 0)
    (hXY : X.toMatrix * Y.toMatrix + Y.toMatrix * X.toMatrix = 0) :
    (Y.toMatrix * W.toMatrix + W.toMatrix * Y.toMatrix).IsSymm ∧
      X.toMatrix * (Y.toMatrix * W.toMatrix + W.toMatrix * Y.toMatrix) = 0 ∧
      (X + W ∈ interior (ProperCone.psdCone P : Set (Matrix.SymmFrobenius P)) →
        Y.toMatrix * W.toMatrix + W.toMatrix * Y.toMatrix = 0 → Y = 0) := by
  obtain ⟨hZsymm, hXZ, hvan⟩ := anticomm_orthog_and_vanishing_of_posSemidef hX hW Y.isSymm_toMatrix
    hWX hXY
  refine ⟨hZsymm, hXZ, fun hXW hYW ↦ Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp ?_⟩
  rw [ProperCone.mem_interior_psdCone_iff, map_add] at hXW
  exact hvan hXW hYW

end SpectralAnticomm

/-! ### 3. Polyhedral extreme-point finiteness and kernel-simplex vertices -/

section PolyhedronExtreme

/-- Any polyhedron `TauCeti.polyhedron f c` cut out by a finite family of linear inequalities over
a strict linearly ordered field has finitely many extreme points. -/
theorem finite_extremePoints_polyhedron {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Finite ι]
    (f : ι → Module.Dual 𝕜 E) (c : ι → 𝕜) :
    ((TauCeti.polyhedron f c).extremePoints 𝕜).Finite := by
  refine Set.finite_coe_iff.mp <| Finite.of_injective
    (fun x : ↥((TauCeti.polyhedron f c).extremePoints 𝕜) ↦ TauCeti.activeSet f c x.1) ?_
  intro x y hxy
  change TauCeti.activeSet f c x.1 = TauCeti.activeSet f c y.1 at hxy
  ext1
  have hx := (TauCeti.mem_extremePoints_polyhedron_iff.mp x.2).2
  refine sub_eq_zero.mp (hx (x.1 - y.1) fun j hj ↦ ?_)
  have hjy : j ∈ TauCeti.activeSet f c y.1 := by rwa [← hxy]
  rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp hjy, sub_self]

/-- Every compact real polyhedron defined by finitely many linear inequalities equals the convex
hull of its finite set of extreme points. -/
theorem convexHull_extremePoints_polyhedron_of_isCompact {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [Finite ι]
    {f : ι → Module.Dual ℝ E} {c : ι → ℝ} (hcomp : IsCompact (TauCeti.polyhedron f c)) :
    convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ) = TauCeti.polyhedron f c := by
  have hclosed : IsClosed (convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ)) :=
    (finite_extremePoints_polyhedron f c).isClosed_convexHull ℝ
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints hcomp TauCeti.convex_polyhedron

end PolyhedronExtreme

section KerSimplex
variable {P : Type*} [Fintype P]

/-- The kernel subspace $H(X) = \{t \in \mathbb{R}^P : X t = 0\}$ of a real matrix
`X : Matrix P P ℝ`. -/
def kerSubspace (X : Matrix P P ℝ) : Submodule ℝ (P → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin X)

/-- Definitional equality for `kerSubspace X`. -/
lemma kerSubspace_def (X : Matrix P P ℝ) :
    kerSubspace X = LinearMap.ker (Matrix.mulVecLin X) := rfl

@[simp, grind =] lemma mem_kerSubspace_iff {X : Matrix P P ℝ} {t : P → ℝ} :
    t ∈ kerSubspace X ↔ X *ᵥ t = 0 := .rfl

/-- For a positive semidefinite real matrix `X`, `X *ᵥ t = 0` holds if and only if the quadratic
form `t ⬝ᵥ (X *ᵥ t)` vanishes. -/
theorem posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero {X : Matrix P P ℝ} (hX : X.PosSemidef)
    {t : P → ℝ} :
    X *ᵥ t = 0 ↔ t ⬝ᵥ (X *ᵥ t) = 0 := by
  refine ⟨fun h ↦ by rw [h, dotProduct_zero], fun h ↦ ?_⟩
  classical
  open scoped MatrixOrder in
  let R := CFC.sqrt X
  have hRp : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)
  have hRs : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hRp.isHermitian
  have hRR : R * R = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hnorm : (R *ᵥ t) ⬝ᵥ (R *ᵥ t) = 0 := by
    rw [← dotProduct_isSymm_mulVec_comm hRs t (R *ᵥ t), Matrix.mulVec_mulVec, hRR, h]
  have hRt : R *ᵥ t = 0 := by
    ext k
    have hsum : ∑ i : P, (R *ᵥ t) i * (R *ᵥ t) i = 0 := hnorm
    exact mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg _)).mp hsum k
        (Finset.mem_univ k)
  rw [← hRR, ← Matrix.mulVec_mulVec, hRt, Matrix.mulVec_zero]

/-- Membership in `kerSubspace X` for positive semidefinite `X` is equivalent to
`t ⬝ᵥ (X *ᵥ t) = 0`. -/
theorem mem_kerSubspace_iff_dotProduct_eq_zero {X : Matrix P P ℝ} (hX : X.PosSemidef)
    {t : P → ℝ} :
    t ∈ kerSubspace X ↔ t ⬝ᵥ (X *ᵥ t) = 0 :=
  mem_kerSubspace_iff.trans (posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero hX)

/-- The normalized nonnegative kernel polytope
$T_*(X) = H(X) \cap \{t \in \mathbb{R}^P : t \ge 0,\; \sum_{k \in P} t_k = 1\}$. -/
def kerSimplex (X : Matrix P P ℝ) : Set (P → ℝ) :=
  (kerSubspace X : Set (P → ℝ)) ∩ {t | (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1}

/-- Definitional equality for `kerSimplex X`. -/
lemma kerSimplex_def (X : Matrix P P ℝ) :
    kerSimplex X = (kerSubspace X : Set (P → ℝ)) ∩ {t | (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1} := rfl

@[simp, grind =] lemma mem_kerSimplex_iff {X : Matrix P P ℝ} {t : P → ℝ} :
    t ∈ kerSimplex X ↔ X *ᵥ t = 0 ∧ (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1 :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Finite half-space realization of `kerSimplex X` as a `TauCeti.polyhedron`. -/
theorem exists_polyhedron_eq_kerSimplex (X : Matrix P P ℝ) :
    ∃ (f : (P ⊕ P ⊕ P ⊕ Bool) → Module.Dual ℝ (P → ℝ)) (c : (P ⊕ P ⊕ P ⊕ Bool) → ℝ),
      kerSimplex X = TauCeti.polyhedron f c := by
  let sumDual : Module.Dual ℝ (P → ℝ) := ∑ k : P, LinearMap.proj k
  let f : (P ⊕ P ⊕ P ⊕ Bool) → Module.Dual ℝ (P → ℝ)
    | .inl i => (LinearMap.proj i).comp (Matrix.mulVecLin X)
    | .inr (.inl i) => -((LinearMap.proj i).comp (Matrix.mulVecLin X))
    | .inr (.inr (.inl k)) => LinearMap.proj k
    | .inr (.inr (.inr true)) => sumDual
    | .inr (.inr (.inr false)) => -sumDual
  let c : (P ⊕ P ⊕ P ⊕ Bool) → ℝ
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr true)) => 1
    | .inr (.inr (.inr false)) => -1
  refine ⟨f, c, Set.ext fun t ↦ ?_⟩
  rw [mem_kerSimplex_iff, TauCeti.mem_polyhedron]
  have hsum : ∀ x : P → ℝ, sumDual x = ∑ k : P, x k := fun x ↦ by
    simp [sumDual, LinearMap.sum_apply]
  refine ⟨fun ⟨hX, hnn, hs⟩ j ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases j with i | i | k | (_ | _)
    · simp [f, c, hX]
    · simp [f, c, hX]
    · exact hnn k
    · simp [f, c, hsum, hs]
    · simp [f, c, hsum, hs]
  · ext i
    have h1 : 0 ≤ (X *ᵥ t) i := by simpa [f, c, Matrix.mulVecLin_apply] using h (.inl i)
    have h2 : 0 ≤ -((X *ᵥ t) i) := by simpa [f, c, Matrix.mulVecLin_apply] using h (.inr (.inl i))
    simp only [Pi.zero_apply]
    linarith
  · intro k
    exact h (.inr (.inr (.inl k)))
  · have h1 : 1 ≤ ∑ k : P, t k := by simpa [f, c, hsum] using h (.inr (.inr (.inr true)))
    have h2 : -1 ≤ -(∑ k : P, t k) := by simpa [f, c, hsum] using h (.inr (.inr (.inr false)))
    linarith

/-- `kerSimplex X` is convex. -/
theorem convex_kerSimplex (X : Matrix P P ℝ) : Convex ℝ (kerSimplex X) := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_kerSimplex X
  rw [hfc]
  exact TauCeti.convex_polyhedron

/-- `kerSimplex X` is compact in `P → ℝ`. -/
theorem isCompact_kerSimplex (X : Matrix P P ℝ) : IsCompact (kerSimplex X) := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_kerSimplex X
  have hclosed : IsClosed (kerSimplex X) := by
    rw [hfc]
    have hEq : TauCeti.polyhedron f c = ⋂ j, {t : P → ℝ | c j ≤ f j t} := by
      ext t
      simp [TauCeti.mem_polyhedron]
    rw [hEq]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional (f j))
  refine (isCompact_univ_pi fun _ : P ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun t ht k _ ↦ ?_
  rw [mem_kerSimplex_iff] at ht
  exact ⟨ht.2.1 k, (Finset.single_le_sum (fun i _ ↦ ht.2.1 i) (Finset.mem_univ k)).trans_eq ht.2.2⟩

/-- `kerSimplex X` has finitely many extreme points. -/
theorem finite_extremePoints_kerSimplex (X : Matrix P P ℝ) :
    ((kerSimplex X).extremePoints ℝ).Finite := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_kerSimplex X
  rw [hfc]
  exact finite_extremePoints_polyhedron f c

/-- `kerSimplex X` equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_kerSimplex (X : Matrix P P ℝ) :
    convexHull ℝ ((kerSimplex X).extremePoints ℝ) = kerSimplex X := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_kerSimplex X
  have hcomp : IsCompact (TauCeti.polyhedron f c) := hfc ▸ isCompact_kerSimplex X
  rw [hfc]
  exact convexHull_extremePoints_polyhedron_of_isCompact hcomp

/-- If the kernel `kerSubspace X` of `X : Matrix P P ℝ` contains a strictly positive vector
`tBar` (`∀ k, 0 < tBar k`), then the extreme points of `kerSimplex X` span `kerSubspace X`. -/
theorem span_extremePoints_kerSimplex_eq_kerSubspace {X : Matrix P P ℝ} {tBar : P → ℝ}
    (htBar : tBar ∈ kerSubspace X) (hpos : ∀ k, 0 < tBar k) :
    Submodule.span ℝ ((kerSimplex X).extremePoints ℝ) = kerSubspace X := by
  refine le_antisymm
    (Submodule.span_le.mpr (extremePoints_subset.trans Set.inter_subset_left)) ?_
  rcases isEmpty_or_nonempty P with hEmpty | hNonempty
  · intro t _
    rw [Subsingleton.elim t 0]
    exact Submodule.zero_mem _
  · intro t ht
    have hconv_sub : kerSimplex X ⊆
        (Submodule.span ℝ ((kerSimplex X).extremePoints ℝ) : Set (P → ℝ)) := by
      conv_lhs => rw [← convexHull_extremePoints_kerSimplex X]
      exact convexHull_min Submodule.subset_span (Submodule.convex _)
    have hmem_of_pos : ∀ u : P → ℝ, u ∈ kerSubspace X → (∀ k, 0 < u k) →
        u ∈ Submodule.span ℝ ((kerSimplex X).extremePoints ℝ) := by
      intro u hu hupos
      set s : ℝ := ∑ k : P, u k
      have hs : 0 < s := Finset.sum_pos (fun k _ ↦ hupos k) Finset.univ_nonempty
      have hnorm : s⁻¹ • u ∈ kerSimplex X := by
        rw [mem_kerSimplex_iff]
        refine ⟨(kerSubspace X).smul_mem s⁻¹ hu, fun k ↦ mul_nonneg (inv_nonneg.mpr hs.le)
          (hupos k).le, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hs.ne'
      have hspan_norm := hconv_sub hnorm
      simpa [smul_smul, mul_inv_cancel₀ hs.ne'] using Submodule.smul_mem _ s hspan_norm
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty tBar
    have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hpos k
    let M : ℝ := ∑ k : P, |t k|
    have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ abs_nonneg (t k)
    let θ : ℝ := (M + 1) / m
    have hθ : 0 < θ := div_pos (by linarith) hm
    have hu₁_pos : ∀ k : P, 0 < (t + θ • tBar) k := fun k ↦ by
      have hm_le : m ≤ tBar k := Finset.inf'_le _ (Finset.mem_univ k)
      have htk_le : |t k| ≤ M :=
        Finset.single_le_sum (fun i _ ↦ abs_nonneg (t i)) (Finset.mem_univ k)
      have hθm : M + 1 ≤ θ * tBar k := by
        calc M + 1 = θ * m := (div_mul_cancel₀ (M + 1) hm.ne').symm
          _ ≤ θ * tBar k := mul_le_mul_of_nonneg_left hm_le hθ.le
      have hneg : -(M + 1) < t k := by linarith [neg_abs_le (t k)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hu₂_pos : ∀ k : P, 0 < (θ • tBar) k := fun k ↦ mul_pos hθ (hpos k)
    have hu₁ := hmem_of_pos (t + θ • tBar) ((kerSubspace X).add_mem ht
      ((kerSubspace X).smul_mem θ htBar)) hu₁_pos
    have hu₂ := hmem_of_pos (θ • tBar) ((kerSubspace X).smul_mem θ htBar) hu₂_pos
    simpa only [add_sub_cancel_right] using Submodule.sub_mem _ hu₁ hu₂

/-- Positive-semidefinite quadratic-form variant of `span_extremePoints_kerSimplex_eq_kerSubspace`:
if `X` is positive semidefinite and `tBar` satisfies `tBar ⬝ᵥ (X *ᵥ tBar) = 0` and
`∀ k, 0 < tBar k`, then the extreme points of `kerSimplex X` span `kerSubspace X`. -/
theorem span_extremePoints_kerSimplex_eq_kerSubspace_of_posSemidef {X : Matrix P P ℝ}
    (hX : X.PosSemidef) {tBar : P → ℝ} (htBar : tBar ⬝ᵥ (X *ᵥ tBar) = 0)
    (hpos : ∀ k, 0 < tBar k) :
    Submodule.span ℝ ((kerSimplex X).extremePoints ℝ) = kerSubspace X :=
  span_extremePoints_kerSimplex_eq_kerSubspace
    ((mem_kerSubspace_iff_dotProduct_eq_zero hX).mpr htBar) hpos

end KerSimplex

/-! ### 4. Upper-triangular index pairs, Dickinson linear independence, and rank-one spanning -/

section UpperPairs
variable {ι : Type*} [LinearOrder ι]

/-- Upper-triangular ordered index pairs $V(I) = \{(i, j) \in I \times I : i \le j\}$ of a finite
set `I : Finset ι`. -/
def upperPairs (I : Finset ι) : Finset (ι × ι) :=
  (I ×ˢ I).filter fun p ↦ p.1 ≤ p.2

/-- Definitional equality for `upperPairs I`. -/
lemma upperPairs_def (I : Finset ι) :
    upperPairs I = (I ×ˢ I).filter fun p ↦ p.1 ≤ p.2 := rfl

@[simp, grind =] lemma mem_upperPairs_iff {I : Finset ι} {p : ι × ι} :
    p ∈ upperPairs I ↔ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2 := by
  simp only [upperPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- `upperPairs` is monotone under subset inclusion. -/
theorem upperPairs_mono {I J : Finset ι} (h : I ⊆ J) : upperPairs I ⊆ upperPairs J := by
  intro p hp
  rw [mem_upperPairs_iff] at hp ⊢
  exact ⟨h hp.1, h hp.2.1, hp.2.2⟩

/-- Exact cardinality formula `|upperPairs I| = |I| * (|I| + 1) / 2`. -/
theorem card_upperPairs (I : Finset ι) :
    (upperPairs I).card = I.card * (I.card + 1) / 2 := by
  let S : Finset (ι × ι) := (I ×ˢ I).filter fun p ↦ p.1 < p.2
  let L : Finset (ι × ι) := (I ×ˢ I).filter fun p ↦ ¬ p.1 ≤ p.2
  let D : Finset (ι × ι) := (I ×ˢ I).filter fun p ↦ p.1 = p.2
  have hUL_union : upperPairs I ∪ L = I ×ˢ I := by
    ext p
    simp only [upperPairs, L, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    tauto
  have hUL_disj : Disjoint (upperPairs I) L := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [upperPairs, L, Finset.mem_filter] at hp1 hp2
    exact hp2.2 hp1.2
  have hUL : (upperPairs I).card + L.card = I.card * I.card := by
    rw [← Finset.card_union_of_disjoint hUL_disj, hUL_union, Finset.card_product]
  have hLS : L.card = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
    · simp only [L, S, Finset.mem_filter, Finset.mem_product, not_le] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · exact Prod.swap_injective h
    · simp only [L, S, Finset.mem_filter, Finset.mem_product, not_le] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have hUD : upperPairs I = D ∪ S := by
    ext p
    simp only [upperPairs, D, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      le_iff_eq_or_lt]
    tauto
  have hdisj : Disjoint D S := by
    rw [Finset.disjoint_left]
    intro p hpD hpS
    simp only [D, S, Finset.mem_filter] at hpD hpS
    exact hpS.2.ne hpD.2
  have hD : D.card = I.card := by
    refine (Finset.card_bij (fun i _ ↦ (i, i)) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
      (fun p hp ↦ ?_)).symm
    · simp only [D, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hi, hi⟩, trivial⟩
    · exact (Prod.mk.inj h).1
    · simp only [D, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
  have hU_eq : (upperPairs I).card = I.card + S.card := by
    rw [hUD, Finset.card_union_of_disjoint hdisj, hD]
  have h2 : 2 * (upperPairs I).card = I.card * (I.card + 1) := by
    have : (upperPairs I).card + (I.card + L.card) = I.card * I.card + I.card := by linarith
    rw [hLS, ← hU_eq] at this
    linarith [Nat.mul_add I.card I.card 1]
  omega

end UpperPairs

section DickinsonLinearIndependence
variable {P : Type*}

/-- **Dickinson's rank-one symmetric independence lemma**: if a family `{τ j : j ∈ I}` in `P → ℝ`
is linearly independent over `ℝ`, then the symmetric matrices
`Matrix.vecMulVec (τ i + τ j) (τ i + τ j)` indexed by `(i, j) ∈ upperPairs I` are linearly
independent over `ℝ`. -/
theorem linearIndependent_upperPairs_vecMulVec_add {ι : Type*} [LinearOrder ι] {I : Finset ι}
    {τ : ι → (P → ℝ)} (hli : LinearIndependent ℝ (fun j : ↥I ↦ τ j)) :
    LinearIndependent ℝ
      (fun p : ↥(upperPairs I) ↦ Matrix.vecMulVec (τ p.1.1 + τ p.1.2) (τ p.1.1 + τ p.1.2)) := by
  let W : Submodule ℝ (P → ℝ) := Submodule.span ℝ (Set.range fun j : ↥I ↦ τ j)
  let bW : Module.Basis ↥I ℝ W := Module.Basis.span hli
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let proj : (P → ℝ) →ₗ[ℝ] W := Submodule.projectionOnto W W' hW'
  let φ : ↥I → ((P → ℝ) →ₗ[ℝ] ℝ) := fun a ↦ (bW.coord a).comp proj
  have hφ_apply : ∀ a b : ↥I, φ a (τ b) = if a = b then 1 else 0 := by
    intro a b
    have hb_mem : τ b ∈ W := Submodule.subset_span ⟨b, rfl⟩
    have hproj : proj (τ b) = bW b := by
      change W.projectionOnto W' hW' (⟨τ b, hb_mem⟩ : W) = bW b
      rw [Submodule.projectionOnto_apply_left hW' ⟨τ b, hb_mem⟩]
      exact (Module.Basis.span_apply hli b).symm
    rw [LinearMap.comp_apply, hproj, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hab : b = a
    · subst hab; simp
    · have hne : a ≠ b := Ne.symm hab
      simp [hab, hne]
  have hquad : ∀ (a b : ↥I) (w : P → ℝ),
      φ a (fun r ↦ φ b (fun c ↦ Matrix.vecMulVec w w r c)) = φ a w * φ b w := by
    intro a b w
    have hcol : ∀ r : P, (fun c ↦ Matrix.vecMulVec w w r c) = w r • w := fun r ↦ rfl
    have hrow : (fun r : P ↦ φ b (fun c ↦ Matrix.vecMulVec w w r c)) = φ b w • w := by
      ext r
      rw [hcol r, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hrow, map_smul, smul_eq_mul, mul_comm]
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have hpair : ∀ a b : ↥I,
      ∑ p : ↥(upperPairs I),
        β p * (φ a (τ p.1.1 + τ p.1.2) * φ b (τ p.1.1 + τ p.1.2)) = 0 := by
    intro a b
    have h0 : φ a (fun r ↦ φ b (fun c ↦ (∑ p : ↥(upperPairs I),
        β p • Matrix.vecMulVec (τ p.1.1 + τ p.1.2) (τ p.1.1 + τ p.1.2)) r c)) = 0 := by
      rw [hβ]
      change φ a (fun _ ↦ φ b 0) = 0
      rw [map_zero]
      exact map_zero (φ a)
    have hsum_eq : (fun r : P ↦ φ b (fun c ↦ (∑ p : ↥(upperPairs I),
        β p • Matrix.vecMulVec (τ p.1.1 + τ p.1.2) (τ p.1.1 + τ p.1.2)) r c)) =
        ∑ p : ↥(upperPairs I),
          β p • (fun r : P ↦ φ b (fun c ↦
            Matrix.vecMulVec (τ p.1.1 + τ p.1.2) (τ p.1.1 + τ p.1.2) r c)) := by
      ext r
      have hc_eq : (fun c : P ↦ (∑ p : ↥(upperPairs I),
          β p • Matrix.vecMulVec (τ p.1.1 + τ p.1.2) (τ p.1.1 + τ p.1.2)) r c) =
          ∑ p : ↥(upperPairs I),
            β p • (fun c : P ↦
              Matrix.vecMulVec (τ p.1.1 + τ p.1.2) (τ p.1.1 + τ p.1.2) r c) := by
        ext c
        simp [Matrix.sum_apply, Finset.sum_apply]
      rw [hc_eq, map_sum, Finset.sum_apply]
      simp
    rw [hsum_eq, map_sum] at h0
    simpa only [map_smul, smul_eq_mul, hquad] using h0
  have hoff : ∀ p : ↥(upperPairs I), p.1.1 < p.1.2 → β p = 0 := by
    intro p hp_lt
    obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp p.2
    let a : ↥I := ⟨p.1.1, hp1⟩
    let b : ↥I := ⟨p.1.2, hp2⟩
    have hab_ne : a ≠ b := fun h ↦ hp_lt.ne (congrArg Subtype.val h)
    have hsum := hpair a b
    rw [Finset.sum_eq_single p] at hsum
    · have ha1 : φ a (τ p.1.1) = 1 := by simpa using hφ_apply a a
      have ha2 : φ a (τ p.1.2) = 0 := by simpa [hab_ne] using hφ_apply a b
      have hb1 : φ b (τ p.1.1) = 0 := by simpa [hab_ne.symm] using hφ_apply b a
      have hb2 : φ b (τ p.1.2) = 1 := by simpa using hφ_apply b b
      rw [map_add, map_add, ha1, ha2, hb1, hb2] at hsum
      linarith
    · intro q _ hqp
      obtain ⟨hq1, hq2, hq_le⟩ := mem_upperPairs_iff.mp q.2
      let qi : ↥I := ⟨q.1.1, hq1⟩
      let qj : ↥I := ⟨q.1.2, hq2⟩
      rw [map_add, map_add]
      change β q * ((φ a (τ qi) + φ a (τ qj)) * (φ b (τ qi) + φ b (τ qj))) = 0
      rw [hφ_apply a qi, hφ_apply a qj, hφ_apply b qi, hφ_apply b qj]
      by_cases h1 : a = qi
      · by_cases h2 : b = qj
        · exfalso
          apply hqp
          ext1
          exact Prod.ext (congrArg Subtype.val h1).symm (congrArg Subtype.val h2).symm
        · have hb_qi : b ≠ qi := fun h ↦ hp_lt.ne ((congrArg Subtype.val h1).trans
            (congrArg Subtype.val h).symm)
          simp [h2, hb_qi]
      · by_cases ha_qj : a = qj
        · have hb_qi : b ≠ qi := fun h ↦ by
            have hle1 : p.1.2 ≤ q.1.2 := (congrArg Subtype.val h).trans_le hq_le
            have heq2 : p.1.1 = q.1.2 := congrArg Subtype.val ha_qj
            exact not_lt_of_ge hle1 (heq2 ▸ hp_lt)
          have hb_qj : b ≠ qj := fun h ↦ hab_ne (ha_qj.trans h.symm)
          simp [h1, hb_qi, hb_qj]
        · simp [h1, ha_qj]
    · intro hp_abs
      exact False.elim (hp_abs (Finset.mem_univ p))
  intro p
  obtain ⟨hp1, _, hp_le⟩ := mem_upperPairs_iff.mp p.2
  rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
  · exact hoff p hp_lt
  · let a : ↥I := ⟨p.1.1, hp1⟩
    have hsum := hpair a a
    rw [Finset.sum_eq_single p] at hsum
    · have ha1 : φ a (τ p.1.1) = 1 := by simpa using hφ_apply a a
      have ha2 : φ a (τ p.1.2) = 1 := by simpa [← hp_eq] using hφ_apply a a
      rw [map_add, ha1, ha2] at hsum
      linarith
    · intro q _ hqp
      obtain ⟨hq1, _, hq_le⟩ := mem_upperPairs_iff.mp q.2
      rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
      · rw [hoff q hq_lt, zero_mul]
      · let qi : ↥I := ⟨q.1.1, hq1⟩
        have hne : a ≠ qi := fun h ↦ hqp <| by
          ext1
          have h1 : p.1.1 = q.1.1 := congrArg Subtype.val h
          exact Prod.ext h1.symm (hq_eq.symm.trans (h1.symm.trans hp_eq))
        have hqi1 : φ a (τ q.1.1) = 0 := by simpa [hne] using hφ_apply a qi
        have hqi2 : φ a (τ q.1.2) = 0 := by rw [← hq_eq]; exact hqi1
        rw [map_add, hqi1, hqi2]
        ring
    · intro hp_abs
      exact False.elim (hp_abs (Finset.mem_univ p))

/-- Cone-space version of `linearIndependent_upperPairs_vecMulVec_add` in
`Matrix.SymmFrobenius P`. -/
theorem linearIndependent_upperPairs_outerSelf_add {ι : Type*} [LinearOrder ι] {I : Finset ι}
    {τ : ι → (P → ℝ)} (hli : LinearIndependent ℝ (fun j : ↥I ↦ τ j)) :
    LinearIndependent ℝ (fun p : ↥(upperPairs I) ↦
      Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (τ p.1.1 + τ p.1.2))) :=
  LinearIndependent.of_comp Matrix.SymmFrobenius.toMatrix
    (linearIndependent_upperPairs_vecMulVec_add hli)

private lemma vecMulVec_mem_span_upperPairs {ι : Type*} [LinearOrder ι] (J_b : Finset ι)
    (τ : ι → (P → ℝ)) {v : P → ℝ} (hv : v ∈ Submodule.span ℝ (τ '' (J_b : Set ι))) :
    Matrix.vecMulVec v v ∈ Submodule.span ℝ
      ((fun p : ι × ι ↦ Matrix.vecMulVec (τ p.1 + τ p.2) (τ p.1 + τ p.2)) ''
        (upperPairs J_b : Set (ι × ι))) := by
  set S := Submodule.span ℝ
    ((fun p : ι × ι ↦ Matrix.vecMulVec (τ p.1 + τ p.2) (τ p.1 + τ p.2)) ''
      (upperPairs J_b : Set (ι × ι)))
  have hdiag : ∀ i ∈ J_b, Matrix.vecMulVec (τ i) (τ i) ∈ S := by
    intro i hi
    have hmem : Matrix.vecMulVec (τ i + τ i) (τ i + τ i) ∈ S :=
      Submodule.subset_span ⟨(i, i), mem_upperPairs_iff.mpr ⟨hi, hi, le_rfl⟩, rfl⟩
    have h4 : (1 / 4 : ℝ) • Matrix.vecMulVec (τ i + τ i) (τ i + τ i) =
        Matrix.vecMulVec (τ i) (τ i) := by
      ext r c
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply, smul_eq_mul]
      ring
    exact h4 ▸ S.smul_mem (1 / 4 : ℝ) hmem
  have hsymm : ∀ i ∈ J_b, ∀ j ∈ J_b,
      Matrix.vecMulVec (τ i) (τ j) + Matrix.vecMulVec (τ j) (τ i) ∈ S := by
    intro i hi j hj
    have hadd : Matrix.vecMulVec (τ i + τ j) (τ i + τ j) ∈ S := by
      rcases le_total i j with hij | hji
      · exact Submodule.subset_span ⟨(i, j), mem_upperPairs_iff.mpr ⟨hi, hj, hij⟩, rfl⟩
      · have hcomm : τ j + τ i = τ i + τ j := add_comm _ _
        exact hcomm ▸ Submodule.subset_span ⟨(j, i), mem_upperPairs_iff.mpr ⟨hj, hi, hji⟩, rfl⟩
    have hpol : Matrix.vecMulVec (τ i) (τ j) + Matrix.vecMulVec (τ j) (τ i) =
        Matrix.vecMulVec (τ i + τ j) (τ i + τ j) - Matrix.vecMulVec (τ i) (τ i) -
          Matrix.vecMulVec (τ j) (τ j) := by
      ext r c
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.add_apply]
      ring
    rw [hpol]
    exact S.sub_mem (S.sub_mem hadd (hdiag i hi)) (hdiag j hj)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hv
  subst hα
  have hexp : Matrix.vecMulVec (∑ i ∈ J_b, α i • τ i) (∑ j ∈ J_b, α j • τ j) =
      (1 / 2 : ℝ) • ∑ i ∈ J_b, ∑ j ∈ J_b,
        (α i * α j) • (Matrix.vecMulVec (τ i) (τ j) + Matrix.vecMulVec (τ j) (τ i)) := by
    ext r c
    simp only [Matrix.vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.add_apply, smul_eq_mul]
    have h1 : (∑ i ∈ J_b, α i * τ i r) * (∑ j ∈ J_b, α j * τ j c) =
        ∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ i r * τ j c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : ∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ i r * τ j c) =
        ∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ j r * τ i c) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    calc (∑ i ∈ J_b, α i * τ i r) * (∑ j ∈ J_b, α j * τ j c)
      _ = ∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ i r * τ j c) := h1
      _ = (1 / 2 : ℝ) * ((∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ i r * τ j c)) +
            (∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ i r * τ j c))) := by ring
      _ = (1 / 2 : ℝ) * ((∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ i r * τ j c)) +
            (∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ j r * τ i c))) := by
            congr 2
      _ = (1 / 2 : ℝ) * ∑ i ∈ J_b, ∑ j ∈ J_b, α i * α j * (τ i r * τ j c + τ j r * τ i c) := by
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  exact S.smul_mem (1 / 2 : ℝ) <| S.sum_mem fun i hi ↦ S.sum_mem fun j hj ↦
    S.smul_mem (α i * α j) (hsymm i hi j hj)

end DickinsonLinearIndependence

section KernelRankOneSpanning
variable {P : Type*} [Fintype P]

private lemma isSymm_eq_sum_eigenvalues_vecMulVec {Z : Matrix P P ℝ} (hZ : Z.IsSymm) :
    let _ := Classical.decEq P
    let hZh := Matrix.isHermitian_iff_isSymm.mpr hZ
    Z = ∑ k : P, hZh.eigenvalues k • Matrix.vecMulVec ⇑(hZh.eigenvectorBasis k)
      ⇑(hZh.eigenvectorBasis k) := by
  classical
  let hZh : Z.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hZ
  have hspec := hZh.spectral_theorem
  ext r c
  conv_lhs => rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- If `Z` is symmetric, `X * Z = 0`, and `{τ j : j ∈ J_b}` spans `kerSubspace X`, then `Z` is a
real linear combination of the rank-one symmetric matrices `(τ i + τ j)(τ i + τ j)ᵀ` over
`(i, j) ∈ upperPairs J_b`. -/
theorem exists_sum_upperPairs_of_span_kerSubspace {ι : Type*} [LinearOrder ι]
    {X Z : Matrix P P ℝ} (hZ : Z.IsSymm) (hXZ : X * Z = 0) {J_b : Finset ι} {τ : ι → (P → ℝ)}
    (hspan : Submodule.span ℝ (τ '' (J_b : Set ι)) = kerSubspace X) :
    ∃ β : ι × ι → ℝ,
      Z = ∑ p ∈ upperPairs J_b, β p • Matrix.vecMulVec (τ p.1 + τ p.2) (τ p.1 + τ p.2) := by
  classical
  let hZh : Z.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hZ
  have hmem : Z ∈ Submodule.span ℝ
      ((fun p : ι × ι ↦ Matrix.vecMulVec (τ p.1 + τ p.2) (τ p.1 + τ p.2)) ''
        (upperPairs J_b : Set (ι × ι))) := by
    rw [isSymm_eq_sum_eigenvalues_vecMulVec hZ]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rcases eq_or_ne (hZh.eigenvalues k) 0 with hk0 | hkne
    · rw [hk0, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (vecMulVec_mem_span_upperPairs J_b τ ?_)
      rw [hspan, mem_kerSubspace_iff]
      have hmul : X *ᵥ (Z *ᵥ ⇑(hZh.eigenvectorBasis k)) = 0 := by
        rw [Matrix.mulVec_mulVec, hXZ, Matrix.zero_mulVec]
      rw [hZh.mulVec_eigenvectorBasis k, Matrix.mulVec_smul] at hmul
      exact (smul_eq_zero.mp hmul).resolve_left hkne
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hmem
  exact ⟨β, hβ.symm⟩

/-- Basis version of `exists_sum_upperPairs_of_span_kerSubspace`: given a basis `b` of
`kerSubspace X` indexed by a finite linearly ordered type `J_b`, every symmetric matrix `Z`
satisfying `X * Z = 0` admits a representation over `upperPairs (Finset.univ : Finset J_b)` in
terms of `((b i).1 + (b j).1)((b i).1 + (b j).1)ᵀ`. -/
theorem exists_sum_upperPairs_of_basis_kerSubspace {J_b : Type*} [Fintype J_b] [LinearOrder J_b]
    {X Z : Matrix P P ℝ} (hZ : Z.IsSymm) (hXZ : X * Z = 0)
    (b : Module.Basis J_b ℝ ↥(kerSubspace X)) :
    ∃ β : ↥(upperPairs (Finset.univ : Finset J_b)) → ℝ,
      Z = ∑ p : ↥(upperPairs (Finset.univ : Finset J_b)),
        β p • Matrix.vecMulVec ((b p.1.1).1 + (b p.1.2).1) ((b p.1.1).1 + (b p.1.2).1) := by
  let τ : J_b → (P → ℝ) := fun j ↦ (b j).1
  have hspan : Submodule.span ℝ (τ '' ((Finset.univ : Finset J_b) : Set J_b)) = kerSubspace X := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
    · rintro _ ⟨j, -, rfl⟩
      exact (b j).2
    · have hrepr : (⟨v, hv⟩ : ↥(kerSubspace X)) = ∑ j : J_b, b.repr ⟨v, hv⟩ j • b j :=
        (b.sum_repr ⟨v, hv⟩).symm
      have hv_eq : v = ∑ j : J_b, b.repr ⟨v, hv⟩ j • τ j := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, τ] using
          congrArg Subtype.val hrepr
      rw [hv_eq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j),
          rfl⟩)
  obtain ⟨β₀, hβ₀⟩ := exists_sum_upperPairs_of_span_kerSubspace hZ hXZ hspan
  refine ⟨fun p ↦ β₀ p.1, ?_⟩
  rw [hβ₀, ← Finset.sum_coe_sort (s := upperPairs (Finset.univ : Finset J_b))]

/-- Bundled `Matrix.SymmFrobenius P` version of `exists_sum_upperPairs_of_span_kerSubspace`. -/
theorem exists_sum_upperPairs_outerSelf_of_span_kerSubspace {ι : Type*} [LinearOrder ι]
    {X : Matrix P P ℝ} {Z : Matrix.SymmFrobenius P} (hXZ : X * Z.toMatrix = 0)
    {J_b : Finset ι} {τ : ι → (P → ℝ)}
    (hspan : Submodule.span ℝ (τ '' (J_b : Set ι)) = kerSubspace X) :
    ∃ β : ι × ι → ℝ,
      Z = ∑ p ∈ upperPairs J_b,
        β p • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (τ p.1 + τ p.2)) := by
  obtain ⟨β, hβ⟩ := exists_sum_upperPairs_of_span_kerSubspace Z.isSymm_toMatrix hXZ hspan
  refine ⟨β, Matrix.SymmFrobenius.toMatrix_injective ?_⟩
  rw [hβ, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [map_smul, Matrix.SymmFrobenius.toMatrix_outerSelf, WithLp.ofLp_toLp]

end KernelRankOneSpanning

/-! ### 5. Orthogonal equivalence of Gram factors and positive factor perturbation -/

section GramFactorPerturbation

/-- Two real rectangular matrices `L, M : Matrix P Q ℝ` have equal row Gram matrices
`L * Lᵀ = M * Mᵀ` if and only if there exists an orthogonal matrix `Ω ∈ Matrix.orthogonalGroup Q ℝ`
such that `L * Ω = M` and `L = M * Ωᵀ`. -/
theorem mul_transpose_self_eq_iff_exists_orthogonal {P Q : Type*} [Fintype Q] [DecidableEq Q]
    {L M : Matrix P Q ℝ} :
    L * Lᵀ = M * Mᵀ ↔ ∃ Ω ∈ Matrix.orthogonalGroup Q ℝ, L * Ω = M ∧ L = M * Ωᵀ := by
  have horth : ∀ {Ω : Matrix Q Q ℝ}, Ω ∈ Matrix.orthogonalGroup Q ℝ ↔ Ω * Ωᵀ = 1 := fun {Ω} ↦ by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff (A := Ω))
  refine ⟨fun h ↦ ?_, fun ⟨Ω, hΩ, hLΩ, _⟩ ↦ ?_⟩
  · have hconj : (Lᵀ)ᴴ * Lᵀ = (Mᵀ)ᴴ * Mᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h
    obtain ⟨U, hU⟩ :=
      (TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul (A := Lᵀ) (B := Mᵀ)).mp hconj
    let Ω : Matrix Q Q ℝ := (U : Matrix Q Q ℝ)ᵀ
    have hΩ : Ω ∈ Matrix.orthogonalGroup Q ℝ := by
      rw [horth]
      have hU' : (U : Matrix Q Q ℝ)ᵀ * (U : Matrix Q Q ℝ) = 1 := by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using Matrix.mem_unitaryGroup_iff'.mp U.2
      simpa only [Ω, Matrix.transpose_transpose] using hU'
    have hLΩ : L * Ω = M := by
      calc L * Ω = ((U : Matrix Q Q ℝ) * Lᵀ)ᵀ := by
            simp [Ω, Matrix.transpose_mul]
        _ = (Mᵀ)ᵀ := by rw [← hU]
        _ = M := Matrix.transpose_transpose M
    refine ⟨Ω, hΩ, hLΩ, ?_⟩
    rw [← hLΩ, Matrix.mul_assoc, horth.mp hΩ, Matrix.mul_one]
  · rw [← hLΩ, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Ω Ωᵀ Lᵀ,
      horth.mp hΩ, Matrix.one_mul]

/-- Column-splitting extension of a strictly positive Gram factor: if `W₀ = M₀ * M₀ᵀ` with
`M₀ : Matrix P (Fin n₀) ℝ`, `0 < n₀`, and `∀ k j, 0 < M₀ k j`, then for every `n ≥ n₀` there exists
`M₀' : Matrix P (Fin n) ℝ` with `W₀ = M₀' * M₀'ᵀ` and `∀ k j, 0 < M₀' k j`. -/
theorem exists_pos_gram_factor_of_le {P : Type*} {n₀ n : ℕ} (hn₀ : 0 < n₀) (hle : n₀ ≤ n)
    {W₀ : Matrix P P ℝ} {M₀ : Matrix P (Fin n₀) ℝ} (hW₀ : W₀ = M₀ * M₀ᵀ)
    (hM₀ : ∀ k j, 0 < M₀ k j) :
    ∃ M₀' : Matrix P (Fin n) ℝ, W₀ = M₀' * M₀'ᵀ ∧ ∀ k j, 0 < M₀' k j := by
  let m : ℕ := n - (n₀ - 1)
  have hm_pos : 0 < m := by omega
  have hm_real_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let s : ℝ := (Real.sqrt (m : ℝ))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hm_real_pos)
  let M₀' : Matrix P (Fin n) ℝ := Matrix.of fun k j ↦
    if hj : j.1 < n₀ - 1 then M₀ k ⟨j.1 + 1, by omega⟩ else s * M₀ k ⟨0, hn₀⟩
  refine ⟨M₀', ?_, fun k j ↦ ?_⟩
  · rw [hW₀]
    ext k q
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    let e : Fin (n₀ - 1) ⊕ Fin m ≃ Fin n :=
      finSumFinEquiv.trans (Fin.castOrderIso (by omega : (n₀ - 1) + m = n)).toEquiv
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hleft : ∑ i : Fin (n₀ - 1), M₀' k (e (.inl i)) * M₀' q (e (.inl i)) =
        ∑ i : Fin (n₀ - 1), M₀ k ⟨i.1 + 1, by omega⟩ * M₀ q ⟨i.1 + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (e (.inl i)).1 = i.1 := by simp [e]
      simp [M₀', hi, i.2]
    have hright : ∑ r : Fin m, M₀' k (e (.inr r)) * M₀' q (e (.inr r)) =
        M₀ k ⟨0, hn₀⟩ * M₀ q ⟨0, hn₀⟩ := by
      have hterm : ∀ r : Fin m, M₀' k (e (.inr r)) * M₀' q (e (.inr r)) =
          s ^ 2 * (M₀ k ⟨0, hn₀⟩ * M₀ q ⟨0, hn₀⟩) := fun r ↦ by
        have hr : ¬ (e (.inr r)).1 < n₀ - 1 := by
          have hv : (e (.inr r)).1 = (n₀ - 1) + r.1 := by simp [e]
          omega
        simp only [M₀', Matrix.of_apply, hr, ↓reduceDIte]
        ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s,
        inv_pow, Real.sq_sqrt hm_real_pos.le]
      rw [← mul_assoc, mul_inv_cancel₀ hm_real_pos.ne', one_mul]
    rw [hleft, hright, add_comm]
    let e₀ : Fin ((n₀ - 1) + 1) ≃ Fin n₀ := (Fin.castOrderIso (by omega)).toEquiv
    rw [← e₀.sum_comp, Fin.sum_univ_succ]
    congr 1
  · simp only [M₀', Matrix.of_apply]
    split_ifs with hj
    · exact hM₀ k ⟨j.1 + 1, by omega⟩
    · exact mul_pos hs_pos (hM₀ k ⟨0, hn₀⟩)

private noncomputable def psdSqrt {P : Type*} [Fintype P] (A : Matrix P P ℝ) : Matrix P P ℝ := by
  classical
  open scoped MatrixOrder in
  exact CFC.sqrt A

private lemma psdSqrt_posSemidef {P : Type*} [Fintype P] (A : Matrix P P ℝ) :
    (psdSqrt A).PosSemidef := by
  classical
  open scoped MatrixOrder in
  exact Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)

private lemma psdSqrt_isSymm {P : Type*} [Fintype P] (A : Matrix P P ℝ) :
    (psdSqrt A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (psdSqrt_posSemidef A).isHermitian

private lemma psdSqrt_mul_self {P : Type*} [Fintype P] {A : Matrix P P ℝ} (hA : A.PosSemidef) :
    psdSqrt A * psdSqrt A = A := by
  classical
  open scoped MatrixOrder in
  exact CFC.sqrt_mul_sqrt_self A hA.nonneg

private lemma eq_psdSqrt_of_mul_self_eq {P : Type*} [Fintype P] {A L : Matrix P P ℝ}
    (hA : A.PosSemidef) (hL : L.PosSemidef) (hLL : L * L = A) :
    L = psdSqrt A := by
  classical
  open scoped MatrixOrder in
  exact ((CFC.sqrt_eq_iff A L hA.nonneg hL.nonneg).mpr hLL).symm

private lemma continuousOn_psdSqrt {P : Type*} [Fintype P] :
    ContinuousOn (psdSqrt : Matrix P P ℝ → Matrix P P ℝ) {A | A.PosSemidef} := by
  intro A₀ hA₀
  have hentry_sq : ∀ {A : Matrix P P ℝ}, A.PosSemidef → ∀ i j : P,
      (psdSqrt A i j) ^ 2 ≤ A.trace := by
    intro A hA i j
    let S := psdSqrt A
    have hSs : S.IsSymm := psdSqrt_isSymm A
    have hSS : S * S = A := psdSqrt_mul_self hA
    have htr : A.trace = ∑ r : P, ∑ c : P, (S r c) ^ 2 := by
      rw [← hSS]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have hcr : S c r = S r c := congrFun (congrFun hSs r) c
      rw [hcr, sq]
    rw [htr]
    exact (Finset.single_le_sum (fun c _ ↦ sq_nonneg (S i c)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (S r c))
        (Finset.mem_univ i))
  let B : ℝ := Real.sqrt (|A₀.trace| + 1)
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hB_sq : B ^ 2 = |A₀.trace| + 1 := Real.sq_sqrt (by positivity)
  let K : Set (Matrix P P ℝ) :=
    {M | M.PosSemidef} ∩ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left
      isClosed_setOfPred_posSemidef
  have htr_cont : Continuous (Matrix.trace : Matrix P P ℝ → ℝ) := by
    change Continuous (fun M : Matrix P P ℝ ↦ ∑ i : P, M i i)
    fun_prop
  have hlt : A₀.trace < B ^ 2 := by
    rw [hB_sq]
    linarith [le_abs_self A₀.trace]
  have hev_tr : ∀ᶠ A in 𝓝[{A | A.PosSemidef}] A₀, A.trace < B ^ 2 :=
    (htr_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt)
  have hev_psd : ∀ᶠ A in 𝓝[{A | A.PosSemidef}] A₀, A.PosSemidef := self_mem_nhdsWithin
  have hev_K : ∀ᶠ A in 𝓝[{A | A.PosSemidef}] A₀, psdSqrt A ∈ K := by
    filter_upwards [hev_psd, hev_tr] with A hA hAtr
    refine ⟨psdSqrt_posSemidef A, fun i _ j _ ↦ ?_⟩
    have hsq : (psdSqrt A i j) ^ 2 ≤ B ^ 2 := (hentry_sq hA i j).trans hAtr.le
    exact abs_le.mp ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hB_nonneg))
  refine hK_comp.tendsto_nhds_of_unique_mapClusterPt hev_K fun L hLK hcl ↦ ?_
  have hmul_cont : Continuous (fun M : Matrix P P ℝ ↦ M * M) := continuous_id.mul continuous_id
  have hcl_sq : MapClusterPt (L * L) (𝓝[{A | A.PosSemidef}] A₀)
      (fun A ↦ psdSqrt A * psdSqrt A) :=
    hcl.continuousAt_comp hmul_cont.continuousAt
  have heq_ev : (fun A : Matrix P P ℝ ↦ psdSqrt A * psdSqrt A) =ᶠ[𝓝[{A | A.PosSemidef}] A₀]
      id := by
    filter_upwards [hev_psd] with A hA
    exact psdSqrt_mul_self hA
  have htend_sq : Filter.Tendsto (fun A : Matrix P P ℝ ↦ psdSqrt A * psdSqrt A)
      (𝓝[{A | A.PosSemidef}] A₀) (𝓝 A₀) :=
    Filter.Tendsto.congr' heq_ev.symm nhdsWithin_le_nhds
  have hcl_nhds : ClusterPt (L * L) (𝓝 A₀) := hcl_sq.clusterPt.mono htend_sq
  exact eq_psdSqrt_of_mul_self_eq hA₀ hLK.1 (eq_of_nhds_neBot hcl_nhds.neBot)

/-- Topological neighborhood perturbation of positive Gram factors when `Fintype.card P ≤ n`: if
`W₀ = M₀ * M₀ᵀ` with `M₀ : Matrix P (Fin n) ℝ` and `∀ k j, 0 < M₀ k j`, there exist a map
`Φ : Matrix P P ℝ → Matrix P (Fin n) ℝ` continuous on `{W | W.PosSemidef}` at `W₀` and a
neighborhood `V ∈ 𝓝 W₀` such that `Φ W₀ = M₀` and for every positive semidefinite `W`,
`W = Φ W * (Φ W)ᵀ`, with `∀ k j, 0 < Φ W k j` whenever `W ∈ V` and `W.PosSemidef`. -/
theorem exists_nhds_pos_gram_factor_of_card_le {P : Type*} [Fintype P] {n : ℕ}
    (hcard : Fintype.card P ≤ n) {W₀ : Matrix P P ℝ} {M₀ : Matrix P (Fin n) ℝ}
    (hW₀ : W₀ = M₀ * M₀ᵀ) (hM₀ : ∀ k j, 0 < M₀ k j) :
    ∃ Φ : Matrix P P ℝ → Matrix P (Fin n) ℝ,
      Φ W₀ = M₀ ∧ ContinuousWithinAt Φ {W | W.PosSemidef} W₀ ∧
      (∀ W : Matrix P P ℝ, W.PosSemidef → W = Φ W * (Φ W)ᵀ) ∧
      ∃ V ∈ 𝓝 W₀, ∀ W ∈ V, W.PosSemidef → ∀ k j, 0 < Φ W k j := by
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let pad : Matrix P P ℝ → Matrix P (Fin n) ℝ := fun B ↦
    Matrix.of fun k j ↦ if hj : j.1 < Fintype.card P then B k (eP.symm ⟨j.1, hj⟩) else 0
  have hpad_cont : Continuous pad := by
    refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
    simp only [pad, Matrix.of_apply]
    split_ifs with hj
    · exact (continuous_apply (eP.symm ⟨j.1, hj⟩)).comp (continuous_apply k)
    · exact continuous_const
  have hpad_gram : ∀ B : Matrix P P ℝ, pad B * (pad B)ᵀ = B * Bᵀ := fun B ↦ by
    ext k q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pad, Matrix.of_apply]
    let d : ℕ := n - Fintype.card P
    let e : P ⊕ Fin d ≃ Fin n :=
      (Equiv.sumCongr eP (Equiv.refl (Fin d))).trans
        (finSumFinEquiv.trans (Fin.castOrderIso (by omega : Fintype.card P + d = n)).toEquiv)
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hleft : ∑ r : P,
        (if hj : (e (.inl r)).1 < Fintype.card P then B k (eP.symm ⟨(e (.inl r)).1, hj⟩) else 0) *
        (if hj : (e (.inl r)).1 < Fintype.card P then B q (eP.symm ⟨(e (.inl r)).1, hj⟩) else 0) =
        ∑ r : P, B k r * B q r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : (e (.inl r)).1 = (eP r).1 := by simp [e]
      have hlt_r : (e (.inl r)).1 < Fintype.card P := hr ▸ (eP r).2
      have hsymm_r : eP.symm ⟨(e (.inl r)).1, hlt_r⟩ = r := by
        have hfin : (⟨(e (.inl r)).1, hlt_r⟩ : Fin (Fintype.card P)) = eP r := Fin.ext hr
        rw [hfin, eP.symm_apply_apply]
      simp [hlt_r, hsymm_r]
    have hright : ∑ s : Fin d,
        (if hj : (e (.inr s)).1 < Fintype.card P then B k (eP.symm ⟨(e (.inr s)).1, hj⟩) else 0) *
        (if hj : (e (.inr s)).1 < Fintype.card P then B q (eP.symm ⟨(e (.inr s)).1, hj⟩) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hs_not : ¬ (e (.inr s)).1 < Fintype.card P := by
        have hv : (e (.inr s)).1 = Fintype.card P + s.1 := by simp [e]
        omega
      simp [hs_not]
    rw [hleft, hright, add_zero]
  have hsqrt_gram : ∀ W : Matrix P P ℝ, W.PosSemidef → psdSqrt W * (psdSqrt W)ᵀ = W := by
    intro W hW
    rw [(psdSqrt_isSymm W).eq]
    exact psdSqrt_mul_self hW
  have hW₀_psd : W₀.PosSemidef := by
    rw [hW₀, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose M₀
  have hgram₀ : pad (psdSqrt W₀) * (pad (psdSqrt W₀))ᵀ = M₀ * M₀ᵀ := by
    rw [hpad_gram, hsqrt_gram W₀ hW₀_psd, hW₀]
  obtain ⟨Ω, hΩ, hpadΩ, -⟩ := mul_transpose_self_eq_iff_exists_orthogonal.mp hgram₀
  have hΩ_mul : Ω * Ωᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hΩ
  let Φ : Matrix P P ℝ → Matrix P (Fin n) ℝ := fun W ↦ pad (psdSqrt W) * Ω
  have hΦ0 : Φ W₀ = M₀ := hpadΩ
  have hmulΩ_cont : Continuous (fun A : Matrix P (Fin n) ℝ ↦ A * Ω) := by
    refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply]
    fun_prop
  have hΦ_cont : ContinuousWithinAt Φ {W | W.PosSemidef} W₀ :=
    (hmulΩ_cont.comp hpad_cont).continuousAt.comp_continuousWithinAt
      (continuousOn_psdSqrt W₀ hW₀_psd)
  have hΦ_gram : ∀ W : Matrix P P ℝ, W.PosSemidef → W = Φ W * (Φ W)ᵀ := by
    intro W hW
    calc W = pad (psdSqrt W) * (pad (psdSqrt W))ᵀ := by
            rw [hpad_gram, hsqrt_gram W hW]
      _ = pad (psdSqrt W) * (Ω * Ωᵀ) * (pad (psdSqrt W))ᵀ := by
            rw [hΩ_mul, Matrix.mul_one]
      _ = Φ W * (Φ W)ᵀ := by
            simp only [Φ, Matrix.transpose_mul, Matrix.mul_assoc]
  let U : Set (Matrix P (Fin n) ℝ) := {A | ∀ k j, 0 < A k j}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ k : P, ⋂ j : Fin n, {A : Matrix P (Fin n) ℝ | 0 < A k j} := by
      ext A
      simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const ((continuous_apply j).comp (continuous_apply k))
  have hU_nhds : U ∈ 𝓝 (Φ W₀) := hU_open.mem_nhds (hΦ0.symm ▸ hM₀)
  have hpre : Φ ⁻¹' U ∈ 𝓝[{W | W.PosSemidef}] W₀ := hΦ_cont.tendsto hU_nhds
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  exact ⟨Φ, hΦ0, hΦ_cont, hΦ_gram, V, hV, fun W hWV hWpsd ↦ hVsub ⟨hWV, hWpsd⟩⟩

/-- Right-continuous positive Gram factor perturbation when `Fintype.card P ≤ n`: if
`W₀ = M₀ * M₀ᵀ` with `M₀ : Matrix P (Fin n) ℝ` and `∀ k j, 0 < M₀ k j`, and `W(ε) → W₀` as
`ε → 0⁺` with `(W ε).PosSemidef` on `[0, ε₁]` (`0 < ε₁`), then there exist `ε₀ ∈ (0, ε₁]` and
`M : ℝ → Matrix P (Fin n) ℝ` with `M 0 = M₀`, `M(ε) → M₀` as `ε → 0⁺`, and
`W ε = M ε * (M ε)ᵀ` with `∀ k j, 0 < M ε k j` for all `ε ∈ [0, ε₀]`. -/
theorem exists_pos_gram_perturbation_of_card_le {P : Type*} [Fintype P] {n : ℕ}
    (hcard : Fintype.card P ≤ n) {W₀ : Matrix P P ℝ} {M₀ : Matrix P (Fin n) ℝ}
    (hW₀ : W₀ = M₀ * M₀ᵀ) (hM₀ : ∀ k j, 0 < M₀ k j) {W : ℝ → Matrix P P ℝ}
    (hW : Filter.Tendsto W (𝓝[≥] (0 : ℝ)) (𝓝 W₀)) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hpsd : ∀ ε ∈ Set.Icc 0 ε₁, (W ε).PosSemidef) :
    ∃ ε₀ > 0, ε₀ ≤ ε₁ ∧ ∃ M : ℝ → Matrix P (Fin n) ℝ,
      M 0 = M₀ ∧ Filter.Tendsto M (𝓝[≥] (0 : ℝ)) (𝓝 M₀) ∧
      ∀ ε ∈ Set.Icc 0 ε₀, W ε = M ε * (M ε)ᵀ ∧ ∀ k j, 0 < M ε k j := by
  obtain ⟨Φ, hΦ0, hΦ_cont, hΦ_gram, V, hV, hΦ_pos⟩ :=
    exists_nhds_pos_gram_factor_of_card_le hcard hW₀ hM₀
  have hW0_eq : W 0 = W₀ :=
    tendsto_nhds_unique (tendsto_pure_nhds W 0)
      (hW.mono_left (pure_le_nhdsWithin (Set.mem_Ici.mpr le_rfl)))
  let M : ℝ → Matrix P (Fin n) ℝ := fun ε ↦ Φ (W ε)
  have hM0 : M 0 = M₀ := by rw [← hΦ0, ← hW0_eq]
  have hIcc_mem : Set.Icc (0 : ℝ) ε₁ ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio ε₁, Iio_mem_nhds hε₁, fun ε ⟨hlt, hge⟩ ↦ ⟨hge, hlt.le⟩⟩
  have hev_psd : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), W ε ∈ {A : Matrix P P ℝ | A.PosSemidef} :=
    Filter.eventually_of_mem hIcc_mem hpsd
  have hW_within : Filter.Tendsto W (𝓝[≥] (0 : ℝ)) (𝓝[{A | A.PosSemidef}] W₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hW, hev_psd⟩
  have hM_tendsto : Filter.Tendsto M (𝓝[≥] (0 : ℝ)) (𝓝 M₀) := by
    rw [← hΦ0]
    exact hΦ_cont.tendsto.comp hW_within
  have hWV : W ⁻¹' V ∈ 𝓝[≥] (0 : ℝ) := hW hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hWV
  let ε₀ : ℝ := min ε₁ (δ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε₁ (half_pos hδ)
  refine ⟨ε₀, hε₀_pos, min_le_left _ _, M, hM0, hM_tendsto, fun ε hε ↦ ?_⟩
  have hε_Icc₁ : ε ∈ Set.Icc 0 ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_psd : (W ε).PosSemidef := hpsd ε hε_Icc₁
  have hε_V : W ε ∈ V := by
    apply hball
    refine ⟨Metric.mem_ball.mpr ?_, hε.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
    have hle_half : ε ≤ δ / 2 := hε.2.trans (min_le_right _ _)
    linarith
  exact ⟨hΦ_gram (W ε) hε_psd, hΦ_pos (W ε) hε_V hε_psd⟩

/-- General positive Gram factor perturbation for any positive column count `0 < n₀`, upgrading
the column dimension to `max n₀ (Fintype.card P)` via column splitting: if `W₀ = M₀ * M₀ᵀ` with
`M₀ : Matrix P (Fin n₀) ℝ`, `0 < n₀`, and `∀ k j, 0 < M₀ k j`, and `W(ε) → W₀` as `ε → 0⁺` with
`(W ε).PosSemidef` on `[0, ε₁]` (`0 < ε₁`), then there exist `ε₀ ∈ (0, ε₁]` and a right-continuous
family `M : ℝ → Matrix P (Fin (max n₀ (Fintype.card P))) ℝ` such that `W ε = M ε * (M ε)ᵀ` and
`∀ k j, 0 < M ε k j` for all `ε ∈ [0, ε₀]`. -/
theorem exists_pos_gram_perturbation {P : Type*} [Fintype P] {n₀ : ℕ} (hn₀ : 0 < n₀)
    {W₀ : Matrix P P ℝ} {M₀ : Matrix P (Fin n₀) ℝ} (hW₀ : W₀ = M₀ * M₀ᵀ)
    (hM₀ : ∀ k j, 0 < M₀ k j) {W : ℝ → Matrix P P ℝ}
    (hW : Filter.Tendsto W (𝓝[≥] (0 : ℝ)) (𝓝 W₀)) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hpsd : ∀ ε ∈ Set.Icc 0 ε₁, (W ε).PosSemidef) :
    ∃ ε₀ > 0, ε₀ ≤ ε₁ ∧ ∃ M : ℝ → Matrix P (Fin (max n₀ (Fintype.card P))) ℝ,
      Filter.Tendsto M (𝓝[≥] (0 : ℝ)) (𝓝 (M 0)) ∧
      ∀ ε ∈ Set.Icc 0 ε₀, W ε = M ε * (M ε)ᵀ ∧ ∀ k j, 0 < M ε k j := by
  obtain ⟨M₀', hW₀', hM₀'⟩ :=
    exists_pos_gram_factor_of_le hn₀ (le_max_left n₀ (Fintype.card P)) hW₀ hM₀
  obtain ⟨ε₀, hε₀_pos, hε₀_le, M, hM0, hM_tendsto, hM_spec⟩ :=
    exists_pos_gram_perturbation_of_card_le (le_max_right n₀ (Fintype.card P)) hW₀' hM₀' hW hε₁ hpsd
  exact ⟨ε₀, hε₀_pos, hε₀_le, M, hM0.symm ▸ hM_tendsto, hM_spec⟩

end GramFactorPerturbation

end Papers.arxiv_2404_17375
