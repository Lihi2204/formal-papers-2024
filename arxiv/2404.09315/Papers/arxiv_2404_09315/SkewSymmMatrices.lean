module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SkewTracePairing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.BilinearForm.CharTwo
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Skew-Symmetric Matrices over `𝔽₂`

This module formalizes the linear-algebraic theory of skew-symmetric (alternating) matrices over
`ZMod 2`, i.e., symmetric zero-diagonal matrices, including congruence actions, rank
classification, symplectic matrices, symplectic groups, congruence transporter sets, and the
standard anti-diagonal alternating matrix.

## Main declarations

* **Subspace `Λ_m` and congruence equivalences**: `altBinSubmodule`, `altBinSubmodule_def`,
  `mem_altBinSubmodule_iff`, `mul_mul_transpose_mem_altBinSubmodule`, `congruenceLinearEquiv`,
  `congruenceLinearEquiv_apply`, `congruenceLinearEquiv_symm_apply`, `altBinCongruenceEquiv`,
  `altBinCongruenceEquiv_apply`, `altBinCongruenceEquiv_symm_apply`,
  `finrank_map_congruenceLinearEquiv`.
* **Matrix congruence and rank classification**: `IsCongruent`, `isCongruent_def`,
  `isCongruent_iff`, `IsCongruent.refl`, `IsCongruent.symm`, `IsCongruent.trans`,
  `rank_eq_of_isCongruent`, `IsSymplecticBin`, `isSymplecticBin_def`, `isSymplecticBin_iff`,
  `rank_eq_iff_isUnit`, `rank_eq_iff_det_ne_zero`, `rank_eq_iff_nondegenerate_toBilin'`,
  `even_of_isSymplecticBin`, `isCongruent_of_isSymplecticBin`,
  `even_rank_of_mem_altBinSubmodule`, `isCongruent_iff_rank_eq`,
  `exists_map_span_congruenceLinearEquiv_iff`.
* **Symplectic groups, transporters, and standard alternating matrix**: `sympGroup`,
  `mem_sympGroup_iff`, `mem_sympGroup_iff_preserves_bilin`, `sympGroupMulEquivOfCongruent`,
  `nonempty_sympGroup_mulEquiv_of_isSymplecticBin`, `sympIsoSet`, `mem_sympIsoSet_iff`,
  `stdAltMatrix`, `stdAltMatrix_def`, `stdAltMatrix_apply`, `isSymplecticBin_stdAltMatrix`.

## Source correspondence

Corresponds to `AutBiMinimalU.tex` (`arXiv:2404.09315v1`),
Section 5.1 ("On skew-symmetric matrices over `𝔽₂`"), plus the symplectic transporter set of
Remark `\label{isouni}` and the standard alternating matrix of the example following it:
* Subspace `Λ_m` and congruence invariance: `altBinSubmodule`, `mem_altBinSubmodule_iff`,
  `mul_mul_transpose_mem_altBinSubmodule`, `congruenceLinearEquiv`, `altBinCongruenceEquiv`,
  `finrank_map_congruenceLinearEquiv`.
* Congruence and rank classification of alternating binary matrices: `IsCongruent`,
  `rank_eq_of_isCongruent`, `IsSymplecticBin`, `even_of_isSymplecticBin`,
  `isCongruent_of_isSymplecticBin`, `even_rank_of_mem_altBinSubmodule`, `isCongruent_iff_rank_eq`,
  `exists_map_span_congruenceLinearEquiv_iff`.
* Symplectic group `Sp(B)`, isomorphism under congruence, transporter set `Sp(φ₁, φ₂)`, and
  standard anti-diagonal alternating matrix: `sympGroup`, `mem_sympGroup_iff_preserves_bilin`,
  `sympGroupMulEquivOfCongruent`, `nonempty_sympGroup_mulEquiv_of_isSymplecticBin`, `sympIsoSet`,
  `stdAltMatrix`, `isSymplecticBin_stdAltMatrix`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2404_09315

/-! ### 1. Subspace `Λ_m` of Alternating Binary Matrices and Congruence Equivalences -/

/-- The `ZMod 2`-subspace `Λ_m` of alternating (symmetric, zero-diagonal) `m × m` matrices over
`ZMod 2`. -/
def altBinSubmodule (m : ℕ) : Submodule (ZMod 2) (Matrix (Fin m) (Fin m) (ZMod 2)) :=
  Matrix.altMatrixSubmodule (Fin m) (ZMod 2)

/-- Definitional unfolding of `altBinSubmodule`. -/
theorem altBinSubmodule_def (m : ℕ) :
    altBinSubmodule m = Matrix.altMatrixSubmodule (Fin m) (ZMod 2) :=
  rfl

/-- Over `ZMod 2`, a square matrix belongs to `altBinSubmodule m` if and only if it is symmetric
and has zero diagonal. -/
@[simp, grind =]
theorem mem_altBinSubmodule_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)} :
    B ∈ altBinSubmodule m ↔ B.IsSymm ∧ ∀ i, B i i = 0 := by
  have hneg : -B = B := by
    ext i j
    exact CharTwo.neg_eq (B i j)
  rw [altBinSubmodule_def, Matrix.mem_altMatrixSubmodule_iff, Matrix.IsSymm, hneg]

/-- Congruence `A * X * Aᵀ` preserves `altBinSubmodule m` for every `m × m` matrix `A` over
`ZMod 2`. -/
theorem mul_mul_transpose_mem_altBinSubmodule {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    {X : Matrix (Fin m) (Fin m) (ZMod 2)} (hX : X ∈ altBinSubmodule m) :
    A * X * Aᵀ ∈ altBinSubmodule m :=
  Matrix.mul_mul_transpose_mem_altMatrixSubmodule hX A

section CongruenceEquiv

variable {F : Type*} [Field F] {m : ℕ}

/-- Congruence action `X ↦ A * X * Aᵀ` as a linear equivalence on `m × m` matrices over a field
`F`, for any invertible matrix `A : GL (Fin m) F`. -/
def congruenceLinearEquiv (A : GL (Fin m) F) :
    Matrix (Fin m) (Fin m) F ≃ₗ[F] Matrix (Fin m) (Fin m) F where
  toFun X := A.val * X * A.valᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
  invFun X := A.inv * X * A.invᵀ
  left_inv X := by
    have h1 : A.inv * A.val = 1 := A.inv_mul
    have h2 : A.valᵀ * A.invᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    dsimp only
    rw [Matrix.mul_assoc, Matrix.mul_assoc (A.val * X), h2, Matrix.mul_one,
      ← Matrix.mul_assoc, h1, Matrix.one_mul]
  right_inv X := by
    have h1 : A.val * A.inv = 1 := A.mul_inv
    have h2 : A.invᵀ * A.valᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    dsimp only
    rw [Matrix.mul_assoc, Matrix.mul_assoc (A.inv * X), h2, Matrix.mul_one,
      ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- Definitional formula for `congruenceLinearEquiv`. -/
theorem congruenceLinearEquiv_def (A : GL (Fin m) F) (X : Matrix (Fin m) (Fin m) F) :
    congruenceLinearEquiv A X = A.val * X * A.valᵀ :=
  rfl

@[simp, grind =]
theorem congruenceLinearEquiv_apply (A : GL (Fin m) F) (X : Matrix (Fin m) (Fin m) F) :
    congruenceLinearEquiv A X = A.val * X * A.valᵀ :=
  rfl

@[simp, grind =]
theorem congruenceLinearEquiv_symm_apply (A : GL (Fin m) F) (X : Matrix (Fin m) (Fin m) F) :
    (congruenceLinearEquiv A).symm X = A.inv * X * A.invᵀ :=
  rfl

/-- Congruence by an invertible matrix preserves the `F`-dimension of any matrix subspace. -/
theorem finrank_map_congruenceLinearEquiv (A : GL (Fin m) F)
    (W : Submodule F (Matrix (Fin m) (Fin m) F)) :
    Module.finrank F (W.map (congruenceLinearEquiv A).toLinearMap) = Module.finrank F W :=
  LinearEquiv.finrank_map_eq (congruenceLinearEquiv A) W

end CongruenceEquiv

/-- Restriction of congruence `X ↦ A * X * Aᵀ` to a linear automorphism of `altBinSubmodule m`. -/
def altBinCongruenceEquiv {m : ℕ} (A : GL (Fin m) (ZMod 2)) :
    altBinSubmodule m ≃ₗ[ZMod 2] altBinSubmodule m where
  toFun X := ⟨A.val * X.1 * A.valᵀ, mul_mul_transpose_mem_altBinSubmodule A.val X.2⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)
  invFun X := ⟨A.inv * X.1 * A.invᵀ, mul_mul_transpose_mem_altBinSubmodule A.inv X.2⟩
  left_inv X := Subtype.ext ((congruenceLinearEquiv A).left_inv X.1)
  right_inv X := Subtype.ext ((congruenceLinearEquiv A).right_inv X.1)

/-- Definitional formula for `altBinCongruenceEquiv`. -/
theorem altBinCongruenceEquiv_def {m : ℕ} (A : GL (Fin m) (ZMod 2)) (X : altBinSubmodule m) :
    (altBinCongruenceEquiv A X : Matrix (Fin m) (Fin m) (ZMod 2)) = A.val * X.1 * A.valᵀ :=
  rfl

@[simp, grind =]
theorem altBinCongruenceEquiv_apply {m : ℕ} (A : GL (Fin m) (ZMod 2)) (X : altBinSubmodule m) :
    (altBinCongruenceEquiv A X : Matrix (Fin m) (Fin m) (ZMod 2)) = A.val * X.1 * A.valᵀ :=
  rfl

@[simp, grind =]
theorem altBinCongruenceEquiv_symm_apply {m : ℕ} (A : GL (Fin m) (ZMod 2))
    (X : altBinSubmodule m) :
    ((altBinCongruenceEquiv A).symm X : Matrix (Fin m) (Fin m) (ZMod 2)) =
      A.inv * X.1 * A.invᵀ :=
  rfl

/-- Mapping `altBinSubmodule m` under `congruenceLinearEquiv A` yields `altBinSubmodule m`. -/
theorem map_altBinSubmodule_congruenceLinearEquiv {m : ℕ} (A : GL (Fin m) (ZMod 2)) :
    (altBinSubmodule m).map (congruenceLinearEquiv A).toLinearMap = altBinSubmodule m := by
  ext X
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, congruenceLinearEquiv_apply]
  refine ⟨fun ⟨Y, hY, hYX⟩ ↦ hYX ▸ mul_mul_transpose_mem_altBinSubmodule A.val hY, fun hX ↦
    ⟨A.inv * X * A.invᵀ, mul_mul_transpose_mem_altBinSubmodule A.inv hX,
      (congruenceLinearEquiv A).right_inv X⟩⟩

/-! ### 2. Matrix Congruence and Rank Classification for `Λ_m` -/

section CongruenceRelation

variable {F : Type*} [Field F] {m : ℕ}

/-- Two `m × m` matrices `B, C` over a field `F` are congruent if `A * B * Aᵀ = C` for some
invertible matrix `A : GL (Fin m) F`. -/
def IsCongruent (B C : Matrix (Fin m) (Fin m) F) : Prop :=
  ∃ A : GL (Fin m) F, A.val * B * A.valᵀ = C

/-- Definitional unfolding of `IsCongruent`. -/
theorem isCongruent_def (B C : Matrix (Fin m) (Fin m) F) :
    IsCongruent B C ↔ ∃ A : GL (Fin m) F, A.val * B * A.valᵀ = C :=
  Iff.rfl

@[simp, grind =]
theorem isCongruent_iff {B C : Matrix (Fin m) (Fin m) F} :
    IsCongruent B C ↔ ∃ A : GL (Fin m) F, A.val * B * A.valᵀ = C :=
  Iff.rfl

/-- Matrix congruence is reflexive. -/
theorem IsCongruent.refl (B : Matrix (Fin m) (Fin m) F) : IsCongruent B B :=
  ⟨1, by simp⟩

/-- Matrix congruence is symmetric. -/
theorem IsCongruent.symm {B C : Matrix (Fin m) (Fin m) F} (h : IsCongruent B C) :
    IsCongruent C B := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨A⁻¹, (congruenceLinearEquiv A).left_inv B⟩

/-- Matrix congruence is transitive. -/
theorem IsCongruent.trans {B C D : Matrix (Fin m) (Fin m) F}
    (hBC : IsCongruent B C) (hCD : IsCongruent C D) :
    IsCongruent B D := by
  obtain ⟨A₁, rfl⟩ := hBC
  obtain ⟨A₂, rfl⟩ := hCD
  exact ⟨A₂ * A₁, by simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- Congruent square matrices over any field have equal rank. -/
theorem rank_eq_of_isCongruent {B C : Matrix (Fin m) (Fin m) F} (h : IsCongruent B C) :
    B.rank = C.rank := by
  obtain ⟨A, rfl⟩ := h
  have hA : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit
  have hAt : IsUnit A.valᵀ.det := by simpa [Matrix.det_transpose] using hA
  rw [Matrix.rank_mul_eq_left_of_isUnit_det A.valᵀ (A.val * B) hAt,
    Matrix.rank_mul_eq_right_of_isUnit_det A.val B hA]

end CongruenceRelation

/-- An `m × m` matrix over `ZMod 2` is symplectic if it lies in `altBinSubmodule m` and has full
rank `m`. -/
def IsSymplecticBin {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2)) : Prop :=
  B ∈ altBinSubmodule m ∧ B.rank = m

/-- Definitional unfolding of `IsSymplecticBin`. -/
theorem isSymplecticBin_def {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsSymplecticBin B ↔ B ∈ altBinSubmodule m ∧ B.rank = m :=
  Iff.rfl

@[simp, grind =]
theorem isSymplecticBin_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)} :
    IsSymplecticBin B ↔ B ∈ altBinSubmodule m ∧ B.rank = m :=
  Iff.rfl

/-- An `m × m` matrix over a field `F` has full rank `m` if and only if it is invertible. -/
theorem rank_eq_iff_isUnit {F : Type*} [Field F] {m : ℕ} {B : Matrix (Fin m) (Fin m) F} :
    B.rank = m ↔ IsUnit B := by
  constructor
  · intro hrank
    have hsurj : Function.Surjective B.toLin' := by
      rw [← LinearMap.range_eq_top]
      refine Submodule.eq_top_of_finrank_eq ?_
      change B.rank = Module.finrank F (Fin m → F)
      rw [hrank, Module.finrank_fin_fun]
    let e : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
      LinearEquiv.ofBijective B.toLin' ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let C : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' e.symm.toLinearMap
    refine ⟨⟨B, C, ?_, ?_⟩, rfl⟩
    · exact Matrix.toLin'.injective <| LinearMap.ext fun x ↦ by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
        rw [show C.toLin' x = e.symm x by simp [C, Matrix.toLin'_toMatrix']]
        exact e.apply_symm_apply x
    · exact Matrix.toLin'.injective <| LinearMap.ext fun x ↦ by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
        change C.toLin' (e x) = x
        rw [show C.toLin' (e x) = e.symm (e x) by simp [C, Matrix.toLin'_toMatrix']]
        exact e.symm_apply_apply x
  · intro hU
    simpa [Fintype.card_fin] using Matrix.rank_of_isUnit B hU

/-- An `m × m` matrix over a field `F` has full rank `m` if and only if its determinant is
nonzero. -/
theorem rank_eq_iff_det_ne_zero {F : Type*} [Field F] {m : ℕ} {B : Matrix (Fin m) (Fin m) F} :
    B.rank = m ↔ B.det ≠ 0 := by
  rw [rank_eq_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- An `m × m` matrix over a field `F` has full rank `m` if and only if its associated bilinear
form `B.toBilin'` is nondegenerate. -/
theorem rank_eq_iff_nondegenerate_toBilin' {F : Type*} [Field F] {m : ℕ}
    {B : Matrix (Fin m) (Fin m) F} :
    B.rank = m ↔ B.toBilin'.Nondegenerate := by
  rw [rank_eq_iff_det_ne_zero, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero]

/-- If an `m × m` matrix over `ZMod 2` is symplectic, then `m` is even. -/
theorem even_of_isSymplecticBin {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : IsSymplecticBin B) : Even m := by
  have halt : B.toBilin'.IsAlt := Matrix.mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp hB.1
  have hnd : B.toBilin'.Nondegenerate := rank_eq_iff_nondegenerate_toBilin'.mp hB.2
  simpa [Module.finrank_fin_fun] using halt.even_finrank hnd

/-- Change-of-basis congruence identity: if a bilinear form `M.toBilin'` has matrix `N` in a basis
`b` of `Fin m → F`, then `M` is congruent to `N`. -/
private lemma isCongruent_of_toMatrix_toBilin' {F : Type*} [Field F] {m : ℕ}
    {M N : Matrix (Fin m) (Fin m) F} (b : Module.Basis (Fin m) F (Fin m → F))
    (hb : LinearMap.BilinForm.toMatrix b M.toBilin' = N) :
    IsCongruent M N := by
  let P : Matrix (Fin m) (Fin m) F := (Pi.basisFun F (Fin m)).toMatrix b
  have hP_unit : IsUnit P :=
    ⟨⟨P, b.toMatrix (Pi.basisFun F (Fin m)),
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun F (Fin m)) b,
      Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun F (Fin m))⟩, rfl⟩
  have hPt_unit : IsUnit Pᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hP_unit
  refine ⟨hPt_unit.unit, ?_⟩
  have hEq := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun F (Fin m)) b M.toBilin'
  have hstd : LinearMap.BilinForm.toMatrix (Pi.basisFun F (Fin m)) M.toBilin' = M := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Matrix.toBilin'_single]
  rw [hstd, hb] at hEq
  simpa [hPt_unit.unit_spec, P] using hEq

private lemma toMatrix_reindex_eq {F V ι ι' : Type*} [CommSemiring F] [AddCommMonoid V]
    [Module F V] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (b : Module.Basis ι F V) (e : ι ≃ ι') (φ : LinearMap.BilinForm F V) :
    LinearMap.BilinForm.toMatrix (b.reindex e) φ =
      Matrix.reindex e e (LinearMap.BilinForm.toMatrix b φ) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    LinearMap.BilinForm.toMatrix_apply]
  simp [Module.Basis.coe_reindex]

/-- Every symplectic `m × m` matrix over `ZMod 2` with `m = 2 * k` is congruent to
`Matrix.blockHyperbolic (ZMod 2) k`. -/
private lemma isCongruent_blockHyperbolic_of_isSymplecticBin {k : ℕ}
    {B : Matrix (Fin (2 * k)) (Fin (2 * k)) (ZMod 2)} (hB : IsSymplecticBin B) :
    IsCongruent B (Matrix.blockHyperbolic (ZMod 2) k) := by
  have halt : B.toBilin'.IsAlt := Matrix.mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp hB.1
  have hnd : B.toBilin'.Nondegenerate := rank_eq_iff_nondegenerate_toBilin'.mp hB.2
  obtain ⟨r, b, hb⟩ := halt.exists_basis_toMatrix_eq_J hnd
  have hr : r = k := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  subst hr
  let b' : Module.Basis (Fin (2 * r)) (ZMod 2) (Fin (2 * r) → ZMod 2) :=
    b.reindex (Matrix.finSumEquivTwoMul r)
  have hb' : LinearMap.BilinForm.toMatrix b' B.toBilin' = Matrix.blockHyperbolic (ZMod 2) r := by
    rw [toMatrix_reindex_eq, hb,
      Matrix.reindex_J_eq_blockHyperbolic CharTwo.two_eq_zero r]
  exact isCongruent_of_toMatrix_toBilin' b' hb'

/-- Any two symplectic `m × m` matrices over `ZMod 2` are congruent. -/
theorem isCongruent_of_isSymplecticBin {m : ℕ} {B C : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : IsSymplecticBin B) (hC : IsSymplecticBin C) :
    IsCongruent B C := by
  obtain ⟨k, hk⟩ := even_of_isSymplecticBin hB
  have hm : m = 2 * k := by omega
  subst hm
  exact (isCongruent_blockHyperbolic_of_isSymplecticBin hB).trans
    (isCongruent_blockHyperbolic_of_isSymplecticBin hC).symm

/-- Canonical alternating normal-form matrix of rank `2 * r` inside `m × m` matrices over `ZMod 2`:
`blockHyperbolic (ZMod 2) r` in the top-left `(2 * r) × (2 * r)` block and zero elsewhere. -/
private def canonAltMatrix (m r : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (i : ℕ) < 2 * r ∧ (j : ℕ) < 2 * r ∧ (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j then 1 else 0

/-- For a symmetric matrix `B` over `ZMod 2`, the left kernel of `B.toBilin'` coincides with
`LinearMap.ker B.toLin'`. -/
private lemma ker_toBilin'_eq_ker_toLin' {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hsym : Bᵀ = B) :
    LinearMap.ker B.toBilin' = LinearMap.ker B.toLin' := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    ext i
    have hi := DFunLike.congr_fun hx (Pi.single i 1)
    rw [Matrix.toBilin'_apply', LinearMap.zero_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hsym, dotProduct_single, mul_one] at hi
    exact hi
  · intro hx
    apply LinearMap.ext
    intro y
    rw [Matrix.toBilin'_apply', LinearMap.zero_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hsym]
    have hx0 : B *ᵥ x = 0 := by simpa [Matrix.toLin'_apply] using hx
    simp [hx0]

/-- Descend an alternating bilinear form `φ` to a nondegenerate alternating bilinear form on the
quotient by its radical `LinearMap.ker φ`. -/
private noncomputable def quotientAltBilinForm {m : ℕ}
    (φ : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2)) (halt : φ.IsAlt) :
    LinearMap.BilinForm (ZMod 2) ((Fin m → ZMod 2) ⧸ LinearMap.ker φ) :=
  let K := LinearMap.ker φ
  let liftLeft := K.liftQ φ (le_refl K)
  have hker_right : ∀ q, K ≤ LinearMap.ker (liftLeft q) := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
    intro y hy
    exact halt.isRefl y x (by simp [show φ y = 0 from hy])
  { toFun := fun q ↦ K.liftQ (liftLeft q) (hker_right q)
    map_add' := fun q₁ q₂ ↦ LinearMap.ext fun q' ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K q'
      simp [Submodule.liftQ_apply]
    map_smul' := fun c q ↦ LinearMap.ext fun q' ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K q'
      simp [Submodule.liftQ_apply] }

/-- Every alternating matrix `B ∈ altBinSubmodule m` has even rank `2 * r` and is congruent to
`canonAltMatrix m r`. -/
private lemma exists_canonAltMatrix_isCongruent {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : B ∈ altBinSubmodule m) :
    ∃ r : ℕ, 2 * r = B.rank ∧ IsCongruent B (canonAltMatrix m r) := by
  classical
  let φ : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2) := B.toBilin'
  have halt : φ.IsAlt := Matrix.mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp hB
  let K : Submodule (ZMod 2) (Fin m → ZMod 2) := LinearMap.ker φ
  have hK_eq : K = LinearMap.ker B.toLin' :=
    ker_toBilin'_eq_ker_toLin' (mem_altBinSubmodule_iff.mp hB).1
  let Q := (Fin m → ZMod 2) ⧸ K
  let ψ : LinearMap.BilinForm (ZMod 2) Q := quotientAltBilinForm φ halt
  have hψ_mk : ∀ x y : Fin m → ZMod 2, ψ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      φ x y := fun _ _ ↦ rfl
  have hψ_alt : ψ.IsAlt := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
    exact halt x
  have hψ_nd : ψ.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hψ_alt.isRefl).mpr fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
    rw [Submodule.Quotient.mk_eq_zero]
    exact LinearMap.ext fun y ↦ by simpa [hψ_mk] using hq (Submodule.Quotient.mk y)
  obtain ⟨r, bQ, hbQ⟩ := hψ_alt.exists_basis_toMatrix_eq_J hψ_nd
  have hfinrank_Q : Module.finrank (ZMod 2) Q = 2 * r := by
    rw [Module.finrank_eq_card_basis bQ, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hrank_eq : 2 * r = B.rank := by
    have hrange := LinearMap.finrank_range_add_finrank_ker B.toLin'
    have hquot := Submodule.finrank_quotient_add_finrank K
    change Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) (Fin m → ZMod 2) at hquot
    rw [hfinrank_Q, hK_eq] at hquot
    change 2 * r = Module.finrank (ZMod 2) (LinearMap.range B.toLin')
    omega
  let bQ' : Module.Basis (Fin (2 * r)) (ZMod 2) Q := bQ.reindex (Matrix.finSumEquivTwoMul r)
  have hbQ' : LinearMap.BilinForm.toMatrix bQ' ψ = Matrix.blockHyperbolic (ZMod 2) r := by
    rw [toMatrix_reindex_eq, hbQ,
      Matrix.reindex_J_eq_blockHyperbolic CharTwo.two_eq_zero r]
  let u : Fin (2 * r) → (Fin m → ZMod 2) :=
    fun i ↦ Classical.choose (Submodule.Quotient.mk_surjective K (bQ' i))
  have hu : ∀ i, Submodule.Quotient.mk (u i) = bQ' i :=
    fun i ↦ Classical.choose_spec (Submodule.Quotient.mk_surjective K (bQ' i))
  let s : ℕ := Module.finrank (ZMod 2) K
  have hsum_dim : 2 * r + s = m := by
    have hquot := Submodule.finrank_quotient_add_finrank K
    rw [Module.finrank_fin_fun, hfinrank_Q] at hquot
    exact hquot
  let bK : Module.Basis (Fin s) (ZMod 2) K := Module.finBasis (ZMod 2) K
  let eIdx : Fin (2 * r) ⊕ Fin s ≃ Fin m :=
    (finSumFinEquiv (m := 2 * r) (n := s)).trans (finCongr hsum_dim)
  let v : Fin m → (Fin m → ZMod 2) :=
    fun i ↦ match eIdx.symm i with
      | Sum.inl a => u a
      | Sum.inr c => (bK c : Fin m → ZMod 2)
  have hv_inl : ∀ a, v (eIdx (Sum.inl a)) = u a := fun _ ↦ by simp [v]
  have hv_inr : ∀ c, v (eIdx (Sum.inr c)) = (bK c : Fin m → ZMod 2) := fun _ ↦ by simp [v]
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hq0 : ∑ a : Fin (2 * r), f (eIdx (Sum.inl a)) • bQ' a = 0 := by
      have hmk := congrArg (Submodule.mkQ K) hf
      rw [map_sum, map_zero, ← Equiv.sum_comp eIdx, Fintype.sum_sum_type] at hmk
      have hinr_zero : ∑ c : Fin s, (Submodule.mkQ K) (f (eIdx (Sum.inr c)) • v (eIdx (Sum.inr c)))
          = 0 := Finset.sum_eq_zero fun c _ ↦ by
        rw [map_smul, hv_inr, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr (bK c).2,
          smul_zero]
      rw [hinr_zero, add_zero] at hmk
      simpa [map_smul, hv_inl, hu] using hmk
    have hfinl : ∀ a, f (eIdx (Sum.inl a)) = 0 :=
      Fintype.linearIndependent_iff.mp bQ'.linearIndependent _ hq0
    have hK0 : ∑ c : Fin s, f (eIdx (Sum.inr c)) • bK c = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      have hf' := hf
      rw [← Equiv.sum_comp eIdx, Fintype.sum_sum_type] at hf'
      have hinl_zero : ∑ a : Fin (2 * r), f (eIdx (Sum.inl a)) • v (eIdx (Sum.inl a)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [hfinl a]
      rw [hinl_zero, zero_add] at hf'
      simpa [hv_inr] using hf'
    have hfinr : ∀ c, f (eIdx (Sum.inr c)) = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent _ hK0
    intro i
    rcases hi : eIdx.symm i with a | c
    · rw [eIdx.symm_apply_eq.mp hi]; exact hfinl a
    · rw [eIdx.symm_apply_eq.mp hi]; exact hfinr c
  let b : Module.Basis (Fin m) (ZMod 2) (Fin m → ZMod 2) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_li
      (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  have he_inl : ∀ (i : Fin m) (hi : (i : ℕ) < 2 * r), eIdx.symm i = Sum.inl ⟨i.1, hi⟩ :=
    fun i hi ↦ eIdx.injective (by rw [Equiv.apply_symm_apply]; ext; simp [eIdx,
      finSumFinEquiv_apply_left])
  have he_inr : ∀ (i : Fin m) (hi : ¬ (i : ℕ) < 2 * r),
      eIdx.symm i = Sum.inr ⟨i.1 - 2 * r, by omega⟩ :=
    fun i hi ↦ eIdx.injective (by rw [Equiv.apply_symm_apply]; ext; simp [eIdx,
      finSumFinEquiv_apply_right]; omega)
  have hgram : LinearMap.BilinForm.toMatrix b φ = canonAltMatrix m r := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, canonAltMatrix, Matrix.of_apply]
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank']
    by_cases hi : (i : ℕ) < 2 * r
    · by_cases hj : (j : ℕ) < 2 * r
      · have hvi : v i = u ⟨i.1, hi⟩ := by simp [v, he_inl i hi]
        have hvj : v j = u ⟨j.1, hj⟩ := by simp [v, he_inl j hj]
        rw [hvi, hvj, ← hψ_mk, hu, hu]
        have hmat := congrFun (congrFun hbQ' ⟨i.1, hi⟩) ⟨j.1, hj⟩
        rw [LinearMap.BilinForm.toMatrix_apply, Matrix.blockHyperbolic_apply] at hmat
        rw [hmat]
        have hne : (⟨i.1, hi⟩ : Fin (2 * r)) ≠ ⟨j.1, hj⟩ ↔ i ≠ j := by simp [Fin.ext_iff]
        simp [hi, hj, hne]
      · have hvj_mem : v j ∈ K := by simp only [v, he_inr j hj]; exact (bK _).2
        rw [halt.isRefl (v j) (v i) (by simp [show φ (v j) = 0 from hvj_mem])]
        simp [hj]
    · have hvi_mem : v i ∈ K := by simp only [v, he_inr i hi]; exact (bK _).2
      simp [show φ (v i) = 0 from hvi_mem, hi]
  exact ⟨r, hrank_eq, isCongruent_of_toMatrix_toBilin' b hgram⟩

/-- Every alternating matrix over `ZMod 2` has even rank. -/
theorem even_rank_of_mem_altBinSubmodule {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : B ∈ altBinSubmodule m) : Even B.rank := by
  obtain ⟨r, hr, -⟩ := exists_canonAltMatrix_isCongruent hB
  exact ⟨r, by omega⟩

/-- Two alternating `m × m` matrices over `ZMod 2` are congruent if and only if they have the same
rank. -/
theorem isCongruent_iff_rank_eq {m : ℕ} {B C : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : B ∈ altBinSubmodule m) (hC : C ∈ altBinSubmodule m) :
    IsCongruent B C ↔ B.rank = C.rank := by
  refine ⟨rank_eq_of_isCongruent, fun hrank ↦ ?_⟩
  obtain ⟨r₁, hr₁, hB₁⟩ := exists_canonAltMatrix_isCongruent hB
  obtain ⟨r₂, hr₂, hC₂⟩ := exists_canonAltMatrix_isCongruent hC
  have hr : r₁ = r₂ := by omega
  subst hr
  exact hB₁.trans hC₂.symm

/-- Two `1`-dimensional (or trivial) subspaces of `altBinSubmodule m` generated by matrices
`B, C ∈ altBinSubmodule m` are congruent under `congruenceLinearEquiv` if and only if `B` and `C`
have the same rank. -/
theorem exists_map_span_congruenceLinearEquiv_iff {m : ℕ} {B C : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : B ∈ altBinSubmodule m) (hC : C ∈ altBinSubmodule m) :
    (∃ A : GL (Fin m) (ZMod 2),
      (Submodule.span (ZMod 2) {C}).map (congruenceLinearEquiv A).toLinearMap =
        Submodule.span (ZMod 2) {B}) ↔ B.rank = C.rank := by
  have hmem_span : ∀ X Y : Matrix (Fin m) (Fin m) (ZMod 2),
      X ∈ Submodule.span (ZMod 2) {Y} → X = 0 ∨ X = Y := by
    intro X Y hX
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX
    fin_cases c
    · left; exact zero_smul (ZMod 2) Y
    · right; exact one_smul (ZMod 2) Y
  constructor
  · rintro ⟨A, hmap⟩
    by_cases hC0 : C = 0
    · subst hC0
      have hB_mem : B ∈ Submodule.span (ZMod 2) {(0 : Matrix (Fin m) (Fin m) (ZMod 2))} := by
        have hB' : B ∈ Submodule.span (ZMod 2) {B} := Submodule.subset_span (Set.mem_singleton B)
        rw [← hmap, Submodule.map_span, Set.image_singleton] at hB'
        simpa using hB'
      have hB0 : B = 0 := by simpa using hB_mem
      rw [hB0]
    · have hAC_mem : congruenceLinearEquiv A C ∈ Submodule.span (ZMod 2) {B} := by
        rw [← hmap]
        exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton C))
      have hAC_ne : congruenceLinearEquiv A C ≠ 0 := fun h0 ↦
        hC0 ((congruenceLinearEquiv A).injective (by simpa using h0))
      have hAC_eq : congruenceLinearEquiv A C = B :=
        (hmem_span _ _ hAC_mem).resolve_left hAC_ne
      exact (rank_eq_of_isCongruent ⟨A, hAC_eq⟩).symm
  · intro hrank
    obtain ⟨A, hA⟩ := (isCongruent_iff_rank_eq hC hB).mpr hrank.symm
    refine ⟨A, ?_⟩
    rw [Submodule.map_span, Set.image_singleton]
    simp [hA]

/-! ### 3. Symplectic Group `Sp(B)`, Transporters, and the Standard Alternating Matrix -/

/-- The symplectic group `Sp(B) ≤ GL (Fin m) (ZMod 2)` of an `m × m` binary matrix `B`, consisting
of all invertible matrices `A` satisfying `A * B * Aᵀ = B`. -/
def sympGroup {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2)) : Subgroup (GL (Fin m) (ZMod 2)) where
  carrier := {A : GL (Fin m) (ZMod 2) | A.val * B * A.valᵀ = B}
  one_mem' := by simp
  mul_mem' {A₁ A₂} h₁ h₂ := by
    change (A₁ * A₂).val * B * (A₁ * A₂).valᵀ = B
    calc (A₁ * A₂).val * B * (A₁ * A₂).valᵀ
        = A₁.val * (A₂.val * B * A₂.valᵀ) * A₁.valᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [h₂, h₁]
  inv_mem' {A} hA := by
    change A.inv * B * A.invᵀ = B
    have h := congrArg (congruenceLinearEquiv A).symm hA
    change (congruenceLinearEquiv A).symm (congruenceLinearEquiv A B) = _ at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h.symm

/-- Definitional carrier equation for `sympGroup`. -/
theorem sympGroup_def {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2)) :
    (sympGroup B : Set (GL (Fin m) (ZMod 2))) =
      {A : GL (Fin m) (ZMod 2) | A.val * B * A.valᵀ = B} :=
  rfl

@[simp, grind =]
theorem mem_sympGroup_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)}
    {A : GL (Fin m) (ZMod 2)} :
    A ∈ sympGroup B ↔ A.val * B * A.valᵀ = B :=
  Iff.rfl

/-- An invertible matrix `A` lies in `sympGroup B` if and only if right-multiplication by `A`
preserves the bilinear form `(x, y) ↦ x ⬝ᵥ (B *ᵥ y)` (equivalently `Aᵀ ∈ Sp(Bᵀ)`). -/
theorem mem_sympGroup_iff_preserves_bilin {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)}
    {A : GL (Fin m) (ZMod 2)} :
    A ∈ sympGroup B ↔
      ∀ x y : Fin m → ZMod 2, (x ᵥ* A.val) ⬝ᵥ (B *ᵥ (y ᵥ* A.val)) = x ⬝ᵥ (B *ᵥ y) := by
  have hrewrite : ∀ x y : Fin m → ZMod 2,
      (x ᵥ* A.val) ⬝ᵥ (B *ᵥ (y ᵥ* A.val)) = x ⬝ᵥ ((A.val * B * A.valᵀ) *ᵥ y) := fun x y ↦ by
    rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro hA x y
    rw [hrewrite, mem_sympGroup_iff.mp hA]
  · intro hpres
    rw [mem_sympGroup_iff]
    ext i j
    have hij := hpres (Pi.single i 1) (Pi.single j 1)
    rw [hrewrite] at hij
    simpa [Matrix.mulVec_single, single_dotProduct] using hij

private lemma inv_congruence_of_eq {m : ℕ} {B C : Matrix (Fin m) (Fin m) (ZMod 2)}
    (A : GL (Fin m) (ZMod 2)) (hA : A.val * B * A.valᵀ = C) :
    A.inv * C * A.invᵀ = B := by
  have h := congrArg (congruenceLinearEquiv A).symm hA
  change (congruenceLinearEquiv A).symm (congruenceLinearEquiv A B) =
    (congruenceLinearEquiv A).symm C at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- If `A * B * Aᵀ = C`, conjugation `M ↦ A * M * A⁻¹` restricts to a group isomorphism
`sympGroup B ≃* sympGroup C`. -/
def sympGroupMulEquivOfCongruent {m : ℕ} {B C : Matrix (Fin m) (Fin m) (ZMod 2)}
    (A : GL (Fin m) (ZMod 2)) (hA : A.val * B * A.valᵀ = C) :
    sympGroup B ≃* sympGroup C where
  toFun M :=
    ⟨A * M.1 * A⁻¹, by
      rw [mem_sympGroup_iff]
      calc
        (A * M.1 * A⁻¹).val * C * (A * M.1 * A⁻¹).valᵀ
            = A.val * (M.1.val * (A.inv * C * A.invᵀ) * M.1.valᵀ) * A.valᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = C := by rw [inv_congruence_of_eq A hA, M.2, hA]⟩
  invFun N :=
    ⟨A⁻¹ * N.1 * A, by
      rw [mem_sympGroup_iff]
      calc
        (A⁻¹ * N.1 * A).val * B * (A⁻¹ * N.1 * A).valᵀ
            = A.inv * (N.1.val * (A.val * B * A.valᵀ) * N.1.valᵀ) * A.invᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = B := by rw [hA, N.2, inv_congruence_of_eq A hA]⟩
  left_inv M := Subtype.ext (by group)
  right_inv N := Subtype.ext (by group)
  map_mul' M₁ M₂ := Subtype.ext (by simp [mul_assoc])

@[simp, grind =]
theorem sympGroupMulEquivOfCongruent_apply {m : ℕ} {B C : Matrix (Fin m) (Fin m) (ZMod 2)}
    (A : GL (Fin m) (ZMod 2)) (hA : A.val * B * A.valᵀ = C) (M : sympGroup B) :
    ((sympGroupMulEquivOfCongruent A hA M : sympGroup C) : GL (Fin m) (ZMod 2)) =
      A * M.1 * A⁻¹ :=
  rfl

@[simp, grind =]
theorem sympGroupMulEquivOfCongruent_symm_apply {m : ℕ} {B C : Matrix (Fin m) (Fin m) (ZMod 2)}
    (A : GL (Fin m) (ZMod 2)) (hA : A.val * B * A.valᵀ = C) (N : sympGroup C) :
    (((sympGroupMulEquivOfCongruent A hA).symm N : sympGroup B) : GL (Fin m) (ZMod 2)) =
      A⁻¹ * N.1 * A :=
  rfl

/-- Any two symplectic `m × m` matrices over `ZMod 2` have isomorphic symplectic groups. -/
theorem nonempty_sympGroup_mulEquiv_of_isSymplecticBin {m : ℕ}
    {B C : Matrix (Fin m) (Fin m) (ZMod 2)} (hB : IsSymplecticBin B) (hC : IsSymplecticBin C) :
    Nonempty (sympGroup B ≃* sympGroup C) := by
  obtain ⟨A, hA⟩ := isCongruent_of_isSymplecticBin hB hC
  exact ⟨sympGroupMulEquivOfCongruent A hA⟩

/-- The congruence transporter set `Sp(B₁, B₂) = {A ∈ GL (Fin m) (ZMod 2) | A * B₂ * Aᵀ = B₁}`. -/
def sympIsoSet {m : ℕ} (B₁ B₂ : Matrix (Fin m) (Fin m) (ZMod 2)) : Set (GL (Fin m) (ZMod 2)) :=
  {A : GL (Fin m) (ZMod 2) | A.val * B₂ * A.valᵀ = B₁}

/-- Definitional unfolding of `sympIsoSet`. -/
theorem sympIsoSet_def {m : ℕ} (B₁ B₂ : Matrix (Fin m) (Fin m) (ZMod 2)) :
    sympIsoSet B₁ B₂ = {A : GL (Fin m) (ZMod 2) | A.val * B₂ * A.valᵀ = B₁} :=
  rfl

@[simp, grind =]
theorem mem_sympIsoSet_iff {m : ℕ} {B₁ B₂ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {A : GL (Fin m) (ZMod 2)} :
    A ∈ sympIsoSet B₁ B₂ ↔ A.val * B₂ * A.valᵀ = B₁ :=
  Iff.rfl

/-- The standard anti-diagonal `(2 * k) × (2 * k)` alternating matrix over `ZMod 2`, with entry
`1` precisely when `i + j + 1 = 2 * k`. -/
def stdAltMatrix (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = 2 * k then 1 else 0

/-- Definitional formula for `stdAltMatrix`. -/
theorem stdAltMatrix_def (k : ℕ) :
    stdAltMatrix k = Matrix.of fun i j : Fin (2 * k) ↦ if i.1 + j.1 + 1 = 2 * k then 1 else 0 :=
  rfl

@[simp, grind =]
theorem stdAltMatrix_apply (k : ℕ) (i j : Fin (2 * k)) :
    stdAltMatrix k i j = if i.1 + j.1 + 1 = 2 * k then 1 else 0 :=
  rfl

/-- `stdAltMatrix k` is an involution (`stdAltMatrix k * stdAltMatrix k = 1`). -/
theorem stdAltMatrix_mul_self (k : ℕ) : stdAltMatrix k * stdAltMatrix k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let rev : Fin (2 * k) := ⟨2 * k - 1 - i.1, by omega⟩
  rw [Finset.sum_eq_single rev]
  · have hi : i.1 + rev.1 + 1 = 2 * k := by dsimp [rev]; omega
    have hj : rev.1 + j.1 + 1 = 2 * k ↔ i = j := by rw [Fin.ext_iff]; dsimp [rev]; omega
    simp [stdAltMatrix_apply, hi, hj]
  · intro l _ hl
    have hne : i.1 + l.1 + 1 ≠ 2 * k := fun h ↦ hl (by ext; dsimp [rev]; omega)
    simp [stdAltMatrix_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For every `k : ℕ`, the anti-diagonal matrix `stdAltMatrix k` is symplectic over `ZMod 2`. -/
theorem isSymplecticBin_stdAltMatrix (k : ℕ) : IsSymplecticBin (stdAltMatrix k) := by
  refine ⟨mem_altBinSubmodule_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · ext i j
    simp [stdAltMatrix_apply, add_comm]
  · intro i
    have hne : i.1 + i.1 + 1 ≠ 2 * k := by omega
    simp [stdAltMatrix_apply, hne]
  · exact rank_eq_iff_isUnit.mpr
      ⟨⟨stdAltMatrix k, stdAltMatrix k, stdAltMatrix_mul_self k, stdAltMatrix_mul_self k⟩, rfl⟩

end Papers.arxiv_2404_09315
