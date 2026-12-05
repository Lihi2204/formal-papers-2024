module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A theoretical analysis of mass scaling techniques", arXiv:2410.23816 (v2),
   https://arxiv.org/abs/2410.23816. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Core Definitions and Generalized Eigenvalue API

Core matrix-pair definitions, Loewner order predicates, generalized eigenpairs (standard and
cross-product forms), reduced symmetric matrices `B⁻¹/² A B⁻¹/²`, ascending generalized
eigenvalues, Courant–Fischer variational characterizations, eigenfrequencies, critical time steps,
and spectral condition numbers for the formalization of Voet, Sande, and Buffa,
*A theoretical analysis of mass scaling techniques* (`arXiv:2410.23816v2`).

## Main declarations

* `spsdMatrices`, `spdMatrices`, `loewnerGE`, `loewnerGT`: SPSD/SPD matrix sets and Loewner order.
* `IsGenEigenpair`, `IsCrossGenEigenpair`, `IsRegularPencil`: standard and cross-product
  generalized eigenpairs and regular matrix pencils.
* `reducedMatrix`, `genRayleighQuotient`, `genEigenvalues`, `genSpectrum`: canonical ascending
  generalized eigenvalues and generalized Rayleigh quotients for `(A, B)` with `A` symmetric and
  `B` symmetric positive definite.
* `genEigenvalues_eq_minMaxFunctional`, `genEigenvalues_eq_maxMinFunctional`,
  `genEigenvalues_congruence`, `genEigenvalues_swap`, `genSpectrum_kronecker_one_left`:
  variational, congruence-invariance, reciprocal, and Kronecker-product spectral identities.
* `eigenfreq`, `criticalTimeStep`, `condNum`, `genCondNum`: eigenfrequencies, central-difference
  critical time step, and spectral condition numbers.

## Source correspondence

Corresponds to Section 2.1.1 (Loewner partial order, `def: 1_SPSD_SPD_matrices`, Equation
`eq: ordering`), Equation `eq: CFL_central_difference`, and the spectral condition number
definitions in Section 2.2.1 of `arXiv:2410.23816v2` (`main.tex`).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder Kronecker

namespace Papers.arxiv_2410_23816

/-! ### Loewner Order and SPSD / SPD Matrix Sets -/

section Loewner

variable {ι : Type*}

/-- The set `𝒮_n` of real symmetric positive semidefinite matrices (`def: 1_SPSD_SPD_matrices`). -/
def spsdMatrices (ι : Type*) : Set (Matrix ι ι ℝ) :=
  {B | B.PosSemidef}

/-- The set `𝒮_n⁺` of real symmetric positive definite matrices (`def: 1_SPSD_SPD_matrices`). -/
def spdMatrices (ι : Type*) : Set (Matrix ι ι ℝ) :=
  {B | B.PosDef}

/-- The Loewner partial order `A ⪰ B` on real matrices: `A - B` is positive semidefinite. -/
def loewnerGE (A B : Matrix ι ι ℝ) : Prop :=
  (A - B).PosSemidef

/-- The strict Loewner order `A ≻ B` on real matrices: `A - B` is positive definite. -/
def loewnerGT (A B : Matrix ι ι ℝ) : Prop :=
  (A - B).PosDef

@[simp]
theorem mem_spsdMatrices_iff {B : Matrix ι ι ℝ} :
    B ∈ spsdMatrices ι ↔ B.PosSemidef := by
  rfl

@[simp]
theorem mem_spdMatrices_iff {B : Matrix ι ι ℝ} :
    B ∈ spdMatrices ι ↔ B.PosDef := by
  rfl

@[simp]
theorem loewnerGE_iff {A B : Matrix ι ι ℝ} :
    loewnerGE A B ↔ (A - B).PosSemidef := by
  rfl

@[simp]
theorem loewnerGT_iff {A B : Matrix ι ι ℝ} :
    loewnerGT A B ↔ (A - B).PosDef := by
  rfl

/-- Agreement between `loewnerGE` and Mathlib's `Matrix.instPartialOrder` (`B ≤ A`). -/
theorem loewnerGE_iff_le {A B : Matrix ι ι ℝ} : loewnerGE A B ↔ B ≤ A := by
  rw [loewnerGE_iff, Matrix.le_iff]

end Loewner

/-! ### Generalized Eigenpairs and Regular Pencils -/

section Eigenpairs

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Standard-form generalized eigenpair `(μ, u)` of a matrix pair `(A, B)`:
`u ≠ 0` and `A u = μ B u`. -/
def IsGenEigenpair (A B : Matrix ι ι R) (μ : R) (u : ι → R) : Prop :=
  u ≠ 0 ∧ A *ᵥ u = μ • (B *ᵥ u)

/-- Cross-product-form generalized eigenpair `((α, β), u)` of a matrix pair `(A, B)`:
`(α, β) ≠ (0, 0)`, `u ≠ 0`, and `β A u = α B u`. -/
def IsCrossGenEigenpair (A B : Matrix ι ι R) (α β : R) (u : ι → R) : Prop :=
  (α ≠ 0 ∨ β ≠ 0) ∧ u ≠ 0 ∧ β • (A *ᵥ u) = α • (B *ᵥ u)

/-- A matrix pair `(A, B)` is regular if `det (β A - α B)` is not identically zero. -/
def IsRegularPencil [DecidableEq ι] (A B : Matrix ι ι R) : Prop :=
  ∃ α β : R, (β • A - α • B).det ≠ 0

@[simp]
theorem isGenEigenpair_iff (A B : Matrix ι ι R) (μ : R) (u : ι → R) :
    IsGenEigenpair A B μ u ↔ u ≠ 0 ∧ A *ᵥ u = μ • (B *ᵥ u) := by
  rfl

@[simp]
theorem isCrossGenEigenpair_iff (A B : Matrix ι ι R) (α β : R) (u : ι → R) :
    IsCrossGenEigenpair A B α β u ↔ (α ≠ 0 ∨ β ≠ 0) ∧ u ≠ 0 ∧ β • (A *ᵥ u) = α • (B *ᵥ u) := by
  rfl

@[simp]
theorem isRegularPencil_iff [DecidableEq ι] (A B : Matrix ι ι R) :
    IsRegularPencil A B ↔ ∃ α β : R, (β • A - α • B).det ≠ 0 := by
  rfl

/-- Any pair `(A, B)` with `B` positive definite is a regular matrix pencil. -/
theorem isRegularPencil_of_posDef_right [DecidableEq ι] (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ}
    (hB : B.PosDef) : IsRegularPencil A B := by
  refine ⟨-1, 0, ?_⟩
  simp only [zero_smul, neg_smul, one_smul, zero_sub, neg_neg]
  exact ne_of_gt hB.det_pos

/-- Real generalized spectrum `Λ(A, B)` in standard form. -/
def genSpectrum (A B : Matrix ι ι ℝ) : Set ℝ :=
  {μ | ∃ u, IsGenEigenpair A B μ u}

@[simp]
theorem mem_genSpectrum_iff {A B : Matrix ι ι ℝ} {μ : ℝ} :
    μ ∈ genSpectrum A B ↔ ∃ u, IsGenEigenpair A B μ u := by
  rfl

end Eigenpairs

/-! ### Square Roots of SPD Matrices and the Reduced Symmetric Matrix -/

section Rayleigh

variable {ι : Type*} [Fintype ι]

/-- Generalized Rayleigh quotient `(xᵀ A x) / (xᵀ B x)`. -/
def genRayleighQuotient (A B : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x)

theorem genRayleighQuotient_def (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    genRayleighQuotient A B x = (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x) := by
  rfl

@[simp]
theorem genRayleighQuotient_one_right [DecidableEq ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    genRayleighQuotient A 1 x = rayleighQuotient A x := by
  simp [genRayleighQuotient_def, rayleighQuotient_def]

theorem genRayleighQuotient_smul (A B : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (x : ι → ℝ) :
    genRayleighQuotient A B (c • x) = genRayleighQuotient A B x := by
  simp only [genRayleighQuotient_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  calc (c * (c * (x ⬝ᵥ A *ᵥ x))) / (c * (c * (x ⬝ᵥ B *ᵥ x)))
      = ((c * c) * (x ⬝ᵥ A *ᵥ x)) / ((c * c) * (x ⬝ᵥ B *ᵥ x)) := by ring
    _ = (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x) := mul_div_mul_left _ _ hc2

theorem genRayleighQuotient_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosDef)
    (x : ι → ℝ) : 0 ≤ genRayleighQuotient A B x := by
  rw [genRayleighQuotient_def]
  exact div_nonneg (by simpa using hA.dotProduct_mulVec_nonneg x)
    (by simpa using hB.posSemidef.dotProduct_mulVec_nonneg x)

theorem genRayleighQuotient_pos {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < genRayleighQuotient A B x := by
  rw [genRayleighQuotient_def]
  exact div_pos (by simpa using hA.dotProduct_mulVec_pos hx)
    (by simpa using hB.dotProduct_mulVec_pos hx)

end Rayleigh

section ReducedMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetric reduced matrix `B⁻¹/² A B⁻¹/²` associated with a symmetric-definite pair
`(A, B)`. -/
def reducedMatrix (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt B⁻¹ * A * CFC.sqrt B⁻¹

theorem reducedMatrix_def (A B : Matrix ι ι ℝ) :
    reducedMatrix A B = CFC.sqrt B⁻¹ * A * CFC.sqrt B⁻¹ := by
  rfl

/-- The square root of `B⁻¹` is symmetric for any real matrix `B`. -/
theorem sqrt_inv_transpose (B : Matrix ι ι ℝ) : (CFC.sqrt B⁻¹)ᵀ = CFC.sqrt B⁻¹ := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B⁻¹)).isHermitian.eq
  simpa using h

/-- For an SPD matrix `B`, its square root `CFC.sqrt B` is invertible. -/
theorem isUnit_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef) : IsUnit (CFC.sqrt B) := by
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hdet : (CFC.sqrt B).det * (CFC.sqrt B).det = B.det := by
    rw [← Matrix.det_mul, hsq]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  rw [h0, zero_mul] at hdet
  exact ne_of_gt hB.det_pos hdet.symm

/-- For an SPD matrix `B`, `CFC.sqrt B⁻¹` is invertible. -/
theorem isUnit_sqrt_inv {B : Matrix ι ι ℝ} (hB : B.PosDef) : IsUnit (CFC.sqrt B⁻¹) := by
  rw [← hB.posSemidef.inv_sqrt]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt hB)).ringInverse

/-- For an SPD matrix `B`, `CFC.sqrt B * CFC.sqrt B⁻¹ = 1`. -/
theorem sqrt_mul_sqrt_inv {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    CFC.sqrt B * CFC.sqrt B⁻¹ = 1 := by
  rw [← hB.posSemidef.inv_sqrt]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt hB))

/-- For an SPD matrix `B`, `CFC.sqrt B⁻¹ * CFC.sqrt B = 1`. -/
theorem sqrt_inv_mul_sqrt {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    CFC.sqrt B⁻¹ * CFC.sqrt B = 1 := by
  rw [← hB.posSemidef.inv_sqrt]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt hB))

/-- For an SPD matrix `B`, `CFC.sqrt B⁻¹` is positive definite. -/
theorem sqrt_inv_posDef {B : Matrix ι ι ℝ} (hB : B.PosDef) : (CFC.sqrt B⁻¹).PosDef := by
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
  refine ⟨Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B⁻¹), ?_⟩
  intro x y hxy
  have := congrArg (CFC.sqrt B *ᵥ ·) hxy
  simpa [Matrix.mulVec_mulVec, sqrt_mul_sqrt_inv hB] using this

/-- The reduced matrix `B⁻¹/² A B⁻¹/²` is Hermitian whenever `A` is Hermitian. -/
theorem reducedMatrix_isHermitian {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (reducedMatrix A B).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt B⁻¹ hA

/-- The reduced matrix `B⁻¹/² A B⁻¹/²` is positive semidefinite when `A` is positive semidefinite.
-/
theorem reducedMatrix_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (reducedMatrix A B).PosSemidef := by
  rw [reducedMatrix_def]
  have h := hA.conjTranspose_mul_mul_same (CFC.sqrt B⁻¹)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sqrt_inv_transpose B] using h

/-- The reduced matrix `B⁻¹/² A B⁻¹/²` is positive definite when `A` and `B` are positive definite.
-/
theorem reducedMatrix_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (reducedMatrix A B).PosDef := by
  rw [reducedMatrix_def]
  have h := hA.conjTranspose_mul_mul_same (sqrt_inv_posDef hB).mulVec_injective
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sqrt_inv_transpose B] using h

@[simp]
theorem reducedMatrix_one_right (A : Matrix ι ι ℝ) : reducedMatrix A 1 = A := by
  simp [reducedMatrix_def, CFC.sqrt_one]

theorem reducedMatrix_self {B : Matrix ι ι ℝ} (hB : B.PosDef) : reducedMatrix B B = 1 := by
  rw [reducedMatrix_def]
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hmid : CFC.sqrt B⁻¹ * B * CFC.sqrt B⁻¹ =
      (CFC.sqrt B⁻¹ * CFC.sqrt B) * (CFC.sqrt B * CFC.sqrt B⁻¹) := by
    calc CFC.sqrt B⁻¹ * B * CFC.sqrt B⁻¹
        = CFC.sqrt B⁻¹ * (CFC.sqrt B * CFC.sqrt B) * CFC.sqrt B⁻¹ := by
            congr 2; exact hsq.symm
      _ = (CFC.sqrt B⁻¹ * CFC.sqrt B) * (CFC.sqrt B * CFC.sqrt B⁻¹) := by
            simp only [Matrix.mul_assoc]
  rw [hmid, sqrt_inv_mul_sqrt hB, sqrt_mul_sqrt_inv hB, Matrix.mul_one]

/-- The linear equivalence `x ↦ B¹/² x` on `ι → ℝ` for an SPD matrix `B`. -/
def sqrtLinearEquiv {B : Matrix ι ι ℝ} (hB : B.PosDef) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (CFC.sqrt B)) (Matrix.mulVecLin (CFC.sqrt B⁻¹))
    (by
      apply LinearMap.ext; intro x
      change CFC.sqrt B *ᵥ (CFC.sqrt B⁻¹ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, sqrt_mul_sqrt_inv hB, one_mulVec])
    (by
      apply LinearMap.ext; intro x
      change CFC.sqrt B⁻¹ *ᵥ (CFC.sqrt B *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, sqrt_inv_mul_sqrt hB, one_mulVec])

@[simp]
theorem sqrtLinearEquiv_apply {B : Matrix ι ι ℝ} (hB : B.PosDef) (x : ι → ℝ) :
    sqrtLinearEquiv hB x = CFC.sqrt B *ᵥ x := by
  rfl

@[simp]
theorem sqrtLinearEquiv_symm_apply {B : Matrix ι ι ℝ} (hB : B.PosDef) (y : ι → ℝ) :
    (sqrtLinearEquiv hB).symm y = CFC.sqrt B⁻¹ *ᵥ y := by
  rfl

/-- Change of variables `y = B¹/² x` transforms the generalized Rayleigh quotient of `(A, B)` into
the standard Rayleigh quotient of `reducedMatrix A B`. -/
theorem genRayleighQuotient_eq_rayleighQuotient_reducedMatrix (A : Matrix ι ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (x : ι → ℝ) :
    genRayleighQuotient A B x = rayleighQuotient (reducedMatrix A B) (CFC.sqrt B *ᵥ x) := by
  rw [genRayleighQuotient_def, rayleighQuotient_def, reducedMatrix_def]
  have hsymB : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa using (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hnum : (CFC.sqrt B *ᵥ x) ⬝ᵥ (CFC.sqrt B⁻¹ * A * CFC.sqrt B⁻¹) *ᵥ (CFC.sqrt B *ᵥ x) =
      x ⬝ᵥ A *ᵥ x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      sqrt_inv_mul_sqrt hB, Matrix.mul_one, ← Matrix.vecMul_transpose, hsymB,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      sqrt_mul_sqrt_inv hB, Matrix.one_mul]
  have hden : (CFC.sqrt B *ᵥ x) ⬝ᵥ (CFC.sqrt B *ᵥ x) = x ⬝ᵥ B *ᵥ x := by
    calc (CFC.sqrt B *ᵥ x) ⬝ᵥ (CFC.sqrt B *ᵥ x)
        = (x ᵥ* (CFC.sqrt B)ᵀ) ⬝ᵥ (CFC.sqrt B *ᵥ x) := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ ((CFC.sqrt B)ᵀ *ᵥ (CFC.sqrt B *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = x ⬝ᵥ B *ᵥ x := by
          rw [hsymB, Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  rw [hnum, hden]

/-- Generalized eigenpairs of `(A, B)` correspond bijectively to standard eigenpairs of
`reducedMatrix A B` via `v = B¹/² u`. -/
theorem isGenEigenpair_iff_reducedMatrix {A B : Matrix ι ι ℝ} (hB : B.PosDef) (μ : ℝ)
    (u : ι → ℝ) :
    IsGenEigenpair A B μ u ↔
      IsGenEigenpair (reducedMatrix A B) 1 μ (CFC.sqrt B *ᵥ u) := by
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  constructor
  · rintro ⟨hu, heq⟩
    refine ⟨?_, ?_⟩
    · intro h0
      apply hu
      have := congrArg (CFC.sqrt B⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, sqrt_inv_mul_sqrt hB] using this
    · rw [reducedMatrix_def, one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        sqrt_inv_mul_sqrt hB, Matrix.mul_one, ← Matrix.mulVec_mulVec, heq,
        Matrix.mulVec_smul]
      congr 1
      calc CFC.sqrt B⁻¹ *ᵥ B *ᵥ u
          = CFC.sqrt B⁻¹ *ᵥ (CFC.sqrt B * CFC.sqrt B) *ᵥ u := by rw [hsq]
        _ = (CFC.sqrt B⁻¹ * CFC.sqrt B * CFC.sqrt B) *ᵥ u := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = CFC.sqrt B *ᵥ u := by rw [sqrt_inv_mul_sqrt hB, Matrix.one_mul]
  · rintro ⟨hv, heq⟩
    refine ⟨?_, ?_⟩
    · intro h0
      exact hv (by simp [h0])
    · rw [reducedMatrix_def, one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        sqrt_inv_mul_sqrt hB, Matrix.mul_one, ← Matrix.mulVec_mulVec] at heq
      have h := congrArg (CFC.sqrt B *ᵥ ·) heq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sqrt_mul_sqrt_inv hB,
        Matrix.one_mul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hsq] at h
      exact h

end ReducedMatrix

/-! ### Ascending Generalized Eigenvalues and Variational API -/

section GenEigenvalues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ascending enumeration `λ₁(A, B) ≤ ⋯ ≤ λₙ(A, B)` of the generalized eigenvalues of a
symmetric-definite pair `(A, B)`, defined as the ascending eigenvalues of `B⁻¹/² A B⁻¹/²`. -/
def genEigenvalues {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (_hB : B.PosDef) :
    Fin (Fintype.card ι) → ℝ :=
  (reducedMatrix_isHermitian (B := B) hA).eigenvaluesInc

theorem genEigenvalues_def {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) :
    genEigenvalues hA hB k = (reducedMatrix_isHermitian (B := B) hA).eigenvaluesInc k := by
  rfl

/-- The generalized eigenvalues `genEigenvalues hA hB` are in ascending order (`eq: ordering`). -/
theorem genEigenvalues_mono {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef) :
    Monotone (genEigenvalues hA hB) :=
  (reducedMatrix_isHermitian (B := B) hA).eigenvaluesInc_mono

/-- Ascending generalized eigenvalues depend only on the matrices, not on the proofs. -/
theorem genEigenvalues_congr {A₁ A₂ B₁ B₂ : Matrix ι ι ℝ} (hAeq : A₁ = A₂) (hBeq : B₁ = B₂)
    (hA₁ : A₁.IsHermitian) (hB₁ : B₁.PosDef) (hA₂ : A₂.IsHermitian) (hB₂ : B₂.PosDef) :
    genEigenvalues hA₁ hB₁ = genEigenvalues hA₂ hB₂ := by
  subst hAeq; subst hBeq; rfl

/-- When `A ∈ 𝒮_n` and `B ∈ 𝒮_n⁺`, every generalized eigenvalue is nonnegative. -/
theorem genEigenvalues_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) : 0 ≤ genEigenvalues hA.isHermitian hB k :=
  (reducedMatrix_posSemidef (B := B) hA).eigenvaluesInc_nonneg k

/-- When `A, B ∈ 𝒮_n⁺`, every generalized eigenvalue is strictly positive. -/
theorem genEigenvalues_pos {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) : 0 < genEigenvalues hA.isHermitian hB k := by
  have hS : (reducedMatrix A B).PosDef := reducedMatrix_posDef hA hB
  rw [genEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def]
  have hmem : hS.isHermitian.eigenvalues₀ k.rev ∈ Set.range hS.isHermitian.eigenvalues := by
    have hroots := hS.isHermitian.roots_charpoly_eq_eigenvalues₀
    have hmem_roots : hS.isHermitian.eigenvalues₀ k.rev ∈ (reducedMatrix A B).charpoly.roots := by
      rw [hroots]
      exact Multiset.mem_map.mpr ⟨k.rev, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hS.isHermitian.roots_charpoly_eq_eigenvalues] at hmem_roots
    rcases Multiset.mem_map.mp hmem_roots with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  rcases hmem with ⟨i, hi⟩
  rw [← hi]
  exact hS.eigenvalues_pos i

/-- Generalized eigenvalues of `(A, I)` coincide with the ascending eigenvalues of `A`. -/
@[simp]
theorem genEigenvalues_one_right {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    genEigenvalues hA Matrix.PosDef.one k = hA.eigenvaluesInc k := by
  exact congrFun (Matrix.IsHermitian.eigenvaluesInc_congr (reducedMatrix_one_right A) _ hA) k

/-- Every generalized eigenvalue of `(B, B)` equals `1`. -/
@[simp]
theorem genEigenvalues_self {B : Matrix ι ι ℝ} (hB : B.PosDef) (k : Fin (Fintype.card ι)) :
    genEigenvalues hB.isHermitian hB k = 1 := by
  have h1 : (1 : Matrix ι ι ℝ).IsHermitian := Matrix.isHermitian_one
  have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr (reducedMatrix_self hB)
    (reducedMatrix_isHermitian (B := B) hB.isHermitian) h1) k
  rw [genEigenvalues_def, hcongr]
  have hdiag : (diagonal (fun _ : Fin (Fintype.card ι) ↦ (1 : ℝ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (isSelfAdjoint_iff.mpr rfl)
  have h1eq : (1 : Matrix ι ι ℝ) =
      (diagonal (fun _ : Fin (Fintype.card ι) ↦ (1 : ℝ))).reindex
        (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  have hr := Matrix.IsHermitian.eigenvaluesInc_reindex hdiag (Fintype.equivFin ι).symm k
  have hcongr2 := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr h1eq h1
    (hdiag.reindex (Fintype.equivFin ι).symm)) k
  rw [hcongr2, hr]
  exact Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) (k := Fintype.card ι)
    (d := fun _ ↦ (1 : ℝ)) monotone_const hdiag
    (Fin.cast (Fintype.card_congr (Fintype.equivFin ι).symm).symm k)

/-- Courant–Fischer min-max characterization of generalized eigenvalues. -/
theorem genEigenvalues_eq_minMaxFunctional {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.PosDef) (k : Fin (Fintype.card ι)) :
    genEigenvalues hA hB k = minMaxFunctional (genRayleighQuotient A B) (k.1 + 1) := by
  rw [genEigenvalues_def,
    Matrix.IsHermitian.eigenvaluesInc_eq_minMaxFunctional (reducedMatrix_isHermitian hA) k]
  have htop : (⊤ : Submodule ℝ (ι → ℝ)).map (sqrtLinearEquiv hB).toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr (sqrtLinearEquiv hB).surjective]
  have hmap := Matrix.minMaxSubspaceFunctional_map_linearEquiv
    (rayleighQuotient (reducedMatrix A B)) (sqrtLinearEquiv hB) ⊤ (k.1 + 1)
  rw [htop, Matrix.minMaxSubspaceFunctional_top, Matrix.minMaxSubspaceFunctional_top] at hmap
  rw [hmap]
  congr 1
  ext x
  exact (genRayleighQuotient_eq_rayleighQuotient_reducedMatrix A hB x).symm

/-- Courant–Fischer max-min characterization of generalized eigenvalues. -/
theorem genEigenvalues_eq_maxMinFunctional {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.PosDef) (k : Fin (Fintype.card ι)) :
    genEigenvalues hA hB k =
      maxMinFunctional (genRayleighQuotient A B) (Fintype.card ι - k.1) := by
  rw [genEigenvalues_def,
    Matrix.IsHermitian.eigenvaluesInc_eq_maxMinFunctional (reducedMatrix_isHermitian hA) k]
  have htop : (⊤ : Submodule ℝ (ι → ℝ)).map (sqrtLinearEquiv hB).toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr (sqrtLinearEquiv hB).surjective]
  have hmap := Matrix.maxMinSubspaceFunctional_map_linearEquiv
    (rayleighQuotient (reducedMatrix A B)) (sqrtLinearEquiv hB) ⊤ (Fintype.card ι - k.1)
  rw [htop, Matrix.maxMinSubspaceFunctional_top, Matrix.maxMinSubspaceFunctional_top] at hmap
  rw [hmap]
  congr 1
  ext x
  exact (genRayleighQuotient_eq_rayleighQuotient_reducedMatrix A hB x).symm

/-- Lower bound: the smallest generalized eigenvalue is a lower bound on the generalized Rayleigh
quotient. -/
theorem genEigenvalues_zero_le_genRayleighQuotient [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    genEigenvalues hA hB ⟨0, Fintype.card_pos⟩ ≤ genRayleighQuotient A B x := by
  rw [genEigenvalues_def, genRayleighQuotient_eq_rayleighQuotient_reducedMatrix A hB x]
  refine (reducedMatrix_isHermitian hA).eigenvaluesInc_zero_le_rayleighQuotient ?_
  intro h0
  exact hx ((sqrtLinearEquiv hB).injective (by simpa using h0))

/-- Upper bound: the largest generalized eigenvalue is an upper bound on the generalized Rayleigh
quotient. -/
theorem genRayleighQuotient_le_genEigenvalues_last [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    genRayleighQuotient A B x ≤
      genEigenvalues hA hB ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [genEigenvalues_def, genRayleighQuotient_eq_rayleighQuotient_reducedMatrix A hB x]
  refine (reducedMatrix_isHermitian hA).rayleighQuotient_le_eigenvaluesInc_last ?_
  intro h0
  exact hx ((sqrtLinearEquiv hB).injective (by simpa using h0))

omit [DecidableEq ι] in
/-- Boundedness below of the generalized Rayleigh quotient on any subspace. -/
theorem bddBelow_genRayleighQuotient {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (W : Submodule ℝ (ι → ℝ)) :
    BddBelow {r : ℝ | ∃ x ∈ W, x ≠ 0 ∧ genRayleighQuotient A B x = r} := by
  classical
  have h := (reducedMatrix_isHermitian (B := B) hA).bddBelow_rayleighQuotient
    (W.map (sqrtLinearEquiv hB).toLinearMap)
  refine h.mono ?_
  rintro r ⟨x, hxW, hx0, rfl⟩
  refine ⟨CFC.sqrt B *ᵥ x, ⟨x, hxW, rfl⟩, ?_,
    (genRayleighQuotient_eq_rayleighQuotient_reducedMatrix A hB x).symm⟩
  intro h0
  exact hx0 ((sqrtLinearEquiv hB).injective (by simpa using h0))

omit [DecidableEq ι] in
/-- Boundedness above of the generalized Rayleigh quotient on any subspace. -/
theorem bddAbove_genRayleighQuotient {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (W : Submodule ℝ (ι → ℝ)) :
    BddAbove {r : ℝ | ∃ x ∈ W, x ≠ 0 ∧ genRayleighQuotient A B x = r} := by
  classical
  have h := (reducedMatrix_isHermitian (B := B) hA).bddAbove_rayleighQuotient
    (W.map (sqrtLinearEquiv hB).toLinearMap)
  refine h.mono ?_
  rintro r ⟨x, hxW, hx0, rfl⟩
  refine ⟨CFC.sqrt B *ᵥ x, ⟨x, hxW, rfl⟩, ?_,
    (genRayleighQuotient_eq_rayleighQuotient_reducedMatrix A hB x).symm⟩
  intro h0
  exact hx0 ((sqrtLinearEquiv hB).injective (by simpa using h0))

/-- Every `genEigenvalues hA hB k` is achieved by a generalized eigenvector of `(A, B)`. -/
theorem exists_isGenEigenpair_genEigenvalues {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.PosDef) (k : Fin (Fintype.card ι)) :
    ∃ u : ι → ℝ, IsGenEigenpair A B (genEigenvalues hA hB k) u := by
  set S := reducedMatrix A B
  have hS : S.IsHermitian := reducedMatrix_isHermitian hA
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let v : ι → ℝ := (hT.eigenvectorBasis finrank_euclideanSpace k.rev).ofLp
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 k.rev
    have hv0 : hT.eigenvectorBasis finrank_euclideanSpace k.rev = 0 := by
      ext i; exact congrFun h0 i
    rw [hv0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hv_eig : S *ᵥ v = genEigenvalues hA hB k • v := by
    have h1 := hT.apply_eigenvectorBasis finrank_euclideanSpace k.rev
    have h2 : (S.toEuclideanLin (hT.eigenvectorBasis finrank_euclideanSpace k.rev)).ofLp =
        (genEigenvalues hA hB k • (hT.eigenvectorBasis finrank_euclideanSpace k.rev)).ofLp := by
      rw [h1]; rfl
    exact h2
  refine ⟨CFC.sqrt B⁻¹ *ᵥ v, ?_⟩
  rw [isGenEigenpair_iff_reducedMatrix hB]
  rw [Matrix.mulVec_mulVec, sqrt_mul_sqrt_inv hB, one_mulVec]
  exact ⟨hv_ne, by simpa [one_mulVec] using hv_eig⟩

/-- The real generalized spectrum `genSpectrum A B` equals the range of `genEigenvalues hA hB`. -/
theorem genSpectrum_eq_range_genEigenvalues {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.PosDef) :
    genSpectrum A B = Set.range (genEigenvalues hA hB) := by
  ext μ
  constructor
  · rintro ⟨u, hu⟩
    rw [isGenEigenpair_iff_reducedMatrix hB] at hu
    rcases hu with ⟨hv0, hveq⟩
    have hS : (reducedMatrix A B).IsHermitian := reducedMatrix_isHermitian hA
    have hmem : μ ∈ spectrum ℝ (reducedMatrix A B) := by
      rw [← Matrix.spectrum_toLpLin (p := 2) (𝕜 := ℝ)]
      have hhas : Module.End.HasEigenvalue (toEuclideanLin (reducedMatrix A B)) μ := by
        refine Module.End.hasEigenvalue_of_hasEigenvector
          (x := WithLp.toLp 2 (CFC.sqrt B *ᵥ u)) ⟨?_, ?_⟩
        · rw [Module.End.mem_eigenspace_iff]
          ext i
          simpa [toEuclideanLin, Matrix.toLpLin_apply, one_mulVec] using congrFun hveq i
        · intro h0
          apply hv0
          ext i
          exact congrFun (congrArg WithLp.ofLp h0) i
      exact (Module.End.hasEigenvalue_iff_mem_spectrum).mp hhas
    rw [hS.spectrum_real_eq_range_eigenvalues] at hmem
    rcases hmem with ⟨i, rfl⟩
    have hroots : hS.eigenvalues i ∈ (reducedMatrix A B).charpoly.roots := by
      rw [hS.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hS.roots_charpoly_eq_eigenvalues₀] at hroots
    rcases Multiset.mem_map.mp hroots with ⟨j, _, hj⟩
    exact ⟨j.rev, by simpa [genEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def] using hj⟩
  · rintro ⟨k, rfl⟩
    exact exists_isGenEigenpair_genEigenvalues hA hB k

/-- If `c ≤ genRayleighQuotient A B x` for all `x ≠ 0`, then `c ≤ λ₁(A, B)`. -/
theorem le_genEigenvalues_zero_of_forall_le [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) {c : ℝ}
    (h : ∀ x : ι → ℝ, x ≠ 0 → c ≤ genRayleighQuotient A B x) :
    c ≤ genEigenvalues hA hB ⟨0, Fintype.card_pos⟩ := by
  rcases exists_isGenEigenpair_genEigenvalues hA hB ⟨0, Fintype.card_pos⟩ with ⟨u, hu0, hueq⟩
  have hpos : 0 < u ⬝ᵥ B *ᵥ u := by simpa using hB.dotProduct_mulVec_pos hu0
  have hq : genRayleighQuotient A B u = genEigenvalues hA hB ⟨0, Fintype.card_pos⟩ := by
    rw [genRayleighQuotient_def, hueq, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (ne_of_gt hpos)]
  rw [← hq]
  exact h u hu0

/-- If `genRayleighQuotient A B x ≤ c` for all `x ≠ 0`, then `λₙ(A, B) ≤ c`. -/
theorem genEigenvalues_last_le_of_forall_le [Nonempty ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) {c : ℝ}
    (h : ∀ x : ι → ℝ, x ≠ 0 → genRayleighQuotient A B x ≤ c) :
    genEigenvalues hA hB ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ c := by
  set kmax : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rcases exists_isGenEigenpair_genEigenvalues hA hB kmax with ⟨u, hu0, hueq⟩
  have hpos : 0 < u ⬝ᵥ B *ᵥ u := by simpa using hB.dotProduct_mulVec_pos hu0
  have hq : genRayleighQuotient A B u = genEigenvalues hA hB kmax := by
    rw [genRayleighQuotient_def, hueq, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (ne_of_gt hpos)]
  rw [← hq]
  exact h u hu0

/-- Congruence invariance of generalized eigenvalues: for any invertible `U`, the pairs
`(Uᵀ A U, Uᵀ B U)` and `(A, B)` have identical ascending generalized eigenvalues. -/
theorem genEigenvalues_congruence {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (U : Matrix ι κ ℝ) (e : (κ → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (he : ∀ x, e x = U *ᵥ x)
    (hcard : Fintype.card κ = Fintype.card ι)
    (hUA : (Uᵀ * A * U).IsHermitian) (hUB : (Uᵀ * B * U).PosDef)
    (k : Fin (Fintype.card κ)) :
    genEigenvalues hUA hUB k = genEigenvalues hA hB (Fin.cast hcard k) := by
  rw [genEigenvalues_eq_minMaxFunctional, genEigenvalues_eq_minMaxFunctional]
  rw [← Matrix.minMaxSubspaceFunctional_top, ← Matrix.minMaxSubspaceFunctional_top]
  have htop : (⊤ : Submodule ℝ (κ → ℝ)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  have hkval : (Fin.cast hcard k).1 + 1 = k.1 + 1 := rfl
  rw [hkval, ← htop, Matrix.minMaxSubspaceFunctional_map_linearEquiv]
  congr 1
  ext x
  simp only [Function.comp_apply, he, genRayleighQuotient_def]
  have h1 : x ⬝ᵥ (Uᵀ * A * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have h2 : x ⬝ᵥ (Uᵀ * B * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ B *ᵥ (U *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [h1, h2]

/-- Square congruence invariance: for an invertible `U : Matrix ι ι ℝ`,
`genEigenvalues` of `(Uᵀ A U, Uᵀ B U)` equals `genEigenvalues` of `(A, B)`. -/
theorem genEigenvalues_congruence_self {A B U : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.PosDef) (hU : IsUnit U)
    (hUA : (Uᵀ * A * U).IsHermitian) (hUB : (Uᵀ * B * U).PosDef)
    (k : Fin (Fintype.card ι)) :
    genEigenvalues hUA hUB k = genEigenvalues hA hB k := by
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin U) (Matrix.mulVecLin U⁻¹)
      (by
        apply LinearMap.ext; intro x
        change U *ᵥ (U⁻¹ *ᵥ x) = x
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det _).mp hU), one_mulVec])
      (by
        apply LinearMap.ext; intro x
        change U⁻¹ *ᵥ (U *ᵥ x) = x
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det _).mp hU), one_mulVec])
  exact genEigenvalues_congruence hA hB U e (fun _ ↦ rfl) rfl hUA hUB k

/-- Reciprocal symmetry for SPD pairs: `λ_k(B, A) = (λ_{n+1-k}(A, B))⁻¹`. -/
theorem genEigenvalues_swap {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) :
    genEigenvalues hB.isHermitian hA k = (genEigenvalues hA.isHermitian hB k.rev)⁻¹ := by
  have hS : (reducedMatrix A B).PosDef := reducedMatrix_posDef hA hB
  set S := reducedMatrix A B
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let Q : Matrix ι (Fin (Fintype.card ι)) ℝ :=
    Matrix.of (fun i j ↦ (hT.eigenvectorBasis finrank_euclideanSpace j.rev).ofLp i)
  let U : Matrix ι (Fin (Fintype.card ι)) ℝ := CFC.sqrt B⁻¹ * Q
  have hQTQ : Qᵀ * Q = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have horth := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal
    have hinner : ⟪hT.eigenvectorBasis finrank_euclideanSpace a.rev,
        hT.eigenvectorBasis finrank_euclideanSpace b.rev⟫_ℝ = if a = b then 1 else 0 := by
      by_cases hab : a = b
      · subst hab; simp [horth.1]
      · have hrev : a.rev ≠ b.rev := fun h ↦ hab (Fin.rev_injective h)
        simp [hab, horth.2 hrev]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hinner
  have hSQ : S * Q = Q * diagonal (genEigenvalues hA.isHermitian hB) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace j.rev
    have hval := congrFun (congrArg WithLp.ofLp heig) i
    change (S *ᵥ (hT.eigenvectorBasis finrank_euclideanSpace j.rev).ofLp) i =
      hS.isHermitian.eigenvalues₀ j.rev *
        (hT.eigenvectorBasis finrank_euclideanSpace j.rev).ofLp i at hval
    rw [Matrix.mulVec, dotProduct] at hval
    rw [hval, genEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def, mul_comm]
  have hUTBU : Uᵀ * B * U = 1 := by
    have hsym : (CFC.sqrt B⁻¹)ᵀ = CFC.sqrt B⁻¹ := sqrt_inv_transpose B
    have h1 : Uᵀ * B * U = Qᵀ * reducedMatrix B B * Q := by
      simp [U, reducedMatrix_def, Matrix.transpose_mul, hsym, Matrix.mul_assoc]
    rw [h1, reducedMatrix_self hB, Matrix.mul_one, hQTQ]
  have hUTAU : Uᵀ * A * U = diagonal (genEigenvalues hA.isHermitian hB) := by
    have hsym : (CFC.sqrt B⁻¹)ᵀ = CFC.sqrt B⁻¹ := sqrt_inv_transpose B
    have h1 : Uᵀ * A * U = Qᵀ * (S * Q) := by
      simp [U, S, reducedMatrix_def, Matrix.transpose_mul, hsym, Matrix.mul_assoc]
    rw [h1, hSQ, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  let d : Fin (Fintype.card ι) → ℝ := fun j ↦ (genEigenvalues hA.isHermitian hB j.rev)⁻¹
  let sc : Fin (Fintype.card ι) → ℝ :=
    fun j ↦ (Real.sqrt (genEigenvalues hA.isHermitian hB j.rev))⁻¹
  let P : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ :=
    Matrix.of (fun i j ↦ if i = j.rev then sc j else 0)
  let W : Matrix ι (Fin (Fintype.card ι)) ℝ := U * P
  have hWTAW : Wᵀ * A * W = 1 := by
    have h1 : Wᵀ * A * W = Pᵀ * (Uᵀ * A * U) * P := by
      simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, hUTAU]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single b.rev]
    · rw [Finset.sum_eq_single b.rev]
      · by_cases hab : a = b
        · subst hab
          have hpos : 0 < genEigenvalues hA.isHermitian hB a.rev := genEigenvalues_pos hA hB a.rev
          simp only [↓reduceIte, sc]
          rw [mul_assoc, mul_comm (genEigenvalues hA.isHermitian hB a.rev), ← mul_assoc,
            ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
        · have hne : b.rev ≠ a.rev := fun h ↦ hab (Fin.rev_injective h.symm)
          simp [hab, hne]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hWTBW : Wᵀ * B * W = diagonal d := by
    have h1 : Wᵀ * B * W = Pᵀ * (Uᵀ * B * U) * P := by
      simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, hUTBU, Matrix.mul_one]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single b.rev]
    · by_cases hab : a = b
      · subst hab
        have hpos : 0 < genEigenvalues hA.isHermitian hB a.rev := genEigenvalues_pos hA hB a.rev
        simp only [↓reduceIte, sc, d]
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
      · have hne : b.rev ≠ a.rev := fun h ↦ hab (Fin.rev_injective h.symm)
        simp [hab, hne]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hW_inj : Function.Injective W.mulVec := by
    intro x y hxy
    have h0 : (x - y) ⬝ᵥ (Wᵀ * A * W) *ᵥ (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self,
        Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
    rw [hWTAW, one_mulVec] at h0
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)
  let eW : (Fin (Fintype.card ι) → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    LinearEquiv.ofBijective (Matrix.mulVecLin W)
      ⟨hW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp)).mp hW_inj⟩
  have hWTBWh : (Wᵀ * B * W).IsHermitian := by
    rw [hWTBW]; exact Matrix.isHermitian_diagonal_of_self_adjoint _ (isSelfAdjoint_iff.mpr rfl)
  have hWTAWp : (Wᵀ * A * W).PosDef := by
    rw [hWTAW]; exact Matrix.PosDef.one
  have hcong := genEigenvalues_congruence hB.isHermitian hA W eW (fun _ ↦ rfl)
    (Fintype.card_fin _) hWTBWh hWTAWp (Fin.cast (Fintype.card_fin _).symm k)
  have hcastk : Fin.cast (Fintype.card_fin _) (Fin.cast (Fintype.card_fin _).symm k) = k := by
    ext; rfl
  rw [hcastk] at hcong
  rw [← hcong]
  have hd_mono : Monotone d := by
    intro i j hij
    exact inv_anti₀ (genEigenvalues_pos hA hB j.rev)
      (genEigenvalues_mono hA.isHermitian hB (Fin.rev_le_rev.mpr hij))
  have hdiag : (diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (isSelfAdjoint_iff.mpr rfl)
  have hcongr2 := congrFun (genEigenvalues_congr hWTBW hWTAW hWTBWh hWTAWp hdiag Matrix.PosDef.one)
    (Fin.cast (Fintype.card_fin _).symm k)
  rw [hcongr2, genEigenvalues_one_right]
  have hval := Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) hd_mono hdiag
    (Fin.cast (Fintype.card_fin _).symm k)
  simpa [d] using hval

/-- When `B ∈ 𝒮_n⁺`, `λ₁(I, B) = (λₙ(B))⁻¹`. -/
theorem genEigenvalues_one_left_zero [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    genEigenvalues Matrix.isHermitian_one hB ⟨0, Fintype.card_pos⟩ =
      (hB.isHermitian.eigenvaluesInc
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ := by
  have h := genEigenvalues_swap hB Matrix.PosDef.one ⟨0, Fintype.card_pos⟩
  rw [genEigenvalues_one_right] at h
  convert h using 3
  ext
  simp [Fin.rev]

/-- When `B ∈ 𝒮_n⁺`, `λₙ(I, B) = (λ₁(B))⁻¹`. -/
theorem genEigenvalues_one_left_last [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    genEigenvalues Matrix.isHermitian_one hB
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      (hB.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹ := by
  have h := genEigenvalues_swap hB Matrix.PosDef.one
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [genEigenvalues_one_right] at h
  convert h using 3
  ext
  simp only [Fin.rev]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  omega

/-- If `Uᵀ A U = diagonal d` and `Uᵀ B U = 1` for an invertible `U`, then the generalized
eigenvalues of `(A, B)` are a permutation of `d` (matching `d` identically when `d` is monotone).
-/
theorem genEigenvalues_of_simultaneous_diag_mono {m : ℕ}
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (U : Matrix ι (Fin m) ℝ) (hcard : Fintype.card ι = m)
    {d : Fin m → ℝ} (hd : Monotone d)
    (hUAU : Uᵀ * A * U = diagonal d) (hUBU : Uᵀ * B * U = 1)
    (k : Fin (Fintype.card ι)) :
    genEigenvalues hA hB k = d (Fin.cast hcard k) := by
  have hU_inj : Function.Injective U.mulVec := by
    intro x y hxy
    have h0 : (x - y) ⬝ᵥ (Uᵀ * B * U) *ᵥ (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self,
        Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
    rw [hUBU, one_mulVec] at h0
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)
  let eU : (Fin m → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    LinearEquiv.ofBijective (Matrix.mulVecLin U)
      ⟨hU_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [hcard])).mp hU_inj⟩
  have hUAh : (Uᵀ * A * U).IsHermitian := by
    rw [hUAU]; exact Matrix.isHermitian_diagonal_of_self_adjoint _ (isSelfAdjoint_iff.mpr rfl)
  have hUBp : (Uᵀ * B * U).PosDef := by
    rw [hUBU]; exact Matrix.PosDef.one
  have hcard' : Fintype.card (Fin m) = Fintype.card ι := by rw [Fintype.card_fin, hcard]
  have hcong := genEigenvalues_congruence hA hB U eU (fun _ ↦ rfl) hcard' hUAh hUBp
    (Fin.cast hcard'.symm k)
  have hcast : Fin.cast hcard' (Fin.cast hcard'.symm k) = k := by ext; rfl
  rw [hcast] at hcong
  rw [← hcong]
  have hdiag : (diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (isSelfAdjoint_iff.mpr rfl)
  have hcongr2 := congrFun (genEigenvalues_congr hUAU hUBU hUAh hUBp hdiag Matrix.PosDef.one)
    (Fin.cast hcard'.symm k)
  rw [hcongr2, genEigenvalues_one_right]
  have hval := Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) hd hdiag
    (Fin.cast hcard'.symm k)
  simpa using hval

omit [DecidableEq ι] in
/-- Kronecker product with `I_d` on the left preserves the generalized spectrum
`Λ(I_d ⊗ A, I_d ⊗ B) = Λ(A, B)` when `d` is nonempty. -/
theorem genSpectrum_kronecker_one_left {δ : Type*} [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {A B : Matrix ι ι ℝ} :
    genSpectrum ((1 : Matrix δ δ ℝ) ⊗ₖ A) ((1 : Matrix δ δ ℝ) ⊗ₖ B) = genSpectrum A B := by
  ext μ
  constructor
  · rintro ⟨w, hw0, hweq⟩
    have hex : ∃ a : δ, (fun i : ι ↦ w (a, i)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw0
      ext ⟨a, i⟩
      exact congrFun (hall a) i
    rcases hex with ⟨a, ha0⟩
    refine ⟨fun i ↦ w (a, i), ha0, ?_⟩
    ext i
    have hi := congrFun hweq (a, i)
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hi
    rw [Finset.sum_eq_single a] at hi
    · rw [Finset.sum_eq_single a] at hi
      · simpa using hi
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨u, hu0, hueq⟩
    obtain ⟨a₀⟩ := ‹Nonempty δ›
    let w : δ × ι → ℝ := fun p ↦ if p.1 = a₀ then u p.2 else 0
    refine ⟨w, ?_, ?_⟩
    · intro hw0
      apply hu0
      ext i
      have := congrFun hw0 (a₀, i)
      simpa [w] using this
    · ext ⟨a, i⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Pi.smul_apply, smul_eq_mul, w]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · by_cases ha : a = a₀
          · subst ha
            simpa [Matrix.mulVec, dotProduct] using congrFun hueq i
          · simp [ha]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Minimum generalized eigenvalue of `(I_d ⊗ A, I_d ⊗ B)` equals that of `(A, B)`. -/
theorem genEigenvalues_kronecker_one_left_zero {δ : Type*} [Fintype δ] [DecidableEq δ]
    [Nonempty δ] [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (hKA : ((1 : Matrix δ δ ℝ) ⊗ₖ A).IsHermitian) (hKB : ((1 : Matrix δ δ ℝ) ⊗ₖ B).PosDef) :
    genEigenvalues hKA hKB ⟨0, Fintype.card_pos⟩ =
      genEigenvalues hA hB ⟨0, Fintype.card_pos⟩ := by
  have hspec := genSpectrum_kronecker_one_left (δ := δ) (A := A) (B := B)
  rw [genSpectrum_eq_range_genEigenvalues hKA hKB,
    genSpectrum_eq_range_genEigenvalues hA hB] at hspec
  apply le_antisymm
  · have hmem : genEigenvalues hA hB ⟨0, Fintype.card_pos⟩ ∈
        Set.range (genEigenvalues hKA hKB) := by
      rw [hspec]; exact ⟨⟨0, Fintype.card_pos⟩, rfl⟩
    rcases hmem with ⟨k, hk⟩
    rw [← hk]
    exact genEigenvalues_mono hKA hKB (Fin.zero_le k)
  · have hmem : genEigenvalues hKA hKB ⟨0, Fintype.card_pos⟩ ∈
        Set.range (genEigenvalues hA hB) := by
      rw [← hspec]; exact ⟨⟨0, Fintype.card_pos⟩, rfl⟩
    rcases hmem with ⟨k, hk⟩
    rw [← hk]
    exact genEigenvalues_mono hA hB (Fin.zero_le k)

/-- Maximum generalized eigenvalue of `(I_d ⊗ A, I_d ⊗ B)` equals that of `(A, B)`. -/
theorem genEigenvalues_kronecker_one_left_last {δ : Type*} [Fintype δ] [DecidableEq δ]
    [Nonempty δ] [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (hKA : ((1 : Matrix δ δ ℝ) ⊗ₖ A).IsHermitian) (hKB : ((1 : Matrix δ δ ℝ) ⊗ₖ B).PosDef) :
    genEigenvalues hKA hKB ⟨Fintype.card (δ × ι) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      genEigenvalues hA hB ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hspec := genSpectrum_kronecker_one_left (δ := δ) (A := A) (B := B)
  rw [genSpectrum_eq_range_genEigenvalues hKA hKB,
    genSpectrum_eq_range_genEigenvalues hA hB] at hspec
  set kK : Fin (Fintype.card (δ × ι)) :=
    ⟨Fintype.card (δ × ι) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set kI : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  apply le_antisymm
  · have hmem : genEigenvalues hKA hKB kK ∈ Set.range (genEigenvalues hA hB) := by
      rw [← hspec]; exact ⟨kK, rfl⟩
    rcases hmem with ⟨k, hk⟩
    rw [← hk]
    exact genEigenvalues_mono hA hB (Nat.le_sub_one_of_lt k.isLt)
  · have hmem : genEigenvalues hA hB kI ∈ Set.range (genEigenvalues hKA hKB) := by
      rw [hspec]; exact ⟨kI, rfl⟩
    rcases hmem with ⟨k, hk⟩
    rw [← hk]
    exact genEigenvalues_mono hKA hKB (Nat.le_sub_one_of_lt k.isLt)

end GenEigenvalues

/-! ### Eigenfrequencies, Critical Time Step, and Condition Numbers -/

section SpectralQuantities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized eigenfrequency `ω_k = √(λ_k(A, B))`. -/
def eigenfreq {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) : ℝ :=
  Real.sqrt (genEigenvalues hA hB k)

theorem eigenfreq_def {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) :
    eigenfreq hA hB k = Real.sqrt (genEigenvalues hA hB k) := by
  rfl

theorem eigenfreq_nonneg {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) : 0 ≤ eigenfreq hA hB k := by
  rw [eigenfreq_def]; exact Real.sqrt_nonneg _

theorem eigenfreq_pos {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) : 0 < eigenfreq hA.isHermitian hB k := by
  rw [eigenfreq_def]; exact Real.sqrt_pos.mpr (genEigenvalues_pos hA hB k)

theorem eigenfreq_sq {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) : (eigenfreq hA.isHermitian hB k) ^ 2 =
      genEigenvalues hA.isHermitian hB k := by
  rw [eigenfreq_def]; exact Real.sq_sqrt (genEigenvalues_nonneg hA hB k)

/-- Critical time step of the central difference method (`eq: CFL_central_difference`):
`Δt_c = 2 / √(λ_n(A, B))`. -/
def criticalTimeStep [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.PosDef) : ℝ :=
  2 / eigenfreq hA hB ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem criticalTimeStep_def [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hB : B.PosDef) :
    criticalTimeStep hA hB =
      2 / eigenfreq hA hB ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rfl

/-- The ratio of critical time steps equals the inverse ratio of largest eigenfrequencies. -/
theorem criticalTimeStep_ratio [Nonempty ι] {A B₁ B₂ : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    criticalTimeStep hA.isHermitian hB₂ / criticalTimeStep hA.isHermitian hB₁ =
      eigenfreq hA.isHermitian hB₁ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        eigenfreq hA.isHermitian hB₂
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have h1 : eigenfreq hA.isHermitian hB₁
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≠ 0 :=
    ne_of_gt (eigenfreq_pos hA hB₁ _)
  have h2 : eigenfreq hA.isHermitian hB₂
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≠ 0 :=
    ne_of_gt (eigenfreq_pos hA hB₂ _)
  rw [criticalTimeStep_def, criticalTimeStep_def]
  field_simp

/-- Spectral condition number `κ(A) = λₙ(A) / λ₁(A)` of a symmetric positive definite matrix `A`.
-/
def condNum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) : ℝ :=
  hA.isHermitian.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
    hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩

theorem condNum_def [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    condNum hA =
      hA.isHermitian.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  rfl

/-- Generalized spectral condition number `κ(A, B) = λₙ(A, B) / λ₁(A, B)` of a pair of SPD
matrices `(A, B)`. -/
def genCondNum [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) : ℝ :=
  genEigenvalues hA.isHermitian hB ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
    genEigenvalues hA.isHermitian hB ⟨0, Fintype.card_pos⟩

theorem genCondNum_def [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    genCondNum hA hB =
      genEigenvalues hA.isHermitian hB
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        genEigenvalues hA.isHermitian hB ⟨0, Fintype.card_pos⟩ := by
  rfl

@[simp]
theorem genCondNum_one_right [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    genCondNum hA Matrix.PosDef.one = condNum hA := by
  simp [genCondNum_def, condNum_def]

theorem one_le_genCondNum [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    1 ≤ genCondNum hA hB := by
  rw [genCondNum_def, one_le_div (genEigenvalues_pos hA hB _)]
  exact genEigenvalues_mono hA.isHermitian hB (Fin.zero_le _)

theorem one_le_condNum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) : 1 ≤ condNum hA := by
  rw [← genCondNum_one_right hA]
  exact one_le_genCondNum hA Matrix.PosDef.one

theorem genCondNum_pos [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    0 < genCondNum hA hB :=
  lt_of_lt_of_le zero_lt_one (one_le_genCondNum hA hB)

theorem condNum_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < condNum hA :=
  lt_of_lt_of_le zero_lt_one (one_le_condNum hA)

end SpectralQuantities

end Papers.arxiv_2410_23816

end
