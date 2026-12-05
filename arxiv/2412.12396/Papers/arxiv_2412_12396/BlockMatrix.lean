module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Golo A. Wimmer, Ben S. Southworth, Koki Sagiyama, Xian-Zhu Tang, "An accurate SUPG-stabilized
continuous Galerkin discretization for anisotropic heat flux in magnetic confinement fusion",
arXiv:2412.12396, https://arxiv.org/abs/2412.12396. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12396.Operators
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Block Matrix Structure and Schur Complements for Anisotropic Heat-Flux Discretizations

This module formalizes the $2 \times 2$ mixed block linear systems and Schur complements arising
from implicit time discretizations of the anisotropic heat flux equation:

1. **Standard mixed and DG-upwind $2 \times 2$ systems** (`mixedBlockMatrix`,
   `mixedSchurComplement`): block matrix-vector evaluation, exact block factorization when the
   auxiliary mass matrix `M2` is invertible, equivalence of the $2 \times 2$ linear system with
   the reduced Schur-complement equation, symmetry and positive (semi)definiteness of the
   anisotropic diffusion term `Dᵀ * M2⁻¹ * D`, positive definiteness of `mixedSchurComplement`
   (including the DG-upwind boundary-penalty specialization `L = LPerp + MBC`), the block
   determinant formula, invertibility, and unique solvability.
2. **SUPG-modified $2 \times 2$ systems** (`supgBlockMatrix`, `supgSchurComplement`): block
   matrix-vector evaluation, exact block factorization, exact elimination of the auxiliary flux
   variable, determinant formula, and invertibility equivalence with the SUPG Schur complement.
3. **Parabolic SPD limit as `τ → 0`**: exact identification of the zero-boundary SUPG system with
   the standard mixed system, convergence of `supgSchurComplement` (and `supgBlockMatrix`) to the
   standard mixed limit when the stabilization parameter vanishes, and eventual invertibility of
   both the SUPG Schur complement and the full SUPG block matrix in a neighborhood of `τ = 0`.
4. **Finite-element Galerkin matrix assembly**: assembly of `supgMassAdvMatrix`,
   `supgMassFluxMatrix`, `supgGradParMatrix`, and `supgGradParBdyMatrix` on basis families,
   identification of `supgMassAdvMatrix` and `supgMassFluxMatrix` with `Matrix.galerkinStiffness`,
   and vanishing of `supgGradParBdyMatrix` under zero boundary stabilization or tangential field.
5. **Concrete witnesses**: a non-trivial $2 \times 2$ SPD witness for the standard mixed system
   and a $2 \times 2$ symmetry-breaking witness showing how the SUPG boundary matrix `GfParB`
   destroys symmetry of `supgSchurComplement`.

## Main declarations

- Standard mixed & DG-upwind systems: `mixedBlockMatrix`, `mixedBlockMatrix_def`,
  `mixedBlockMatrix_apply₁₁`, `mixedBlockMatrix_apply₁₂`, `mixedBlockMatrix_apply₂₁`,
  `mixedBlockMatrix_apply₂₂`, `mixedSchurComplement`, `mixedSchurComplement_def`,
  `mixedBlockMatrix_mulVec_sumElim`, `mixedBlockMatrix_eq_ldu`,
  `mixedBlockMatrix_mulVec_iff_schur`, `isSymm_transpose_mul_inv_mul`,
  `posSemidef_transpose_mul_inv_mul`, `posDef_transpose_mul_inv_mul_of_injective`,
  `isSymm_mixedSchurComplement`, `posDef_mixedSchurComplement`,
  `posDef_dgUpwindSchurComplement`, `det_mixedBlockMatrix`, `isUnit_mixedBlockMatrix_iff`,
  `isUnit_mixedBlockMatrix_of_posDef`, `existsUnique_mixedBlockMatrix_mulVec_of_posDef`.
- SUPG-modified systems: `supgBlockMatrix`, `supgBlockMatrix_def`, `supgBlockMatrix_apply₁₁`,
  `supgBlockMatrix_apply₁₂`, `supgBlockMatrix_apply₂₁`, `supgBlockMatrix_apply₂₂`,
  `supgSchurComplement`, `supgSchurComplement_def`, `supgBlockMatrix_mulVec_sumElim`,
  `supgBlockMatrix_eq_ldu`, `supgBlockMatrix_mulVec_iff_schur`, `det_supgBlockMatrix`,
  `isUnit_supgBlockMatrix_iff`.
- Limit recovery as `τ → 0`: `supgBlockMatrix_zero_bdy_eq_mixed`,
  `supgSchurComplement_zero_bdy_eq_mixed`, `tendsto_supgBlockMatrix`,
  `tendsto_supgSchurComplement`, `eventually_isUnit_supgSchurComplement`,
  `eventually_isUnit_supgBlockMatrix`.
- Finite-element Galerkin matrix assembly: `supgMassAdvMatrix`, `supgMassAdvMatrix_apply`,
  `supgMassFluxMatrix`, `supgMassFluxMatrix_apply`, `supgGradParMatrix`,
  `supgGradParMatrix_apply`, `supgGradParBdyMatrix`, `supgGradParBdyMatrix_apply`,
  `supgMassAdvMatrix_eq_galerkinStiffness`, `supgMassFluxMatrix_eq_galerkinStiffness`,
  `supgGradParBdyMatrix_eq_zero_of_bdy_tau_zero`.
- Concrete witnesses: `exists_posDef_mixedSchurComplement_fin_two`,
  `exists_not_isSymm_supgSchurComplement_fin_two`.

## Source correspondence

Corresponds to `Anisotropic_CG_SUPG.tex` (arXiv:2412.12396):
- `\label{matrix_Gunter}`: `mixedBlockMatrix`, `mixedBlockMatrix_mulVec_sumElim`,
  `mixedBlockMatrix_eq_ldu`, `det_mixedBlockMatrix`, `isUnit_mixedBlockMatrix_of_posDef`,
  `existsUnique_mixedBlockMatrix_mulVec_of_posDef`.
- `\label{Schur_Gunter}`: `mixedSchurComplement`, `mixedBlockMatrix_mulVec_iff_schur`,
  `isSymm_transpose_mul_inv_mul`, `posSemidef_transpose_mul_inv_mul`,
  `posDef_transpose_mul_inv_mul_of_injective`, `isSymm_mixedSchurComplement`,
  `posDef_mixedSchurComplement`, `exists_posDef_mixedSchurComplement_fin_two`.
- `\label{matrix_DG}`: `posDef_dgUpwindSchurComplement`.
- `\label{matrix_SUPG}`: `supgBlockMatrix`, `supgBlockMatrix_mulVec_sumElim`,
  `supgBlockMatrix_eq_ldu`, `det_supgBlockMatrix`, `isUnit_supgBlockMatrix_iff`,
  `supgBlockMatrix_zero_bdy_eq_mixed`, `tendsto_supgBlockMatrix`,
  `eventually_isUnit_supgBlockMatrix`, `supgMassAdvMatrix`, `supgMassFluxMatrix`,
  `supgGradParMatrix`, `supgGradParBdyMatrix`, `supgMassAdvMatrix_eq_galerkinStiffness`,
  `supgMassFluxMatrix_eq_galerkinStiffness`, `supgGradParBdyMatrix_eq_zero_of_bdy_tau_zero`.
- `\label{Schur_SUPG}`: `supgSchurComplement`, `supgBlockMatrix_mulVec_iff_schur`,
  `supgSchurComplement_zero_bdy_eq_mixed`, `tendsto_supgSchurComplement`,
  `eventually_isUnit_supgSchurComplement`, `exists_not_isSymm_supgSchurComplement_fin_two`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2412_12396

/-! ### Private Helpers for 2×2 Block Elimination and Matrix Limits -/

section PrivateHelpers

private lemma fromBlocks_neg_eq_ldu {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) {M : Matrix m m ℝ}
    (hM : IsUnit M) :
    Matrix.fromBlocks A B (-C) M =
      Matrix.fromBlocks 1 (B * M⁻¹) 0 1 *
        Matrix.fromBlocks (A + B * M⁻¹ * C) 0 0 M *
        Matrix.fromBlocks 1 0 (-(M⁻¹ * C)) 1 := by
  let _ : Invertible M := hM.invertible
  have hldu := Matrix.fromBlocks_eq_of_invertible₂₂ A B (-C) M
  simpa only [Matrix.invOf_eq_nonsing_inv, Matrix.mul_neg, sub_neg_eq_add] using hldu

private lemma fromBlocks_neg_mulVec_iff_schur {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) {M : Matrix m m ℝ}
    (hM : IsUnit M) (Tc RT : n → ℝ) (ζc Rζ : m → ℝ) :
    Matrix.fromBlocks A B (-C) M *ᵥ Sum.elim Tc ζc = Sum.elim RT Rζ ↔
      ζc = M⁻¹ *ᵥ (Rζ + C *ᵥ Tc) ∧ (A + B * M⁻¹ * C) *ᵥ Tc = RT - B *ᵥ (M⁻¹ *ᵥ Rζ) := by
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)
  have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)
  have hblock :
      Matrix.fromBlocks A B (-C) M *ᵥ Sum.elim Tc ζc =
        Sum.elim (A *ᵥ Tc + B *ᵥ ζc) (M *ᵥ ζc - C *ᵥ Tc) := by
    rw [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_add_eq_sub]
  have hsum_eq :
      Matrix.fromBlocks A B (-C) M *ᵥ Sum.elim Tc ζc = Sum.elim RT Rζ ↔
        A *ᵥ Tc + B *ᵥ ζc = RT ∧ M *ᵥ ζc - C *ᵥ Tc = Rζ := by
    rw [hblock]
    constructor
    · intro h
      refine ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  have hζ_iff : M *ᵥ ζc - C *ᵥ Tc = Rζ ↔ ζc = M⁻¹ *ᵥ (Rζ + C *ᵥ Tc) := by
    rw [sub_eq_iff_eq_add]
    constructor
    · intro h
      rw [← h, Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
    · intro h
      rw [h, Matrix.mulVec_mulVec, hM_mul, Matrix.one_mulVec]
  rw [hsum_eq, hζ_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_add] at h1
    rw [eq_sub_iff_add_eq, Matrix.add_mulVec, add_assoc]
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc,
      add_comm ((B * M⁻¹) *ᵥ Rζ)] using h1
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_add]
    have h1' : A *ᵥ Tc + ((B * M⁻¹ * C) *ᵥ Tc + B *ᵥ (M⁻¹ *ᵥ Rζ)) = RT := by
      rw [← add_assoc, ← Matrix.add_mulVec]
      exact eq_sub_iff_add_eq.mp h1
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc,
      add_comm ((B * (M⁻¹ * C)) *ᵥ Tc)] using h1'

private lemma eventually_isUnit_of_tendsto {k : Type*} [Fintype k] [DecidableEq k]
    {A : ℝ → Matrix k k ℝ} {A₀ : Matrix k k ℝ}
    (hA : Filter.Tendsto A (𝓝 0) (𝓝 A₀)) (hA₀ : IsUnit A₀) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), IsUnit (A τ) := by
  have hdet : Filter.Tendsto (fun τ ↦ (A τ).det) (𝓝 0) (𝓝 A₀.det) :=
    (continuous_id.matrix_det.tendsto A₀).comp hA
  have hne : A₀.det ≠ 0 := isUnit_iff_ne_zero.mp (A₀.isUnit_iff_isUnit_det.mp hA₀)
  refine (hdet.eventually (isOpen_ne.mem_nhds hne)).mono fun τ hτ ↦ ?_
  exact (A τ).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hτ)

end PrivateHelpers

/-! ### 1. Standard Mixed and DG-Upwind 2×2 Block Matrix and Schur Complement -/

section MixedBasic

variable {n m : Type*}

/-- The $2 \times 2$ block matrix of the implicitly time-discretized standard mixed
anisotropic heat-flux system, `[[dt⁻¹ • M1 + L, Dᵀ], [-D, M2]]`, where `dt` is the time step,
`M1` and `M2` are mass matrices, `L` is the isotropic diffusion (plus any boundary penalty)
operator, and `D` is the discrete directional gradient. -/
noncomputable def mixedBlockMatrix (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (dt⁻¹ • M1 + L) Dᵀ (-D) M2

/-- Definitional unfolding of `mixedBlockMatrix`. -/
theorem mixedBlockMatrix_def (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) :
    mixedBlockMatrix dt M1 L D M2 = Matrix.fromBlocks (dt⁻¹ • M1 + L) Dᵀ (-D) M2 := by rfl

@[simp, grind =]
theorem mixedBlockMatrix_apply₁₁ (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) (i j : n) :
    mixedBlockMatrix dt M1 L D M2 (Sum.inl i) (Sum.inl j) = dt⁻¹ * M1 i j + L i j := by rfl

@[simp, grind =]
theorem mixedBlockMatrix_apply₁₂ (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) (i : n) (j : m) :
    mixedBlockMatrix dt M1 L D M2 (Sum.inl i) (Sum.inr j) = D j i := by rfl

@[simp, grind =]
theorem mixedBlockMatrix_apply₂₁ (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) (i : m) (j : n) :
    mixedBlockMatrix dt M1 L D M2 (Sum.inr i) (Sum.inl j) = -D i j := by rfl

@[simp, grind =]
theorem mixedBlockMatrix_apply₂₂ (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) (i j : m) :
    mixedBlockMatrix dt M1 L D M2 (Sum.inr i) (Sum.inr j) = M2 i j := by rfl

/-- Block matrix-vector multiplication for `mixedBlockMatrix`. -/
theorem mixedBlockMatrix_mulVec_sumElim [Fintype n] [Fintype m]
    (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ) (M2 : Matrix m m ℝ)
    (Tc : n → ℝ) (ζc : m → ℝ) :
    mixedBlockMatrix dt M1 L D M2 *ᵥ Sum.elim Tc ζc =
      Sum.elim ((dt⁻¹ • M1 + L) *ᵥ Tc + Dᵀ *ᵥ ζc) (M2 *ᵥ ζc - D *ᵥ Tc) := by
  rw [mixedBlockMatrix_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_add_eq_sub]

end MixedBasic

section MixedSchur

variable {n m : Type*}

/-- The Schur complement `dt⁻¹ • M1 + Dᵀ * M2⁻¹ * D + L` obtained by eliminating the auxiliary
flux variable from `mixedBlockMatrix dt M1 L D M2`. -/
noncomputable def mixedSchurComplement [Fintype m] [DecidableEq m]
    (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ) (M2 : Matrix m m ℝ) : Matrix n n ℝ :=
  dt⁻¹ • M1 + Dᵀ * M2⁻¹ * D + L

/-- Definitional unfolding of `mixedSchurComplement`. -/
theorem mixedSchurComplement_def [Fintype m] [DecidableEq m]
    (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    mixedSchurComplement dt M1 L D M2 = dt⁻¹ • M1 + Dᵀ * M2⁻¹ * D + L := by rfl

/-- Exact block factorization of `mixedBlockMatrix` when `M2` is invertible. -/
theorem mixedBlockMatrix_eq_ldu [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : IsUnit M2) :
    mixedBlockMatrix dt M1 L D M2 =
      Matrix.fromBlocks 1 (Dᵀ * M2⁻¹) 0 1 *
        Matrix.fromBlocks (mixedSchurComplement dt M1 L D M2) 0 0 M2 *
        Matrix.fromBlocks 1 0 (-(M2⁻¹ * D)) 1 := by
  have hldu := fromBlocks_neg_eq_ldu (dt⁻¹ • M1 + L) Dᵀ D hM2
  rw [mixedBlockMatrix_def, mixedSchurComplement_def, add_right_comm (dt⁻¹ • M1) (Dᵀ * M2⁻¹ * D) L]
  exact hldu

/-- Exact algebraic elimination of the auxiliary flux variable `ζc` from the standard mixed
$2 \times 2$ linear system when `M2` is invertible. -/
theorem mixedBlockMatrix_mulVec_iff_schur [Fintype n] [Fintype m] [DecidableEq m]
    (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : IsUnit M2)
    (Tc RT : n → ℝ) (ζc Rζ : m → ℝ) :
    mixedBlockMatrix dt M1 L D M2 *ᵥ Sum.elim Tc ζc = Sum.elim RT Rζ ↔
      ζc = M2⁻¹ *ᵥ (Rζ + D *ᵥ Tc) ∧
        mixedSchurComplement dt M1 L D M2 *ᵥ Tc = RT - Dᵀ *ᵥ (M2⁻¹ *ᵥ Rζ) := by
  rw [mixedBlockMatrix_def, mixedSchurComplement_def,
    add_right_comm (dt⁻¹ • M1) (Dᵀ * M2⁻¹ * D) L]
  exact fromBlocks_neg_mulVec_iff_schur (dt⁻¹ • M1 + L) Dᵀ D hM2 Tc RT ζc Rζ

/-- If `M2` is positive definite, then the discrete anisotropic diffusion operator
`Dᵀ * M2⁻¹ * D` is symmetric. -/
theorem isSymm_transpose_mul_inv_mul [Fintype m] [DecidableEq m]
    {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) (D : Matrix m n ℝ) :
    (Dᵀ * M2⁻¹ * D).IsSymm := by
  have hM2_symm : M2.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM2.isHermitian
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hM2_symm.eq, Matrix.mul_assoc]

/-- If `M2` is positive definite, then the discrete anisotropic diffusion operator
`Dᵀ * M2⁻¹ * D` is positive semidefinite. -/
theorem posSemidef_transpose_mul_inv_mul [Fintype m] [DecidableEq m] [Finite n]
    {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) (D : Matrix m n ℝ) :
    (Dᵀ * M2⁻¹ * D).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM2.inv.posSemidef.conjTranspose_mul_mul_same D

/-- If `M2` is positive definite and `D.mulVec` is injective, then `Dᵀ * M2⁻¹ * D` is positive
definite. -/
theorem posDef_transpose_mul_inv_mul_of_injective [Fintype n] [Fintype m] [DecidableEq m]
    {M2 : Matrix m m ℝ} {D : Matrix m n ℝ}
    (hM2 : M2.PosDef) (hD : Function.Injective D.mulVec) :
    (Dᵀ * M2⁻¹ * D).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM2.inv.conjTranspose_mul_mul_same hD

/-- If `M1` and `M2` are positive definite and `L` is positive semidefinite, then
`mixedSchurComplement dt M1 L D M2` is symmetric. -/
theorem isSymm_mixedSchurComplement [Fintype m] [DecidableEq m]
    (dt : ℝ) {M1 L : Matrix n n ℝ} {D : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hM1 : M1.PosDef) (hM2 : M2.PosDef) (hL : L.PosSemidef) :
    (mixedSchurComplement dt M1 L D M2).IsSymm := by
  have hM1_symm : M1.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM1.isHermitian
  have hL_symm : L.IsSymm := Matrix.isHermitian_iff_isSymm.mp hL.isHermitian
  have hD_symm : (Dᵀ * M2⁻¹ * D).IsSymm := isSymm_transpose_mul_inv_mul hM2 D
  rw [mixedSchurComplement_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, hM1_symm.eq, hD_symm.eq, hL_symm.eq]

/-- If `0 < dt`, `M1` and `M2` are positive definite, and `L` is positive semidefinite, then
`mixedSchurComplement dt M1 L D M2` is symmetric positive definite. -/
theorem posDef_mixedSchurComplement [Finite n] [Fintype m] [DecidableEq m]
    {dt : ℝ} {M1 L : Matrix n n ℝ} {D : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hdt : 0 < dt) (hM1 : M1.PosDef) (hM2 : M2.PosDef) (hL : L.PosSemidef) :
    (mixedSchurComplement dt M1 L D M2).PosDef := by
  rw [mixedSchurComplement_def]
  exact ((hM1.smul (inv_pos.mpr hdt)).add_posSemidef
    (posSemidef_transpose_mul_inv_mul hM2 D)).add_posSemidef hL

/-- Specialization of `posDef_mixedSchurComplement` to the DG-upwind discretization where
`L = LPerp + MBC` with both `LPerp` and the boundary-penalty matrix `MBC` positive
semidefinite. -/
theorem posDef_dgUpwindSchurComplement [Finite n] [Fintype m] [DecidableEq m]
    {dt : ℝ} {M1 LPerp MBC : Matrix n n ℝ} {GPar : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hdt : 0 < dt) (hM1 : M1.PosDef) (hM2 : M2.PosDef)
    (hLPerp : LPerp.PosSemidef) (hMBC : MBC.PosSemidef) :
    (mixedSchurComplement dt M1 (LPerp + MBC) GPar M2).PosDef :=
  posDef_mixedSchurComplement hdt hM1 hM2 (hLPerp.add hMBC)

/-- Determinant formula for `mixedBlockMatrix` when `M2` is invertible. -/
theorem det_mixedBlockMatrix [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : IsUnit M2) :
    (mixedBlockMatrix dt M1 L D M2).det =
      M2.det * (mixedSchurComplement dt M1 L D M2).det := by
  rw [mixedBlockMatrix_eq_ldu dt M1 L D hM2, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_one, mul_comm]

/-- When `M2` is invertible, `mixedBlockMatrix` is invertible if and only if
`mixedSchurComplement` is invertible. -/
theorem isUnit_mixedBlockMatrix_iff [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : IsUnit M2) :
    IsUnit (mixedBlockMatrix dt M1 L D M2) ↔ IsUnit (mixedSchurComplement dt M1 L D M2) := by
  rw [mixedBlockMatrix_eq_ldu dt M1 L D hM2]
  have hU : IsUnit (Matrix.fromBlocks (1 : Matrix n n ℝ) (Dᵀ * M2⁻¹) 0 (1 : Matrix m m ℝ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  have hL : IsUnit (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 (-(M2⁻¹ * D)) (1 : Matrix m m ℝ)) :=
    Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  simp only [hU, hL, true_and, and_true, Matrix.isUnit_fromBlocks_zero₁₂, hM2]

/-- If `0 < dt`, `M1` and `M2` are positive definite, and `L` is positive semidefinite, then
`mixedBlockMatrix dt M1 L D M2` is invertible. -/
theorem isUnit_mixedBlockMatrix_of_posDef [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {dt : ℝ} {M1 L : Matrix n n ℝ} {D : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hdt : 0 < dt) (hM1 : M1.PosDef) (hM2 : M2.PosDef) (hL : L.PosSemidef) :
    IsUnit (mixedBlockMatrix dt M1 L D M2) :=
  (isUnit_mixedBlockMatrix_iff dt M1 L D hM2.isUnit).mpr
    (posDef_mixedSchurComplement hdt hM1 hM2 hL).isUnit

/-- If `0 < dt`, `M1` and `M2` are positive definite, and `L` is positive semidefinite, then
the standard mixed $2 \times 2$ linear system admits a unique solution for every right-hand
side `(RT, Rζ)`. -/
theorem existsUnique_mixedBlockMatrix_mulVec_of_posDef [Fintype n] [Fintype m]
    {dt : ℝ} {M1 L : Matrix n n ℝ} {D : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hdt : 0 < dt) (hM1 : M1.PosDef) (hM2 : M2.PosDef) (hL : L.PosSemidef)
    (RT : n → ℝ) (Rζ : m → ℝ) :
    ∃! x : n ⊕ m → ℝ, mixedBlockMatrix dt M1 L D M2 *ᵥ x = Sum.elim RT Rζ := by
  classical
  obtain ⟨u, hu⟩ := isUnit_mixedBlockMatrix_of_posDef hdt hM1 hM2 hL (D := D)
  refine ⟨(↑u⁻¹ : Matrix (n ⊕ m) (n ⊕ m) ℝ) *ᵥ Sum.elim RT Rζ, ?_, fun x hx ↦ ?_⟩
  · dsimp only
    rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · rw [← hx, ← hu, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

end MixedSchur

/-! ### 2. SUPG-Modified 2×2 Block Matrix and Schur Complement -/

section SupgBasic

variable {n m : Type*}

/-- The $2 \times 2$ block matrix of the implicitly time-discretized SUPG-modified mixed
anisotropic heat-flux system, `[[dt⁻¹ • Ma + LfPerp, GfParᵀ], [-GfPar - GfParB, Mf]]`, where
`dt` is the time step, `Ma` and `Mf` are the advective and flux-based SUPG-modified mass
matrices, `LfPerp` is the SUPG-modified isotropic diffusion operator, `GfPar` is the
SUPG-modified directional gradient, and `GfParB` is the boundary-type directional gradient
matrix. -/
noncomputable def supgBlockMatrix (dt : ℝ) (Ma LfPerp : Matrix n n ℝ)
    (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (dt⁻¹ • Ma + LfPerp) GfParᵀ (-GfPar - GfParB) Mf

/-- Definitional unfolding of `supgBlockMatrix`. -/
theorem supgBlockMatrix_def (dt : ℝ) (Ma LfPerp : Matrix n n ℝ)
    (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ) :
    supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf =
      Matrix.fromBlocks (dt⁻¹ • Ma + LfPerp) GfParᵀ (-GfPar - GfParB) Mf := by rfl

@[simp, grind =]
theorem supgBlockMatrix_apply₁₁ (dt : ℝ) (Ma LfPerp : Matrix n n ℝ)
    (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ) (i j : n) :
    supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf (Sum.inl i) (Sum.inl j) =
      dt⁻¹ * Ma i j + LfPerp i j := by rfl

@[simp, grind =]
theorem supgBlockMatrix_apply₁₂ (dt : ℝ) (Ma LfPerp : Matrix n n ℝ)
    (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ) (i : n) (j : m) :
    supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf (Sum.inl i) (Sum.inr j) = GfPar j i := by rfl

@[simp, grind =]
theorem supgBlockMatrix_apply₂₁ (dt : ℝ) (Ma LfPerp : Matrix n n ℝ)
    (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ) (i : m) (j : n) :
    supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf (Sum.inr i) (Sum.inl j) =
      -GfPar i j - GfParB i j := by rfl

@[simp, grind =]
theorem supgBlockMatrix_apply₂₂ (dt : ℝ) (Ma LfPerp : Matrix n n ℝ)
    (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ) (i j : m) :
    supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf (Sum.inr i) (Sum.inr j) = Mf i j := by rfl

/-- Block matrix-vector multiplication for `supgBlockMatrix`. -/
theorem supgBlockMatrix_mulVec_sumElim [Fintype n] [Fintype m]
    (dt : ℝ) (Ma LfPerp : Matrix n n ℝ) (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ)
    (Tc : n → ℝ) (ζc : m → ℝ) :
    supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf *ᵥ Sum.elim Tc ζc =
      Sum.elim ((dt⁻¹ • Ma + LfPerp) *ᵥ Tc + GfParᵀ *ᵥ ζc)
        (Mf *ᵥ ζc - (GfPar + GfParB) *ᵥ Tc) := by
  have hneg : -GfPar - GfParB = -(GfPar + GfParB) := by rw [neg_add, sub_eq_add_neg]
  rw [supgBlockMatrix_def, hneg, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_add_eq_sub]

end SupgBasic

section SupgSchur

variable {n m : Type*}

/-- The SUPG-modified Schur complement
`dt⁻¹ • Ma + GfParᵀ * Mf⁻¹ * (GfPar + GfParB) + LfPerp` obtained by eliminating the auxiliary
flux variable from `supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf`. -/
noncomputable def supgSchurComplement [Fintype m] [DecidableEq m]
    (dt : ℝ) (Ma LfPerp : Matrix n n ℝ) (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ) :
    Matrix n n ℝ :=
  dt⁻¹ • Ma + GfParᵀ * Mf⁻¹ * (GfPar + GfParB) + LfPerp

/-- Definitional unfolding of `supgSchurComplement`. -/
theorem supgSchurComplement_def [Fintype m] [DecidableEq m]
    (dt : ℝ) (Ma LfPerp : Matrix n n ℝ) (GfPar GfParB : Matrix m n ℝ) (Mf : Matrix m m ℝ) :
    supgSchurComplement dt Ma LfPerp GfPar GfParB Mf =
      dt⁻¹ • Ma + GfParᵀ * Mf⁻¹ * (GfPar + GfParB) + LfPerp := by rfl

/-- Exact block factorization of `supgBlockMatrix` when `Mf` is invertible. -/
theorem supgBlockMatrix_eq_ldu [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (dt : ℝ) (Ma LfPerp : Matrix n n ℝ) (GfPar GfParB : Matrix m n ℝ)
    {Mf : Matrix m m ℝ} (hMf : IsUnit Mf) :
    supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf =
      Matrix.fromBlocks 1 (GfParᵀ * Mf⁻¹) 0 1 *
        Matrix.fromBlocks (supgSchurComplement dt Ma LfPerp GfPar GfParB Mf) 0 0 Mf *
        Matrix.fromBlocks 1 0 (-(Mf⁻¹ * (GfPar + GfParB))) 1 := by
  have hneg : -GfPar - GfParB = -(GfPar + GfParB) := by rw [neg_add, sub_eq_add_neg]
  have hldu := fromBlocks_neg_eq_ldu (dt⁻¹ • Ma + LfPerp) GfParᵀ (GfPar + GfParB) hMf
  rw [supgBlockMatrix_def, hneg, supgSchurComplement_def,
    add_right_comm (dt⁻¹ • Ma) (GfParᵀ * Mf⁻¹ * (GfPar + GfParB)) LfPerp]
  exact hldu

/-- Exact algebraic elimination of the auxiliary flux variable `ζc` from the SUPG-modified
$2 \times 2$ linear system when `Mf` is invertible. -/
theorem supgBlockMatrix_mulVec_iff_schur [Fintype n] [Fintype m] [DecidableEq m]
    (dt : ℝ) (Ma LfPerp : Matrix n n ℝ) (GfPar GfParB : Matrix m n ℝ)
    {Mf : Matrix m m ℝ} (hMf : IsUnit Mf) (Tc RT : n → ℝ) (ζc Rζ : m → ℝ) :
    supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf *ᵥ Sum.elim Tc ζc = Sum.elim RT Rζ ↔
      ζc = Mf⁻¹ *ᵥ (Rζ + (GfPar + GfParB) *ᵥ Tc) ∧
        supgSchurComplement dt Ma LfPerp GfPar GfParB Mf *ᵥ Tc =
          RT - GfParᵀ *ᵥ (Mf⁻¹ *ᵥ Rζ) := by
  have hneg : -GfPar - GfParB = -(GfPar + GfParB) := by rw [neg_add, sub_eq_add_neg]
  rw [supgBlockMatrix_def, hneg, supgSchurComplement_def,
    add_right_comm (dt⁻¹ • Ma) (GfParᵀ * Mf⁻¹ * (GfPar + GfParB)) LfPerp]
  exact fromBlocks_neg_mulVec_iff_schur (dt⁻¹ • Ma + LfPerp) GfParᵀ (GfPar + GfParB)
    hMf Tc RT ζc Rζ

/-- Determinant formula for `supgBlockMatrix` when `Mf` is invertible. -/
theorem det_supgBlockMatrix [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (dt : ℝ) (Ma LfPerp : Matrix n n ℝ) (GfPar GfParB : Matrix m n ℝ)
    {Mf : Matrix m m ℝ} (hMf : IsUnit Mf) :
    (supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf).det =
      Mf.det * (supgSchurComplement dt Ma LfPerp GfPar GfParB Mf).det := by
  rw [supgBlockMatrix_eq_ldu dt Ma LfPerp GfPar GfParB hMf, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_one, mul_comm]

/-- When `Mf` is invertible, `supgBlockMatrix` is invertible if and only if
`supgSchurComplement` is invertible. -/
theorem isUnit_supgBlockMatrix_iff [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (dt : ℝ) (Ma LfPerp : Matrix n n ℝ) (GfPar GfParB : Matrix m n ℝ)
    {Mf : Matrix m m ℝ} (hMf : IsUnit Mf) :
    IsUnit (supgBlockMatrix dt Ma LfPerp GfPar GfParB Mf) ↔
      IsUnit (supgSchurComplement dt Ma LfPerp GfPar GfParB Mf) := by
  rw [supgBlockMatrix_eq_ldu dt Ma LfPerp GfPar GfParB hMf]
  have hU : IsUnit (Matrix.fromBlocks (1 : Matrix n n ℝ) (GfParᵀ * Mf⁻¹) 0 (1 : Matrix m m ℝ)) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  have hL :
      IsUnit (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 (-(Mf⁻¹ * (GfPar + GfParB)))
        (1 : Matrix m m ℝ)) :=
    Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  simp only [hU, hL, true_and, and_true, Matrix.isUnit_fromBlocks_zero₁₂, hMf]

end SupgSchur

/-! ### 3. Recovery of Parabolic SPD Structure in the `τ → 0` Limit -/

section ZeroLimit

variable {n m : Type*}

/-- When the SUPG boundary matrix vanishes (`GfParB = 0`), `supgBlockMatrix` reduces identically
to `mixedBlockMatrix`. -/
@[simp]
theorem supgBlockMatrix_zero_bdy_eq_mixed (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) :
    supgBlockMatrix dt M1 L D 0 M2 = mixedBlockMatrix dt M1 L D M2 := by
  simp only [supgBlockMatrix_def, mixedBlockMatrix_def, sub_zero]

/-- When the SUPG boundary matrix vanishes (`GfParB = 0`), `supgSchurComplement` reduces
identically to `mixedSchurComplement`. -/
@[simp]
theorem supgSchurComplement_zero_bdy_eq_mixed [Fintype m] [DecidableEq m]
    (dt : ℝ) (M1 L : Matrix n n ℝ) (D : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    supgSchurComplement dt M1 L D 0 M2 = mixedSchurComplement dt M1 L D M2 := by
  simp only [supgSchurComplement_def, mixedSchurComplement_def, add_zero]

/-- As `τ → 0`, if the SUPG block families `(Ma, LfPerp, GfPar, GfParB, Mf)` converge to
`(M1, L, D, 0, M2)`, then `supgBlockMatrix` converges to `mixedBlockMatrix`. -/
theorem tendsto_supgBlockMatrix (dt : ℝ)
    {Ma LfPerp : ℝ → Matrix n n ℝ} {GfPar GfParB : ℝ → Matrix m n ℝ} {Mf : ℝ → Matrix m m ℝ}
    {M1 L : Matrix n n ℝ} {D : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hMa : Filter.Tendsto Ma (𝓝 0) (𝓝 M1))
    (hL : Filter.Tendsto LfPerp (𝓝 0) (𝓝 L))
    (hGfPar : Filter.Tendsto GfPar (𝓝 0) (𝓝 D))
    (hGfParB : Filter.Tendsto GfParB (𝓝 0) (𝓝 0))
    (hMf : Filter.Tendsto Mf (𝓝 0) (𝓝 M2)) :
    Filter.Tendsto
      (fun τ ↦ supgBlockMatrix dt (Ma τ) (LfPerp τ) (GfPar τ) (GfParB τ) (Mf τ))
      (𝓝 0) (𝓝 (mixedBlockMatrix dt M1 L D M2)) := by
  have h11 : Filter.Tendsto (fun τ ↦ dt⁻¹ • Ma τ + LfPerp τ) (𝓝 0) (𝓝 (dt⁻¹ • M1 + L)) :=
    (hMa.const_smul dt⁻¹).add hL
  have h12 : Filter.Tendsto (fun τ ↦ (GfPar τ)ᵀ) (𝓝 0) (𝓝 Dᵀ) :=
    (continuous_id.matrix_transpose.tendsto D).comp hGfPar
  have h21 : Filter.Tendsto (fun τ ↦ -GfPar τ - GfParB τ) (𝓝 0) (𝓝 (-D)) := by
    simpa only [sub_zero] using hGfPar.neg.sub hGfParB
  have hfb : Continuous (fun p :
      ((Matrix n n ℝ × Matrix n m ℝ) × Matrix m n ℝ) × Matrix m m ℝ ↦
        Matrix.fromBlocks p.1.1.1 p.1.1.2 p.1.2 p.2) :=
    (continuous_fst.comp (continuous_fst.comp continuous_fst)).matrix_fromBlocks
      (continuous_snd.comp (continuous_fst.comp continuous_fst))
      (continuous_snd.comp continuous_fst) continuous_snd
  have hprod := ((h11.prodMk_nhds h12).prodMk_nhds h21).prodMk_nhds hMf
  exact (hfb.tendsto (((dt⁻¹ • M1 + L, Dᵀ), -D), M2)).comp hprod

/-- As `τ → 0`, if the SUPG block families `(Ma, LfPerp, GfPar, GfParB, Mf)` converge to
`(M1, L, D, 0, M2)` with `M2` invertible, then `supgSchurComplement` converges to
`mixedSchurComplement`. -/
theorem tendsto_supgSchurComplement [Fintype m] [DecidableEq m] (dt : ℝ)
    {Ma LfPerp : ℝ → Matrix n n ℝ} {GfPar GfParB : ℝ → Matrix m n ℝ} {Mf : ℝ → Matrix m m ℝ}
    {M1 L : Matrix n n ℝ} {D : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hMa : Filter.Tendsto Ma (𝓝 0) (𝓝 M1))
    (hL : Filter.Tendsto LfPerp (𝓝 0) (𝓝 L))
    (hGfPar : Filter.Tendsto GfPar (𝓝 0) (𝓝 D))
    (hGfParB : Filter.Tendsto GfParB (𝓝 0) (𝓝 0))
    (hMf : Filter.Tendsto Mf (𝓝 0) (𝓝 M2))
    (hM2 : IsUnit M2) :
    Filter.Tendsto
      (fun τ ↦ supgSchurComplement dt (Ma τ) (LfPerp τ) (GfPar τ) (GfParB τ) (Mf τ))
      (𝓝 0) (𝓝 (mixedSchurComplement dt M1 L D M2)) := by
  have hdet_ne : M2.det ≠ 0 := isUnit_iff_ne_zero.mp (M2.isUnit_iff_isUnit_det.mp hM2)
  have hinv_cont : ContinuousAt (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) M2 := by
    refine continuousAt_matrix_inv M2 ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet_ne
  have hMf_inv : Filter.Tendsto (fun τ ↦ (Mf τ)⁻¹) (𝓝 0) (𝓝 M2⁻¹) :=
    hinv_cont.tendsto.comp hMf
  have hGfParT : Filter.Tendsto (fun τ ↦ (GfPar τ)ᵀ) (𝓝 0) (𝓝 Dᵀ) :=
    (continuous_id.matrix_transpose.tendsto D).comp hGfPar
  have hGfSum : Filter.Tendsto (fun τ ↦ GfPar τ + GfParB τ) (𝓝 0) (𝓝 D) := by
    simpa only [add_zero] using hGfPar.add hGfParB
  have hmul1 : Filter.Tendsto (fun τ ↦ (GfPar τ)ᵀ * (Mf τ)⁻¹) (𝓝 0) (𝓝 (Dᵀ * M2⁻¹)) :=
    ((continuous_fst.matrix_mul continuous_snd).tendsto (Dᵀ, M2⁻¹)).comp
      (hGfParT.prodMk_nhds hMf_inv)
  have hmul2 :
      Filter.Tendsto (fun τ ↦ (GfPar τ)ᵀ * (Mf τ)⁻¹ * (GfPar τ + GfParB τ))
        (𝓝 0) (𝓝 (Dᵀ * M2⁻¹ * D)) :=
    ((continuous_fst.matrix_mul continuous_snd).tendsto (Dᵀ * M2⁻¹, D)).comp
      (hmul1.prodMk_nhds hGfSum)
  exact ((hMa.const_smul dt⁻¹).add hmul2).add hL

/-- Under `0 < dt`, `M1.PosDef`, `M2.PosDef`, and `L.PosSemidef`, the SUPG Schur complement
is eventually invertible in a neighborhood of `τ = 0`. -/
theorem eventually_isUnit_supgSchurComplement [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {dt : ℝ}
    {Ma LfPerp : ℝ → Matrix n n ℝ} {GfPar GfParB : ℝ → Matrix m n ℝ} {Mf : ℝ → Matrix m m ℝ}
    {M1 L : Matrix n n ℝ} {D : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hdt : 0 < dt) (hM1 : M1.PosDef) (hM2 : M2.PosDef) (hL : L.PosSemidef)
    (hMa : Filter.Tendsto Ma (𝓝 0) (𝓝 M1))
    (hLf : Filter.Tendsto LfPerp (𝓝 0) (𝓝 L))
    (hGfPar : Filter.Tendsto GfPar (𝓝 0) (𝓝 D))
    (hGfParB : Filter.Tendsto GfParB (𝓝 0) (𝓝 0))
    (hMf : Filter.Tendsto Mf (𝓝 0) (𝓝 M2)) :
    ∀ᶠ τ in 𝓝 (0 : ℝ),
      IsUnit (supgSchurComplement dt (Ma τ) (LfPerp τ) (GfPar τ) (GfParB τ) (Mf τ)) :=
  eventually_isUnit_of_tendsto
    (tendsto_supgSchurComplement dt hMa hLf hGfPar hGfParB hMf hM2.isUnit)
    (posDef_mixedSchurComplement hdt hM1 hM2 hL).isUnit

/-- Under `0 < dt`, `M1.PosDef`, `M2.PosDef`, and `L.PosSemidef`, the full $2 \times 2$ SUPG
block matrix is eventually invertible in a neighborhood of `τ = 0`. -/
theorem eventually_isUnit_supgBlockMatrix [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {dt : ℝ}
    {Ma LfPerp : ℝ → Matrix n n ℝ} {GfPar GfParB : ℝ → Matrix m n ℝ} {Mf : ℝ → Matrix m m ℝ}
    {M1 L : Matrix n n ℝ} {D : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hdt : 0 < dt) (hM1 : M1.PosDef) (hM2 : M2.PosDef) (hL : L.PosSemidef)
    (hMa : Filter.Tendsto Ma (𝓝 0) (𝓝 M1))
    (hLf : Filter.Tendsto LfPerp (𝓝 0) (𝓝 L))
    (hGfPar : Filter.Tendsto GfPar (𝓝 0) (𝓝 D))
    (hGfParB : Filter.Tendsto GfParB (𝓝 0) (𝓝 0))
    (hMf : Filter.Tendsto Mf (𝓝 0) (𝓝 M2)) :
    ∀ᶠ τ in 𝓝 (0 : ℝ),
      IsUnit (supgBlockMatrix dt (Ma τ) (LfPerp τ) (GfPar τ) (GfParB τ) (Mf τ)) := by
  have hMf_unit : ∀ᶠ τ in 𝓝 (0 : ℝ), IsUnit (Mf τ) :=
    eventually_isUnit_of_tendsto hMf hM2.isUnit
  have hS_unit :=
    eventually_isUnit_supgSchurComplement hdt hM1 hM2 hL hMa hLf hGfPar hGfParB hMf
  exact (hMf_unit.and hS_unit).mono fun τ ⟨h1, h2⟩ ↦
    (isUnit_supgBlockMatrix_iff dt (Ma τ) (LfPerp τ) (GfPar τ) (GfParB τ) h1).mpr h2

end ZeroLimit

/-! ### 4. Finite-Element Galerkin Matrix Assembly -/

section GalerkinAssembly

variable {n m : Type*}

/-- Galerkin mass-advection matrix `(M^a)_{i, j} = M^a(Φ_i, Φ_j)` assembled on basis `Φ`. -/
noncomputable def supgMassAdvMatrix {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : n → (EuclideanSpace ℝ (Fin d) → ℝ)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ supgMassAdv Ω s τ (Φ i) (Φ j)

/-- Entrywise evaluation of `supgMassAdvMatrix`. -/
@[simp, grind =]
theorem supgMassAdvMatrix_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Φ : n → (EuclideanSpace ℝ (Fin d) → ℝ)) (i j : n) :
    supgMassAdvMatrix Ω s τ Φ i j = supgMassAdv Ω s τ (Φ i) (Φ j) := by rfl

/-- Galerkin flux-mass matrix `(M^f)_{i, j} = M^f(Ψ_i, Ψ_j)` assembled on basis `Ψ`. -/
noncomputable def supgMassFluxMatrix {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : m → (EuclideanSpace ℝ (Fin d) → ℝ)) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ supgMassFlux Ω s τ (Ψ i) (Ψ j)

/-- Entrywise evaluation of `supgMassFluxMatrix`. -/
@[simp, grind =]
theorem supgMassFluxMatrix_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : m → (EuclideanSpace ℝ (Fin d) → ℝ)) (i j : m) :
    supgMassFluxMatrix Ω s τ Ψ i j = supgMassFlux Ω s τ (Ψ i) (Ψ j) := by rfl

/-- Galerkin directional-gradient matrix `(G^f_∥)_{i, j} = G^f_∥(Φ_j, Ψ_i)` assembled on trial
basis `Φ` and auxiliary test basis `Ψ`. -/
noncomputable def supgGradParMatrix {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : m → (EuclideanSpace ℝ (Fin d) → ℝ))
    (Φ : n → (EuclideanSpace ℝ (Fin d) → ℝ)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ supgGradPar Ω s τ (Φ j) (Ψ i)

/-- Entrywise evaluation of `supgGradParMatrix`. -/
@[simp, grind =]
theorem supgGradParMatrix_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : m → (EuclideanSpace ℝ (Fin d) → ℝ))
    (Φ : n → (EuclideanSpace ℝ (Fin d) → ℝ)) (i : m) (j : n) :
    supgGradParMatrix Ω s τ Ψ Φ i j = supgGradPar Ω s τ (Φ j) (Ψ i) := by rfl

/-- Boundary directional-gradient matrix
`(G^f_{∥, b})_{i, j} = - ∫_{∂Ω} τ Ψ_i (s · ∇Φ_j)(n · s) dS` appearing in `\eqref{matrix_SUPG}`. -/
noncomputable def supgGradParBdyMatrix {d : ℕ}
    (D : MeasureTheory.GaussGreenBundle d)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : m → (EuclideanSpace ℝ (Fin d) → ℝ))
    (Φ : n → (EuclideanSpace ℝ (Fin d) → ℝ)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦
    - ∫ x in frontier D.interiorSet,
        τ x * Ψ i x * ⟪s x, gradient (Φ j) x⟫_ℝ * ⟪D.outwardNormal x, s x⟫_ℝ ∂D.boundaryMeasure

/-- Entrywise evaluation of `supgGradParBdyMatrix`. -/
@[simp, grind =]
theorem supgGradParBdyMatrix_apply {d : ℕ}
    (D : MeasureTheory.GaussGreenBundle d)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : m → (EuclideanSpace ℝ (Fin d) → ℝ))
    (Φ : n → (EuclideanSpace ℝ (Fin d) → ℝ)) (i : m) (j : n) :
    supgGradParBdyMatrix D s τ Ψ Φ i j =
      - ∫ x in frontier D.interiorSet,
          τ x * Ψ i x * ⟪s x, gradient (Φ j) x⟫_ℝ *
            ⟪D.outwardNormal x, s x⟫_ℝ ∂D.boundaryMeasure := by
  rfl

/-- Identification of `supgMassAdvMatrix` with `Matrix.galerkinStiffness` for any bilinear form
`aMa : V0 →ₗ[ℝ] V0 →ₗ[ℝ] ℝ` representing `(u, v) ↦ supgMassAdv Ω s τ v u`. -/
theorem supgMassAdvMatrix_eq_galerkinStiffness {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    {V0 : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (aMa : V0 →ₗ[ℝ] V0 →ₗ[ℝ] ℝ)
    (haMa : ∀ u v : V0, aMa u v = supgMassAdv Ω s τ (v : _) (u : _))
    (Φ : n → V0) :
    supgMassAdvMatrix Ω s τ (fun i ↦ (Φ i : EuclideanSpace ℝ (Fin d) → ℝ)) =
      Matrix.galerkinStiffness aMa Φ := by
  ext i j
  rw [supgMassAdvMatrix_apply, Matrix.galerkinStiffness_apply, haMa]

/-- Identification of `supgMassFluxMatrix` with `Matrix.galerkinStiffness` for any bilinear form
`aMf : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` representing `(u, v) ↦ supgMassFlux Ω s τ v u`. -/
theorem supgMassFluxMatrix_eq_galerkinStiffness {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (aMf : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (haMf : ∀ u v : V, aMf u v = supgMassFlux Ω s τ (v : _) (u : _))
    (Ψ : m → V) :
    supgMassFluxMatrix Ω s τ (fun i ↦ (Ψ i : EuclideanSpace ℝ (Fin d) → ℝ)) =
      Matrix.galerkinStiffness aMf Ψ := by
  ext i j
  rw [supgMassFluxMatrix_apply, Matrix.galerkinStiffness_apply, haMf]

/-- If `τ` vanishes on `frontier D.interiorSet` (or `s` is tangential to `∂Ω`), the SUPG boundary
directional-gradient matrix `supgGradParBdyMatrix` vanishes identically. -/
theorem supgGradParBdyMatrix_eq_zero_of_bdy_tau_zero {d : ℕ}
    (D : MeasureTheory.GaussGreenBundle d)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : m → (EuclideanSpace ℝ (Fin d) → ℝ))
    (Φ : n → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hτ : ∀ x ∈ frontier D.interiorSet, τ x = 0) :
    supgGradParBdyMatrix D s τ Ψ Φ = 0 := by
  ext i j
  rw [supgGradParBdyMatrix_apply, Matrix.zero_apply]
  have hcongr :
      (∫ x in frontier D.interiorSet,
        τ x * Ψ i x * ⟪s x, gradient (Φ j) x⟫_ℝ * ⟪D.outwardNormal x, s x⟫_ℝ ∂D.boundaryMeasure) =
      ∫ _ in frontier D.interiorSet, (0 : ℝ) ∂D.boundaryMeasure :=
    MeasureTheory.setIntegral_congr_fun measurableSet_frontier fun x hx ↦ by simp [hτ x hx]
  rw [hcongr, MeasureTheory.integral_zero, neg_zero]

end GalerkinAssembly

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Non-trivial $2 \times 2$ concrete SPD witness for the standard mixed Schur complement and
invertibility of the corresponding $2 \times 2$ block matrix. -/
theorem exists_posDef_mixedSchurComplement_fin_two :
    ∃ (dt : ℝ) (M1 L D M2 : Matrix (Fin 2) (Fin 2) ℝ),
      0 < dt ∧ M1.PosDef ∧ M2.PosDef ∧ L.PosSemidef ∧ D ≠ 0 ∧ L ≠ 0 ∧
        (mixedSchurComplement dt M1 L D M2).PosDef ∧
        IsUnit (mixedBlockMatrix dt M1 L D M2) := by
  let dt : ℝ := 1
  let M1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then (2 : ℝ) else 3
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then (1 : ℝ) else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (1 : ℝ) else if i = 0 then 1 else 0
  have hdt : 0 < dt := by norm_num [dt]
  have hM1 : M1.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM2 : M2.PosDef := Matrix.PosDef.one
  have hL : L.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD : D ≠ 0 := by
    intro h0
    have h00 : D 0 0 = 0 := by rw [h0]; rfl
    simp [D] at h00
  have hLne : L ≠ 0 := by
    intro h0
    have h00 : L 0 0 = 0 := by rw [h0]; rfl
    simp [L, Matrix.diagonal_apply_eq] at h00
  exact ⟨dt, M1, L, D, M2, hdt, hM1, hM2, hL, hD, hLne,
    posDef_mixedSchurComplement hdt hM1 hM2 hL,
    isUnit_mixedBlockMatrix_of_posDef hdt hM1 hM2 hL⟩

/-- Concrete $2 \times 2$ witness with `Ma = Mf = 1`, `LfPerp = 0`, `dt = 1`, `GfPar ≠ 0`, and
`GfParB ≠ 0` showing that the SUPG boundary matrix `GfParB` breaks symmetry of
`supgSchurComplement`. -/
theorem exists_not_isSymm_supgSchurComplement_fin_two :
    ∃ (GfPar GfParB : Matrix (Fin 2) (Fin 2) ℝ),
      GfPar ≠ 0 ∧ GfParB ≠ 0 ∧
        ¬ (supgSchurComplement 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 GfPar GfParB 1).IsSymm := by
  let GfPar : Matrix (Fin 2) (Fin 2) ℝ := 1
  let GfParB : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  have hGfPar : GfPar ≠ 0 := by
    intro h0
    have h00 : GfPar 0 0 = 0 := by rw [h0]; rfl
    simp [GfPar] at h00
  have hGfParB : GfParB ≠ 0 := by
    intro h0
    have h01 : GfParB 0 1 = 0 := by rw [h0]; rfl
    simp [GfParB] at h01
  have hnotSymm :
      ¬ (supgSchurComplement 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 GfPar GfParB 1).IsSymm := by
    intro hsymm
    have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_left_inv (Matrix.one_mul 1)
    have heq := congrFun (congrFun hsymm.eq 1) 0
    simp only [supgSchurComplement_def, GfPar, GfParB, inv_one, one_smul, Matrix.transpose_one,
      hinv1, Matrix.one_mul, add_zero, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply] at heq
    norm_num at heq
  exact ⟨GfPar, GfParB, hGfPar, hGfParB, hnotSymm⟩

end Witnesses

end Papers.arxiv_2412_12396
