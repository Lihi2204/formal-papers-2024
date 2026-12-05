module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Dovod Khojasteh Slakuyeh, "A
   modified version of the PRESB preconditioner for a class of non-Hermitian complex systems of
   linear equations", arXiv:2402.11184 (v1), https://arxiv.org/abs/2402.11184v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_11184/README.md.
-/

public import Papers.arxiv_2402_11184.Defs
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Time-Harmonic Parabolic Optimal Control Model Problem and MPRESB Spectral Analysis

Formalization of Section 3 of Axelsson and Salkuyeh (`arXiv:2402.11184v1`),
covering the continuous time-harmonic optimal control cost functional, the discrete `2 × 2` block
KKT optimality system, the MPRESB and PRESB preconditioners, the spectral clustering theorem for
`R⁻¹ Q` together with the sign-correction erratum for negative frequencies `ω < 0`, and the
three-step Algorithm 1 solver under standard Lean axioms.

## Main declarations

- Continuous optimal control cost functional:
  `costFunctional`, `costFunctional_def`, `costFunctional_nonneg`.
- Discrete time-harmonic optimal control block system:
  `optControlBlock`, `optControlBlock_def`, `optSystemMatrix`, `optSystemMatrix_def`,
  `optSystemMatrix_eq_fromBlocks`, `optSystemMatrix_mulVec_eq_iff_kkt`,
  `isAccretive_optControlBlock`, `isStrictlyAccretive_optSystemMatrix`, `isUnit_optSystemMatrix`.
- Optimal control MPRESB and PRESB preconditioners:
  `optControlBlock_add_conjTranspose`, `optControlBlock_conjTranspose_sub`,
  `optMpresbRealMatrix`, `optMpresbRealMatrix_def`, `optMpresbRealMatrix_eq_presbRealMatrix`,
  `optMpresbRealMatrix_map_ofReal_eq`, `optPresbMatrix`, `optPresbMatrix_def`,
  `optPresbMatrix_eq_presbMatrix`, `isUnit_optMpresbRealMatrix`, `isUnit_optPresbMatrix`.
- Spectral clustering bounds and negative-frequency erratum witness:
  `transformedStiffness`, `transformedStiffness_def`, `isSymm_transformedStiffness`,
  `posSemidef_transformedStiffness`, `posDef_transformedStiffness`,
  `minEigenvalue_transformedStiffness_nonneg`, `opt_mpresb_inv_mul_presb_eigenvalue_bounds`,
  `opt_mpresb_inv_mul_presb_eigenvalue_bounds_of_nonneg`, `erratum_thm3_neg_omega_counterexample`.
- Three-step MPRESB preconditioner solve (`Algorithm 1`):
  `posDef_mass_add_sqrt_stiffness`, `mpresbAlg1Step`, `mpresbAlg1Step_def`,
  `mpresbAlg1Step_spec`.

## Source correspondence

- `DKS-OA-Mod.tex`, `\label{EqOptim}` (line 320):
  `costFunctional`, `costFunctional_def`, `costFunctional_nonneg`.
- `DKS-OA-Mod.tex`, `\label{RC1}` (lines 335–342):
  `optControlBlock`, `optSystemMatrix`, `optSystemMatrix_eq_fromBlocks`,
  `optSystemMatrix_mulVec_eq_iff_kkt`, `isAccretive_optControlBlock`, `isUnit_optSystemMatrix`.
- `DKS-OA-Mod.tex`, `\label{RC3}` (lines 346–365, 379):
  `optControlBlock_add_conjTranspose`, `optControlBlock_conjTranspose_sub`,
  `optMpresbRealMatrix`, `optMpresbRealMatrix_map_ofReal_eq`, `optPresbMatrix`,
  `optPresbMatrix_eq_presbMatrix`, `isUnit_optMpresbRealMatrix`, `isUnit_optPresbMatrix`.
- `DKS-OA-Mod.tex`, `\label{Thm3}` (lines 368–392):
  `transformedStiffness`, `isSymm_transformedStiffness`, `posSemidef_transformedStiffness`,
  `posDef_transformedStiffness`, `minEigenvalue_transformedStiffness_nonneg`,
  `opt_mpresb_inv_mul_presb_eigenvalue_bounds`,
  `opt_mpresb_inv_mul_presb_eigenvalue_bounds_of_nonneg`, `erratum_thm3_neg_omega_counterexample`.
- `DKS-OA-Mod.tex`, `Algorithm 1` (lines 424–429):
  `posDef_mass_add_sqrt_stiffness`, `mpresbAlg1Step`, `mpresbAlg1Step_spec`.

## Formalization Notes

- In Theorem 2 (`\label{Thm3}`, `DKS-OA-Mod.tex` lines 368–374), the paper writes
  `√ν ω / (1 + √ν λ_max(S)) ≤ |Im(λ)| ≤ √ν ω / (1 + √ν λ_min(S))` without absolute value on `ω`.
  Because `Im(λ) = ± √ν ω / (1 + √ν (y* S y) / (y* y))` (`\label{RC}`, line 385), the true
  two-sided enclosure has `√ν |ω|` in both numerators
  (`opt_mpresb_inv_mul_presb_eigenvalue_bounds`), recovering the printed bound when `0 ≤ ω`
  (`opt_mpresb_inv_mul_presb_eigenvalue_bounds_of_nonneg`) and failing when `ω < 0`
  (`erratum_thm3_neg_omega_counterexample`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2402_11184

/-! ### 1. Continuous time-harmonic optimal control cost functional -/

section CostFunctional

/-- Continuous parabolic optimal control tracking-and-regularization cost functional
`(1 / 2) ∫_0^T ∫_Ω |y(x, t) - y_d(x, t)|^2 dx dt + (ν / 2) ∫_0^T ∫_Ω |u_c(x, t)|^2 dx dt`. -/
def costFunctional {d : ℕ} (Ω : Set (Fin d → ℝ)) (T ν : ℝ)
    (y u_c y_d : (Fin d → ℝ) → ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in Set.Ioo 0 T, ∫ x in Ω, |y x t - y_d x t| ^ 2) +
    (ν / 2) * (∫ t in Set.Ioo 0 T, ∫ x in Ω, |u_c x t| ^ 2)

/-- Definitional expansion of `costFunctional`. -/
theorem costFunctional_def {d : ℕ} (Ω : Set (Fin d → ℝ)) (T ν : ℝ)
    (y u_c y_d : (Fin d → ℝ) → ℝ → ℝ) :
    costFunctional Ω T ν y u_c y_d =
      (1 / 2) * (∫ t in Set.Ioo 0 T, ∫ x in Ω, |y x t - y_d x t| ^ 2) +
        (ν / 2) * (∫ t in Set.Ioo 0 T, ∫ x in Ω, |u_c x t| ^ 2) := rfl

/-- Nonnegativity of `costFunctional` whenever the regularization parameter `ν` is nonnegative. -/
theorem costFunctional_nonneg {d : ℕ} (Ω : Set (Fin d → ℝ)) (T ν : ℝ)
    (y u_c y_d : (Fin d → ℝ) → ℝ → ℝ) (hν : 0 ≤ ν) :
    0 ≤ costFunctional Ω T ν y u_c y_d := by
  rw [costFunctional_def]
  have h1 : 0 ≤ ∫ t in Set.Ioo 0 T, ∫ x in Ω, |y x t - y_d x t| ^ 2 :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ t in Set.Ioo 0 T, ∫ x in Ω, |u_c x t| ^ 2 :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  positivity

end CostFunctional

/-! ### 2. Discrete time-harmonic optimal control block system -/

section DiscreteSystem

/-- Off-diagonal coupling block `G = √ν (K + i ω M)` of the discrete time-harmonic optimal control
system. -/
def optControlBlock {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) : Matrix n n ℂ :=
  Real.sqrt ν •
    (K.map Complex.ofReal + (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal)

/-- Definitional expansion of `optControlBlock`. -/
theorem optControlBlock_def {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) :
    optControlBlock M K ν ω =
      Real.sqrt ν •
        (K.map Complex.ofReal + (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal) := rfl

/-- Discrete `2 × 2` block linear system matrix `A = blockSystemMatrix M (√ν (K + i ω M))`
arising from the discretize-first-then-optimize time-harmonic parabolic control problem. -/
def optSystemMatrix {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  blockSystemMatrix (M.map Complex.ofReal) (optControlBlock M K ν ω)

/-- Definitional expansion of `optSystemMatrix`. -/
theorem optSystemMatrix_def {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) :
    optSystemMatrix M K ν ω =
      blockSystemMatrix (M.map Complex.ofReal) (optControlBlock M K ν ω) := rfl

private lemma optControlBlock_conjTranspose {n : Type*} {M K : Matrix n n ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    (optControlBlock M K ν ω)ᴴ =
      Real.sqrt ν •
        (K.map Complex.ofReal - (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal) := by
  ext i j; simp [optControlBlock_def, hM.apply, hK.apply, Complex.real_smul]; ring

/-- Explicit `2 × 2` block representation of `optSystemMatrix` for symmetric `M` and `K`. -/
theorem optSystemMatrix_eq_fromBlocks {n : Type*} {M K : Matrix n n ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    optSystemMatrix M K ν ω =
      fromBlocks (M.map Complex.ofReal)
        (-(Real.sqrt ν • (K.map Complex.ofReal -
          (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal)))
        (Real.sqrt ν • (K.map Complex.ofReal +
          (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal))
        (M.map Complex.ofReal) := by
  rw [optSystemMatrix_def, blockSystemMatrix_def, optControlBlock_conjTranspose hM hK ν ω,
    optControlBlock_def]

/-- Equivalence between `optSystemMatrix M K ν ω *ᵥ Sum.elim p q = Sum.elim 0 (M *ᵥ y_d)` and
the coupled discrete time-harmonic KKT optimality equations. -/
theorem optSystemMatrix_mulVec_eq_iff_kkt {n : Type*} [Fintype n]
    {M K : Matrix n n ℝ} (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) (p q yd : n → ℂ) :
    optSystemMatrix M K ν ω *ᵥ Sum.elim p q =
      Sum.elim (0 : n → ℂ) (M.map Complex.ofReal *ᵥ yd) ↔
      M.map Complex.ofReal *ᵥ p -
        Real.sqrt ν • ((K.map Complex.ofReal -
          (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal) *ᵥ q) = 0 ∧
      Real.sqrt ν • ((K.map Complex.ofReal +
          (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal) *ᵥ p) +
        M.map Complex.ofReal *ᵥ q = M.map Complex.ofReal *ᵥ yd := by
  rw [optSystemMatrix_def, blockSystemMatrix_mulVec, optControlBlock_conjTranspose hM hK ν ω,
    optControlBlock_def]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, smul_mulVec]
  rw [funext_iff, Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]

/-- Hermitian part identity `G + Gᴴ = (2 * √ν) • K` for `G = optControlBlock M K ν ω`. -/
theorem optControlBlock_add_conjTranspose {n : Type*} {M K : Matrix n n ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    optControlBlock M K ν ω + (optControlBlock M K ν ω)ᴴ =
      (2 * Real.sqrt ν) • K.map Complex.ofReal := by
  rw [optControlBlock_conjTranspose hM hK ν ω, optControlBlock_def, ← smul_add,
    add_add_sub_cancel, ← two_smul ℝ (K.map Complex.ofReal), smul_smul, mul_comm (Real.sqrt ν) 2]

/-- Skew-Hermitian difference `Gᴴ - G = (-2 i √ν ω) • M` for `G = optControlBlock M K ν ω`. -/
theorem optControlBlock_conjTranspose_sub {n : Type*} {M K : Matrix n n ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    (optControlBlock M K ν ω)ᴴ - optControlBlock M K ν ω =
      (-2 * Complex.I * Real.sqrt ν * Complex.ofReal ω) • M.map Complex.ofReal := by
  ext i j; simp [optControlBlock_def, hM.apply, hK.apply, Complex.real_smul]; ring

/-- When `M` is symmetric and `K` is positive semidefinite, `optControlBlock M K ν ω` is
accretive. -/
theorem isAccretive_optControlBlock {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.IsSymm) (hK : K.PosSemidef) (ν ω : ℝ) :
    (optControlBlock M K ν ω).IsAccretive := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose,
    optControlBlock_add_conjTranspose hM hK.isHermitian.isSymm ν ω]
  exact hK.map_ofReal.smul (mul_nonneg (by norm_num) (Real.sqrt_nonneg ν))

/-- When `M` is symmetric positive definite, `optSystemMatrix M K ν ω` is strictly accretive. -/
theorem isStrictlyAccretive_optSystemMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (ν ω : ℝ) :
    (optSystemMatrix M K ν ω).IsStrictlyAccretive :=
  isStrictlyAccretive_blockSystemMatrix hM.map_ofReal (optControlBlock M K ν ω)

/-- When `M` is symmetric positive definite, `optSystemMatrix M K ν ω` is invertible (`IsUnit`). -/
theorem isUnit_optSystemMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (ν ω : ℝ) :
    IsUnit (optSystemMatrix M K ν ω) :=
  isUnit_blockSystemMatrix hM.map_ofReal (optControlBlock M K ν ω)

end DiscreteSystem

/-! ### 3. Optimal control MPRESB and PRESB preconditioners -/

section OptimalPreconditioners

/-- Real MPRESB preconditioner `R = fromBlocks M (-√ν K) (√ν K) (M + 2 √ν K)` for the time-harmonic
optimal control system. -/
def optMpresbRealMatrix {n : Type*} (M K : Matrix n n ℝ) (ν : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks M (-(Real.sqrt ν • K)) (Real.sqrt ν • K) (M + (2 * Real.sqrt ν) • K)

/-- Definitional expansion of `optMpresbRealMatrix`. -/
theorem optMpresbRealMatrix_def {n : Type*} (M K : Matrix n n ℝ) (ν : ℝ) :
    optMpresbRealMatrix M K ν =
      fromBlocks M (-(Real.sqrt ν • K)) (Real.sqrt ν • K) (M + (2 * Real.sqrt ν) • K) := rfl

/-- `optMpresbRealMatrix M K ν` equals `presbRealMatrix M (Real.sqrt ν • K)`. -/
theorem optMpresbRealMatrix_eq_presbRealMatrix {n : Type*} (M K : Matrix n n ℝ) (ν : ℝ) :
    optMpresbRealMatrix M K ν = presbRealMatrix M (Real.sqrt ν • K) := by
  rw [optMpresbRealMatrix_def, presbRealMatrix_def, two_smul, ← add_smul, two_mul]

/-- Complexifying `optMpresbRealMatrix M K ν` recovers
`mpresbMatrix (M.map Complex.ofReal) (optControlBlock M K ν ω)`. -/
theorem optMpresbRealMatrix_map_ofReal_eq {n : Type*} {M K : Matrix n n ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    (optMpresbRealMatrix M K ν).map Complex.ofReal =
      mpresbMatrix (M.map Complex.ofReal) (optControlBlock M K ν ω) := by
  rw [optMpresbRealMatrix_def, mpresbMatrix_def, fromBlocks_map,
    optControlBlock_add_conjTranspose hM hK ν ω]
  have h12 : (-(Real.sqrt ν • K)).map Complex.ofReal =
      (-(1 / 2 : ℂ)) • ((2 * Real.sqrt ν) • K.map Complex.ofReal) := by
    ext i j; simp [Complex.real_smul]; ring
  have h21 : (Real.sqrt ν • K).map Complex.ofReal =
      (1 / 2 : ℂ) • ((2 * Real.sqrt ν) • K.map Complex.ofReal) := by
    ext i j; simp [Complex.real_smul]; ring
  have h22 : (M + (2 * Real.sqrt ν) • K).map Complex.ofReal =
      M.map Complex.ofReal + (2 * Real.sqrt ν) • K.map Complex.ofReal := by
    ext i j; simp [Complex.real_smul]
  rw [h12, h21, h22]

/-- Complex PRESB preconditioner `Q` for the time-harmonic optimal control system. -/
def optPresbMatrix {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (M.map Complex.ofReal)
    (-(Real.sqrt ν • (K.map Complex.ofReal -
      (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal)))
    (Real.sqrt ν • (K.map Complex.ofReal +
      (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal))
    (M.map Complex.ofReal + (2 * Real.sqrt ν) • K.map Complex.ofReal)

/-- Definitional expansion of `optPresbMatrix`. -/
theorem optPresbMatrix_def {n : Type*} (M K : Matrix n n ℝ) (ν ω : ℝ) :
    optPresbMatrix M K ν ω =
      fromBlocks (M.map Complex.ofReal)
        (-(Real.sqrt ν • (K.map Complex.ofReal -
          (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal)))
        (Real.sqrt ν • (K.map Complex.ofReal +
          (Complex.I * Complex.ofReal ω) • M.map Complex.ofReal))
        (M.map Complex.ofReal + (2 * Real.sqrt ν) • K.map Complex.ofReal) := rfl

/-- `optPresbMatrix M K ν ω` coincides with
`presbMatrix (M.map Complex.ofReal) (optControlBlock M K ν ω)`. -/
theorem optPresbMatrix_eq_presbMatrix {n : Type*} {M K : Matrix n n ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    optPresbMatrix M K ν ω =
      presbMatrix (M.map Complex.ofReal) (optControlBlock M K ν ω) := by
  rw [optPresbMatrix_def, presbMatrix_def, optControlBlock_conjTranspose hM hK ν ω,
    optControlBlock_def, add_assoc, ← smul_add, add_add_sub_cancel,
    ← two_smul ℝ (K.map Complex.ofReal), smul_smul, mul_comm (Real.sqrt ν) 2]

/-- Invertibility of `optMpresbRealMatrix M K ν` when `M` is SPD and `K` is PSD. -/
theorem isUnit_optMpresbRealMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) (ν : ℝ) :
    IsUnit (optMpresbRealMatrix M K ν) := by
  rw [optMpresbRealMatrix_eq_presbRealMatrix]
  exact isUnit_presbRealMatrix hM (hK.smul (Real.sqrt_nonneg ν))

/-- Invertibility of `optPresbMatrix M K ν ω` when `M` is SPD and `K` is PSD. -/
theorem isUnit_optPresbMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) (ν ω : ℝ) :
    IsUnit (optPresbMatrix M K ν ω) := by
  rw [optPresbMatrix_eq_presbMatrix hM.isHermitian.isSymm hK.isHermitian.isSymm ν ω]
  exact isUnit_presbMatrix hM.map_ofReal
    (isAccretive_optControlBlock hM.isHermitian.isSymm hK ν ω)

end OptimalPreconditioners

/-! ### 4. Theorem 2 spectral bounds and negative-`ω` erratum repair -/

section SpectralClustering

/-- Transformed stiffness matrix `S = M⁻¹/² K M⁻¹/²`. -/
def transformedStiffness {n : Type*} [Fintype n] [DecidableEq n]
    (M K : Matrix n n ℝ) : Matrix n n ℝ :=
  (CFC.sqrt M)⁻¹ * K * (CFC.sqrt M)⁻¹

/-- Definitional expansion of `transformedStiffness`. -/
theorem transformedStiffness_def {n : Type*} [Fintype n] [DecidableEq n]
    (M K : Matrix n n ℝ) :
    transformedStiffness M K = (CFC.sqrt M)⁻¹ * K * (CFC.sqrt M)⁻¹ := rfl

private lemma isSymm_inv_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : ((CFC.sqrt M)⁻¹).IsSymm := by
  have hsymm : (CFC.sqrt M).IsSymm := (CFC.sqrt_nonneg M).posSemidef.isHermitian.isSymm
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]

private lemma isUnit_cfc_sqrt_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : IsUnit (CFC.sqrt M) := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M := by rw [← sq]; exact CFC.sq_sqrt M
  exact isUnit_of_mul_isUnit_left (hsq.symm ▸ hM.isUnit)

/-- `transformedStiffness M K` is real symmetric whenever `K` is symmetric. -/
theorem isSymm_transformedStiffness {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {K : Matrix n n ℝ} (hK : K.IsSymm) :
    (transformedStiffness M K).IsSymm := by
  rw [transformedStiffness_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_inv_cfc_sqrt M).eq, hK.eq, Matrix.mul_assoc]

/-- `transformedStiffness M K` is positive semidefinite whenever `K` is PSD. -/
theorem posSemidef_transformedStiffness {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    (transformedStiffness M K).PosSemidef := by
  rw [transformedStiffness_def]
  have hH : ((CFC.sqrt M)⁻¹)ᴴ = (CFC.sqrt M)⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_inv_cfc_sqrt M)).eq
  simpa only [hH] using hK.conjTranspose_mul_mul_same (CFC.sqrt M)⁻¹

/-- `transformedStiffness M K` is positive definite when both `M` and `K` are SPD. -/
theorem posDef_transformedStiffness {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosDef) :
    (transformedStiffness M K).PosDef := by
  rw [transformedStiffness_def]
  have hH : ((CFC.sqrt M)⁻¹)ᴴ = (CFC.sqrt M)⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_inv_cfc_sqrt M)).eq
  have hdet : IsUnit (CFC.sqrt M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt_of_posDef hM)
  have hinj : Function.Injective ((CFC.sqrt M)⁻¹ *ᵥ ·) := fun x y hxy ↦ by
    have h1 := congrArg (CFC.sqrt M *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] using h1
  simpa only [hH] using hK.conjTranspose_mul_mul_same hinj

/-- On a nonempty finite index type, `0 ≤ λ_min(S)` for `S = transformedStiffness M K`. -/
theorem minEigenvalue_transformedStiffness_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (M : Matrix n n ℝ) {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    0 ≤ (isSymm_transformedStiffness M hK.isHermitian.isSymm).minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ :=
    (isSymm_transformedStiffness M hK.isHermitian.isSymm).exists_unit_eigenvector_minEigenvalue
  have hpsd := (posSemidef_transformedStiffness M hK).dotProduct_mulVec_nonneg v
  rw [star_trivial, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpsd
  exact hpsd

/-- `M + √ν K` is symmetric positive definite whenever `M` is SPD and `K` is PSD. -/
theorem posDef_mass_add_sqrt_stiffness {n : Type*}
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) (ν : ℝ) :
    (M + Real.sqrt ν • K).PosDef :=
  hM.add_posSemidef (hK.smul (Real.sqrt_nonneg ν))

private lemma mpresb_inv_mul_presb_branch {n : Type*} [Fintype n] [DecidableEq n]
    {F G : Matrix n n ℂ} (hF : F.PosDef) (hG : G.IsAccretive) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((mpresbMatrix F G)⁻¹ * presbMatrix F G)) :
    let H : Matrix n n ℂ := F + (1 / 2 : ℂ) • (G + Gᴴ)
    ∃ x : n → ℂ, x ≠ 0 ∧
      ((F + G) *ᵥ x = lam • (H *ᵥ x) ∨ (F + Gᴴ) *ᵥ x = lam • (H *ᵥ x)) := by
  intro H
  obtain ⟨v, hv, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  have hRdet : IsUnit (mpresbMatrix F G).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mpresbMatrix hF hG)
  have hQR : presbMatrix F G *ᵥ v = lam • (mpresbMatrix F G *ᵥ v) := by
    have hmul := congrArg ((mpresbMatrix F G) *ᵥ ·) heig
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul,
      mulVec_smul] at hmul
  rw [presbMatrix_eq_factorization, mpresbMatrix_eq_factorization] at hQR
  let u : n ⊕ n → ℂ := unitUpperBlock n *ᵥ v
  have hu : u ≠ 0 := fun hu0 ↦ hv <| by
    have hmul := congrArg ((invUnitUpperBlock n) *ᵥ ·) hu0
    simpa [u, mulVec_mulVec, invUnitUpperBlock_mul_unitUpperBlock, one_mulVec] using hmul
  have hfac : presbFactorMatrix F G *ᵥ u = lam • (mpresbFactorMatrix F G *ᵥ u) := by
    have h1 : invUnitUpperBlock n *ᵥ (presbFactorMatrix F G *ᵥ u) =
        invUnitUpperBlock n *ᵥ (lam • (mpresbFactorMatrix F G *ᵥ u)) := by
      simpa [u, mulVec_mulVec, Matrix.mul_assoc, mulVec_smul] using hQR
    have hmul := congrArg ((unitUpperBlock n) *ᵥ ·) h1
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, unitUpperBlock_mul_invUnitUpperBlock,
      one_mulVec] using hmul
  by_cases hu1 : u ∘ Sum.inl = 0
  · have hu2 : u ∘ Sum.inr ≠ 0 := fun hu20 ↦ hu <| funext fun i ↦ by
      cases i with
      | inl i => exact congrFun hu1 i
      | inr i => exact congrFun hu20 i
    refine ⟨u ∘ Sum.inr, hu2, Or.inr (funext fun i ↦ ?_)⟩
    have h2 := congrFun hfac (Sum.inr i)
    simp only [presbFactorMatrix_def, mpresbFactorMatrix_def, fromBlocks_mulVec, Sum.elim_inr,
      Pi.smul_apply, hu1, mulVec_zero, zero_add] at h2
    exact h2
  · refine ⟨u ∘ Sum.inl, hu1, Or.inl (funext fun i ↦ ?_)⟩
    have h1 := congrFun hfac (Sum.inl i)
    simp only [presbFactorMatrix_def, mpresbFactorMatrix_def, fromBlocks_mulVec, Sum.elim_inl,
      Pi.smul_apply, zero_mulVec, add_zero] at h1
    exact h1

private lemma rayleigh_transform_identities {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (ν : ℝ) {x : n → ℂ} (hx : x ≠ 0) :
    let y : n → ℂ := ((CFC.sqrt M).map Complex.ofReal) *ᵥ x
    y ≠ 0 ∧
      complexQuadForm M x = complexNormSq y ∧
      complexQuadForm (M + Real.sqrt ν • K) x =
        complexNormSq y *
          (1 + Real.sqrt ν * complexRayleighQuotient (transformedStiffness M K) y) := by
  intro y
  let R : Matrix n n ℝ := CFC.sqrt M
  let RC : Matrix n n ℂ := R.map Complex.ofReal
  have hR_unit : IsUnit R := isUnit_cfc_sqrt_of_posDef hM
  have hRC_det : IsUnit RC.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_map_ofReal_iff.mpr hR_unit)
  have hy : y ≠ 0 := fun hy0 ↦ hx <| by
    have hmul := congrArg (RC⁻¹ *ᵥ ·) hy0
    dsimp only [y, RC] at hmul
    rwa [mulVec_mulVec, nonsing_inv_mul _ hRC_det, one_mulVec, mulVec_zero] at hmul
  have hR_symm : R.IsSymm := (CFC.sqrt_nonneg M).posSemidef.isHermitian.isSymm
  have hRC_herm : RCᴴ = RC := (Matrix.isHermitian_iff_isSymm.mpr hR_symm).map_ofReal.eq
  have hR_sq : R * R = M := by rw [← sq]; exact CFC.sq_sqrt M
  have hRC_sq : RC * RC = M.map Complex.ofReal := by
    rw [show RC * RC = (Complex.ofRealHom.mapMatrix R) * (Complex.ofRealHom.mapMatrix R) from rfl,
      ← map_mul, hR_sq]
    rfl
  have hquadM : complexQuadForm M x = complexNormSq y := by
    have hstar : star y ⬝ᵥ y = star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x) := by
      calc star y ⬝ᵥ y = (star x ᵥ* RCᴴ) ⬝ᵥ (RC *ᵥ x) := by
            dsimp only [y, RC]; rw [Matrix.star_mulVec]
        _ = (star x ᵥ* (RCᴴ * RC)) ⬝ᵥ x := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        _ = star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x) := by
            rw [← Matrix.dotProduct_mulVec, hRC_herm, hRC_sq]
    rw [complexQuadForm_def, ← hstar, star_dotProduct_self_eq_ofReal_complexNormSq,
      Complex.ofReal_re]
  have hRC_inv : RC⁻¹ = Complex.ofRealHom.mapMatrix R⁻¹ := Matrix.inv_map_ofReal hR_unit
  have hquadK : complexQuadForm K x = complexQuadForm (transformedStiffness M K) y := by
    have hSC : (transformedStiffness M K).map Complex.ofReal =
        RC⁻¹ * K.map Complex.ofReal * RC⁻¹ := by
      rw [transformedStiffness_def]
      change Complex.ofRealHom.mapMatrix (R⁻¹ * K * R⁻¹) = _
      rw [map_mul, map_mul, ← hRC_inv]
      rfl
    have hstar : star y ⬝ᵥ (((transformedStiffness M K).map Complex.ofReal) *ᵥ y) =
        star x ⬝ᵥ ((K.map Complex.ofReal) *ᵥ x) := by
      calc star y ⬝ᵥ (((transformedStiffness M K).map Complex.ofReal) *ᵥ y)
          = (star x ᵥ* RCᴴ) ⬝ᵥ ((RC⁻¹ * K.map Complex.ofReal * RC⁻¹) *ᵥ (RC *ᵥ x)) := by
            dsimp only [y, RC]; rw [hSC, Matrix.star_mulVec]
        _ = (star x ᵥ* (RC * (RC⁻¹ * K.map Complex.ofReal * (RC⁻¹ * RC)))) ⬝ᵥ x := by
            rw [hRC_herm, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        _ = star x ⬝ᵥ ((K.map Complex.ofReal) *ᵥ x) := by
            rw [nonsing_inv_mul _ hRC_det, Matrix.mul_one, ← Matrix.mul_assoc,
              mul_nonsing_inv _ hRC_det, Matrix.one_mul, ← Matrix.dotProduct_mulVec]
    rw [complexQuadForm_def, complexQuadForm_def, hstar]
  have hlin : complexQuadForm (M + Real.sqrt ν • K) x =
      complexQuadForm M x + Real.sqrt ν * complexQuadForm K x := by
    have hmap : (M + Real.sqrt ν • K).map Complex.ofReal =
        M.map Complex.ofReal + Real.sqrt ν • K.map Complex.ofReal := by
      ext i j; simp [Complex.real_smul]
    rw [complexQuadForm_def, hmap, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, complexQuadForm_def, complexQuadForm_def]
  have hnorm_ne : complexNormSq y ≠ 0 := (complexNormSq_pos_iff.mpr hy).ne'
  refine ⟨hy, hquadM, ?_⟩
  rw [hlin, hquadM, hquadK, complexRayleighQuotient_def]
  field_simp [hnorm_ne]

/-- **Theorem 2 (`\label{Thm3}`, repaired for general `ω ∈ ℝ`)**: for `M` SPD, `K` PSD, and any
`ν, ω : ℝ`, every eigenvalue `λ` of `R⁻¹ Q` satisfies `Re(λ) = 1` and
`√ν |ω| / (1 + √ν λ_max(S)) ≤ |Im(λ)| ≤ √ν |ω| / (1 + √ν λ_min(S))`, where `S = M⁻¹/² K M⁻¹/²`.
-/
theorem opt_mpresb_inv_mul_presb_eigenvalue_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) (ν ω : ℝ) {lam : ℂ}
    (hlam : lam ∈
      spectrum ℂ (((optMpresbRealMatrix M K ν).map Complex.ofReal)⁻¹ *
        optPresbMatrix M K ν ω)) :
    lam.re = 1 ∧
      Real.sqrt ν * |ω| /
        (1 + Real.sqrt ν * (isSymm_transformedStiffness M hK.isHermitian.isSymm).maxEigenvalue) ≤
        |lam.im| ∧
      |lam.im| ≤
        Real.sqrt ν * |ω| /
          (1 + Real.sqrt ν *
            (isSymm_transformedStiffness M hK.isHermitian.isSymm).minEigenvalue) := by
  let F : Matrix n n ℂ := M.map Complex.ofReal
  let G : Matrix n n ℂ := optControlBlock M K ν ω
  let H : Matrix n n ℂ := F + (1 / 2 : ℂ) • (G + Gᴴ)
  have hMs : M.IsSymm := hM.isHermitian.isSymm
  have hKs : K.IsSymm := hK.isHermitian.isSymm
  rw [optMpresbRealMatrix_map_ofReal_eq hMs hKs ν ω,
    optPresbMatrix_eq_presbMatrix hMs hKs ν ω] at hlam
  obtain ⟨x, hx, hbranch⟩ := mpresb_inv_mul_presb_branch hM.map_ofReal
    (isAccretive_optControlBlock hMs hK ν ω) hlam
  have : Nonempty n := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hx (Subsingleton.elim x 0)
  have hH_eq : H = (M + Real.sqrt ν • K).map Complex.ofReal := by
    dsimp only [H, F, G]; rw [optControlBlock_add_conjTranspose hMs hKs ν ω]
    ext i j; simp [Complex.real_smul]; ring
  have hA_pd : (M + Real.sqrt ν • K).PosDef := posDef_mass_add_sqrt_stiffness hM hK ν
  let num : ℝ := complexQuadForm M x
  let denom : ℝ := complexQuadForm (M + Real.sqrt ν • K) x
  have hnum_pos : 0 < num := hM.complexQuadForm_pos hx
  have hdenom_pos : 0 < denom := hA_pd.complexQuadForm_pos hx
  have hstarH : star x ⬝ᵥ (H *ᵥ x) = (denom : ℂ) := by
    rw [hH_eq]; exact hA_pd.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal x
  have hstarGdiff : star x ⬝ᵥ ((Gᴴ - G) *ᵥ x) =
      (-2 * Complex.I * Real.sqrt ν * Complex.ofReal ω) * (num : ℂ) := by
    dsimp only [G, num]
    rw [optControlBlock_conjTranspose_sub hMs hKs ν ω, smul_mulVec, dotProduct_smul,
      smul_eq_mul, hMs.star_dotProduct_map_ofReal_mulVec_eq_ofReal x]
  have hlam_cases :
      lam = 1 + Complex.I * ((Real.sqrt ν * ω * num / denom : ℝ) : ℂ) ∨
      lam = 1 - Complex.I * ((Real.sqrt ν * ω * num / denom : ℝ) : ℂ) := by
    have hdenom_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
    rcases hbranch with h1 | h2
    · left
      have hdot := congrArg (star x ⬝ᵥ ·) h1
      have hsplit : F + G = H - (1 / 2 : ℂ) • (Gᴴ - G) := by
        dsimp only [H]; ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsplit, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_smul, smul_eq_mul, hstarH, hstarGdiff] at hdot
      apply mul_right_cancel₀ hdenom_ne; rw [← hdot]; push_cast; field_simp [hdenom_ne]; ring
    · right
      have hdot := congrArg (star x ⬝ᵥ ·) h2
      have hsplit : F + Gᴴ = H + (1 / 2 : ℂ) • (Gᴴ - G) := by
        dsimp only [H]; ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsplit, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_smul, smul_eq_mul, hstarH, hstarGdiff] at hdot
      apply mul_right_cancel₀ hdenom_ne; rw [← hdot]; push_cast; field_simp [hdenom_ne]; ring
  have hre : lam.re = 1 := by rcases hlam_cases with rfl | rfl <;> simp
  have him_abs : |lam.im| = |Real.sqrt ν * ω * num / denom| := by
    rcases hlam_cases with rfl | rfl <;> simp
  obtain ⟨hy, hquadM, hquadA⟩ := rayleigh_transform_identities hM ν hx
  set y : n → ℂ := ((CFC.sqrt M).map Complex.ofReal) *ᵥ x
  set S : Matrix n n ℝ := transformedStiffness M K
  have hS_symm : S.IsSymm := isSymm_transformedStiffness M hKs
  have hray_mem :
      complexRayleighQuotient S y ∈ Set.Icc hS_symm.minEigenvalue hS_symm.maxEigenvalue :=
    hS_symm.complexRayleighQuotient_mem_Icc hy
  have hmin_nn : 0 ≤ hS_symm.minEigenvalue := minEigenvalue_transformedStiffness_nonneg M hK
  have hsqrt_nn : 0 ≤ Real.sqrt ν := Real.sqrt_nonneg ν
  have hnorm_pos : 0 < complexNormSq y := complexNormSq_pos_iff.mpr hy
  have hden_lo : 0 < 1 + Real.sqrt ν * hS_symm.minEigenvalue := by nlinarith
  have hden_mid_le_hi :
      1 + Real.sqrt ν * complexRayleighQuotient S y ≤ 1 + Real.sqrt ν * hS_symm.maxEigenvalue := by
    nlinarith [hray_mem.2]
  have hden_lo_le_mid :
      1 + Real.sqrt ν * hS_symm.minEigenvalue ≤ 1 + Real.sqrt ν * complexRayleighQuotient S y := by
    nlinarith [hray_mem.1]
  have hden_mid_pos : 0 < 1 + Real.sqrt ν * complexRayleighQuotient S y :=
    lt_of_lt_of_le hden_lo hden_lo_le_mid
  have hnum_den : num / denom = 1 / (1 + Real.sqrt ν * complexRayleighQuotient S y) := by
    dsimp only [num, denom]; rw [hquadM, hquadA]; field_simp [hnorm_pos.ne', hden_mid_pos.ne']
  have him_eq : |lam.im| =
      Real.sqrt ν * |ω| / (1 + Real.sqrt ν * complexRayleighQuotient S y) := by
    rw [him_abs, mul_div_assoc, abs_mul, abs_mul, abs_of_nonneg hsqrt_nn,
      abs_of_pos (div_pos hnum_pos hdenom_pos), hnum_den, mul_one_div]
  have htop_nn : 0 ≤ Real.sqrt ν * |ω| := mul_nonneg hsqrt_nn (abs_nonneg ω)
  refine ⟨hre, ?_, ?_⟩
  · rw [him_eq]; exact div_le_div_of_nonneg_left htop_nn hden_mid_pos hden_mid_le_hi
  · rw [him_eq]; exact div_le_div_of_nonneg_left htop_nn hden_lo hden_lo_le_mid

/-- Exact printed eigenvalue bounds of Theorem 2 under the nonnegative frequency
assumption `0 ≤ ω`. -/
theorem opt_mpresb_inv_mul_presb_eigenvalue_bounds_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) (ν : ℝ)
    {ω : ℝ} (hω : 0 ≤ ω) {lam : ℂ}
    (hlam : lam ∈
      spectrum ℂ (((optMpresbRealMatrix M K ν).map Complex.ofReal)⁻¹ *
        optPresbMatrix M K ν ω)) :
    lam.re = 1 ∧
      Real.sqrt ν * ω /
        (1 + Real.sqrt ν * (isSymm_transformedStiffness M hK.isHermitian.isSymm).maxEigenvalue) ≤
        |lam.im| ∧
      |lam.im| ≤
        Real.sqrt ν * ω /
          (1 + Real.sqrt ν *
            (isSymm_transformedStiffness M hK.isHermitian.isSymm).minEigenvalue) := by
  simpa only [abs_of_nonneg hω] using
    opt_mpresb_inv_mul_presb_eigenvalue_bounds hM hK ν ω hlam

/-- **Erratum counterexample for Theorem 2 when `ω < 0`**: on `Fin 1` with
`M = 1`, `K = 1`, `ν = 1`, and `ω = -1`, `R⁻¹ Q` has eigenvalue `λ = 1 + i / 2` with
`|Im(λ)| = 1 / 2`, whereas the printed upper bound `√ν ω / (1 + √ν λ_min(S))` is strictly
negative. -/
theorem erratum_thm3_neg_omega_counterexample :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      ∃ lam ∈
        spectrum ℂ
          (((optMpresbRealMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1).map Complex.ofReal)⁻¹ *
            optPresbMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (-1)),
        lam.re = 1 ∧
          |lam.im| = 1 / 2 ∧
          (Real.sqrt 1 * (-1)) /
              (1 + Real.sqrt 1 *
                (isSymm_transformedStiffness (1 : Matrix (Fin 1) (Fin 1) ℝ)
                  Matrix.PosDef.one.posSemidef.isHermitian.isSymm).minEigenvalue) < |lam.im| := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hmin_nn :
      0 ≤ (isSymm_transformedStiffness (1 : Matrix (Fin 1) (Fin 1) ℝ)
        h1.posSemidef.isHermitian.isSymm).minEigenvalue :=
    minEigenvalue_transformedStiffness_nonneg 1 h1.posSemidef
  refine ⟨h1, h1, 1 + Complex.I * (1 / 2 : ℂ), ?_, by simp, by simp, ?_⟩
  · rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
    have hv : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 (Sum.inr 0); simp [v] at h
    have hRdet :
        IsUnit
          ((optMpresbRealMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1).map Complex.ofReal).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.isUnit_map_ofReal_iff.mpr (isUnit_optMpresbRealMatrix h1 h1.posSemidef 1))
    refine ⟨v, hv, ?_⟩
    have hQR :
        optPresbMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (-1) *ᵥ v =
          (1 + Complex.I * (1 / 2 : ℂ)) •
            (((optMpresbRealMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1).map Complex.ofReal) *ᵥ
              v) := by
      ext i
      rcases i with i | i <;> fin_cases i
      · simp [v, optPresbMatrix_def, optMpresbRealMatrix_def, two_smul, mulVec, dotProduct]; ring
      · simp [v, optPresbMatrix_def, optMpresbRealMatrix_def, two_smul, mulVec, dotProduct]; ring
    have hmul := congrArg
      (((optMpresbRealMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1).map Complex.ofReal)⁻¹ *ᵥ ·) hQR
    rw [mulVec_smul] at hmul
    nth_rw 2 [mulVec_mulVec] at hmul
    rw [nonsing_inv_mul _ hRdet, one_mulVec] at hmul
    rw [← mulVec_mulVec]
    exact hmul
  · have hneg : (Real.sqrt 1 * (-1)) /
        (1 + Real.sqrt 1 *
          (isSymm_transformedStiffness (1 : Matrix (Fin 1) (Fin 1) ℝ)
            h1.posSemidef.isHermitian.isSymm).minEigenvalue) < 0 := by
      rw [Real.sqrt_one, one_mul, one_mul]
      exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
    refine lt_trans hneg ?_
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    norm_num

end SpectralClustering

/-! ### 5. Algorithm 1 three-step MPRESB preconditioner solve -/

section Algorithm1

/-- Three-step solve (`Algorithm 1`) for `optMpresbRealMatrix M K ν *ᵥ [r; s] = [p; q]`:
1. `u := (M + √ν K)⁻¹ *ᵥ (p + q)`,
2. `s := (M + √ν K)⁻¹ *ᵥ (q - √ν K *ᵥ u)`,
3. `r := u - s`. -/
def mpresbAlg1Step {n : Type*} [Fintype n] [DecidableEq n]
    (M K : Matrix n n ℝ) (ν : ℝ) (p q : n → ℝ) : (n → ℝ) × (n → ℝ) :=
  let A := M + Real.sqrt ν • K
  let u := A⁻¹ *ᵥ (p + q)
  let s := A⁻¹ *ᵥ (q - (Real.sqrt ν • K) *ᵥ u)
  (u - s, s)

/-- Definitional expansion of `mpresbAlg1Step`. -/
theorem mpresbAlg1Step_def {n : Type*} [Fintype n] [DecidableEq n]
    (M K : Matrix n n ℝ) (ν : ℝ) (p q : n → ℝ) :
    mpresbAlg1Step M K ν p q =
      let A := M + Real.sqrt ν • K
      let u := A⁻¹ *ᵥ (p + q)
      let s := A⁻¹ *ᵥ (q - (Real.sqrt ν • K) *ᵥ u)
      (u - s, s) := rfl

/-- Exactness and uniqueness of the three-step `Algorithm 1` solver for
`optMpresbRealMatrix M K ν *ᵥ Sum.elim r s = Sum.elim p q`. -/
theorem mpresbAlg1Step_spec {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) (ν : ℝ) (p q : n → ℝ) :
    optMpresbRealMatrix M K ν *ᵥ
        Sum.elim (mpresbAlg1Step M K ν p q).1 (mpresbAlg1Step M K ν p q).2 =
      Sum.elim p q ∧
    ∀ r' s' : n → ℝ,
      optMpresbRealMatrix M K ν *ᵥ Sum.elim r' s' = Sum.elim p q →
        (r', s') = mpresbAlg1Step M K ν p q := by
  let B : Matrix n n ℝ := Real.sqrt ν • K
  let A : Matrix n n ℝ := M + B
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_mass_add_sqrt_stiffness hM hK ν).isUnit
  have hAAinv : ∀ w : n → ℝ, A *ᵥ (A⁻¹ *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, mul_nonsing_inv _ hAdet, one_mulVec]
  have hAinvA : ∀ w : n → ℝ, A⁻¹ *ᵥ (A *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, nonsing_inv_mul _ hAdet, one_mulVec]
  let u : n → ℝ := A⁻¹ *ᵥ (p + q)
  let s : n → ℝ := A⁻¹ *ᵥ (q - B *ᵥ u)
  let r : n → ℝ := u - s
  have hAu : A *ᵥ u = p + q := hAAinv (p + q)
  have hAs : A *ᵥ s = q - B *ᵥ u := hAAinv (q - B *ᵥ u)
  have hM_eq : M = A - B := (add_sub_cancel_right M B).symm
  have hM2B_eq : M + (2 * Real.sqrt ν) • K = A + B := by
    dsimp only [A, B]; rw [add_assoc]; congr 1; rw [two_mul, add_smul]
  refine ⟨?_, ?_⟩
  · have hrow1 : M *ᵥ r - B *ᵥ s = p := by
      rw [hM_eq, sub_mulVec]; dsimp only [r]; rw [mulVec_sub, mulVec_sub, hAu, hAs]; abel
    have hrow2 : B *ᵥ r + (M + (2 * Real.sqrt ν) • K) *ᵥ s = q := by
      rw [hM2B_eq, add_mulVec]; dsimp only [r]; rw [mulVec_sub, hAs]; abel
    rw [mpresbAlg1Step_def, optMpresbRealMatrix_def, fromBlocks_mulVec]
    dsimp only
    change Sum.elim (M *ᵥ r + (-B) *ᵥ s) (B *ᵥ r + (M + (2 * Real.sqrt ν) • K) *ᵥ s) =
      Sum.elim p q
    rw [neg_mulVec, ← sub_eq_add_neg, hrow1, hrow2]
  · intro r' s' hsys
    have h1 : A *ᵥ r' - B *ᵥ r' - B *ᵥ s' = p := by
      have h1' : M *ᵥ r' - B *ᵥ s' = p := funext fun i ↦ by
        simpa [optMpresbRealMatrix_def, fromBlocks_mulVec, neg_mulVec, ← sub_eq_add_neg, B]
          using congrFun hsys (Sum.inl i)
      rwa [hM_eq, sub_mulVec] at h1'
    have h2 : B *ᵥ r' + (A *ᵥ s' + B *ᵥ s') = q := by
      have h2' : B *ᵥ r' + (M + (2 * Real.sqrt ν) • K) *ᵥ s' = q := funext fun i ↦ by
        simpa [optMpresbRealMatrix_def, fromBlocks_mulVec, B] using congrFun hsys (Sum.inr i)
      rwa [hM2B_eq, add_mulVec] at h2'
    have hsum : A *ᵥ (r' + s') = p + q := by
      rw [mulVec_add]
      calc A *ᵥ r' + A *ᵥ s'
          = (A *ᵥ r' - B *ᵥ r' - B *ᵥ s') + (B *ᵥ r' + (A *ᵥ s' + B *ᵥ s')) := by abel
        _ = p + q := by rw [h1, h2]
    have hu' : r' + s' = u := by
      calc r' + s' = A⁻¹ *ᵥ (A *ᵥ (r' + s')) := (hAinvA (r' + s')).symm
        _ = u := by rw [hsum]
    have hAs' : A *ᵥ s' = q - B *ᵥ u := by
      rw [← hu', mulVec_add]
      calc A *ᵥ s'
          = (B *ᵥ r' + (A *ᵥ s' + B *ᵥ s')) - (B *ᵥ r' + B *ᵥ s') := by abel
        _ = q - (B *ᵥ r' + B *ᵥ s') := by rw [h2]
    have hs' : s' = s := by
      calc s' = A⁻¹ *ᵥ (A *ᵥ s') := (hAinvA s').symm
        _ = s := by rw [hAs']
    have hr' : r' = r := by
      calc r' = (r' + s') - s' := (add_sub_cancel_right r' s').symm
        _ = r := by rw [hu', hs']
    rw [mpresbAlg1Step_def, hr', hs']

end Algorithm1

end Papers.arxiv_2402_11184
