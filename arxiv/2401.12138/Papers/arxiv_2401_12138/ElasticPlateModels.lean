/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.DiscreteErrorMeasures
public import Papers.arxiv_2401_12138.GPOpInfFramework

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5.2.3: Semi-Discrete 3D Linear Elastic Cantilever Plate

Formalization of Section 5.2.3 (lines 1434–1540) of Yuwei Geng, Jasdeep Singh, Lili Ju,
Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order
Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **Semi-discrete cantilever plate energy, gradient, and properties (L1437–1466)**:
  `Papers.«arxiv-2401.12138».plateEnergyMatrix`, `Papers.«arxiv-2401.12138».plateH`,
  `Papers.«arxiv-2401.12138».plateGradH`, `Papers.«arxiv-2401.12138».plateH_eq_quadraticForm`,
  `Papers.«arxiv-2401.12138».plateGradH_eq_mulVec`,
  `Papers.«arxiv-2401.12138».plateEnergyMatrix_isSymm`,
  `Papers.«arxiv-2401.12138».plateEnergyMatrix_posDef`,
  `Papers.«arxiv-2401.12138».plateH_nonneg`, `Papers.«arxiv-2401.12138».hasFDerivAt_plateH`,
  `Papers.«arxiv-2401.12138».isQLipschitz_plateGradH`,
  `Papers.«arxiv-2401.12138».plate_fomRhs_eq`,
  `Papers.«arxiv-2401.12138».isPortHamiltonian_plate`.
- **FOM / *SP-G* / *GP-OpInf* energy conservation and a priori error bound (L1479–1540)**:
  `Papers.«arxiv-2401.12138».plate_fom_conserves_H`,
  `Papers.«arxiv-2401.12138».plate_spg_conserves_H`,
  `Papers.«arxiv-2401.12138».plate_gpOpInf_conserves_H`,
  `Papers.«arxiv-2401.12138».plate_gpOpInf_error_bound`,
  `Papers.«arxiv-2401.12138».plate_gpOpInf_error_bound_rom`.
- **Non-degenerate witness**:
  `Papers.«arxiv-2401.12138».plate_fom_spg_gradProj_witness_fin_four`.

## Source correspondence

- `manuscript_R1.tex`, Section 5.2.3 (L1434–1540), strictly before
  `\end{document}`:
  - L1437–1466: `plateEnergyMatrix`, `plateH`, `plateGradH`, `plate_fomRhs_eq`,
    `plate_fom_conserves_H`.
  - L1479–1540: `plate_spg_conserves_H`, `plate_gpOpInf_conserves_H`,
    `plate_gpOpInf_error_bound`, `plate_gpOpInf_error_bound_rom` (explaining independence from
    `discreteGradProjErrorMeasure`, L1534–1537).
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2401_12138

/-! ### 1. Semi-Discrete 3D Linear Elastic Cantilever Plate -/

section CantileverPlate

private lemma fromBlocks_diag_mulVec {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ ℝ) (B : Matrix n₂ n₂ ℝ) (y : n₁ ⊕ n₂ → ℝ) :
    Matrix.fromBlocks A 0 0 B *ᵥ y = Sum.elim (A *ᵥ (y ∘ Sum.inl)) (B *ᵥ (y ∘ Sum.inr)) := by
  conv_lhs => rw [show y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) from by ext (i | i) <;> rfl]
  rw [fromBlocks_mulVec, zero_mulVec, add_zero, zero_mulVec, zero_add]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma dotProduct_fromBlocks_diag_mulVec {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ ℝ) (B : Matrix n₂ n₂ ℝ) (y : n₁ ⊕ n₂ → ℝ) :
    y ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ y =
      (y ∘ Sum.inl) ⬝ᵥ A *ᵥ (y ∘ Sum.inl) + (y ∘ Sum.inr) ⬝ᵥ B *ᵥ (y ∘ Sum.inr) := by
  rw [fromBlocks_diag_mulVec]
  conv_lhs =>
    arg 1
    rw [show y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) from by ext (i | i) <;> rfl]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Block energy matrix `Matrix.fromBlocks K 0 0 M⁻¹` of the semi-discrete 3D linear elastic
cantilever plate. -/
def plateEnergyMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks K 0 0 M⁻¹

/-- Definitional expansion of `Papers.«arxiv-2401.12138».plateEnergyMatrix`. -/
theorem plateEnergyMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ) :
    plateEnergyMatrix K M = Matrix.fromBlocks K 0 0 M⁻¹ := by
  rfl

/-- Discrete Hamiltonian `H(u, v) = (1 / 2) (uᵀ K u + vᵀ M⁻¹ v)` of the semi-discrete cantilever
plate. -/
def plateH {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ)
    (y : ι ⊕ ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((y ∘ Sum.inl) ⬝ᵥ K *ᵥ (y ∘ Sum.inl) + (y ∘ Sum.inr) ⬝ᵥ M⁻¹ *ᵥ (y ∘ Sum.inr))

/-- Definitional expansion of `Papers.«arxiv-2401.12138».plateH`. -/
theorem plateH_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ)
    (y : ι ⊕ ι → ℝ) :
    plateH K M y =
      (1 / 2 : ℝ) *
        ((y ∘ Sum.inl) ⬝ᵥ K *ᵥ (y ∘ Sum.inl) + (y ∘ Sum.inr) ⬝ᵥ M⁻¹ *ᵥ (y ∘ Sum.inr)) := by
  rfl

/-- Gradient `\nabla H(u, v) = (K u, M⁻¹ v)` of `Papers.«arxiv-2401.12138».plateH`. -/
def plateGradH {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ)
    (y : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (K *ᵥ (y ∘ Sum.inl)) (M⁻¹ *ᵥ (y ∘ Sum.inr))

/-- Definitional expansion of `Papers.«arxiv-2401.12138».plateGradH`. -/
theorem plateGradH_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ)
    (y : ι ⊕ ι → ℝ) :
    plateGradH K M y = Sum.elim (K *ᵥ (y ∘ Sum.inl)) (M⁻¹ *ᵥ (y ∘ Sum.inr)) := by
  rfl

@[simp, grind =] theorem plateGradH_apply_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K M : Matrix ι ι ℝ) (y : ι ⊕ ι → ℝ) (i : ι) :
    plateGradH K M y (Sum.inl i) = (K *ᵥ (y ∘ Sum.inl)) i := by
  rfl

@[simp, grind =] theorem plateGradH_apply_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K M : Matrix ι ι ℝ) (y : ι ⊕ ι → ℝ) (i : ι) :
    plateGradH K M y (Sum.inr i) = (M⁻¹ *ᵥ (y ∘ Sum.inr)) i := by
  rfl

/-- Quadratic-form identity `plateH K M y = (1 / 2) * (y ⬝ᵥ plateEnergyMatrix K M *ᵥ y)`. -/
theorem plateH_eq_quadraticForm {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ)
    (y : ι ⊕ ι → ℝ) :
    plateH K M y = (1 / 2 : ℝ) * (y ⬝ᵥ plateEnergyMatrix K M *ᵥ y) := by
  rw [plateEnergyMatrix_def, dotProduct_fromBlocks_diag_mulVec, plateH_def]

/-- Matrix-vector representation `plateGradH K M y = plateEnergyMatrix K M *ᵥ y`. -/
theorem plateGradH_eq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ)
    (y : ι ⊕ ι → ℝ) :
    plateGradH K M y = plateEnergyMatrix K M *ᵥ y := by
  rw [plateEnergyMatrix_def, fromBlocks_diag_mulVec, plateGradH_def]

/-- Symmetry of `plateEnergyMatrix K M` when `Kᵀ = K` and `M.PosDef`. -/
theorem plateEnergyMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K M : Matrix ι ι ℝ} (hK : Kᵀ = K) (hM : M.PosDef) :
    (plateEnergyMatrix K M)ᵀ = plateEnergyMatrix K M := by
  have hMinv : (M⁻¹)ᵀ = M⁻¹ := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.inv.isHermitian
  rw [plateEnergyMatrix_def, fromBlocks_transpose, transpose_zero, hK, hMinv]

/-- Positive definiteness of `plateEnergyMatrix K M` when `K.PosDef` and `M.PosDef`. -/
theorem plateEnergyMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K M : Matrix ι ι ℝ} (hK : K.PosDef) (hM : M.PosDef) :
    (plateEnergyMatrix K M).PosDef := by
  have hKsym : Kᵀ = K := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hK.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
  · simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      plateEnergyMatrix_isSymm hKsym hM
  · simp only [star_trivial]
    have hmul : y ⬝ᵥ plateEnergyMatrix K M *ᵥ y =
        (y ∘ Sum.inl) ⬝ᵥ K *ᵥ (y ∘ Sum.inl) + (y ∘ Sum.inr) ⬝ᵥ M⁻¹ *ᵥ (y ∘ Sum.inr) := by
      have hq := plateH_eq_quadraticForm K M y
      rw [plateH_def] at hq
      linarith
    rw [hmul]
    have h1 : 0 ≤ (y ∘ Sum.inl) ⬝ᵥ K *ᵥ (y ∘ Sum.inl) := by
      simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg (y ∘ Sum.inl)
    have h2 : 0 ≤ (y ∘ Sum.inr) ⬝ᵥ M⁻¹ *ᵥ (y ∘ Sum.inr) := by
      simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg (y ∘ Sum.inr)
    by_cases hu : (y ∘ Sum.inl) = 0
    · have hv : (y ∘ Sum.inr) ≠ 0 := fun hv0 ↦ hy (by
        ext (i | i)
        · exact congrFun hu i
        · exact congrFun hv0 i)
      have hvpos : 0 < (y ∘ Sum.inr) ⬝ᵥ M⁻¹ *ᵥ (y ∘ Sum.inr) := by
        simpa only [star_trivial] using hM.inv.dotProduct_mulVec_pos hv
      linarith
    · have hupos : 0 < (y ∘ Sum.inl) ⬝ᵥ K *ᵥ (y ∘ Sum.inl) := by
        simpa only [star_trivial] using hK.dotProduct_mulVec_pos hu
      linarith

/-- Nonnegativity of `plateH K M y` when `K.PosSemidef` and `M.PosDef`. -/
theorem plateH_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) (y : ι ⊕ ι → ℝ) : 0 ≤ plateH K M y := by
  rw [plateH_def]
  have h1 : 0 ≤ (y ∘ Sum.inl) ⬝ᵥ K *ᵥ (y ∘ Sum.inl) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (y ∘ Sum.inl)
  have h2 : 0 ≤ (y ∘ Sum.inr) ⬝ᵥ M⁻¹ *ᵥ (y ∘ Sum.inr) := by
    simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg (y ∘ Sum.inr)
  linarith

/-- Exact Fréchet derivative of `plateH K M` at `y` is `dotProductCLM (plateGradH K M y)`. -/
theorem hasFDerivAt_plateH {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : Matrix ι ι ℝ}
    (hK : Kᵀ = K) (hM : M.PosDef) (y : ι ⊕ ι → ℝ) :
    HasFDerivAt (plateH K M) (Dynamics.dotProductCLM (plateGradH K M y)) y := by
  have hfun : plateH K M = fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ plateEnergyMatrix K M *ᵥ z) :=
    funext (plateH_eq_quadraticForm K M)
  rw [hfun, plateGradH_eq_mulVec]
  exact Dynamics.hasFDerivAt_quadraticForm (plateEnergyMatrix_isSymm hK hM) y

/-- Global Lipschitz continuity of `plateGradH K M` in the Euclidean `qNorm 1`. -/
theorem isQLipschitz_plateGradH {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ) :
    Matrix.IsQLipschitz (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (plateGradH K M) := by
  have hfun : plateGradH K M = (plateEnergyMatrix K M).mulVec := funext (plateGradH_eq_mulVec K M)
  rw [hfun]
  exact Matrix.isQLipschitz_mulVec Matrix.PosDef.one _

/-- Right-hand side of the gradient-structured cantilever plate FOM:
`(u, v) ↦ (M⁻¹ v, -K u)`. -/
theorem plate_fomRhs_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (K M : Matrix ι ι ℝ)
    (u v : ι → ℝ) :
    fomRhs (canonicalSymplecticMat ι) (plateGradH K M) (Sum.elim u v) =
      Sum.elim (M⁻¹ *ᵥ v) (-(K *ᵥ u)) := by
  rw [fomRhs_def, plateGradH_def]
  have h1 : (Sum.elim u v ∘ Sum.inl) = u := rfl
  have h2 : (Sum.elim u v ∘ Sum.inr) = v := rfl
  rw [h1, h2, canonicalSymplecticMat_mulVec]

/-- Port-Hamiltonian structure bridge for the semi-discrete cantilever plate. -/
theorem isPortHamiltonian_plate {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) :
    Dynamics.IsPortHamiltonian (canonicalSymplecticMat ι) 0 (plateH K M) (plateGradH K M) := by
  have hKsym : Kᵀ = K := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hK.isHermitian
  exact isPortHamiltonian_of_skewSymm (canonicalSymplecticMat_transpose ι)
    (hasFDerivAt_plateH hKsym hM) (plateH_nonneg hK hM)

/-- Cantilever plate FOM energy conservation: `plateH K M` is constant along any plate FOM
trajectory. -/
theorem plate_fom_conserves_H {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : Matrix ι ι ℝ}
    (hK : Kᵀ = K) (hM : M.PosDef) {y : ℝ → ι ⊕ ι → ℝ} {t₁ t₂ : ℝ}
    (htraj : IsGradientFOMTrajectoryOn (canonicalSymplecticMat ι) (plateGradH K M) y
      (Set.uIcc t₁ t₂)) :
    plateH K M (y t₂) = plateH K M (y t₁) :=
  H_eq_H_of_skewSymm (canonicalSymplecticMat_transpose ι) (hasFDerivAt_plateH hK hM) htraj

/-- Intrusive *SP-G* ROM energy conservation for the semi-discrete cantilever plate. -/
theorem plate_spg_conserves_H {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq ι]
    {K M : Matrix ι ι ℝ} (hK : Kᵀ = K) (hM : M.PosDef) (Phi : Matrix (ι ⊕ ι) r ℝ)
    {yr : ℝ → r → ℝ} {t₁ t₂ : ℝ}
    (htraj : IsGradientFOMTrajectoryOn (reducedOperator Phi (canonicalSymplecticMat ι))
      (reducedGradH (plateGradH K M) Phi) yr (Set.uIcc t₁ t₂)) :
    reducedH (plateH K M) Phi (yr t₂) = reducedH (plateH K M) Phi (yr t₁) :=
  spg_H_eq_H_of_skewSymm (canonicalSymplecticMat_transpose ι) Phi
    (hasFDerivAt_plateH hK hM) htraj

/-- Non-intrusive conservative *GP-OpInf* ROM energy conservation for the semi-discrete
cantilever plate whenever `Drᵀ = -Dr`. -/
theorem plate_gpOpInf_conserves_H {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq ι]
    {K M : Matrix ι ι ℝ} (hK : Kᵀ = K) (hM : M.PosDef) {Dr : Matrix r r ℝ} (hDr : Drᵀ = -Dr)
    (Phi : Matrix (ι ⊕ ι) r ℝ) {yr : ℝ → r → ℝ} {t₁ t₂ : ℝ}
    (htraj : IsGPOpInfTrajectoryOn Dr (plateGradH K M) Phi yr (Set.uIcc t₁ t₂)) :
    reducedH (plateH K M) Phi (yr t₂) = reducedH (plateH K M) Phi (yr t₁) :=
  gpOpInf_H_eq_H_of_skewSymm hDr Phi (hasFDerivAt_plateH hK hM) htraj

/-- A priori *GP-OpInf* error estimate specialized to the semi-discrete cantilever plate: the
bound depends only on the POD state projection error `projErrorRho Phi (y t)`, time-derivative
data error, and optimization error, and is independent of the Hamiltonian gradient projection
error. -/
theorem plate_gpOpInf_error_bound {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq ι]
    [DecidableEq r] (K M : Matrix ι ι ℝ) {Phi : Matrix (ι ⊕ ι) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) Phi) (Dr : Matrix r r ℝ)
    {y Dt_y : ℝ → ι ⊕ ι → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn (canonicalSymplecticMat ι) (plateGradH K M) y
      (Set.Icc 0 T))
    (htrajYr : IsGradientFOMTrajectoryOn Dr (reducedGradH (plateGradH K M) Phi) yr
      (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T,
        Matrix.qNormSq (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (romApproxError Phi (y t) (yr t)) ≤
      errorBoundCoeff (errorConstC1 Phi Dr (plateGradH K M))
          (errorConstC2 Phi Dr (plateGradH K M)) T *
        ((∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
              (dataErrorZeta (fomRhs (canonicalSymplecticMat ι) (plateGradH K M) (y t))
                (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEta Phi Dr (plateGradH K M) (Dt_y t) (y t))) :=
  fom_integral_qNormSq_one_romApproxError_le hPhi (isQLipschitz_plateGradH K M) hT
    htrajY htrajYr hy0 hDt

/-- A priori *GP-OpInf* error estimate directly for a *GP-OpInf* ROM trajectory
`IsGPOpInfTrajectoryOn Dr (plateGradH K M) Phi yr (Set.Icc 0 T)` of the semi-discrete cantilever
plate. -/
theorem plate_gpOpInf_error_bound_rom {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq ι]
    [DecidableEq r] (K M : Matrix ι ι ℝ) {Phi : Matrix (ι ⊕ ι) r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) Phi) (Dr : Matrix r r ℝ)
    {y Dt_y : ℝ → ι ⊕ ι → ℝ} {yr : ℝ → r → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (htrajY : IsGradientFOMTrajectoryOn (canonicalSymplecticMat ι) (plateGradH K M) y
      (Set.Icc 0 T))
    (htrajYr : IsGPOpInfTrajectoryOn Dr (plateGradH K M) Phi yr (Set.Icc 0 T))
    (hy0 : yr 0 = Phiᵀ *ᵥ y 0) (hDt : ContinuousOn Dt_y (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T,
        Matrix.qNormSq (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (romApproxError Phi (y t) (yr t)) ≤
      errorBoundCoeff (errorConstC1 Phi Dr (plateGradH K M))
          (errorConstC2 Phi Dr (plateGradH K M)) T *
        ((∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (projErrorRho Phi (y t))) +
          (∫ t in (0 : ℝ)..T,
            Matrix.qNormSq (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
              (dataErrorZeta (fomRhs (canonicalSymplecticMat ι) (plateGradH K M) (y t))
                (Dt_y t))) +
          ∫ t in (0 : ℝ)..T, Matrix.qNormSq (1 : Matrix r r ℝ)
            (optErrorEta Phi Dr (plateGradH K M) (Dt_y t) (y t))) :=
  gpOpInf_integral_qNormSq_one_romApproxError_le hPhi (isQLipschitz_plateGradH K M) hT
    htrajY htrajYr hy0 hDt

end CantileverPlate

/-! ### 2. Non-Degenerate Cantilever Plate Witness on `Fin 2 ⊕ Fin 2` -/

section Witness

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cos (c * τ)) (-(c * Real.sin (c * t))) t := by
  rw [show -(c * Real.sin (c * t)) = -Real.sin (c * t) * c by ring]
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact (Real.hasDerivAt_cos (c * t)).comp t hlin

private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.sin (c * τ)) (c * Real.cos (c * t)) t := by
  rw [show c * Real.cos (c * t) = Real.cos (c * t) * c by ring]
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact (Real.hasDerivAt_sin (c * t)).comp t hlin

private lemma hasDerivAt_neg_mul_sin_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ -(c * Real.sin (c * τ))) (-(c * c) * Real.cos (c * t)) t := by
  rw [show -(c * c) * Real.cos (c * t) = -(c * (c * Real.cos (c * t))) by ring]
  exact ((hasDerivAt_sin_mul c t).const_mul c).neg

private lemma isPosDef_fin_two_const_offdiag {a b : ℝ} (h : |b| < a) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then a else b).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then a else b
  have hsym : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAherm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hsym
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hAherm fun v hv ↦ ?_
  simp only [star_trivial]
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv (by ext i; fin_cases i <;> [exact h0.1; exact h0.2])
  have hq : v ⬝ᵥ A *ᵥ v = ((a + b) / 2) * (v 0 + v 1) ^ 2 + ((a - b) / 2) * (v 0 - v 1) ^ 2 := by
    simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hbounds := abs_lt.mp h
  have hab1 : 0 < (a + b) / 2 := by linarith
  have hab2 : 0 < (a - b) / 2 := by linarith
  have hsq : 0 < (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 := by
    have heq : (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [heq]
    rcases hvne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have hmin : 0 < min ((a + b) / 2) ((a - b) / 2) := lt_min hab1 hab2
  have h1 : min ((a + b) / 2) ((a - b) / 2) * (v 0 + v 1) ^ 2 ≤
      ((a + b) / 2) * (v 0 + v 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min ((a + b) / 2) ((a - b) / 2) * (v 0 - v 1) ^ 2 ≤
      ((a - b) / 2) * (v 0 - v 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h3 : 0 < min ((a + b) / 2) ((a - b) / 2) * ((v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2) :=
    mul_pos hmin hsq
  rw [hq]
  linarith

/-- Non-degenerate `Fin 2 ⊕ Fin 2` witness for the semi-discrete cantilever plate with
non-diagonal SPD stiffness matrix `K = [[5, -1], [-1, 5]]` and non-diagonal SPD mass matrix
`M = [[5, -4], [-4, 5]]`: verifies `K.PosDef`, `M.PosDef`, `plateEnergyMatrix K M |>.PosDef`,
exact non-constant FOM and cotangent-lift *SP-G* ROM trajectories conserving `plateH`, and an
exact state `y_samp ∈ range Phi_alt` where `discreteProjErrorMeasure = 0` yet
`discreteGradProjErrorMeasure > 0`. -/
theorem plate_fom_spg_gradProj_witness_fin_four :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else -1
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else -4
    let PhiU : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
    let Phi : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := blockPODBasis PhiU PhiU
    let y : ℝ → Fin 2 ⊕ Fin 2 → ℝ := fun t ↦
      Sum.elim (fun _ ↦ Real.cos (2 * t) / Real.sqrt 2)
        (fun _ ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2)
    let yr : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦
      Sum.elim (fun _ ↦ Real.cos (2 * t)) (fun _ ↦ -(2 * Real.sin (2 * t)))
    let PhiU_alt : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
    let Phi_alt : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := blockPODBasis PhiU_alt PhiU_alt
    let y_samp : Fin 1 → Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ Phi_alt *ᵥ Sum.elim ![1] ![1]
    K.PosDef ∧ M.PosDef ∧ (plateEnergyMatrix K M).PosDef ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Phi ∧
      reducedOperator Phi (canonicalSymplecticMat (Fin 2)) = canonicalSymplecticMat (Fin 1) ∧
      IsGradientFOMTrajectoryOn (canonicalSymplecticMat (Fin 2)) (plateGradH K M) y Set.univ ∧
      (∀ t : ℝ, plateH K M (y t) = plateH K M (y 0)) ∧
      IsGradientFOMTrajectoryOn (reducedOperator Phi (canonicalSymplecticMat (Fin 2)))
        (reducedGradH (plateGradH K M) Phi) yr Set.univ ∧
      (∀ t : ℝ, reducedH (plateH K M) Phi (yr t) = reducedH (plateH K M) Phi (yr 0)) ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Phi_alt ∧
      discreteProjErrorMeasure 1 1 y_samp Phi_alt = 0 ∧
      0 < discreteGradProjErrorMeasure 1 1 y_samp (plateGradH K M) Phi_alt := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else -1
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else -4
  let PhiU : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 2
  let Phi : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := blockPODBasis PhiU PhiU
  let y : ℝ → Fin 2 ⊕ Fin 2 → ℝ := fun t ↦
    Sum.elim (fun _ ↦ Real.cos (2 * t) / Real.sqrt 2)
      (fun _ ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2)
  let yr : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦
    Sum.elim (fun _ ↦ Real.cos (2 * t)) (fun _ ↦ -(2 * Real.sin (2 * t)))
  let PhiU_alt : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5
  let Phi_alt : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := blockPODBasis PhiU_alt PhiU_alt
  let y_samp : Fin 1 → Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ Phi_alt *ᵥ Sum.elim ![1] ![1]
  have hKsym : Kᵀ = K := by ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hK : K.PosDef := isPosDef_fin_two_const_offdiag (a := 5) (b := -1) (by norm_num)
  have hM : M.PosDef := isPosDef_fin_two_const_offdiag (a := 5) (b := -4) (by norm_num)
  have hEM : (plateEnergyMatrix K M).PosDef := plateEnergyMatrix_posDef hK hM
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hPhiU : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) PhiU := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, transpose_apply, PhiU, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq]
    field_simp [hne2]; linarith [hsq2]
  have hPhi : Matrix.IsQOrthonormal (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Phi :=
    blockPODBasis_isQOrthonormal hPhiU hPhiU
  have hPhiU_id : PhiUᵀ * PhiU = 1 := by
    simpa only [Matrix.mul_one] using
      (Matrix.isQOrthonormal_def (1 : Matrix (Fin 2) (Fin 2) ℝ) PhiU).mp hPhiU
  have hredJ : reducedOperator Phi (canonicalSymplecticMat (Fin 2)) =
      canonicalSymplecticMat (Fin 1) :=
    reducedOperator_blockPOD_canonicalSymplectic_cotangent hPhiU_id
  have hMinv_ones : M⁻¹ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    have hM_ones : M *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ 1 := by
      ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    calc M⁻¹ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))
        = M⁻¹ *ᵥ (M *ᵥ (fun _ ↦ 1)) := by rw [hM_ones]
      _ = (M⁻¹ * M) *ᵥ (fun _ ↦ 1) := by rw [mulVec_mulVec]
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun _ ↦ 1) := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = fun _ ↦ 1 := one_mulVec _
  have hK_ones : K *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ ↦ 4 := by
    ext i; fin_cases i <;> simp [K, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have htrajY : IsGradientFOMTrajectoryOn (canonicalSymplecticMat (Fin 2)) (plateGradH K M) y
      Set.univ := by
    refine isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ ?_
    have hy_eq : y t = Sum.elim (fun _ : Fin 2 ↦ Real.cos (2 * t) / Real.sqrt 2)
        (fun _ : Fin 2 ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2) := rfl
    rw [← fomRhs_def, hy_eq, plate_fomRhs_eq]
    have hv_eq : M⁻¹ *ᵥ (fun _ : Fin 2 ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2) =
        fun _ ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2 := by
      rw [show (fun _ : Fin 2 ↦ -(2 * Real.sin (2 * t)) / Real.sqrt 2) =
          (-(2 * Real.sin (2 * t)) / Real.sqrt 2) • (fun _ ↦ 1) by ext; simp,
        mulVec_smul, hMinv_ones]
    have hu_eq : -(K *ᵥ (fun _ : Fin 2 ↦ Real.cos (2 * t) / Real.sqrt 2)) =
        fun _ ↦ -4 * Real.cos (2 * t) / Real.sqrt 2 := by
      rw [show (fun _ : Fin 2 ↦ Real.cos (2 * t) / Real.sqrt 2) =
          (Real.cos (2 * t) / Real.sqrt 2) • (fun _ ↦ 1) by ext; simp,
        mulVec_smul, hK_ones]
      ext; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hv_eq, hu_eq, hasDerivAt_pi]
    rintro (i | i)
    · exact (hasDerivAt_cos_mul 2 t).div_const (Real.sqrt 2)
    · exact ((hasDerivAt_neg_mul_sin_mul 2 t).div_const (Real.sqrt 2)).congr_deriv (by
        simp only [Sum.elim_inr]; ring)
  have hconsY : ∀ t : ℝ, plateH K M (y t) = plateH K M (y 0) :=
    fun t ↦ plate_fom_conserves_H hKsym hM (htrajY.mono (Set.subset_univ _))
  have htrajYr : IsGradientFOMTrajectoryOn
      (reducedOperator Phi (canonicalSymplecticMat (Fin 2)))
      (reducedGradH (plateGradH K M) Phi) yr Set.univ := by
    refine isGradientFOMTrajectoryOn_iff.mpr fun t _ ↦ ?_
    have hKred : PhiUᵀ * K * PhiU = Matrix.of fun _ _ ↦ (4 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp [PhiU, K, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hne2]; linarith [hsq2]
    have hMinvred : PhiUᵀ * M⁻¹ * PhiU = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have hact : M⁻¹ *ᵥ (PhiU *ᵥ ![1]) = PhiU *ᵥ ![1] := by
        have hcol : PhiU *ᵥ ![1] = (1 / Real.sqrt 2) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
          ext i; simp [PhiU, mulVec, dotProduct]
        rw [hcol, mulVec_smul, hMinv_ones]
      ext i j; fin_cases i; fin_cases j
      calc (PhiUᵀ * M⁻¹ * PhiU) 0 0
          = ((PhiUᵀ * M⁻¹ * PhiU) *ᵥ ![1]) 0 := by simp [mulVec, dotProduct]
        _ = (PhiUᵀ *ᵥ (M⁻¹ *ᵥ (PhiU *ᵥ ![1]))) 0 := by rw [mulVec_mulVec, mulVec_mulVec]
        _ = (PhiUᵀ *ᵥ (PhiU *ᵥ ![1])) 0 := by rw [hact]
        _ = ((PhiUᵀ * PhiU) *ᵥ ![1]) 0 := by rw [mulVec_mulVec]
        _ = 1 := by rw [hPhiU_id, one_mulVec]; rfl
    have hgradr : reducedGradH (plateGradH K M) Phi (yr t) =
        Sum.elim (fun _ : Fin 1 ↦ 4 * Real.cos (2 * t))
          (fun _ : Fin 1 ↦ -(2 * Real.sin (2 * t))) := by
      dsimp only [Phi]
      rw [reducedGradH_def, plateGradH_eq_mulVec, mulVec_mulVec, mulVec_mulVec, blockPODBasis_def,
        plateEnergyMatrix_def, fromBlocks_transpose, transpose_zero, fromBlocks_multiply,
        fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hKred, hMinvred,
        fromBlocks_mulVec, zero_mulVec, one_mulVec]
      ext (i | i) <;> simp [yr, mulVec, dotProduct]
    rw [hredJ, hgradr, canonicalSymplecticMat_mulVec, hasDerivAt_pi]
    rintro (i | i)
    · exact hasDerivAt_cos_mul 2 t
    · exact (hasDerivAt_neg_mul_sin_mul 2 t).congr_deriv (by
        simp only [Sum.elim_inr, Pi.neg_apply]; ring)
  have hconsYr : ∀ t : ℝ, reducedH (plateH K M) Phi (yr t) =
      reducedH (plateH K M) Phi (yr 0) :=
    fun t ↦ plate_spg_conserves_H hKsym hM Phi (htrajYr.mono (Set.subset_univ _))
  have hPhiU_alt : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) PhiU_alt := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j
    simp [PhiU_alt, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hPhi_alt :
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Phi_alt :=
    blockPODBasis_isQOrthonormal hPhiU_alt hPhiU_alt
  have hPhi_alt_id : Phi_altᵀ * Phi_alt = 1 := by
    simpa only [Matrix.mul_one] using
      (Matrix.isQOrthonormal_def (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Phi_alt).mp
        hPhi_alt
  have hproj0 : discreteProjErrorMeasure 1 1 y_samp Phi_alt = 0 := by
    rw [discreteProjErrorMeasure_def]
    have hρ0 : projErrorRho Phi_alt (y_samp 0) = 0 := by
      rw [projErrorRho_def]
      have hmul : (Phi_alt * Phi_altᵀ) *ᵥ y_samp 0 = y_samp 0 := by
        simp only [y_samp, mulVec_mulVec, Matrix.mul_assoc]
        rw [hPhi_alt_id, Matrix.mul_one]
      rw [hmul, sub_self]
    simp [hρ0]
  have hgradProj_pos : 0 < discreteGradProjErrorMeasure 1 1 y_samp (plateGradH K M) Phi_alt := by
    rw [discreteGradProjErrorMeasure_def]
    have hu_samp : (y_samp 0 ∘ Sum.inl) = ![3 / 5, 4 / 5] := by
      ext i; fin_cases i <;>
        simp [y_samp, Phi_alt, blockPODBasis_def, PhiU_alt, fromBlocks_mulVec]
    have hKu : K *ᵥ (y_samp 0 ∘ Sum.inl) = ![11 / 5, 17 / 5] := by
      rw [hu_samp]
      ext i; fin_cases i <;> simp [K, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have hres0 : (plateGradH K M (y_samp 0) -
        (Phi_alt * Phi_altᵀ) *ᵥ plateGradH K M (y_samp 0)) (Sum.inl 0) = -(28 / 125 : ℝ) := by
      simp only [Pi.sub_apply, plateGradH_apply_inl]
      have hP : ((Phi_alt * Phi_altᵀ) *ᵥ plateGradH K M (y_samp 0)) (Sum.inl 0) =
          ((PhiU_alt * PhiU_altᵀ) *ᵥ (K *ᵥ (y_samp 0 ∘ Sum.inl))) 0 := by
        dsimp only [Phi_alt]
        rw [blockPODBasis_def, fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        have hgr := plateGradH_def K M (y_samp 0)
        rw [hgr, fromBlocks_mulVec, zero_mulVec, add_zero, zero_mulVec, zero_add,
          Sum.elim_comp_inl, Sum.elim_inl]
      rw [hP, hKu]
      simp [PhiU_alt, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hq_pos : 0 < Matrix.qNormSq (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
        (plateGradH K M (y_samp 0) - (Phi_alt * Phi_altᵀ) *ᵥ plateGradH K M (y_samp 0)) := by
      rw [Matrix.qNormSq_one]
      have heq : dotProduct
          (plateGradH K M (y_samp 0) - (Phi_alt * Phi_altᵀ) *ᵥ plateGradH K M (y_samp 0))
          (plateGradH K M (y_samp 0) - (Phi_alt * Phi_altᵀ) *ᵥ plateGradH K M (y_samp 0)) =
          ∑ x : Fin 2 ⊕ Fin 2,
            ((plateGradH K M (y_samp 0) -
              (Phi_alt * Phi_altᵀ) *ᵥ plateGradH K M (y_samp 0)) x) ^ 2 := by
        simp only [dotProduct, sq]
      rw [heq]
      have hle := Finset.single_le_sum
        (f := fun x : Fin 2 ⊕ Fin 2 ↦
          ((plateGradH K M (y_samp 0) -
            (Phi_alt * Phi_altᵀ) *ᵥ plateGradH K M (y_samp 0)) x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inl 0))
      rw [hres0] at hle
      linarith [show (0 : ℝ) < (-(28 / 125 : ℝ)) ^ 2 by norm_num]
    simpa [Fin.sum_univ_one] using hq_pos
  exact ⟨hK, hM, hEM, hPhi, hredJ, htrajY, hconsY, htrajYr, hconsYr, hPhi_alt, hproj0,
    hgradProj_pos⟩

end Witness

end Papers.arxiv_2401_12138
