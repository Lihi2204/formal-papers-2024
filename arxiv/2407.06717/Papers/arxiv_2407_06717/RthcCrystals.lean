module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Acoustic axes conditions
   revised", arXiv:2407.06717 (v1), https://arxiv.org/abs/2407.06717. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2407_06717.PolarizationAndEquiv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RTHC Crystals: Orthorhombic, Tetragonal, Hexagonal, and Cubic Acoustic Axes

This module formalizes Section 7.3 (RTHC crystals) of Yakov Itin, *Acoustic axes conditions
revised* (`arXiv:2407.06717v1`), under standard Lean axioms.

## Main declarations

- Elasticity tensors on `Elasticity.FourthOrderTensor (Fin 3)` and
  `Elasticity.orthotropicBlockMatrix`: `voigtPairIdx`, `orthorhombicTensor`, `tetragonalTensor`,
  `hexagonalTensor`, `isHookeTensor_orthorhombicTensor`, `voigtMatrixOfTensor_orthorhombicTensor`,
  `isOrthotropicVoigtMatrix_orthorhombicTensor`, and `orthorhombic_posDef_iff`.
- Unified RTHC Christoffel form (`RTHC1`–`RTHC3`): `rthcChristoffel`,
  `christoffelTensor_orthorhombicTensor`, `orthorhombic_rthc_a_symm`, `rthcCubic_params`,
  `rthcReducedCoeff`, `traceParam_rthc`, and `reducedChristoffel_rthc`.
- Case (i) coordinate axes and symmetry table:
  `rthc_coordAxis_x_{longitudinal,transverse_y,transverse_z}`,
  `rthc_coordAxis_y_{longitudinal,transverse_x,transverse_z}`,
  `rthc_coordAxis_z_{longitudinal,transverse_x,transverse_y}`,
  `rthc_coordAxis_{x,y,z}_isAcousticAxis_iff`, `tetragonal_z_axis_isAcousticAxis`,
  `hexagonal_z_axis_isAcousticAxis`, and `hexagonal_xy_coordAxes_cond`.
- Case (ii) coordinate planes (`RTHC5`–`RTHC10`): `rthcXYQuad{A,B,C}`, `rthcYZQuad{A,B,C}`,
  `rthcXZQuad{A,B,C}`, `rthc_xyPlane_polarization`, `rthc_xyPlane_isAcousticAxis_iff`,
  `rthc_xyPlane_cubic_no_offAxis`, `rthc_xyPlane_offAxis_card_le_four`,
  `rthc_xyPlane_total_card_le_four_of_no_transverse_coord`, `rthcChristoffel_cyclic_perm`,
  `rthc_yzPlane_total_card_le_four_of_no_transverse_coord`,
  `rthc_xzPlane_total_card_le_four_of_no_transverse_coord`, and `rthc_coordPlanes_card_le_twelve`.
- Case (iii) oblique axes, 16-axis bound, and hexagonal conic (`RTHC11`–`RTHC16`):
  `rthcAlpha1`–`rthcAlpha3`, `rthcMaterialVec1`, `rthcMaterialVec2`,
  `rthc_oblique_polarization_relations`, `rthc_oblique_prolate_oblate_iff`,
  `rthc_oblique_crossProduct_formula`, `rthc_total_card_le_sixteen`,
  `rthc_oblique_no_axes_of_same_sign`, `rthc_materialVec_eq_iff`, `hexagonal_materialVec_eq`,
  `hexagonal_conic_isAcousticAxis`, `hexagonal_oblique_isAcousticAxis_iff`, and
  `hexagonal_conic_circle_of_opposite_signs`.

## Source correspondence

Section 7.3 (`RTHC1`–`RTHC16`, coordinate-axis table, Boulanger–Hayes quadratic, oblique cross
product formula, and hexagonal conic) of `arXiv:2407.06717v1`.

## Formalization Notes

- Line 1174 prints cubic RTHC parameters $a_{ii}=\alpha$, $a_{ij}=\beta-\gamma$,
  $r_{ij}=2\beta+\gamma$; `rthcCubic_params` gives $a_{ii}=C_{11}/\rho$, $a_{ij}=C_{44}/\rho$
  ($i\ne j$), $r_{ij}=(C_{12}+C_{44})/\rho$.
- Line 1257 prints $\sigma=(a_{11}-a_{31})/3$ instead of $(a_{11}-a_{21})/3$ for
  $\mathbf{n}=(1,0,0)$, $\mathbf{q}=(0,1,0)$; `rthc_coordAxis_x_transverse_y` gives the exact value.
- Line 1270 marks $(0,1,0)$ as an unconditional hexagonal acoustic axis while leaving $(1,0,0)$
  unmarked; `hexagonal_xy_coordAxes_cond` shows both require $(C_{11}-C_{12})/2 = C_{44}$.
-/

@[expose] public section

namespace Papers.arxiv_2407_06717

open Matrix Polynomial

/-! ### 1. Orthorhombic, Tetragonal, Hexagonal Elasticity Tensors and RTHC Form -/

/-- Canonical Voigt index in `Fin 6` for a symmetric pair `(i, j) : Fin 3 × Fin 3`, inverting
`Elasticity.voigtIdx`. -/
def voigtPairIdx (i j : Fin 3) : Fin 6 :=
  match i, j with
  | 0, 0 => 0 | 1, 1 => 1 | 2, 2 => 2 | 1, 2 | 2, 1 => 3 | 0, 2 | 2, 0 => 4 | 0, 1 | 1, 0 => 5
theorem voigtPairIdx_def (i j : Fin 3) :
    voigtPairIdx i j = match i, j with
      | 0, 0 => 0 | 1, 1 => 1 | 2, 2 => 2
      | 1, 2 | 2, 1 => 3 | 0, 2 | 2, 0 => 4 | 0, 1 | 1, 0 => 5 := rfl
theorem voigtPairIdx_symm (i j : Fin 3) : voigtPairIdx i j = voigtPairIdx j i := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem voigtPairIdx_voigtIdx (a : Fin 6) :
    voigtPairIdx (Elasticity.voigtIdx a).1 (Elasticity.voigtIdx a).2 = a := by
  fin_cases a <;> simp [voigtPairIdx_def]

private lemma orthotropicBlockMatrix_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (d0 d1 d2 : ℝ)
    (i j : Fin 6) :
    Elasticity.orthotropicBlockMatrix A d0 d1 d2 i j =
      if hi : i.val < 3 then if hj : j.val < 3 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then if i = 3 then d0 else if i = 4 then d1 else d2 else 0 := by
  rw [Elasticity.orthotropicBlockMatrix_def]; rfl

/-- Genuine fourth-order Hooke elasticity tensor of an orthorhombic crystal with Voigt stiffness
moduli $c_{11}, c_{22}, c_{33}, c_{12}, c_{13}, c_{23}, c_{44}, c_{55}, c_{66}$. -/
def orthorhombicTensor (c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ) :
    Elasticity.FourthOrderTensor (Fin 3) :=
  fun i j k l ↦ Elasticity.orthotropicBlockMatrix
    (Matrix.of ![![c11, c12, c13], ![c12, c22, c23], ![c13, c23, c33]]) c44 c55 c66
    (voigtPairIdx i j) (voigtPairIdx k l)
theorem orthorhombicTensor_def (c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ) :
    orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66 = fun i j k l ↦
      Elasticity.orthotropicBlockMatrix
        (Matrix.of ![![c11, c12, c13], ![c12, c22, c23], ![c13, c23, c33]]) c44 c55 c66
        (voigtPairIdx i j) (voigtPairIdx k l) := rfl
@[simp] theorem orthorhombicTensor_apply (c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ)
    (i j k l : Fin 3) :
    orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66 i j k l =
      Elasticity.orthotropicBlockMatrix
        (Matrix.of ![![c11, c12, c13], ![c12, c22, c23], ![c13, c23, c33]]) c44 c55 c66
        (voigtPairIdx i j) (voigtPairIdx k l) := rfl

/-- Every `orthorhombicTensor` satisfies both minor and major Hooke symmetries. -/
theorem isHookeTensor_orthorhombicTensor (c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ) :
    Elasticity.IsHookeTensor (orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66) := by
  have hnorm : (Matrix.of ![![c11, c12, c13], ![c12, c22, c23], ![c13, c23, c33]] :
      Matrix (Fin 3) (Fin 3) ℝ).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM := (Elasticity.orthotropicBlockMatrix_isSymm_iff (d0 := c44) (d1 := c55)
    (d2 := c66)).mpr hnorm
  exact Elasticity.isHookeTensor_iff.mpr ⟨Elasticity.hasMinorSymm_iff.mpr fun i j k l ↦
      ⟨by simp only [orthorhombicTensor_apply, voigtPairIdx_symm i j],
       by simp only [orthorhombicTensor_apply, voigtPairIdx_symm k l]⟩,
    Elasticity.hasMajorSymm_iff.mpr fun i j k l ↦ hM.apply (voigtPairIdx i j) (voigtPairIdx k l)⟩

/-- The $6 \times 6$ Voigt stiffness matrix of `orthorhombicTensor` is the canonical orthotropic
block-diagonal matrix. -/
theorem voigtMatrixOfTensor_orthorhombicTensor (c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ) :
    Elasticity.voigtMatrixOfTensor (orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66) =
      Elasticity.orthotropicBlockMatrix
        (Matrix.of ![![c11, c12, c13], ![c12, c22, c23], ![c13, c23, c33]]) c44 c55 c66 := by
  ext a b; simp only [Elasticity.voigtMatrixOfTensor_apply, orthorhombicTensor_apply,
    voigtPairIdx_voigtIdx]

/-- The Voigt matrix of `orthorhombicTensor` satisfies `Elasticity.IsOrthotropicVoigtMatrix`. -/
theorem isOrthotropicVoigtMatrix_orthorhombicTensor (c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ) :
    Elasticity.IsOrthotropicVoigtMatrix
      (Elasticity.voigtMatrixOfTensor (orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66)) :=
  voigtMatrixOfTensor_orthorhombicTensor .. ▸
    Elasticity.isOrthotropicVoigtMatrix_orthotropicBlockMatrix _ _ _ _

/-- Sylvester positive-definiteness criterion for an orthorhombic crystal's Voigt matrix. -/
theorem orthorhombic_posDef_iff (c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ) :
    (Elasticity.voigtMatrixOfTensor
        (orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66)).PosDef ↔
      Elasticity.IsSylvesterPosDef3
          (Matrix.of ![![c11, c12, c13], ![c12, c22, c23], ![c13, c23, c33]]) ∧
        0 < c44 ∧ 0 < c55 ∧ 0 < c66 := by
  rw [voigtMatrixOfTensor_orthorhombicTensor, Elasticity.posDef_orthotropicBlockMatrix_iff,
    Elasticity.posDef_iff_isSylvesterPosDef3]

/-- Fourth-order Hooke elasticity tensor of a tetragonal crystal ($c_{22}=c_{11}$, $c_{23}=c_{13}$,
$c_{55}=c_{44}$). -/
def tetragonalTensor (c11 c33 c12 c13 c44 c66 : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  orthorhombicTensor c11 c11 c33 c12 c13 c13 c44 c44 c66
theorem tetragonalTensor_def (c11 c33 c12 c13 c44 c66 : ℝ) :
    tetragonalTensor c11 c33 c12 c13 c44 c66 =
      orthorhombicTensor c11 c11 c33 c12 c13 c13 c44 c44 c66 := rfl
@[simp] theorem tetragonalTensor_apply (c11 c33 c12 c13 c44 c66 : ℝ) (i j k l : Fin 3) :
    tetragonalTensor c11 c33 c12 c13 c44 c66 i j k l =
      orthorhombicTensor c11 c11 c33 c12 c13 c13 c44 c44 c66 i j k l := rfl
theorem isHookeTensor_tetragonalTensor (c11 c33 c12 c13 c44 c66 : ℝ) :
    Elasticity.IsHookeTensor (tetragonalTensor c11 c33 c12 c13 c44 c66) :=
  isHookeTensor_orthorhombicTensor ..

/-- Fourth-order Hooke elasticity tensor of a hexagonal (transversely isotropic) crystal
($c_{22}=c_{11}$, $c_{23}=c_{13}$, $c_{55}=c_{44}$, $c_{66}=(c_{11}-c_{12})/2$). -/
noncomputable def hexagonalTensor (c11 c12 c13 c33 c44 : ℝ) :
    Elasticity.FourthOrderTensor (Fin 3) :=
  orthorhombicTensor c11 c11 c33 c12 c13 c13 c44 c44 ((c11 - c12) / 2)
theorem hexagonalTensor_def (c11 c12 c13 c33 c44 : ℝ) :
    hexagonalTensor c11 c12 c13 c33 c44 =
      orthorhombicTensor c11 c11 c33 c12 c13 c13 c44 c44 ((c11 - c12) / 2) := rfl
@[simp] theorem hexagonalTensor_apply (c11 c12 c13 c33 c44 : ℝ) (i j k l : Fin 3) :
    hexagonalTensor c11 c12 c13 c33 c44 i j k l =
      orthorhombicTensor c11 c11 c33 c12 c13 c13 c44 c44 ((c11 - c12) / 2) i j k l := rfl
theorem isHookeTensor_hexagonalTensor (c11 c12 c13 c33 c44 : ℝ) :
    Elasticity.IsHookeTensor (hexagonalTensor c11 c12 c13 c33 c44) :=
  isHookeTensor_orthorhombicTensor ..

/-- Unified RTHC Christoffel tensor (Eqs. `RTHC1`–`RTHC2`) with diagonal coefficients `a i j` and
off-diagonal coupling coefficients `r12, r13, r23`. -/
def rthcChristoffel (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ∑ k : Fin 3, a 0 k * n k ^ 2 | 1, 1 => ∑ k : Fin 3, a 1 k * n k ^ 2
    | 2, 2 => ∑ k : Fin 3, a 2 k * n k ^ 2 | 0, 1 | 1, 0 => r12 * n 0 * n 1
    | 0, 2 | 2, 0 => r13 * n 0 * n 2 | 1, 2 | 2, 1 => r23 * n 1 * n 2
theorem rthcChristoffel_def (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ) :
    rthcChristoffel a r12 r13 r23 n = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => ∑ k : Fin 3, a 0 k * n k ^ 2 | 1, 1 => ∑ k : Fin 3, a 1 k * n k ^ 2
      | 2, 2 => ∑ k : Fin 3, a 2 k * n k ^ 2 | 0, 1 | 1, 0 => r12 * n 0 * n 1
      | 0, 2 | 2, 0 => r13 * n 0 * n 2 | 1, 2 | 2, 1 => r23 * n 1 * n 2 := rfl
@[simp] theorem rthcChristoffel_apply (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ)
    (i j : Fin 3) :
    rthcChristoffel a r12 r13 r23 n i j = match i, j with
      | 0, 0 => ∑ k : Fin 3, a 0 k * n k ^ 2 | 1, 1 => ∑ k : Fin 3, a 1 k * n k ^ 2
      | 2, 2 => ∑ k : Fin 3, a 2 k * n k ^ 2 | 0, 1 | 1, 0 => r12 * n 0 * n 1
      | 0, 2 | 2, 0 => r13 * n 0 * n 2 | 1, 2 | 2, 1 => r23 * n 1 * n 2 := rfl
theorem rthcChristoffel_apply_diag (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ)
    (i : Fin 3) : rthcChristoffel a r12 r13 r23 n i i = ∑ k : Fin 3, a i k * n k ^ 2 := by
  fin_cases i <;> rfl

/-- The RTHC Christoffel matrix is symmetric. -/
theorem isSymm_rthcChristoffel (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ) :
    (rthcChristoffel a r12 r13 r23 n).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Negating the propagation vector leaves the RTHC Christoffel tensor unchanged. -/
theorem rthcChristoffel_neg (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ) :
    rthcChristoffel a r12 r13 r23 (-n) = rthcChristoffel a r12 r13 r23 n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]

/-- Exact Christoffel tensor of `orthorhombicTensor` in unified RTHC form, with symmetric diagonal
coefficient matrix $a_{ij} = a_{ji}$. -/
theorem christoffelTensor_orthorhombicTensor
    (c11 c22 c33 c12 c13 c23 c44 c55 c66 ρ : ℝ) (n : Fin 3 → ℝ) :
    christoffelTensor (orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66) ρ n =
      rthcChristoffel
        ![![c11 / ρ, c66 / ρ, c55 / ρ], ![c66 / ρ, c22 / ρ, c44 / ρ], ![c55 / ρ, c44 / ρ, c33 / ρ]]
        ((c12 + c66) / ρ) ((c13 + c55) / ρ) ((c23 + c44) / ρ) n := by
  ext i l; fin_cases i <;> fin_cases l <;>
    simp [christoffelTensor_apply, orthorhombicTensor_apply, rthcChristoffel_apply,
      Fin.sum_univ_three, voigtPairIdx_def, orthotropicBlockMatrix_apply] <;> ring

/-- Symmetry $a_{ij} = a_{ji}$ of the orthorhombic RTHC diagonal coefficient table. -/
theorem orthorhombic_rthc_a_symm (c11 c22 c33 c44 c55 c66 ρ : ℝ) (i j : Fin 3) :
    (![![c11 / ρ, c66 / ρ, c55 / ρ], ![c66 / ρ, c22 / ρ, c44 / ρ],
       ![c55 / ρ, c44 / ρ, c33 / ρ]] : Fin 3 → Fin 3 → ℝ) i j =
      (![![c11 / ρ, c66 / ρ, c55 / ρ], ![c66 / ρ, c22 / ρ, c44 / ρ],
         ![c55 / ρ, c44 / ρ, c33 / ρ]] : Fin 3 → Fin 3 → ℝ) j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact RTHC parameters of a cubic crystal ($c_{11}=c_{22}=c_{33}$, $c_{44}=c_{55}=c_{66}$,
$c_{12}=c_{13}=c_{23}$): $a_{ii} = c_{11}/\rho$, $a_{ij} = c_{44}/\rho$ ($i \ne j$), and
$r_{12} = r_{13} = r_{23} = (c_{12} + c_{44})/\rho$. -/
theorem rthcCubic_params (c11 c12 c44 ρ : ℝ) (n : Fin 3 → ℝ) :
    let a : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then c11 / ρ else c44 / ρ
    christoffelTensor (orthorhombicTensor c11 c11 c11 c12 c12 c12 c44 c44 c44) ρ n =
        rthcChristoffel a ((c12 + c44) / ρ) ((c12 + c44) / ρ) ((c12 + c44) / ρ) n ∧
      (∀ i : Fin 3, a i i = c11 / ρ) ∧ (∀ i j : Fin 3, i ≠ j → a i j = c44 / ρ) := by
  intro a; refine ⟨?_, fun i ↦ by simp [a], fun i j hij ↦ by simp [a, hij]⟩
  rw [christoffelTensor_orthorhombicTensor]
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, Fin.sum_univ_three]

/-- Reduced diagonal coefficients $b_{ij} = a_{ij} - \frac{1}{3}(a_{0j} + a_{1j} + a_{2j})$
of the traceless RTHC Christoffel tensor (Eq. `RTHC1b`). -/
noncomputable def rthcReducedCoeff (a : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  a i j - (1 / 3 : ℝ) * (a 0 j + a 1 j + a 2 j)
theorem rthcReducedCoeff_def (a : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    rthcReducedCoeff a i j = a i j - (1 / 3 : ℝ) * (a 0 j + a 1 j + a 2 j) := rfl

/-- Explicit Eq. `RTHC1b` formulas $b_{1j} = \frac{1}{3}(2 a_{1j} - a_{2j} - a_{3j})$ etc. -/
theorem rthcReducedCoeff_eq_formula (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    rthcReducedCoeff a 0 j = (1 / 3 : ℝ) * (2 * a 0 j - a 1 j - a 2 j) ∧
      rthcReducedCoeff a 1 j = (1 / 3 : ℝ) * (2 * a 1 j - a 0 j - a 2 j) ∧
      rthcReducedCoeff a 2 j = (1 / 3 : ℝ) * (2 * a 2 j - a 0 j - a 1 j) := by
  simp only [rthcReducedCoeff_def]; exact ⟨by ring, by ring, by ring⟩

/-- Column-sum tracelessness identity $b_{0j} + b_{1j} + b_{2j} = 0$. -/
@[simp] theorem rthcReducedCoeff_sum_zero (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    rthcReducedCoeff a 0 j + rthcReducedCoeff a 1 j + rthcReducedCoeff a 2 j = 0 := by
  simp only [rthcReducedCoeff_def]; ring

/-- Trace scalar $\gamma = \frac{1}{3} \sum_j (a_{0j} + a_{1j} + a_{2j}) n_j^2$ of an RTHC
Christoffel tensor. -/
theorem traceParam_rthc (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ) :
    traceParam (rthcChristoffel a r12 r13 r23 n) =
      (1 / 3 : ℝ) * ∑ j : Fin 3, (a 0 j + a 1 j + a 2 j) * n j ^ 2 := by
  rw [traceParam_eq_sum]; simp only [rthcChristoffel_apply, Fin.sum_univ_three]; ring

/-- The reduced (traceless) RTHC Christoffel tensor is again of RTHC form with diagonal
coefficients `rthcReducedCoeff a` and identical off-diagonal coefficients (`RTHC1a`, `RTHC3`). -/
theorem reducedChristoffel_rthc (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 n) =
      rthcChristoffel (rthcReducedCoeff a) r12 r13 r23 n := by
  ext i j
  rw [reducedChristoffel_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, traceParam_rthc]
  fin_cases i <;> fin_cases j <;> simp [rthcReducedCoeff_def, Fin.sum_univ_three] <;> ring

/-! ### 2. Case (i): Coordinate Axes and Symmetry Table -/

private def coordPolEq (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) (σ : ℝ) (q : Fin 3 → ℝ) : Prop :=
  (rthcReducedCoeff a 0 j = -3 * σ * (q 0 ^ 2 - 1 / 3) ∧
   rthcReducedCoeff a 1 j = -3 * σ * (q 1 ^ 2 - 1 / 3) ∧
   rthcReducedCoeff a 2 j = -3 * σ * (q 2 ^ 2 - 1 / 3)) ∧
  (0 = -3 * σ * (q 0 * q 1) ∧ 0 = -3 * σ * (q 0 * q 2) ∧ 0 = -3 * σ * (q 1 * q 2))

private lemma rthc_x_pol_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) (q : Fin 3 → ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![1, 0, 0]) =
      σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q) ↔ coordPolEq a 0 σ q := by
  rw [reducedChristoffel_rthc, polarization_iff_entries (isSymm_rthcChristoffel ..)]
  simp [coordPolEq, Fin.sum_univ_three]

private lemma rthc_y_pol_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) (q : Fin 3 → ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![0, 1, 0]) =
      σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q) ↔ coordPolEq a 1 σ q := by
  rw [reducedChristoffel_rthc, polarization_iff_entries (isSymm_rthcChristoffel ..)]
  simp [coordPolEq, Fin.sum_univ_three]

private lemma rthc_z_pol_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) (q : Fin 3 → ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![0, 0, 1]) =
      σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q) ↔ coordPolEq a 2 σ q := by
  rw [reducedChristoffel_rthc, polarization_iff_entries (isSymm_rthcChristoffel ..)]
  simp [coordPolEq, Fin.sum_univ_three]

private lemma rthc_pol_qx (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) (σ : ℝ) :
    coordPolEq a j σ ![1, 0, 0] ↔ a 1 j = a 2 j ∧ σ = (1 / 3 : ℝ) * (a 1 j - a 0 j) := by
  simp only [coordPolEq, rthcReducedCoeff_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_zero, and_self, and_true]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma rthc_pol_qy (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) (σ : ℝ) :
    coordPolEq a j σ ![0, 1, 0] ↔ a 0 j = a 2 j ∧ σ = (1 / 3 : ℝ) * (a 0 j - a 1 j) := by
  simp only [coordPolEq, rthcReducedCoeff_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, and_self, and_true]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma rthc_pol_qz (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) (σ : ℝ) :
    coordPolEq a j σ ![0, 0, 1] ↔ a 0 j = a 1 j ∧ σ = (1 / 3 : ℝ) * (a 0 j - a 2 j) := by
  simp only [coordPolEq, rthcReducedCoeff_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, zero_pow (by decide : 2 ≠ 0),
    zero_mul, mul_zero, and_self, and_true]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Longitudinal polarization $\mathbf{q} = (1, 0, 0)$ along $\mathbf{n} = (1, 0, 0)$. -/
theorem rthc_coordAxis_x_longitudinal (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![1, 0, 0]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0]) ↔
      a 1 0 = a 2 0 ∧ σ = (1 / 3 : ℝ) * (a 1 0 - a 0 0) :=
  (rthc_x_pol_iff ..).trans (rthc_pol_qx a 0 σ)

/-- Transverse polarization $\mathbf{q} = (0, 1, 0)$ along $\mathbf{n} = (1, 0, 0)$. -/
theorem rthc_coordAxis_x_transverse_y (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![1, 0, 0]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![0, 1, 0] ![0, 1, 0]) ↔
      a 0 0 = a 2 0 ∧ σ = (1 / 3 : ℝ) * (a 0 0 - a 1 0) :=
  (rthc_x_pol_iff ..).trans (rthc_pol_qy a 0 σ)

/-- Transverse polarization $\mathbf{q} = (0, 0, 1)$ along $\mathbf{n} = (1, 0, 0)$. -/
theorem rthc_coordAxis_x_transverse_z (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![1, 0, 0]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]) ↔
      a 0 0 = a 1 0 ∧ σ = (1 / 3 : ℝ) * (a 0 0 - a 2 0) :=
  (rthc_x_pol_iff ..).trans (rthc_pol_qz a 0 σ)

/-- Longitudinal polarization $\mathbf{q} = (0, 1, 0)$ along $\mathbf{n} = (0, 1, 0)$. -/
theorem rthc_coordAxis_y_longitudinal (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![0, 1, 0]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![0, 1, 0] ![0, 1, 0]) ↔
      a 0 1 = a 2 1 ∧ σ = (1 / 3 : ℝ) * (a 0 1 - a 1 1) :=
  (rthc_y_pol_iff ..).trans (rthc_pol_qy a 1 σ)

/-- Transverse polarization $\mathbf{q} = (1, 0, 0)$ along $\mathbf{n} = (0, 1, 0)$. -/
theorem rthc_coordAxis_y_transverse_x (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![0, 1, 0]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0]) ↔
      a 1 1 = a 2 1 ∧ σ = (1 / 3 : ℝ) * (a 1 1 - a 0 1) :=
  (rthc_y_pol_iff ..).trans (rthc_pol_qx a 1 σ)

/-- Transverse polarization $\mathbf{q} = (0, 0, 1)$ along $\mathbf{n} = (0, 1, 0)$. -/
theorem rthc_coordAxis_y_transverse_z (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![0, 1, 0]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]) ↔
      a 0 1 = a 1 1 ∧ σ = (1 / 3 : ℝ) * (a 0 1 - a 2 1) :=
  (rthc_y_pol_iff ..).trans (rthc_pol_qz a 1 σ)

/-- Longitudinal polarization $\mathbf{q} = (0, 0, 1)$ along $\mathbf{n} = (0, 0, 1)$. -/
theorem rthc_coordAxis_z_longitudinal (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![0, 0, 1]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]) ↔
      a 0 2 = a 1 2 ∧ σ = (1 / 3 : ℝ) * (a 0 2 - a 2 2) :=
  (rthc_z_pol_iff ..).trans (rthc_pol_qz a 2 σ)

/-- Transverse polarization $\mathbf{q} = (1, 0, 0)$ along $\mathbf{n} = (0, 0, 1)$. -/
theorem rthc_coordAxis_z_transverse_x (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![0, 0, 1]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0]) ↔
      a 1 2 = a 2 2 ∧ σ = (1 / 3 : ℝ) * (a 1 2 - a 0 2) :=
  (rthc_z_pol_iff ..).trans (rthc_pol_qx a 2 σ)

/-- Transverse polarization $\mathbf{q} = (0, 1, 0)$ along $\mathbf{n} = (0, 0, 1)$. -/
theorem rthc_coordAxis_z_transverse_y (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ) :
    reducedChristoffel (rthcChristoffel a r12 r13 r23 ![0, 0, 1]) =
        σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![0, 1, 0] ![0, 1, 0]) ↔
      a 0 2 = a 2 2 ∧ σ = (1 / 3 : ℝ) * (a 0 2 - a 1 2) :=
  (rthc_z_pol_iff ..).trans (rthc_pol_qy a 2 σ)

private lemma isAcousticAxis_diagonal_iff (d0 d1 d2 : ℝ) :
    IsAcousticAxis (Matrix.diagonal ![d0, d1, d2]) ↔ d1 = d2 ∨ d0 = d2 ∨ d0 = d1 := by
  rw [isAcousticAxis_iff_reduced, isAcousticAxis_iff_discriminant
    (isSymm_reducedChristoffel (Matrix.isSymm_diagonal _)) (trace_reducedChristoffel _)]
  have hid : 2 * (reducedChristoffel (Matrix.diagonal ![d0, d1, d2])).det ^ 2 -
        ((1 / 3 : ℝ) * ((reducedChristoffel (Matrix.diagonal ![d0, d1, d2])) ^ 2).trace) ^ 3 =
      -(2 / 27 : ℝ) * ((d1 - d2) * (d0 - d2) * (d0 - d1)) ^ 2 := by
    simp [reducedChristoffel_eq, traceParam_eq_sum, Matrix.det_fin_three, Matrix.trace, sq,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hiff : 2 * (reducedChristoffel (Matrix.diagonal ![d0, d1, d2])).det ^ 2 =
      ((1 / 3 : ℝ) * ((reducedChristoffel (Matrix.diagonal ![d0, d1, d2])) ^ 2).trace) ^ 3 ↔
      (d1 - d2) * (d0 - d2) * (d0 - d1) = 0 :=
    ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith),
     fun h ↦ by have : ((d1 - d2) * (d0 - d2) * (d0 - d1)) ^ 2 = 0 := by rw [h]; norm_num
                linarith⟩
  rw [hiff]; simp [mul_eq_zero, sub_eq_zero, or_assoc]

/-- Complete acoustic-axis characterization along the $x$-axis $\mathbf{n} = (1, 0, 0)$. -/
theorem rthc_coordAxis_x_isAcousticAxis_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    IsAcousticAxis (rthcChristoffel a r12 r13 r23 ![1, 0, 0]) ↔
      a 1 0 = a 2 0 ∨ a 0 0 = a 2 0 ∨ a 0 0 = a 1 0 := by
  rw [show rthcChristoffel a r12 r13 r23 ![1, 0, 0] = Matrix.diagonal ![a 0 0, a 1 0, a 2 0] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]]
  exact isAcousticAxis_diagonal_iff ..

/-- Complete acoustic-axis characterization along the $y$-axis $\mathbf{n} = (0, 1, 0)$. -/
theorem rthc_coordAxis_y_isAcousticAxis_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    IsAcousticAxis (rthcChristoffel a r12 r13 r23 ![0, 1, 0]) ↔
      a 1 1 = a 2 1 ∨ a 0 1 = a 2 1 ∨ a 0 1 = a 1 1 := by
  rw [show rthcChristoffel a r12 r13 r23 ![0, 1, 0] = Matrix.diagonal ![a 0 1, a 1 1, a 2 1] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]]
  exact isAcousticAxis_diagonal_iff ..

/-- Complete acoustic-axis characterization along the $z$-axis $\mathbf{n} = (0, 0, 1)$. -/
theorem rthc_coordAxis_z_isAcousticAxis_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    IsAcousticAxis (rthcChristoffel a r12 r13 r23 ![0, 0, 1]) ↔
      a 1 2 = a 2 2 ∨ a 0 2 = a 2 2 ∨ a 0 2 = a 1 2 := by
  rw [show rthcChristoffel a r12 r13 r23 ![0, 0, 1] = Matrix.diagonal ![a 0 2, a 1 2, a 2 2] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]]
  exact isAcousticAxis_diagonal_iff ..

/-- For any tetragonal crystal, the $z$-axis $(0, 0, 1)$ is unconditionally a longitudinal acoustic
axis ($a_{02} = a_{12} = c_{44}/\rho$). -/
theorem tetragonal_z_axis_isAcousticAxis (c11 c33 c12 c13 c44 c66 ρ : ℝ) :
    IsAcousticAxis (christoffelTensor (tetragonalTensor c11 c33 c12 c13 c44 c66) ρ ![0, 0, 1]) ∧
      reducedChristoffel
          (christoffelTensor (tetragonalTensor c11 c33 c12 c13 c44 c66) ρ ![0, 0, 1]) =
        ((c44 - c33) / (3 * ρ)) • (1 - (3 : ℝ) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]) := by
  rw [tetragonalTensor_def, christoffelTensor_orthorhombicTensor]
  exact ⟨(rthc_coordAxis_z_isAcousticAxis_iff ..).mpr (Or.inr (Or.inr rfl)),
    (rthc_coordAxis_z_longitudinal ..).mpr ⟨rfl, by simp; ring⟩⟩

/-- For any hexagonal crystal, the $z$-axis $(0, 0, 1)$ is unconditionally a longitudinal acoustic
axis. -/
theorem hexagonal_z_axis_isAcousticAxis (c11 c12 c13 c33 c44 ρ : ℝ) :
    IsAcousticAxis (christoffelTensor (hexagonalTensor c11 c12 c13 c33 c44) ρ ![0, 0, 1]) ∧
      reducedChristoffel
          (christoffelTensor (hexagonalTensor c11 c12 c13 c33 c44) ρ ![0, 0, 1]) =
        ((c44 - c33) / (3 * ρ)) • (1 - (3 : ℝ) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]) :=
  tetragonal_z_axis_isAcousticAxis c11 c33 c12 c13 c44 ((c11 - c12) / 2) ρ

/-- In a hexagonal crystal with density $\rho \ne 0$, the longitudinal coordinate-axis conditions
along $(1, 0, 0)$ and $(0, 1, 0)$ are both equivalent to $(c_{11} - c_{12}) / 2 = c_{44}$. -/
theorem hexagonal_xy_coordAxes_cond (c11 c12 c13 c33 c44 ρ : ℝ) (hρ : ρ ≠ 0) :
    let a : Fin 3 → Fin 3 → ℝ :=
      ![![c11 / ρ, ((c11 - c12) / 2) / ρ, c44 / ρ],
        ![((c11 - c12) / 2) / ρ, c11 / ρ, c44 / ρ], ![c44 / ρ, c44 / ρ, c33 / ρ]]
    christoffelTensor (hexagonalTensor c11 c12 c13 c33 c44) ρ =
        rthcChristoffel a ((c12 + (c11 - c12) / 2) / ρ) ((c13 + c44) / ρ) ((c13 + c44) / ρ) ∧
      (a 1 0 = a 2 0 ↔ (c11 - c12) / 2 = c44) ∧ (a 0 1 = a 2 1 ↔ (c11 - c12) / 2 = c44) := by
  intro a
  refine ⟨funext fun n ↦ by rw [hexagonalTensor_def, christoffelTensor_orthorhombicTensor], ?_, ?_⟩
  all_goals simp [a, div_eq_div_iff hρ hρ, hρ]

/-! ### 3. Case (ii): Coordinate Planes Away from Coordinate Axes -/

/-- Quadratic leading coefficient $a = (a_{00} - a_{20})(a_{10} - a_{20})$ (Eq. `RTHC9`). -/
def rthcXYQuadA (a : Fin 3 → Fin 3 → ℝ) : ℝ := (a 0 0 - a 2 0) * (a 1 0 - a 2 0)
theorem rthcXYQuadA_def (a : Fin 3 → Fin 3 → ℝ) :
    rthcXYQuadA a = (a 0 0 - a 2 0) * (a 1 0 - a 2 0) := rfl

/-- Quadratic constant coefficient $c = (a_{01} - a_{21})(a_{11} - a_{21})$ (Eq. `RTHC9`). -/
def rthcXYQuadC (a : Fin 3 → Fin 3 → ℝ) : ℝ := (a 0 1 - a 2 1) * (a 1 1 - a 2 1)
theorem rthcXYQuadC_def (a : Fin 3 → Fin 3 → ℝ) :
    rthcXYQuadC a = (a 0 1 - a 2 1) * (a 1 1 - a 2 1) := rfl

/-- Quadratic middle coefficient
$b = (a_{00} - a_{20})(a_{11} - a_{21}) + (a_{01} - a_{21})(a_{10} - a_{20}) - r_{12}^2$
(Eq. `RTHC9`). -/
def rthcXYQuadB (a : Fin 3 → Fin 3 → ℝ) (r12 : ℝ) : ℝ :=
  (a 0 0 - a 2 0) * (a 1 1 - a 2 1) + (a 0 1 - a 2 1) * (a 1 0 - a 2 0) - r12 ^ 2
theorem rthcXYQuadB_def (a : Fin 3 → Fin 3 → ℝ) (r12 : ℝ) :
    rthcXYQuadB a r12 =
      (a 0 0 - a 2 0) * (a 1 1 - a 2 1) + (a 0 1 - a 2 1) * (a 1 0 - a 2 0) - r12 ^ 2 := rfl

/-- Polarization properties for an off-axis acoustic axis in the $xy$-plane ($n_2 = 0$,
$n_0, n_1 \ne 0$, $r_{12} \ne 0$): $q_2 = 0$, $q_0 q_1 \ne 0$,
$r_{12} n_0 n_1 = -3\sigma q_0 q_1$ (`RTHC5`), and $\sigma = b_{20} n_0^2 + b_{21} n_1^2$
(`RTHC10`). -/
theorem rthc_xyPlane_polarization (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ)
    {n q : Fin 3 → ℝ} (hn2 : n 2 = 0) (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) (hr12 : r12 ≠ 0)
    (hpol : reducedChristoffel (rthcChristoffel a r12 r13 r23 n) =
      σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q)) :
    q 2 = 0 ∧ q 0 * q 1 ≠ 0 ∧ r12 * n 0 * n 1 = -3 * σ * q 0 * q 1 ∧
      σ = rthcReducedCoeff a 2 0 * n 0 ^ 2 + rthcReducedCoeff a 2 1 * n 1 ^ 2 := by
  rw [reducedChristoffel_rthc, polarization_iff_entries (isSymm_rthcChristoffel ..)] at hpol
  rcases hpol with ⟨⟨_, _, h22⟩, ⟨h01, h02, _⟩⟩
  simp only [rthcChristoffel_apply, Fin.sum_univ_three, hn2, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] at h22 h01 h02
  have hprod_ne : r12 * n 0 * n 1 ≠ 0 := mul_ne_zero (mul_ne_zero hr12 hn0) hn1
  have hσ : σ ≠ 0 := fun h0 ↦ hprod_ne (by rw [h0] at h01; linarith)
  have hq01 : q 0 * q 1 ≠ 0 := fun h0 ↦ hprod_ne (by rw [h0] at h01; linarith)
  have hq2 : q 2 = 0 := (mul_eq_zero.mp (by linarith : (-3 * σ * q 0) * q 2 = 0)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hσ) fun h0 ↦ hq01 (by simp [h0]))
  exact ⟨hq2, hq01, by linarith, by rw [hq2] at h22; linarith⟩

/-- Complete acoustic-axis characterization in the $xy$-plane away from the coordinate axes
($n_2 = 0$, $n_0, n_1 \ne 0$, $r_{12} \ne 0$): equivalence with Eq. `RTHC7` and the
Boulanger–Hayes quadratic equation in $t = (n_0 / n_1)^2$ (`RTHC8`–`RTHC9`). -/
theorem rthc_xyPlane_isAcousticAxis_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ)
    {n : Fin 3 → ℝ} (hn2 : n 2 = 0) (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) (hr12 : r12 ≠ 0) :
    let Y := reducedChristoffel (rthcChristoffel a r12 r13 r23 n)
    (IsAcousticAxis (rthcChristoffel a r12 r13 r23 n) ↔
        (Y 0 0 - Y 2 2) * (Y 1 1 - Y 2 2) = r12 ^ 2 * n 0 ^ 2 * n 1 ^ 2) ∧
      (IsAcousticAxis (rthcChristoffel a r12 r13 r23 n) ↔
        rthcXYQuadA a * (n 0 / n 1) ^ 4 + rthcXYQuadB a r12 * (n 0 / n 1) ^ 2 +
          rthcXYQuadC a = 0) := by
  intro Y
  have hYsymm : Y.IsSymm := isSymm_reducedChristoffel (isSymm_rthcChristoffel ..)
  have hYtr : Y.trace = 0 := trace_reducedChristoffel _
  have hiff1 : IsAcousticAxis (rthcChristoffel a r12 r13 r23 n) ↔
      (Y 0 0 - Y 2 2) * (Y 1 1 - Y 2 2) = r12 ^ 2 * n 0 ^ 2 * n 1 ^ 2 := by
    refine ⟨fun hax ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨σ, q, _, hpol⟩ :=
        (isAcousticAxis_iff_polarization hYsymm hYtr).mp (isAcousticAxis_iff_reduced.mp hax)
      obtain ⟨hq2, _, h01eq, _⟩ := rthc_xyPlane_polarization a r12 r13 r23 σ hn2 hn0 hn1 hr12 hpol
      rcases (polarization_iff_entries hYsymm σ q).mp hpol with ⟨⟨h00, h11, h22⟩, _⟩
      have hY22 : Y 2 2 = σ := by rw [hq2] at h22; linarith
      calc (Y 0 0 - Y 2 2) * (Y 1 1 - Y 2 2) = (-3 * σ * q 0 * q 1) ^ 2 := by
              rw [h00, h11, hY22]; ring
        _ = (r12 * n 0 * n 1) ^ 2 := by rw [← h01eq]
        _ = r12 ^ 2 * n 0 ^ 2 * n 1 ^ 2 := by ring
    · rw [isAcousticAxis_iff_reduced, isAcousticAxis_traceless_iff hYtr]
      refine ⟨Y 2 2, (adjugate_smul_one_sub_eq_zero_iff hYsymm hYtr (Y 2 2)).mp ?_⟩
      have hY02 : Y 0 2 = 0 := by simp [Y, reducedChristoffel_rthc, hn2]
      have hY12 : Y 1 2 = 0 := by simp [Y, reducedChristoffel_rthc, hn2]
      have hY20 : Y 2 0 = 0 := by simp [Y, reducedChristoffel_rthc, hn2]
      have hY21 : Y 2 1 = 0 := by simp [Y, reducedChristoffel_rthc, hn2]
      have hY01 : Y 0 1 = r12 * n 0 * n 1 := by simp [Y, reducedChristoffel_rthc]
      have hY10 : Y 1 0 = r12 * n 0 * n 1 := by simp [Y, reducedChristoffel_rthc]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.adjugate_apply,
          Matrix.det_fin_three, Matrix.updateRow_apply, Pi.single_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.isValue,
          ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, one_mul, zero_mul, sub_self, hY02, hY12,
          hY20, hY21, hY01, hY10] <;> first | ring1 | linear_combination heq
  have hiff2 : (Y 0 0 - Y 2 2) * (Y 1 1 - Y 2 2) = r12 ^ 2 * n 0 ^ 2 * n 1 ^ 2 ↔
      rthcXYQuadA a * (n 0 / n 1) ^ 4 + rthcXYQuadB a r12 * (n 0 / n 1) ^ 2 +
        rthcXYQuadC a = 0 := by
    have hsub : ∀ i : Fin 3, Y i i - Y 2 2 =
        (a i 0 - a 2 0) * n 0 ^ 2 + (a i 1 - a 2 1) * n 1 ^ 2 := fun i ↦ by
      rw [reducedChristoffel_diag_sub, rthcChristoffel_apply_diag, rthcChristoffel_apply_diag]
      simp [Fin.sum_univ_three, hn2]; ring
    rw [hsub 0, hsub 1, rthcXYQuadA_def, rthcXYQuadB_def, rthcXYQuadC_def]
    set Q := (a 0 0 - a 2 0) * (a 1 0 - a 2 0) * (n 0 / n 1) ^ 4 +
      ((a 0 0 - a 2 0) * (a 1 1 - a 2 1) + (a 0 1 - a 2 1) * (a 1 0 - a 2 0) - r12 ^ 2) *
        (n 0 / n 1) ^ 2 + (a 0 1 - a 2 1) * (a 1 1 - a 2 1)
    have hscale : ((a 0 0 - a 2 0) * n 0 ^ 2 + (a 0 1 - a 2 1) * n 1 ^ 2) *
        ((a 1 0 - a 2 0) * n 0 ^ 2 + (a 1 1 - a 2 1) * n 1 ^ 2) -
        r12 ^ 2 * n 0 ^ 2 * n 1 ^ 2 = n 1 ^ 4 * Q := by simp only [Q]; field_simp [hn1]; ring
    exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith : n 1 ^ 4 * Q = 0)).resolve_left
        (pow_ne_zero 4 hn1), fun h ↦ by rw [h, mul_zero] at hscale; linarith⟩
  exact ⟨hiff1, hiff1.trans hiff2⟩

/-- For non-isotropic cubic-type RTHC coefficients ($a_{10} = a_{20}$, $a_{01} = a_{21}$,
$r_{12} \ne 0$, and $b \ne 0$), both extreme quadratic coefficients vanish ($a = c = 0$) and no
off-axis direction in the $xy$-plane is an acoustic axis. -/
theorem rthc_xyPlane_cubic_no_offAxis (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ)
    (h10 : a 1 0 = a 2 0) (h01 : a 0 1 = a 2 1) (hr12 : r12 ≠ 0) (hb : rthcXYQuadB a r12 ≠ 0) :
    rthcXYQuadA a = 0 ∧ rthcXYQuadC a = 0 ∧
      ∀ n : Fin 3 → ℝ, n 2 = 0 → n 0 ≠ 0 → n 1 ≠ 0 →
        ¬ IsAcousticAxis (rthcChristoffel a r12 r13 r23 n) := by
  have hA : rthcXYQuadA a = 0 := by simp [rthcXYQuadA_def, h10]
  have hC : rthcXYQuadC a = 0 := by simp [rthcXYQuadC_def, h01]
  refine ⟨hA, hC, fun n hn2 hn0 hn1 hax ↦ ?_⟩
  have hq := (rthc_xyPlane_isAcousticAxis_iff a r12 r13 r23 hn2 hn0 hn1 hr12).2.mp hax
  rw [hA, hC] at hq
  exact hb ((mul_eq_zero.mp (by linarith : rthcXYQuadB a r12 * (n 0 / n 1) ^ 2 = 0)).resolve_right
    (pow_ne_zero 2 (div_ne_zero hn0 hn1)))

private lemma not_iff_pos_of_eq_neg {x y : ℝ} (hx : x ≠ 0) (hxy : x = -y)
    (hi : 0 < x ↔ 0 < y) : False := by
  rcases lt_trichotomy x 0 with hlt | hze | hgt
  exacts [by linarith [hi.mpr (by linarith : 0 < y)], hx hze, by linarith [hi.mp hgt]]

private lemma linear_roots_card_le_one {B C : ℝ} (hBC : B ≠ 0 ∨ C ≠ 0) (T : Finset ℝ)
    (hT : ∀ t ∈ T, B * t + C = 0) : T.card ≤ 1 := by
  by_contra hgt; obtain ⟨t1, ht1, t2, ht2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have h1 := hT t1 ht1; have h2 := hT t2 ht2
  have hB : B = 0 := (mul_eq_zero.mp (by linarith : B * (t1 - t2) = 0)).resolve_right
    (sub_ne_zero.mpr h12)
  exact hBC.elim (· hB) fun h ↦ h (by rw [hB] at h1; linarith)

private lemma quad_roots_card_le_two {A B C : ℝ} (hABC : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) (T : Finset ℝ)
    (hT : ∀ t ∈ T, A * t ^ 2 + B * t + C = 0) : T.card ≤ 2 := by
  by_contra hgt; obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨t2, ht2, t3, ht3, h23⟩ :=
    Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem ht1]; omega : 1 < (T.erase t1).card)
  have e1 := hT t1 ht1; have e2 := hT t2 (Finset.mem_of_mem_erase ht2)
  have e3 := hT t3 (Finset.mem_of_mem_erase ht3)
  have d12 : A * (t1 + t2) + B = 0 :=
    (mul_eq_zero.mp (by linarith : (t1 - t2) * (A * (t1 + t2) + B) = 0)).resolve_left
      (sub_ne_zero.mpr (Finset.ne_of_mem_erase ht2).symm)
  have d13 : A * (t1 + t3) + B = 0 :=
    (mul_eq_zero.mp (by linarith : (t1 - t3) * (A * (t1 + t3) + B) = 0)).resolve_left
      (sub_ne_zero.mpr (Finset.ne_of_mem_erase ht3).symm)
  have hA : A = 0 := (mul_eq_zero.mp (by linarith : A * (t2 - t3) = 0)).resolve_right
    (sub_ne_zero.mpr h23)
  have hB : B = 0 := by rw [hA] at d12; linarith
  exact hABC.elim (· hA) fun h ↦ h.elim (· hB) fun hC ↦ hC (by rw [hA, hB] at e1; linarith)

private lemma card_le_one_of_eq_or_neg (F : Finset (Fin 3 → ℝ)) (v₀ : Fin 3 → ℝ)
    (hF : ∀ u ∈ F, u = v₀ ∨ u = -v₀) (hnc : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u ≠ -v) : F.card ≤ 1 := by
  by_contra hgt; obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  rcases hF u hu with rfl | rfl <;> rcases hF v hv with rfl | rfl
  all_goals first | exact huv rfl | exact hnc _ hu _ hv huv (by simp)

private lemma xyPlane_fiber_card_le_two (F : Finset (Fin 3 → ℝ)) (t : ℝ)
    (hF : ∀ u ∈ F, dotProduct u u = 1 ∧ u 2 = 0 ∧ u 1 ≠ 0 ∧ (u 0 / u 1) ^ 2 = t)
    (hnc : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u ≠ -v) : F.card ≤ 2 := by
  classical
  have hsum : ∀ u ∈ F, u 0 ^ 2 + u 1 ^ 2 = 1 := fun u hu ↦ by
    have : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using (hF u hu).1
    rw [(hF u hu).2.1] at this; linarith
  have hrat : ∀ u ∈ F, u 0 ^ 2 = t * u 1 ^ 2 := fun u hu ↦ by
    rw [← (hF u hu).2.2.2, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (hF u hu).2.2.1)]
  have hsq : ∀ u ∈ F, ∀ v ∈ F, u 0 ^ 2 = v 0 ^ 2 ∧ u 1 ^ 2 = v 1 ^ 2 := fun u hu v hv ↦ by
    have ht_nn : 0 ≤ t := by rw [← (hF u hu).2.2.2]; exact sq_nonneg _
    exact ⟨by nlinarith [hsum u hu, hsum v hv, hrat u hu, hrat v hv],
      by nlinarith [hsum u hu, hsum v hv, hrat u hu, hrat v hv]⟩
  have hcard : F.card ≤ (Finset.univ : Finset Bool).card := by
    refine Finset.card_le_card_of_injOn (fun u ↦ decide (0 < u 0 * u 1))
      (fun _ _ ↦ Finset.mem_univ _) fun u hu v hv heq ↦ ?_
    by_contra huv; obtain ⟨h0, h1⟩ := hsq u hu v hv
    have hu2 := (hF u hu).2.1; have hv2 := (hF v hv).2.1
    have hiff : 0 < u 0 * u 1 ↔ 0 < v 0 * v 1 := by simpa using heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with h0' | h0' <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1' | h1'
    · exact huv (by ext i; fin_cases i <;> simp [h0', h1', hu2, hv2])
    · by_cases hu0 : u 0 = 0
      · have hv0 : v 0 = 0 := by linarith
        exact hnc u hu v hv huv (by ext i; fin_cases i <;> simp [hu0, hv0, h1', hu2, hv2])
      · exact not_iff_pos_of_eq_neg (mul_ne_zero hu0 (hF u hu).2.2.1)
          (by rw [h0', h1']; ring) hiff
    · by_cases hu0 : u 0 = 0
      · have hv0 : v 0 = 0 := by linarith
        exact huv (by ext i; fin_cases i <;> simp [hu0, hv0, h1', hu2, hv2])
      · exact not_iff_pos_of_eq_neg (mul_ne_zero hu0 (hF u hu).2.2.1)
          (by rw [h0', h1']; ring) hiff
    · exact hnc u hu v hv huv (by ext i; fin_cases i <;> simp [h0', h1', hu2, hv2])
  simpa using hcard

private lemma xyPlane_card_le_two_mul_image (S : Finset (Fin 3 → ℝ))
    (hS : ∀ n ∈ S, dotProduct n n = 1 ∧ n 2 = 0 ∧ n 1 ≠ 0)
    (hnc : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) :
    S.card ≤ 2 * (S.image fun n ↦ (n 0 / n 1) ^ 2).card := by
  classical
  set T := S.image fun n ↦ (n 0 / n 1) ^ 2
  calc S.card ≤ (T.biUnion fun t ↦ S.filter fun n ↦ (n 0 / n 1) ^ 2 = t).card :=
        Finset.card_le_card fun n hn ↦ Finset.mem_biUnion.mpr
          ⟨(n 0 / n 1) ^ 2, Finset.mem_image_of_mem _ hn, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
    _ ≤ ∑ t ∈ T, (S.filter fun n ↦ (n 0 / n 1) ^ 2 = t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum fun t _ ↦ xyPlane_fiber_card_le_two _ t
        (fun u hu ↦ ⟨(hS u (Finset.mem_filter.mp hu).1).1,
          (hS u (Finset.mem_filter.mp hu).1).2.1, (hS u (Finset.mem_filter.mp hu).1).2.2,
          (Finset.mem_filter.mp hu).2⟩)
        (fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
    _ = 2 * T.card := by simp [mul_comm]

/-- Sharp counting bound for off-axis acoustic axes in the $xy$-plane: when $r_{12} \ne 0$ and the
Boulanger–Hayes quadratic is not identically zero, there are at most $4$ pairwise non-collinear
off-axis unit acoustic axes in the $xy$-plane. -/
theorem rthc_xyPlane_offAxis_card_le_four (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ)
    (hr12 : r12 ≠ 0) (hnondeg : rthcXYQuadA a ≠ 0 ∨ rthcXYQuadB a r12 ≠ 0 ∨ rthcXYQuadC a ≠ 0)
    (S : Finset (Fin 3 → ℝ))
    (hS : ∀ n ∈ S, dotProduct n n = 1 ∧ n 2 = 0 ∧ n 0 ≠ 0 ∧ n 1 ≠ 0 ∧
      IsAcousticAxis (rthcChristoffel a r12 r13 r23 n))
    (hnc : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) : S.card ≤ 4 := by
  classical
  have h1 := xyPlane_card_le_two_mul_image S
    (fun n hn ↦ ⟨(hS n hn).1, (hS n hn).2.1, (hS n hn).2.2.2.1⟩) hnc
  have hT : (S.image fun n ↦ (n 0 / n 1) ^ 2).card ≤ 2 :=
    quad_roots_card_le_two hnondeg _ fun t ht ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht; obtain ⟨_, hn2, hn0, hn1, hax⟩ := hS n hn
      have hq := (rthc_xyPlane_isAcousticAxis_iff a r12 r13 r23 hn2 hn0 hn1 hr12).2.mp hax
      rwa [show ((n 0 / n 1) ^ 2) ^ 2 = (n 0 / n 1) ^ 4 by ring]
  omega

/-- Sharp total counting bound on the $xy$-plane (including $(1, 0, 0)$ and $(0, 1, 0)$): when
$r_{12} \ne 0$, the Boulanger–Hayes quadratic is not identically zero, and neither coordinate axis
is a transverse-$q_z$ acoustic axis ($a_{00} \ne a_{10}$, $a_{01} \ne a_{11}$), there are at most
$4$ pairwise non-collinear unit acoustic axes in the entire $xy$-plane. -/
theorem rthc_xyPlane_total_card_le_four_of_no_transverse_coord
    (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (hr12 : r12 ≠ 0)
    (hnondeg : rthcXYQuadA a ≠ 0 ∨ rthcXYQuadB a r12 ≠ 0 ∨ rthcXYQuadC a ≠ 0)
    (hno_x : a 0 0 ≠ a 1 0) (hno_y : a 0 1 ≠ a 1 1) (S : Finset (Fin 3 → ℝ))
    (hS : ∀ n ∈ S, dotProduct n n = 1 ∧ n 2 = 0 ∧ IsAcousticAxis (rthcChristoffel a r12 r13 r23 n))
    (hnc : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) : S.card ≤ 4 := by
  classical
  let Sx := S.filter fun n ↦ n 1 = 0; let Sy := S.filter fun n ↦ n 0 = 0
  let Soff := S.filter fun n ↦ n 0 ≠ 0 ∧ n 1 ≠ 0
  have hunit : ∀ n ∈ S, n 0 ^ 2 + n 1 ^ 2 = 1 := fun n hn ↦ by
    have : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using (hS n hn).1
    rw [(hS n hn).2.1] at this; linarith
  have hSx_eq : ∀ n ∈ Sx, n = ![1, 0, 0] ∨ n = -![1, 0, 0] := fun n hn ↦ by
    obtain ⟨hnS, hn1⟩ := Finset.mem_filter.mp hn
    exact (sq_eq_one_iff.mp (by linarith [hunit n hnS, show n 1 ^ 2 = 0 by simp [hn1]] :
      n 0 ^ 2 = 1)).imp (fun h0 ↦ by ext i; fin_cases i <;> simp [h0, hn1, (hS n hnS).2.1])
      (fun h0 ↦ by ext i; fin_cases i <;> simp [h0, hn1, (hS n hnS).2.1])
  have hSy_eq : ∀ n ∈ Sy, n = ![0, 1, 0] ∨ n = -![0, 1, 0] := fun n hn ↦ by
    obtain ⟨hnS, hn0⟩ := Finset.mem_filter.mp hn
    exact (sq_eq_one_iff.mp (by linarith [hunit n hnS, show n 0 ^ 2 = 0 by simp [hn0]] :
      n 1 ^ 2 = 1)).imp (fun h1 ↦ by ext i; fin_cases i <;> simp [hn0, h1, (hS n hnS).2.1])
      (fun h1 ↦ by ext i; fin_cases i <;> simp [hn0, h1, (hS n hnS).2.1])
  have hSx_le := card_le_one_of_eq_or_neg Sx ![1, 0, 0] hSx_eq
    fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
  have hSy_le := card_le_one_of_eq_or_neg Sy ![0, 1, 0] hSy_eq
    fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
  have hcard_le : S.card ≤ Sx.card + Sy.card + Soff.card := by
    have hcov : S ⊆ Sx ∪ (Sy ∪ Soff) := fun n hn ↦
      if h1 : n 1 = 0 then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h1⟩)
      else if h0 : n 0 = 0 then
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h0⟩))
      else Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h0, h1⟩))
    have := Finset.card_le_card hcov; have := Finset.card_union_le Sx (Sy ∪ Soff)
    have := Finset.card_union_le Sy Soff; omega
  have hSoff_quad : ∀ t ∈ Soff.image (fun n ↦ (n 0 / n 1) ^ 2),
      0 < t ∧ rthcXYQuadA a * t ^ 2 + rthcXYQuadB a r12 * t + rthcXYQuadC a = 0 := fun t ht ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht; obtain ⟨hnS, hn0, hn1⟩ := Finset.mem_filter.mp hn
    have hq := (rthc_xyPlane_isAcousticAxis_iff a r12 r13 r23
      (hS n hnS).2.1 hn0 hn1 hr12).2.mp (hS n hnS).2.2
    exact ⟨sq_pos_of_ne_zero (div_ne_zero hn0 hn1),
      by rwa [show ((n 0 / n 1) ^ 2) ^ 2 = (n 0 / n 1) ^ 4 by ring]⟩
  have hSoff_bound := xyPlane_card_le_two_mul_image Soff
    (fun n hn ↦ ⟨(hS n (Finset.mem_filter.mp hn).1).1,
      (hS n (Finset.mem_filter.mp hn).1).2.1, (Finset.mem_filter.mp hn).2.2⟩)
    (fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
  have hA0_of : Sx.Nonempty → rthcXYQuadA a = 0 := fun ⟨u, hu⟩ ↦ by
    have huax := (hS u (Finset.mem_filter.mp hu).1).2.2
    have hax : IsAcousticAxis (rthcChristoffel a r12 r13 r23 ![1, 0, 0]) :=
      (hSx_eq u hu).elim (· ▸ huax) fun h ↦ by rwa [h, rthcChristoffel_neg] at huax
    rcases (rthc_coordAxis_x_isAcousticAxis_iff ..).mp hax with h | h | h
    exacts [by simp [rthcXYQuadA_def, h], by simp [rthcXYQuadA_def, h], absurd h hno_x]
  have hC0_of : Sy.Nonempty → rthcXYQuadC a = 0 := fun ⟨u, hu⟩ ↦ by
    have huax := (hS u (Finset.mem_filter.mp hu).1).2.2
    have hax : IsAcousticAxis (rthcChristoffel a r12 r13 r23 ![0, 1, 0]) :=
      (hSy_eq u hu).elim (· ▸ huax) fun h ↦ by rwa [h, rthcChristoffel_neg] at huax
    rcases (rthc_coordAxis_y_isAcousticAxis_iff ..).mp hax with h | h | h
    exacts [by simp [rthcXYQuadC_def, h], by simp [rthcXYQuadC_def, h], absurd h hno_y]
  by_cases hx : Sx.Nonempty <;> by_cases hy : Sy.Nonempty
  · have hA0 := hA0_of hx; have hC0 := hC0_of hy
    have hBne : rthcXYQuadB a r12 ≠ 0 := hnondeg.elim (absurd hA0) fun h ↦ h.elim id (absurd hC0)
    have hT0 : (Soff.image fun n ↦ (n 0 / n 1) ^ 2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht; obtain ⟨htp, hq⟩ := hSoff_quad t ht; rw [hA0, hC0] at hq
      exact hBne ((mul_eq_zero.mp (by linarith : rthcXYQuadB a r12 * t = 0)).resolve_right
        (ne_of_gt htp))
    omega
  · have hA0 := hA0_of hx
    have hSy0 : Sy.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hy)
    have hT1 := linear_roots_card_le_one (hnondeg.elim (absurd hA0) id) _
      fun t ht ↦ by have hq := (hSoff_quad t ht).2; rw [hA0] at hq; linarith
    omega
  · have hC0 := hC0_of hy
    have hSx0 : Sx.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hx)
    have hT1 := linear_roots_card_le_one (hnondeg.elim Or.inl fun h ↦ h.elim Or.inr (absurd hC0)) _
      fun t ht ↦ by
        obtain ⟨htp, hq⟩ := hSoff_quad t ht; rw [hC0] at hq
        exact (mul_eq_zero.mp (by linarith :
          t * (rthcXYQuadA a * t + rthcXYQuadB a r12) = 0)).resolve_left (ne_of_gt htp)
    omega
  · have hSx0 : Sx.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hx)
    have hSy0 : Sy.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hy)
    have hT2 := quad_roots_card_le_two hnondeg _ fun t ht ↦ (hSoff_quad t ht).2; omega

/-- Leading coefficient of the $yz$-plane Boulanger–Hayes quadratic in $(n_1 / n_2)^2$. -/
def rthcYZQuadA (a : Fin 3 → Fin 3 → ℝ) : ℝ := (a 1 1 - a 0 1) * (a 2 1 - a 0 1)
theorem rthcYZQuadA_def (a : Fin 3 → Fin 3 → ℝ) :
    rthcYZQuadA a = (a 1 1 - a 0 1) * (a 2 1 - a 0 1) := rfl
/-- Constant coefficient of the $yz$-plane Boulanger–Hayes quadratic in $(n_1 / n_2)^2$. -/
def rthcYZQuadC (a : Fin 3 → Fin 3 → ℝ) : ℝ := (a 1 2 - a 0 2) * (a 2 2 - a 0 2)
theorem rthcYZQuadC_def (a : Fin 3 → Fin 3 → ℝ) :
    rthcYZQuadC a = (a 1 2 - a 0 2) * (a 2 2 - a 0 2) := rfl
/-- Middle coefficient of the $yz$-plane Boulanger–Hayes quadratic in $(n_1 / n_2)^2$. -/
def rthcYZQuadB (a : Fin 3 → Fin 3 → ℝ) (r23 : ℝ) : ℝ :=
  (a 1 1 - a 0 1) * (a 2 2 - a 0 2) + (a 1 2 - a 0 2) * (a 2 1 - a 0 1) - r23 ^ 2
theorem rthcYZQuadB_def (a : Fin 3 → Fin 3 → ℝ) (r23 : ℝ) :
    rthcYZQuadB a r23 =
      (a 1 1 - a 0 1) * (a 2 2 - a 0 2) + (a 1 2 - a 0 2) * (a 2 1 - a 0 1) - r23 ^ 2 := rfl

/-- Leading coefficient of the $zx$-plane Boulanger–Hayes quadratic in $(n_2 / n_0)^2$. -/
def rthcXZQuadA (a : Fin 3 → Fin 3 → ℝ) : ℝ := (a 2 2 - a 1 2) * (a 0 2 - a 1 2)
theorem rthcXZQuadA_def (a : Fin 3 → Fin 3 → ℝ) :
    rthcXZQuadA a = (a 2 2 - a 1 2) * (a 0 2 - a 1 2) := rfl
/-- Constant coefficient of the $zx$-plane Boulanger–Hayes quadratic in $(n_2 / n_0)^2$. -/
def rthcXZQuadC (a : Fin 3 → Fin 3 → ℝ) : ℝ := (a 2 0 - a 1 0) * (a 0 0 - a 1 0)
theorem rthcXZQuadC_def (a : Fin 3 → Fin 3 → ℝ) :
    rthcXZQuadC a = (a 2 0 - a 1 0) * (a 0 0 - a 1 0) := rfl
/-- Middle coefficient of the $zx$-plane Boulanger–Hayes quadratic in $(n_2 / n_0)^2$. -/
def rthcXZQuadB (a : Fin 3 → Fin 3 → ℝ) (r13 : ℝ) : ℝ :=
  (a 2 2 - a 1 2) * (a 0 0 - a 1 0) + (a 2 0 - a 1 0) * (a 0 2 - a 1 2) - r13 ^ 2
theorem rthcXZQuadB_def (a : Fin 3 → Fin 3 → ℝ) (r13 : ℝ) :
    rthcXZQuadB a r13 =
      (a 2 2 - a 1 2) * (a 0 0 - a 1 0) + (a 2 0 - a 1 0) * (a 0 2 - a 1 2) - r13 ^ 2 := rfl

/-- Cyclic coordinate permutation symmetry of `rthcChristoffel`: shifting indices by
`cyc = ![1, 2, 0]` conjugates the Christoffel matrix by the orthogonal cyclic permutation matrix
and preserves `IsAcousticAxis`. -/
theorem rthcChristoffel_cyclic_perm (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (n : Fin 3 → ℝ) :
    let cyc : Fin 3 → Fin 3 := ![1, 2, 0]
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      rthcChristoffel (fun i j ↦ a (cyc i) (cyc j)) r23 r12 r13 (fun i ↦ n (cyc i)) =
        P * rthcChristoffel a r12 r13 r23 n * Pᵀ ∧
      (IsAcousticAxis
          (rthcChristoffel (fun i j ↦ a (cyc i) (cyc j)) r23 r12 r13 (fun i ↦ n (cyc i))) ↔
        IsAcousticAxis (rthcChristoffel a r12 r13 r23 n)) := by
  intro cyc P
  have hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have heq : rthcChristoffel (fun i j ↦ a (cyc i) (cyc j)) r23 r12 r13 (fun i ↦ n (cyc i)) =
      P * rthcChristoffel a r12 r13 r23 n * Pᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [P, cyc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        rthcChristoffel_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> ring
  exact ⟨hP, heq, heq ▸ isAcousticAxis_conj_orthogonal hP⟩

private lemma cycVec_injective : Function.Injective (fun (u : Fin 3 → ℝ) i ↦ u (![1, 2, 0] i)) :=
  fun _ _ h ↦ funext fun i ↦ by fin_cases i; exacts [congrFun h 2, congrFun h 0, congrFun h 1]

private lemma dotProduct_cycVec (u : Fin 3 → ℝ) :
    dotProduct (fun i ↦ u (![1, 2, 0] i)) (fun i ↦ u (![1, 2, 0] i)) = dotProduct u u := by
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Sharp total counting bound on the $yz$-plane ($n_0 = 0$, including $(0, 1, 0)$ and $(0, 0, 1)$):
when $r_{23} \ne 0$, the $yz$-plane Boulanger–Hayes quadratic is not identically zero, and neither
in-plane coordinate axis has a transverse-$q_x$ degeneracy ($a_{11} \ne a_{21}$,
$a_{12} \ne a_{22}$), there are at most $4$ pairwise non-collinear unit acoustic axes in the
$yz$-plane. -/
theorem rthc_yzPlane_total_card_le_four_of_no_transverse_coord
    (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (hr23 : r23 ≠ 0)
    (hnondeg : rthcYZQuadA a ≠ 0 ∨ rthcYZQuadB a r23 ≠ 0 ∨ rthcYZQuadC a ≠ 0)
    (hno_y : a 1 1 ≠ a 2 1) (hno_z : a 1 2 ≠ a 2 2) (S : Finset (Fin 3 → ℝ))
    (hS : ∀ n ∈ S, dotProduct n n = 1 ∧ n 0 = 0 ∧ IsAcousticAxis (rthcChristoffel a r12 r13 r23 n))
    (hnc : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) : S.card ≤ 4 := by
  classical
  let cyc : Fin 3 → Fin 3 := ![1, 2, 0]; let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u i ↦ u (cyc i)
  rw [← Finset.card_image_of_injective S cycVec_injective]
  refine rthc_xyPlane_total_card_le_four_of_no_transverse_coord
    (fun i j ↦ a (cyc i) (cyc j)) r23 r12 r13 hr23 hnondeg hno_y hno_z (S.image f) ?_ ?_
  · intro n' hn'; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'
    exact ⟨(dotProduct_cycVec n).trans (hS n hn).1, (hS n hn).2.1,
      (rthcChristoffel_cyclic_perm a r12 r13 r23 n).2.2.mpr (hS n hn).2.2⟩
  · intro u' hu' v' hv' hne hneg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    exact hnc u hu v hv (fun h ↦ hne (congrArg f h)) (cycVec_injective hneg)

/-- Sharp total counting bound on the $zx$-plane ($n_1 = 0$, including $(0, 0, 1)$ and $(1, 0, 0)$):
when $r_{13} \ne 0$, the $zx$-plane Boulanger–Hayes quadratic is not identically zero, and neither
in-plane coordinate axis has a transverse-$q_y$ degeneracy ($a_{22} \ne a_{02}$,
$a_{20} \ne a_{00}$), there are at most $4$ pairwise non-collinear unit acoustic axes in the
$zx$-plane. -/
theorem rthc_xzPlane_total_card_le_four_of_no_transverse_coord
    (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (hr13 : r13 ≠ 0)
    (hnondeg : rthcXZQuadA a ≠ 0 ∨ rthcXZQuadB a r13 ≠ 0 ∨ rthcXZQuadC a ≠ 0)
    (hno_z : a 2 2 ≠ a 0 2) (hno_x : a 2 0 ≠ a 0 0) (S : Finset (Fin 3 → ℝ))
    (hS : ∀ n ∈ S, dotProduct n n = 1 ∧ n 1 = 0 ∧ IsAcousticAxis (rthcChristoffel a r12 r13 r23 n))
    (hnc : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) : S.card ≤ 4 := by
  classical
  let cyc : Fin 3 → Fin 3 := ![1, 2, 0]; let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u i ↦ u (cyc i)
  rw [← Finset.card_image_of_injective S cycVec_injective]
  refine rthc_yzPlane_total_card_le_four_of_no_transverse_coord
    (fun i j ↦ a (cyc i) (cyc j)) r23 r12 r13 hr13 hnondeg hno_z hno_x (S.image f) ?_ ?_
  · intro n' hn'; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'
    exact ⟨(dotProduct_cycVec n).trans (hS n hn).1, (hS n hn).2.1,
      (rthcChristoffel_cyclic_perm a r12 r13 r23 n).2.2.mpr (hS n hn).2.2⟩
  · intro u' hu' v' hv' hne hneg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    exact hnc u hu v hv (fun h ↦ hne (congrArg f h)) (cycVec_injective hneg)

/-- Sharp 12-axis bound across all three coordinate planes: when $r_{12} r_{13} r_{23} \ne 0$,
each of the three coordinate-plane Boulanger–Hayes quadratics is not identically zero, and no
coordinate axis has a transverse-in-plane degeneracy, any finite set of pairwise non-collinear unit
acoustic axes with $n_0 n_1 n_2 = 0$ has cardinality at most $12$. -/
theorem rthc_coordPlanes_card_le_twelve
    (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (hr : r12 * r13 * r23 ≠ 0)
    (hxy : rthcXYQuadA a ≠ 0 ∨ rthcXYQuadB a r12 ≠ 0 ∨ rthcXYQuadC a ≠ 0)
    (hyz : rthcYZQuadA a ≠ 0 ∨ rthcYZQuadB a r23 ≠ 0 ∨ rthcYZQuadC a ≠ 0)
    (hxz : rthcXZQuadA a ≠ 0 ∨ rthcXZQuadB a r13 ≠ 0 ∨ rthcXZQuadC a ≠ 0)
    (hno_xy : a 0 0 ≠ a 1 0 ∧ a 0 1 ≠ a 1 1) (hno_yz : a 1 1 ≠ a 2 1 ∧ a 1 2 ≠ a 2 2)
    (hno_xz : a 2 2 ≠ a 0 2 ∧ a 2 0 ≠ a 0 0) (S : Finset (Fin 3 → ℝ))
    (hS : ∀ n ∈ S, dotProduct n n = 1 ∧ n 0 * n 1 * n 2 = 0 ∧
      IsAcousticAxis (rthcChristoffel a r12 r13 r23 n))
    (hnc : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) : S.card ≤ 12 := by
  classical
  let Sxy := S.filter fun n ↦ n 2 = 0; let Syz := S.filter fun n ↦ n 0 = 0
  let Sxz := S.filter fun n ↦ n 1 = 0
  have hcov : S ⊆ Sxy ∪ (Syz ∪ Sxz) := fun n hn ↦
    (mul_eq_zero.mp (hS n hn).2.1).elim
      (fun h01 ↦ (mul_eq_zero.mp h01).elim
        (fun h0 ↦ Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h0⟩)))
        (fun h1 ↦ Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h1⟩))))
      (fun h2 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h2⟩))
  have hc1 := rthc_xyPlane_total_card_le_four_of_no_transverse_coord a r12 r13 r23
    (fun h ↦ hr (by simp [h])) hxy hno_xy.1 hno_xy.2 Sxy
    (fun n hn ↦ ⟨(hS n (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2,
      (hS n (Finset.mem_filter.mp hn).1).2.2⟩)
    (fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
  have hc2 := rthc_yzPlane_total_card_le_four_of_no_transverse_coord a r12 r13 r23
    (fun h ↦ hr (by simp [h])) hyz hno_yz.1 hno_yz.2 Syz
    (fun n hn ↦ ⟨(hS n (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2,
      (hS n (Finset.mem_filter.mp hn).1).2.2⟩)
    (fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
  have hc3 := rthc_xzPlane_total_card_le_four_of_no_transverse_coord a r12 r13 r23
    (fun h ↦ hr (by simp [h])) hxz hno_xz.1 hno_xz.2 Sxz
    (fun n hn ↦ ⟨(hS n (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2,
      (hS n (Finset.mem_filter.mp hn).1).2.2⟩)
    (fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
  have := Finset.card_le_card hcov; have := Finset.card_union_le Sxy (Syz ∪ Sxz)
  have := Finset.card_union_le Syz Sxz; omega

/-! ### 4. Case (iii): Oblique Axes and Hexagonal Conic -/

/-- First RTHC oblique coupling ratio $\alpha_1 = r_{12} r_{13} / r_{23}$ (Eq. `RTHC12a`). -/
noncomputable def rthcAlpha1 (r12 r13 r23 : ℝ) : ℝ := r12 * r13 / r23
theorem rthcAlpha1_def (r12 r13 r23 : ℝ) : rthcAlpha1 r12 r13 r23 = r12 * r13 / r23 := rfl
/-- Second RTHC oblique coupling ratio $\alpha_2 = r_{12} r_{23} / r_{13}$ (Eq. `RTHC12a`). -/
noncomputable def rthcAlpha2 (r12 r13 r23 : ℝ) : ℝ := r12 * r23 / r13
theorem rthcAlpha2_def (r12 r13 r23 : ℝ) : rthcAlpha2 r12 r13 r23 = r12 * r23 / r13 := rfl
/-- Third RTHC oblique coupling ratio $\alpha_3 = r_{13} r_{23} / r_{12}$ (Eq. `RTHC12a`). -/
noncomputable def rthcAlpha3 (r12 r13 r23 : ℝ) : ℝ := r13 * r23 / r12
theorem rthcAlpha3_def (r12 r13 r23 : ℝ) : rthcAlpha3 r12 r13 r23 = r13 * r23 / r12 := rfl

/-- First material parameter vector in the oblique linear system `RTHC12d` / `RTHC13`. -/
noncomputable def rthcMaterialVec1 (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) : Fin 3 → ℝ :=
  ![rthcReducedCoeff a 0 0 - (2 / 3 : ℝ) * rthcAlpha1 r12 r13 r23,
    rthcReducedCoeff a 0 1 + (1 / 3 : ℝ) * rthcAlpha2 r12 r13 r23,
    rthcReducedCoeff a 0 2 + (1 / 3 : ℝ) * rthcAlpha3 r12 r13 r23]
theorem rthcMaterialVec1_def (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec1 a r12 r13 r23 =
      ![rthcReducedCoeff a 0 0 - (2 / 3 : ℝ) * rthcAlpha1 r12 r13 r23,
        rthcReducedCoeff a 0 1 + (1 / 3 : ℝ) * rthcAlpha2 r12 r13 r23,
        rthcReducedCoeff a 0 2 + (1 / 3 : ℝ) * rthcAlpha3 r12 r13 r23] := rfl
@[simp] theorem rthcMaterialVec1_zero (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec1 a r12 r13 r23 0 =
      rthcReducedCoeff a 0 0 - (2 / 3 : ℝ) * rthcAlpha1 r12 r13 r23 := rfl
@[simp] theorem rthcMaterialVec1_one (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec1 a r12 r13 r23 1 =
      rthcReducedCoeff a 0 1 + (1 / 3 : ℝ) * rthcAlpha2 r12 r13 r23 := rfl
@[simp] theorem rthcMaterialVec1_two (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec1 a r12 r13 r23 2 =
      rthcReducedCoeff a 0 2 + (1 / 3 : ℝ) * rthcAlpha3 r12 r13 r23 := rfl

/-- Second material parameter vector in the oblique linear system `RTHC12d1` / `RTHC13`. -/
noncomputable def rthcMaterialVec2 (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) : Fin 3 → ℝ :=
  ![rthcReducedCoeff a 1 0 + (1 / 3 : ℝ) * rthcAlpha1 r12 r13 r23,
    rthcReducedCoeff a 1 1 - (2 / 3 : ℝ) * rthcAlpha2 r12 r13 r23,
    rthcReducedCoeff a 1 2 + (1 / 3 : ℝ) * rthcAlpha3 r12 r13 r23]
theorem rthcMaterialVec2_def (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec2 a r12 r13 r23 =
      ![rthcReducedCoeff a 1 0 + (1 / 3 : ℝ) * rthcAlpha1 r12 r13 r23,
        rthcReducedCoeff a 1 1 - (2 / 3 : ℝ) * rthcAlpha2 r12 r13 r23,
        rthcReducedCoeff a 1 2 + (1 / 3 : ℝ) * rthcAlpha3 r12 r13 r23] := rfl
@[simp] theorem rthcMaterialVec2_zero (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec2 a r12 r13 r23 0 =
      rthcReducedCoeff a 1 0 + (1 / 3 : ℝ) * rthcAlpha1 r12 r13 r23 := rfl
@[simp] theorem rthcMaterialVec2_one (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec2 a r12 r13 r23 1 =
      rthcReducedCoeff a 1 1 - (2 / 3 : ℝ) * rthcAlpha2 r12 r13 r23 := rfl
@[simp] theorem rthcMaterialVec2_two (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec2 a r12 r13 r23 2 =
      rthcReducedCoeff a 1 2 + (1 / 3 : ℝ) * rthcAlpha3 r12 r13 r23 := rfl

private lemma oblique_q_sq {ra rb rc nx ny nz qx qy qz σ : ℝ}
    (hny : ny ≠ 0) (hnz : nz ≠ 0) (hrc : rc ≠ 0) (hσ : σ ≠ 0)
    (hab : ra * nx * ny = -3 * σ * (qx * qy)) (hac : rb * nx * nz = -3 * σ * (qx * qz))
    (hbc : rc * ny * nz = -3 * σ * (qy * qz)) :
    qx ^ 2 = -(ra * rb / rc / (3 * σ)) * nx ^ 2 := by
  have h3 : (rc * ny * nz) * (-3 * σ * qx ^ 2) = (ra * rb * nx ^ 2) * (ny * nz) := by
    linear_combination (-3 * σ * qx ^ 2) * hbc - (-3 * σ * (qx * qz)) * hab -
      (ra * nx * ny) * hac
  have h4 : rc * (-3 * σ * qx ^ 2) = ra * rb * nx ^ 2 :=
    mul_right_cancel₀ (mul_ne_zero hny hnz) (by linarith)
  field_simp [hrc, hσ]; linarith

/-- Complete polarization relations for an oblique RTHC acoustic axis ($n_0 n_1 n_2 \ne 0$,
$r_{12} r_{13} r_{23} \ne 0$): nonvanishing of $\sigma$ and $q_0 q_1 q_2$, cubic product
identity (`RTHC11`), prolate/oblate sign criterion, squared-polarization proportions (`RTHC12b`),
explicit speed parameter (`RTHC15`), and the two-equation linear system (`RTHC12d`–`RTHC12d1`). -/
theorem rthc_oblique_polarization_relations (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 σ : ℝ)
    {n q : Fin 3 → ℝ} (hq : dotProduct q q = 1) (hn : n 0 * n 1 * n 2 ≠ 0)
    (hr : r12 * r13 * r23 ≠ 0)
    (hpol : reducedChristoffel (rthcChristoffel a r12 r13 r23 n) =
      σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q)) :
    σ ≠ 0 ∧ q 0 * q 1 * q 2 ≠ 0 ∧
      r12 * r13 * r23 * n 0 ^ 2 * n 1 ^ 2 * n 2 ^ 2 =
        -27 * σ ^ 3 * q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2 ∧
      ((σ < 0 ↔ 0 < r12 * r13 * r23) ∧ (0 < σ ↔ r12 * r13 * r23 < 0)) ∧
      (q 0 ^ 2 = -(rthcAlpha1 r12 r13 r23 / (3 * σ)) * n 0 ^ 2 ∧
        q 1 ^ 2 = -(rthcAlpha2 r12 r13 r23 / (3 * σ)) * n 1 ^ 2 ∧
        q 2 ^ 2 = -(rthcAlpha3 r12 r13 r23 / (3 * σ)) * n 2 ^ 2) ∧
      σ = -(1 / 3 : ℝ) * (rthcAlpha1 r12 r13 r23 * n 0 ^ 2 +
        rthcAlpha2 r12 r13 r23 * n 1 ^ 2 + rthcAlpha3 r12 r13 r23 * n 2 ^ 2) ∧
      (dotProduct (rthcMaterialVec1 a r12 r13 r23) ![n 0 ^ 2, n 1 ^ 2, n 2 ^ 2] = 0 ∧
        dotProduct (rthcMaterialVec2 a r12 r13 r23) ![n 0 ^ 2, n 1 ^ 2, n 2 ^ 2] = 0) := by
  have hn0 : n 0 ≠ 0 := fun h ↦ hn (by simp [h]); have hn1 : n 1 ≠ 0 := fun h ↦ hn (by simp [h])
  have hn2 : n 2 ≠ 0 := fun h ↦ hn (by simp [h]); have hr12 : r12 ≠ 0 := fun h ↦ hr (by simp [h])
  have hr13 : r13 ≠ 0 := fun h ↦ hr (by simp [h]); have hr23 : r23 ≠ 0 := fun h ↦ hr (by simp [h])
  rw [reducedChristoffel_rthc, polarization_iff_entries (isSymm_rthcChristoffel ..)] at hpol
  rcases hpol with ⟨⟨h00, h11, _⟩, ⟨h01, h02, h12⟩⟩
  simp only [rthcChristoffel_apply, Fin.sum_univ_three] at h00 h11 h01 h02 h12
  have hprod : r12 * r13 * r23 * n 0 ^ 2 * n 1 ^ 2 * n 2 ^ 2 =
      -27 * σ ^ 3 * q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2 := by
    linear_combination (r13 * n 0 * n 2) * (r23 * n 1 * n 2) * h01 +
      (-3 * σ * (q 0 * q 1)) * (r23 * n 1 * n 2) * h02 +
      (-3 * σ * (q 0 * q 1)) * (-3 * σ * (q 0 * q 2)) * h12
  have hlhs_ne : r12 * r13 * r23 * n 0 ^ 2 * n 1 ^ 2 * n 2 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr (pow_ne_zero 2 hn0)) (pow_ne_zero 2 hn1))
      (pow_ne_zero 2 hn2)
  have hσ : σ ≠ 0 := fun h ↦ hlhs_ne (by rw [hprod, h]; ring)
  have hqprod : q 0 * q 1 * q 2 ≠ 0 := fun h ↦ hlhs_ne (by
    rw [hprod, show -27 * σ ^ 3 * q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2 =
      -27 * σ ^ 3 * (q 0 * q 1 * q 2) ^ 2 by ring, h]; ring)
  have hnpos : 0 < n 0 ^ 2 * n 1 ^ 2 * n 2 ^ 2 := by positivity
  have hqpos : 0 < q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2 :=
    (show q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2 = (q 0 * q 1 * q 2) ^ 2 by ring) ▸ sq_pos_of_ne_zero hqprod
  have hprod' : (r12 * r13 * r23) * (n 0 ^ 2 * n 1 ^ 2 * n 2 ^ 2) =
      (-27 * σ ^ 3) * (q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2) := by linarith
  have hsign1 : σ < 0 ↔ 0 < r12 * r13 * r23 :=
    ⟨fun h ↦ by have : σ ^ 3 < 0 := by nlinarith [sq_pos_of_neg h]
                nlinarith,
     fun h ↦ by by_contra hle; push Not at hle; have : 0 ≤ σ ^ 3 := pow_nonneg hle 3; nlinarith⟩
  have hsign2 : 0 < σ ↔ r12 * r13 * r23 < 0 :=
    ⟨fun h ↦ by have : 0 < σ ^ 3 := pow_pos h 3; nlinarith,
     fun h ↦ by by_contra hle; push Not at hle
                have : σ ^ 3 ≤ 0 := by nlinarith [sq_nonneg σ]
                nlinarith⟩
  have hq0sq : q 0 ^ 2 = -(rthcAlpha1 r12 r13 r23 / (3 * σ)) * n 0 ^ 2 :=
    oblique_q_sq hn1 hn2 hr23 hσ h01 h02 h12
  have hq1sq : q 1 ^ 2 = -(rthcAlpha2 r12 r13 r23 / (3 * σ)) * n 1 ^ 2 :=
    oblique_q_sq (qy := q 0) (qz := q 2) hn0 hn2 hr13 hσ (by linarith) h12 h02
  have hq2sq : q 2 ^ 2 = -(rthcAlpha3 r12 r13 r23 / (3 * σ)) * n 2 ^ 2 :=
    oblique_q_sq (qy := q 0) (qz := q 1) hn0 hn1 hr12 hσ (by linarith) (by linarith) h01
  set α1 := rthcAlpha1 r12 r13 r23; set α2 := rthcAlpha2 r12 r13 r23
  set α3 := rthcAlpha3 r12 r13 r23
  have h3q0 : -3 * σ * q 0 ^ 2 = α1 * n 0 ^ 2 := by rw [hq0sq]; field_simp [hσ]
  have h3q1 : -3 * σ * q 1 ^ 2 = α2 * n 1 ^ 2 := by rw [hq1sq]; field_simp [hσ]
  have h3q2 : -3 * σ * q 2 ^ 2 = α3 * n 2 ^ 2 := by rw [hq2sq]; field_simp [hσ]
  have hqsum : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hq
  have hσ_eq : σ = -(1 / 3 : ℝ) * (α1 * n 0 ^ 2 + α2 * n 1 ^ 2 + α3 * n 2 ^ 2) := by
    linarith [show -3 * σ * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) = -3 * σ by rw [hqsum, mul_one]]
  have hlin1 : dotProduct (rthcMaterialVec1 a r12 r13 r23) ![n 0 ^ 2, n 1 ^ 2, n 2 ^ 2] = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, rthcMaterialVec1_zero, rthcMaterialVec1_one,
      rthcMaterialVec1_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linarith
  have hlin2 : dotProduct (rthcMaterialVec2 a r12 r13 r23) ![n 0 ^ 2, n 1 ^ 2, n 2 ^ 2] = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, rthcMaterialVec2_zero, rthcMaterialVec2_one,
      rthcMaterialVec2_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; linarith
  exact ⟨hσ, hqprod, hprod, ⟨hsign1, hsign2⟩, ⟨hq0sq, hq1sq, hq2sq⟩, hσ_eq, ⟨hlin1, hlin2⟩⟩

private lemma speedParam_of_polarization {σ : ℝ} {q : Fin 3 → ℝ} (hq : dotProduct q q = 1)
    (hσ : σ ≠ 0) :
    speedParam (σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q)) = σ := by
  set Y : Matrix (Fin 3) (Fin 3) ℝ :=
    σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q)
  have hqsum : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hq
  have hdet : Y.det = -2 * σ ^ 3 := by
    simp only [Y, Matrix.det_fin_three, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linear_combination -3 * σ ^ 3 * hqsum
  have htr2 : (Y ^ 2).trace = 6 * σ ^ 2 := by
    have hYsymm : Y.IsSymm := (Matrix.isSymm_one.sub (by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm])).smul σ
    rw [trace_sq_eq_sum_sq hYsymm]
    simp only [Y, Fin.sum_univ_three, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linear_combination 3 * σ ^ 2 * (3 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) + 1) * hqsum
  rw [speedParam_def, hdet, htr2]; field_simp [hσ]; ring

/-- Prolate and oblate classification of an oblique RTHC acoustic axis ($n_0 n_1 n_2 \ne 0$,
$r_{12} r_{13} r_{23} \ne 0$): prolate ($\sigma < 0$) iff $r_{12} r_{13} r_{23} > 0$, and oblate
($\sigma > 0$) iff $r_{12} r_{13} r_{23} < 0$. -/
theorem rthc_oblique_prolate_oblate_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ)
    {n : Fin 3 → ℝ} (hn : n 0 * n 1 * n 2 ≠ 0) (hr : r12 * r13 * r23 ≠ 0)
    (hax : IsAcousticAxis (rthcChristoffel a r12 r13 r23 n)) :
    (IsProlateAxis (reducedChristoffel (rthcChristoffel a r12 r13 r23 n)) ↔
        0 < r12 * r13 * r23) ∧
      (IsOblateAxis (reducedChristoffel (rthcChristoffel a r12 r13 r23 n)) ↔
        r12 * r13 * r23 < 0) := by
  have hYax := isAcousticAxis_iff_reduced.mp hax
  obtain ⟨σ, q, hq, hpol⟩ := (isAcousticAxis_iff_polarization
    (isSymm_reducedChristoffel (isSymm_rthcChristoffel ..)) (trace_reducedChristoffel _)).mp hYax
  obtain ⟨hσ, _, _, ⟨hsign1, hsign2⟩, _, _, _⟩ :=
    rthc_oblique_polarization_relations a r12 r13 r23 σ hq hn hr hpol
  rw [isProlateAxis_iff, isOblateAxis_iff,
    (congrArg speedParam hpol).trans (speedParam_of_polarization hq hσ)]
  exact ⟨⟨fun h ↦ hsign1.mp h.2, fun h ↦ ⟨hYax, hsign1.mpr h⟩⟩,
    ⟨fun h ↦ hsign2.mp h.2, fun h ↦ ⟨hYax, hsign2.mpr h⟩⟩⟩

private lemma exists_smul_crossProduct_of_dot_zero {u v1 v2 : Fin 3 → ℝ}
    (h1 : dotProduct v1 u = 0) (h2 : dotProduct v2 u = 0) (hc : crossProduct v1 v2 ≠ 0) :
    ∃ C : ℝ, u = C • crossProduct v1 v2 := by
  set w := crossProduct v1 v2
  have hdot1 : v1 0 * u 0 + v1 1 * u 1 + v1 2 * u 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h1
  have hdot2 : v2 0 * u 0 + v2 1 * u 1 + v2 2 * u 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h2
  have hcross_zero : ∀ i j : Fin 3, u i * w j = u j * w i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · fin_cases i <;> fin_cases j <;>
        simp_all only [ne_eq, not_true_eq_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, w, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exacts [by linear_combination v1 2 * hdot2 - v2 2 * hdot1,
        by linear_combination v2 1 * hdot1 - v1 1 * hdot2,
        by linear_combination v2 2 * hdot1 - v1 2 * hdot2,
        by linear_combination v1 0 * hdot2 - v2 0 * hdot1,
        by linear_combination v1 1 * hdot2 - v2 1 * hdot1,
        by linear_combination v2 0 * hdot1 - v1 0 * hdot2]
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, w k ≠ 0 := by
    by_contra hall; push Not at hall; exact hc (funext hall)
  refine ⟨u k / w k, funext fun i ↦ ?_⟩; simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, ← hcross_zero i k, mul_div_cancel_right₀ _ hk]

/-- Cross-product formula (`RTHC13`) and sharp oblique counting bound: when $v_1 \times v_2 \ne 0$
and $r_{12} r_{13} r_{23} \ne 0$, every oblique acoustic axis satisfies
$(n_0^2, n_1^2, n_2^2) = C (v_1 \times v_2)$, and there are at most $4$ pairwise non-collinear
unit oblique acoustic axes. -/
theorem rthc_oblique_crossProduct_formula (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ)
    (hr : r12 * r13 * r23 ≠ 0)
    (hcross : crossProduct (rthcMaterialVec1 a r12 r13 r23)
      (rthcMaterialVec2 a r12 r13 r23) ≠ 0) :
    (∀ n : Fin 3 → ℝ, n 0 * n 1 * n 2 ≠ 0 →
      IsAcousticAxis (rthcChristoffel a r12 r13 r23 n) →
      ∃ C : ℝ, ![n 0 ^ 2, n 1 ^ 2, n 2 ^ 2] =
        C • crossProduct (rthcMaterialVec1 a r12 r13 r23) (rthcMaterialVec2 a r12 r13 r23)) ∧
    (∀ S : Finset (Fin 3 → ℝ),
      (∀ n ∈ S, dotProduct n n = 1 ∧ n 0 * n 1 * n 2 ≠ 0 ∧
        IsAcousticAxis (rthcChristoffel a r12 r13 r23 n)) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) → S.card ≤ 4) := by
  set w := crossProduct (rthcMaterialVec1 a r12 r13 r23) (rthcMaterialVec2 a r12 r13 r23)
  have hpart1 : ∀ n : Fin 3 → ℝ, n 0 * n 1 * n 2 ≠ 0 →
      IsAcousticAxis (rthcChristoffel a r12 r13 r23 n) →
      ∃ C : ℝ, ![n 0 ^ 2, n 1 ^ 2, n 2 ^ 2] = C • w := fun n hn hax ↦ by
    obtain ⟨σ, q, hq, hpol⟩ := (isAcousticAxis_iff_polarization
      (isSymm_reducedChristoffel (isSymm_rthcChristoffel ..))
      (trace_reducedChristoffel _)).mp (isAcousticAxis_iff_reduced.mp hax)
    obtain ⟨_, _, _, _, _, _, hlin1, hlin2⟩ :=
      rthc_oblique_polarization_relations a r12 r13 r23 σ hq hn hr hpol
    exact exists_smul_crossProduct_of_dot_zero hlin1 hlin2 hcross
  refine ⟨hpart1, fun S hS hnc ↦ ?_⟩
  classical
  have hsq : ∀ u ∈ S, ∀ v ∈ S, u 0 ^ 2 = v 0 ^ 2 ∧ u 1 ^ 2 = v 1 ^ 2 ∧ u 2 ^ 2 = v 2 ^ 2 :=
    fun u hu v hv ↦ by
      obtain ⟨Cu, hCu⟩ := hpart1 u (hS u hu).2.1 (hS u hu).2.2
      obtain ⟨Cv, hCv⟩ := hpart1 v (hS v hv).2.1 (hS v hv).2.2
      have hu_sum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using (hS u hu).1
      have hv_sum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using (hS v hv).1
      have hu0 := congrFun hCu 0; have hu1 := congrFun hCu 1; have hu2 := congrFun hCu 2
      have hv0 := congrFun hCv 0; have hv1 := congrFun hCv 1; have hv2 := congrFun hCv 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] at hu0 hu1 hu2 hv0 hv1 hv2
      have hw_ne : w 0 + w 1 + w 2 ≠ 0 := fun h0 ↦ by
        have : Cu * (w 0 + w 1 + w 2) = 1 := by linarith
        rw [h0, mul_zero] at this; norm_num at this
      have hCeq : Cu = Cv := mul_right_cancel₀ hw_ne (by linarith)
      exact ⟨by rw [hu0, hv0, hCeq], by rw [hu1, hv1, hCeq], by rw [hu2, hv2, hCeq]⟩
  have hcard : S.card ≤ (Finset.univ : Finset (Bool × Bool)).card := by
    refine Finset.card_le_card_of_injOn
      (fun u ↦ (decide (0 < u 0 * u 2), decide (0 < u 1 * u 2)))
      (fun _ _ ↦ Finset.mem_univ _) fun u hu v hv heq ↦ ?_
    by_contra huv; obtain ⟨h0, h1, h2⟩ := hsq u hu v hv; have hun := (hS u hu).2.1
    have hne02 : u 0 * u 2 ≠ 0 :=
      mul_ne_zero (fun h ↦ hun (by simp [h])) (fun h ↦ hun (by simp [h]))
    have hne12 : u 1 * u 2 ≠ 0 :=
      mul_ne_zero (fun h ↦ hun (by simp [h])) (fun h ↦ hun (by simp [h]))
    have hiff0 : 0 < u 0 * u 2 ↔ 0 < v 0 * v 2 := by simpa using congrArg Prod.fst heq
    have hiff1 : 0 < u 1 * u 2 ↔ 0 < v 1 * v 2 := by simpa using congrArg Prod.snd heq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with h0' | h0' <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1' | h1' <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h2' | h2'
    exacts [huv (by ext i; fin_cases i <;> simp [h0', h1', h2']),
      not_iff_pos_of_eq_neg hne02 (by rw [h0', h2']; ring) hiff0,
      not_iff_pos_of_eq_neg hne12 (by rw [h1', h2']; ring) hiff1,
      not_iff_pos_of_eq_neg hne02 (by rw [h0', h2']; ring) hiff0,
      not_iff_pos_of_eq_neg hne02 (by rw [h0', h2']; ring) hiff0,
      not_iff_pos_of_eq_neg hne12 (by rw [h1', h2']; ring) hiff1,
      not_iff_pos_of_eq_neg hne02 (by rw [h0', h2']; ring) hiff0,
      hnc u hu v hv huv (by ext i; fin_cases i <;> simp [h0', h1', h2'])]
  simpa using hcard

/-- Sharp 16-axis global bound for RTHC crystals: combining at most $12$ coordinate-plane axes and
at most $4$ oblique axes, any finite set of pairwise non-collinear unit acoustic axes on $S^2$ has
cardinality at most $16$. -/
theorem rthc_total_card_le_sixteen
    (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) (hr : r12 * r13 * r23 ≠ 0)
    (hxy : rthcXYQuadA a ≠ 0 ∨ rthcXYQuadB a r12 ≠ 0 ∨ rthcXYQuadC a ≠ 0)
    (hyz : rthcYZQuadA a ≠ 0 ∨ rthcYZQuadB a r23 ≠ 0 ∨ rthcYZQuadC a ≠ 0)
    (hxz : rthcXZQuadA a ≠ 0 ∨ rthcXZQuadB a r13 ≠ 0 ∨ rthcXZQuadC a ≠ 0)
    (hno_xy : a 0 0 ≠ a 1 0 ∧ a 0 1 ≠ a 1 1) (hno_yz : a 1 1 ≠ a 2 1 ∧ a 1 2 ≠ a 2 2)
    (hno_xz : a 2 2 ≠ a 0 2 ∧ a 2 0 ≠ a 0 0)
    (hcross : crossProduct (rthcMaterialVec1 a r12 r13 r23)
      (rthcMaterialVec2 a r12 r13 r23) ≠ 0) (S : Finset (Fin 3 → ℝ))
    (hS : ∀ n ∈ S, dotProduct n n = 1 ∧ IsAcousticAxis (rthcChristoffel a r12 r13 r23 n))
    (hnc : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) : S.card ≤ 16 := by
  classical
  let Spl := S.filter fun n ↦ n 0 * n 1 * n 2 = 0; let Sob := S.filter fun n ↦ n 0 * n 1 * n 2 ≠ 0
  have hcov : S ⊆ Spl ∪ Sob := fun n hn ↦
    if h0 : n 0 * n 1 * n 2 = 0 then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h0⟩)
    else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h0⟩)
  have hc_pl := rthc_coordPlanes_card_le_twelve a r12 r13 r23 hr hxy hyz hxz hno_xy hno_yz hno_xz
    Spl (fun n hn ↦ ⟨(hS n (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2,
      (hS n (Finset.mem_filter.mp hn).1).2⟩)
    (fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
  have hc_ob := (rthc_oblique_crossProduct_formula a r12 r13 r23 hr hcross).2 Sob
    (fun n hn ↦ ⟨(hS n (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2,
      (hS n (Finset.mem_filter.mp hn).1).2⟩)
    (fun u hu v hv ↦ hnc u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
  have := Finset.card_le_card hcov; have := Finset.card_union_le Spl Sob; omega

/-- If all three entries of `rthcMaterialVec1` are strictly positive (or all strictly negative)
and $r_{12} r_{13} r_{23} \ne 0$, then no oblique acoustic axis exists. -/
theorem rthc_oblique_no_axes_of_same_sign (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ)
    (hr : r12 * r13 * r23 ≠ 0)
    (hsign : (∀ i : Fin 3, 0 < rthcMaterialVec1 a r12 r13 r23 i) ∨
      (∀ i : Fin 3, rthcMaterialVec1 a r12 r13 r23 i < 0))
    (n : Fin 3 → ℝ) (hn : n 0 * n 1 * n 2 ≠ 0) :
    ¬ IsAcousticAxis (rthcChristoffel a r12 r13 r23 n) := fun hax ↦ by
  obtain ⟨σ, q, hq, hpol⟩ := (isAcousticAxis_iff_polarization
    (isSymm_reducedChristoffel (isSymm_rthcChristoffel ..))
    (trace_reducedChristoffel _)).mp (isAcousticAxis_iff_reduced.mp hax)
  obtain ⟨_, _, _, _, _, _, hlin1, _⟩ :=
    rthc_oblique_polarization_relations a r12 r13 r23 σ hq hn hr hpol
  have hn0 : 0 < n 0 ^ 2 := sq_pos_of_ne_zero fun h ↦ hn (by simp [h])
  have hn1 : 0 < n 1 ^ 2 := sq_pos_of_ne_zero fun h ↦ hn (by simp [h])
  have hn2 : 0 < n 2 ^ 2 := sq_pos_of_ne_zero fun h ↦ hn (by simp [h])
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hlin1
  rcases hsign with hpos | hneg
  · linarith [mul_pos (hpos 0) hn0, mul_pos (hpos 1) hn1, mul_pos (hpos 2) hn2]
  · linarith [mul_neg_of_neg_of_pos (hneg 0) hn0, mul_neg_of_neg_of_pos (hneg 1) hn1,
      mul_neg_of_neg_of_pos (hneg 2) hn2]

/-- Characterization of equality of the two oblique material vectors (Eq. `RTHC16`). -/
theorem rthc_materialVec_eq_iff (a : Fin 3 → Fin 3 → ℝ) (r12 r13 r23 : ℝ) :
    rthcMaterialVec1 a r12 r13 r23 = rthcMaterialVec2 a r12 r13 r23 ↔
      rthcReducedCoeff a 0 0 = rthcReducedCoeff a 1 0 + rthcAlpha1 r12 r13 r23 ∧
        rthcReducedCoeff a 1 1 = rthcReducedCoeff a 0 1 + rthcAlpha2 r12 r13 r23 ∧
        rthcReducedCoeff a 0 2 = rthcReducedCoeff a 1 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ ?_⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp only [rthcMaterialVec1_zero, rthcMaterialVec1_one, rthcMaterialVec1_two,
      rthcMaterialVec2_zero, rthcMaterialVec2_one, rthcMaterialVec2_two] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rthcMaterialVec1_zero,
        rthcMaterialVec1_one, rthcMaterialVec1_two, rthcMaterialVec2_zero, rthcMaterialVec2_one,
        rthcMaterialVec2_two] <;> linarith

/-- Hexagonal RTHC reduced parameters, equality of the two oblique material vectors, and
equivalence of $v_1 \cdot (n_0^2, n_1^2, n_2^2) = 0$ with both the rational and
cleared-denominator circular-cone equations when $c_{66} = (c_{11} - c_{12})/2$,
$c_{12} + c_{66} \ne 0$, $c_{13} + c_{44} \ne 0$, and $\rho \ne 0$. -/
theorem hexagonal_materialVec_eq (c11 c12 c13 c33 c44 ρ : ℝ)
    (h12 : c12 + (c11 - c12) / 2 ≠ 0) (h13 : c13 + c44 ≠ 0) (hρ : ρ ≠ 0) :
    let c66 := (c11 - c12) / 2
    let a : Fin 3 → Fin 3 → ℝ :=
      ![![c11 / ρ, c66 / ρ, c44 / ρ], ![c66 / ρ, c11 / ρ, c44 / ρ], ![c44 / ρ, c44 / ρ, c33 / ρ]]
    let r12 := (c12 + c66) / ρ; let r13 := (c13 + c44) / ρ
    (rthcReducedCoeff a 0 0 = (2 * c11 - c66 - c44) / (3 * ρ) ∧
      rthcReducedCoeff a 1 0 = (2 * c66 - c11 - c44) / (3 * ρ) ∧
      rthcReducedCoeff a 0 2 = (c44 - c33) / (3 * ρ) ∧
      rthcAlpha1 r12 r13 r13 = (c12 + c66) / ρ ∧ rthcAlpha2 r12 r13 r13 = (c12 + c66) / ρ) ∧
    rthcMaterialVec1 a r12 r13 r13 = rthcMaterialVec2 a r12 r13 r13 ∧
      ∀ n : Fin 3 → ℝ,
        (dotProduct (rthcMaterialVec1 a r12 r13 r13) ![n 0 ^ 2, n 1 ^ 2, n 2 ^ 2] = 0 ↔
          (c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
            (c44 - c33 + (c13 + c44) ^ 2 / (c12 + c66)) * n 2 ^ 2 = 0) ∧
        (((c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
            (c44 - c33 + (c13 + c44) ^ 2 / (c12 + c66)) * n 2 ^ 2 = 0) ↔
          (c12 + c66) * (c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
            ((c12 + c66) * (c44 - c33) + (c13 + c44) ^ 2) * n 2 ^ 2 = 0) := by
  intro c66 a r12 r13
  have hparams : rthcReducedCoeff a 0 0 = (2 * c11 - c66 - c44) / (3 * ρ) ∧
      rthcReducedCoeff a 1 0 = (2 * c66 - c11 - c44) / (3 * ρ) ∧
      rthcReducedCoeff a 0 2 = (c44 - c33) / (3 * ρ) ∧
      rthcAlpha1 r12 r13 r13 = (c12 + c66) / ρ ∧ rthcAlpha2 r12 r13 r13 = (c12 + c66) / ρ := by
    simp only [rthcReducedCoeff_def, rthcAlpha1_def, rthcAlpha2_def, a, r12, r13,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨by field_simp [hρ]; ring, by field_simp [hρ]; ring, by field_simp [hρ]; ring,
      by field_simp [h13, hρ], by field_simp [h13, hρ]⟩
  have hv1 : rthcMaterialVec1 a r12 r13 r13 = rthcMaterialVec2 a r12 r13 r13 := by
    have hb11 : rthcReducedCoeff a 1 1 = rthcReducedCoeff a 0 0 := by
      simp [rthcReducedCoeff_def, a]; ring
    have hb01 : rthcReducedCoeff a 0 1 = rthcReducedCoeff a 1 0 := by
      simp [rthcReducedCoeff_def, a]; ring
    have hb12 : rthcReducedCoeff a 1 2 = rthcReducedCoeff a 0 2 := by simp [rthcReducedCoeff_def, a]
    rw [rthc_materialVec_eq_iff, hb11, hb01, hb12, hparams.1, hparams.2.1, hparams.2.2.2.1,
      hparams.2.2.2.2]
    have hc66_eq : c66 = (c11 - c12) / 2 := rfl
    exact ⟨by rw [hc66_eq]; field_simp [hρ]; ring, by rw [hc66_eq]; field_simp [hρ]; ring, rfl⟩
  refine ⟨hparams, hv1, fun n ↦ ⟨?_, ?_⟩⟩
  · have hdot : dotProduct (rthcMaterialVec1 a r12 r13 r13) ![n 0 ^ 2, n 1 ^ 2, n 2 ^ 2] =
        (1 / (3 * ρ)) * ((c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
          (c44 - c33 + (c13 + c44) ^ 2 / (c12 + c66)) * n 2 ^ 2) := by
      simp only [dotProduct, Fin.sum_univ_three, rthcMaterialVec1_zero, rthcMaterialVec1_one,
        rthcMaterialVec1_two, rthcReducedCoeff_def, rthcAlpha1_def, rthcAlpha2_def,
        rthcAlpha3_def, a, r12, r13, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [h12, h13, hρ]; ring
    rw [hdot, mul_eq_zero]; simp [hρ]
  · have hc66_ne : c12 + c66 ≠ 0 := h12
    have hmul : (c12 + c66) * ((c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
          (c44 - c33 + (c13 + c44) ^ 2 / (c12 + c66)) * n 2 ^ 2) =
        (c12 + c66) * (c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
          ((c12 + c66) * (c44 - c33) + (c13 + c44) ^ 2) * n 2 ^ 2 := by field_simp [hc66_ne]
    exact ⟨fun h ↦ by rw [← hmul, h, mul_zero],
      fun h ↦ (mul_eq_zero.mp (hmul.trans h)).resolve_left hc66_ne⟩

private lemma adjugate_smul_vecMulVec_eq_zero (c : ℝ) (w : Fin 3 → ℝ) :
    (c • Matrix.vecMulVec w w).adjugate = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.vecMulVec_apply] <;> ring

/-- Circular cone of acoustic axes in a hexagonal crystal: with $c_{66} = (c_{11} - c_{12})/2$,
$c_{12} + c_{66} \ne 0$, and $\rho \ne 0$, every direction $\mathbf{n}$ on the circular cone is an
acoustic axis (via exact rank-one factorization of $\Gamma - \lambda \mathbf{I}$). -/
theorem hexagonal_conic_isAcousticAxis (c11 c12 c13 c33 c44 ρ : ℝ) (n : Fin 3 → ℝ)
    (h12 : c12 + (c11 - c12) / 2 ≠ 0) (hρ : ρ ≠ 0)
    (hconic : ((c11 - c12) / 2 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
      (c44 - c33 + (c13 + c44) ^ 2 / (c12 + (c11 - c12) / 2)) * n 2 ^ 2 = 0) :
    IsAcousticAxis (christoffelTensor (hexagonalTensor c11 c12 c13 c33 c44) ρ n) := by
  set c66 := (c11 - c12) / 2; have hc11 : c11 = c12 + 2 * c66 := by dsimp [c66]; ring
  set Γ := christoffelTensor (hexagonalTensor c11 c12 c13 c33 c44) ρ n
  set lam := (c66 * (n 0 ^ 2 + n 1 ^ 2) + c44 * n 2 ^ 2) / ρ
  set w : Fin 3 → ℝ := ![(c12 + c66) * n 0, (c12 + c66) * n 1, (c13 + c44) * n 2]
  have hΓsymm : Γ.IsSymm := isSymm_christoffelTensor
    (Elasticity.isHookeTensor_iff.mp (isHookeTensor_hexagonalTensor ..)).2 ρ n
  have hconic' : (c12 + c66) * ((c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) + (c44 - c33) * n 2 ^ 2) +
      (c13 + c44) ^ 2 * n 2 ^ 2 = 0 := by
    have hm := congrArg ((c12 + c66) * ·) hconic
    have hrew : (c12 + c66) * ((c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
        (c44 - c33 + (c13 + c44) ^ 2 / (c12 + c66)) * n 2 ^ 2) =
      (c12 + c66) * ((c66 - c44) * (n 0 ^ 2 + n 1 ^ 2) + (c44 - c33) * n 2 ^ 2) +
        (c13 + c44) ^ 2 * n 2 ^ 2 := by field_simp [h12]; ring
    linarith [mul_zero (c12 + c66)]
  have hrank1 : Γ - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (ρ * (c12 + c66))⁻¹ • Matrix.vecMulVec w w := by
    have hΓr : Γ = rthcChristoffel
        ![![(c12 + 2 * c66) / ρ, c66 / ρ, c44 / ρ],
          ![c66 / ρ, (c12 + 2 * c66) / ρ, c44 / ρ], ![c44 / ρ, c44 / ρ, c33 / ρ]]
        ((c12 + c66) / ρ) ((c13 + c44) / ρ) ((c13 + c44) / ρ) n := by
      simp only [Γ, hexagonalTensor_def, c66]; rw [← hc11]
      exact christoffelTensor_orthorhombicTensor ..
    rw [hΓr]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.sub_apply,
        rthcChristoffel_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, w, lam] <;>
      field_simp [h12, hρ] <;> first | ring1 | linear_combination -hconic'
  rw [isAcousticAxis_iff_reduced, isAcousticAxis_traceless_iff (trace_reducedChristoffel Γ)]
  refine ⟨lam - traceParam Γ, (adjugate_smul_one_sub_eq_zero_iff
    (isSymm_reducedChristoffel hΓsymm) (trace_reducedChristoffel Γ) (lam - traceParam Γ)).mp ?_⟩
  have hshift : (lam - traceParam Γ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - reducedChristoffel Γ =
      (-(ρ * (c12 + c66))⁻¹) • Matrix.vecMulVec w w := by
    rw [reducedChristoffel_eq, neg_smul, ← hrank1]
    ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hshift]; exact adjugate_smul_vecMulVec_eq_zero _ w

/-- Complete characterization of oblique acoustic axes ($n_0 n_1 n_2 \ne 0$) in a hexagonal
crystal: when $c_{12} + (c_{11} - c_{12})/2 \ne 0$, $c_{13} + c_{44} \ne 0$, and $\rho \ne 0$, an
oblique direction $\mathbf{n}$ is an acoustic axis iff it lies on the hexagonal circular cone. -/
theorem hexagonal_oblique_isAcousticAxis_iff (c11 c12 c13 c33 c44 ρ : ℝ)
    {n : Fin 3 → ℝ} (hn : n 0 * n 1 * n 2 ≠ 0)
    (h12 : c12 + (c11 - c12) / 2 ≠ 0) (h13 : c13 + c44 ≠ 0) (hρ : ρ ≠ 0) :
    IsAcousticAxis (christoffelTensor (hexagonalTensor c11 c12 c13 c33 c44) ρ n) ↔
      ((c11 - c12) / 2 - c44) * (n 0 ^ 2 + n 1 ^ 2) +
        (c44 - c33 + (c13 + c44) ^ 2 / (c12 + (c11 - c12) / 2)) * n 2 ^ 2 = 0 := by
  refine ⟨fun hax ↦ ?_, hexagonal_conic_isAcousticAxis c11 c12 c13 c33 c44 ρ n h12 hρ⟩
  rw [hexagonalTensor_def, christoffelTensor_orthorhombicTensor] at hax
  obtain ⟨σ, q, hq, hpol⟩ := (isAcousticAxis_iff_polarization
    (isSymm_reducedChristoffel (isSymm_rthcChristoffel ..))
    (trace_reducedChristoffel _)).mp (isAcousticAxis_iff_reduced.mp hax)
  have hr : ((c12 + (c11 - c12) / 2) / ρ) * ((c13 + c44) / ρ) * ((c13 + c44) / ρ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero h12 hρ) (div_ne_zero h13 hρ)) (div_ne_zero h13 hρ)
  obtain ⟨_, _, _, _, _, _, hlin1, _⟩ :=
    rthc_oblique_polarization_relations _ _ _ _ σ hq hn hr hpol
  exact ((hexagonal_materialVec_eq c11 c12 c13 c33 c44 ρ h12 h13 hρ).2.2 n).1.mp hlin1

private lemma div_sub_nonneg_of_mul_neg {A B : ℝ} (hAB : A * B < 0) (hBA : B - A ≠ 0) :
    0 ≤ B / (B - A) ∧ 0 ≤ -A / (B - A) := by
  refine ⟨div_nonneg_iff.mpr ?_, div_nonneg_iff.mpr ?_⟩ <;> rcases lt_or_gt_of_ne hBA with h | h
  exacts [Or.inr ⟨by nlinarith [sq_nonneg B], h.le⟩, Or.inl ⟨by nlinarith [sq_nonneg B], h.le⟩,
    Or.inr ⟨by nlinarith [sq_nonneg A], h.le⟩, Or.inl ⟨by nlinarith [sq_nonneg A], h.le⟩]

/-- Explicit circular cone of unit acoustic axes in a hexagonal crystal when the radial and axial
cone coefficients $A = (c_{11} - c_{12})/2 - c_{44}$ and
$B = c_{44} - c_{33} + (c_{13} + c_{44})^2 / (c_{12} + (c_{11} - c_{12})/2)$ have opposite signs
($A B < 0$). -/
theorem hexagonal_conic_circle_of_opposite_signs (c11 c12 c13 c33 c44 ρ φ : ℝ)
    (h12 : c12 + (c11 - c12) / 2 ≠ 0) (hρ : ρ ≠ 0)
    (hopp : ((c11 - c12) / 2 - c44) *
      (c44 - c33 + (c13 + c44) ^ 2 / (c12 + (c11 - c12) / 2)) < 0) :
    let A := (c11 - c12) / 2 - c44
    let B := c44 - c33 + (c13 + c44) ^ 2 / (c12 + (c11 - c12) / 2)
    let n : Fin 3 → ℝ := ![Real.sqrt (B / (B - A)) * Real.cos φ,
      Real.sqrt (B / (B - A)) * Real.sin φ, Real.sqrt (-A / (B - A))]
    dotProduct n n = 1 ∧
      IsAcousticAxis (christoffelTensor (hexagonalTensor c11 c12 c13 c33 c44) ρ n) := by
  intro A B n; have hAB : A * B < 0 := hopp
  have hBA_ne : B - A ≠ 0 := fun h ↦ by
    have hBA : B = A := sub_eq_zero.mp h; rw [hBA] at hAB; nlinarith [sq_nonneg A]
  obtain ⟨hB_nn, hA_nn⟩ := div_sub_nonneg_of_mul_neg hAB hBA_ne
  have hn01 : n 0 ^ 2 + n 1 ^ 2 = B / (B - A) := by
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, Real.sq_sqrt hB_nn]
    linear_combination (B / (B - A)) * Real.cos_sq_add_sin_sq φ
  have hn2 : n 2 ^ 2 = -A / (B - A) := by
    simp only [n, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.sq_sqrt hA_nn]
  have hunit : dotProduct n n = 1 := by
    have hsum : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by rw [hn01, hn2]; field_simp [hBA_ne]; ring
    simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hsum
  refine ⟨hunit, hexagonal_conic_isAcousticAxis c11 c12 c13 c33 c44 ρ n h12 hρ ?_⟩
  change A * (n 0 ^ 2 + n 1 ^ 2) + B * n 2 ^ 2 = 0; rw [hn01, hn2]; field_simp [hBA_ne]; ring

end Papers.arxiv_2407_06717
