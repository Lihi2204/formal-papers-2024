module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gesa Sarnighausen, Anne Wald, Alexander
   Meaney, "Dynamic computerized tomography using inexact models and motion estimation",
   arXiv:2403.08714 (v1), https://arxiv.org/abs/2403.08714v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.PlanarProjection
public import PaperLib.Analysis.RadonTransform.RigidLine
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dynamic Planar Radon Operator, Constant-Speed Affine Motion, and Landmark Least-Squares Recovery

This module formalizes under standard Lean axioms the planar motion-compensated Radon forward
model, the static-plus-inexactness sinogram decomposition, the constant-speed affine deformation
model, the four-landmark $8 \times 6$ overdetermined linear least-squares estimator, the pure-shift
mean corner estimator, and the concrete synthetic shift and stretch phantom motions from
`arXiv:2403.08714v1`.

## Main declarations

- `Papers.arxiv_2403_08714.planarAffineMap`, `Papers.arxiv_2403_08714.planarAffineInv`,
  `Papers.arxiv_2403_08714.planarAffineEquiv`, `Papers.arxiv_2403_08714.planarLinearEquiv`,
  `Papers.arxiv_2403_08714.planarAffineHomeomorph`: planar 2D affine maps $x \mapsto C x + b$,
  Euclidean/$\ell^2$ bridges, explicit inverses $y \mapsto C^{-1}(y - b)$ when $\det C \neq 0$, and
  bundled equivalences and homeomorphisms when $\det C$ is a unit.
- `Papers.arxiv_2403_08714.dynamicPlanarRadon`, `Papers.arxiv_2403_08714.radonModelingError`,
  `Papers.arxiv_2403_08714.dynamicPlanarRadon_eq_static_add_error`,
  `Papers.arxiv_2403_08714.dynamicPlanarRadon_shift`: dynamic planar Radon operator
  $R^\Gamma f(\varphi, s) = R(f \circ \Gamma_\varphi)(\varphi, s)$, modeling-error decomposition
  $R^\Gamma f = R f + \eta$, linearity, identity reduction, and pure-translation sinogram shift.
- `Papers.arxiv_2403_08714.constSpeedMatrix`, `Papers.arxiv_2403_08714.constSpeedShift`,
  `Papers.arxiv_2403_08714.constSpeedMotion`,
  `Papers.arxiv_2403_08714.constSpeedMotion_eq_interp`,
  `Papers.arxiv_2403_08714.hasDerivAt_constSpeedMotion_fst`,
  `Papers.arxiv_2403_08714.hasDerivAt_constSpeedMotion_snd`: constant-speed affine motion
  $\Gamma_t x = A(t) x + b(t)$, endpoint evaluations at $t = 0$ and $t = N - 1$, affine
  interpolation formula, and constant time-derivatives.
- `Papers.arxiv_2403_08714.packAffineParams`, `Papers.arxiv_2403_08714.unpackMatrix`,
  `Papers.arxiv_2403_08714.unpackShift`, `Papers.arxiv_2403_08714.affineParamsEquiv`,
  `Papers.arxiv_2403_08714.landmarkDesignMatrix`, `Papers.arxiv_2403_08714.landmarkTargetVec`,
  `Papers.arxiv_2403_08714.AreNonCollinear`, `Papers.arxiv_2403_08714.landmarkNormalMatrix`,
  `Papers.arxiv_2403_08714.landmarkLeastSquaresObj`,
  `Papers.arxiv_2403_08714.landmarkLeastSquaresEst`: six-parameter bijection, $8 \times 6$
  four-landmark design system, full column rank and positive definiteness of the $6 \times 6$ normal
  matrix on non-collinear landmarks, unique global least-squares minimizer, normal-equation
  characterization, and exact affine motion recovery.
- `Papers.arxiv_2403_08714.rectLandmarks`, `Papers.arxiv_2403_08714.meanShiftEst`,
  `Papers.arxiv_2403_08714.shiftLeastSquaresObj`: rectangle corner landmarks (non-collinear for
  positive width and height on closed axis-aligned rectangles) and unique global least-squares
  optimality and shift recovery of the four-corner mean shift estimator.
- `Papers.arxiv_2403_08714.syntheticShiftMatrix`, `Papers.arxiv_2403_08714.syntheticShiftVec`,
  `Papers.arxiv_2403_08714.syntheticShiftMotion`, `Papers.arxiv_2403_08714.stretchTargetMatrix`,
  `Papers.arxiv_2403_08714.syntheticStretchMatrix`,
  `Papers.arxiv_2403_08714.syntheticStretchMotion`: concrete simulated shift and horizontal
  stretch phantom motions, scan-interval determinant bounds $\det C_2(t) = 1 + t / (N - 1) \ge 1$
  (including $N = 450$), and exact landmark motion recovery on rectangle corners.

## Source correspondence

From `SWM_arxiv.tex` (`arXiv:2403.08714v1`):
- Section 1 (lines 144--167): `planarAffineMap`, `planarAffineInv`, `planarAffineEquiv`,
  `planarLinearEquiv`, `planarAffineHomeomorph`, `dynamicPlanarRadon`, `radonModelingError`,
  `dynamicPlanarRadon_eq_static_add_error`, `dynamicPlanarRadon_id`, `radonModelingError_id`,
  `dynamicPlanarRadon_add`, `dynamicPlanarRadon_const_mul`, `dynamicPlanarRadon_shift`.
- Section 2.2 (`\label{ss:landmark}`, lines 1526--1542):
  `constSpeedMatrix`, `constSpeedShift`, `constSpeedMotion`, `constSpeedMotion_zero`,
  `constSpeedMotion_end`, `constSpeedMotion_eq_interp`, `hasDerivAt_constSpeedMotion_fst`,
  `hasDerivAt_constSpeedMotion_snd`, `packAffineParams`, `unpackMatrix`, `unpackShift`,
  `affineParamsEquiv`, `landmarkDesignMatrix`, `landmarkTargetVec`,
  `landmarkDesignMatrix_mulVec_packAffineParams_eq_iff`, `AreNonCollinear`,
  `injective_landmarkDesignMatrix_mulVec`, `posDef_landmarkNormalMatrix`,
  `existsUnique_landmarkLeastSquaresObj_min`, `unpackMatrix_landmarkLeastSquaresEst`,
  `unpackShift_landmarkLeastSquaresEst`, `rectLandmarks`, `areNonCollinear_rectLandmarks`.
- Section 3.1 (`\label{s:results}`, lines 2681--2736): `meanShiftEst`, `shiftLeastSquaresObj`,
  `existsUnique_shiftLeastSquaresObj_min`, `meanShiftEst_of_shift`, `syntheticShiftMatrix`,
  `syntheticShiftVec`, `syntheticShiftMotion`, `stretchTargetMatrix`, `syntheticStretchMatrix`,
  `syntheticStretchMotion`, `det_syntheticStretchMatrix`, `one_le_det_syntheticStretchMatrix`,
  `det_syntheticStretchMatrix_450`, `syntheticShiftMotion_rectLandmarks_recovery`,
  `syntheticStretchMotion_rectLandmarks_recovery`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08714

open scoped Matrix

/-! ### Planar 2D Affine Transformations and Inverses -/

section PlanarAffine

/-- Planar 2D affine transformation $x \mapsto C x + b$ acting on ordered pairs
$x = (x_1, x_2) \in \mathbb{R} \times \mathbb{R}$ for $C \in \mathbb{R}^{2 \times 2}$ and
$b \in \mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarAffineMap (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (x : ℝ × ℝ) :
    ℝ × ℝ :=
  (C 0 0 * x.1 + C 0 1 * x.2 + b.1, C 1 0 * x.1 + C 1 1 * x.2 + b.2)

/-- Function-level unfolding of `planarAffineMap`. -/
lemma planarAffineMap_def (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    planarAffineMap C b = fun x : ℝ × ℝ ↦
      (C 0 0 * x.1 + C 0 1 * x.2 + b.1, C 1 0 * x.1 + C 1 1 * x.2 + b.2) := rfl

/-- Pair-variable unfolding of `planarAffineMap`. -/
lemma planarAffineMap_eq (C : Matrix (Fin 2) (Fin 2) ℝ) (b x : ℝ × ℝ) :
    planarAffineMap C b x =
      (C 0 0 * x.1 + C 0 1 * x.2 + b.1, C 1 0 * x.1 + C 1 1 * x.2 + b.2) := rfl

/-- Ordered-pair evaluation of `planarAffineMap`. -/
@[simp, grind =]
theorem planarAffineMap_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (x₁ x₂ : ℝ) :
    planarAffineMap C b (x₁, x₂) =
      (C 0 0 * x₁ + C 0 1 * x₂ + b.1, C 1 0 * x₁ + C 1 1 * x₂ + b.2) := rfl

/-- First coordinate $(C x + b)_1 = C_{0, 0} x_1 + C_{0, 1} x_2 + b_1$ of `planarAffineMap`. -/
theorem planarAffineMap_fst (C : Matrix (Fin 2) (Fin 2) ℝ) (b x : ℝ × ℝ) :
    (planarAffineMap C b x).1 = C 0 0 * x.1 + C 0 1 * x.2 + b.1 := rfl

/-- Second coordinate $(C x + b)_2 = C_{1, 0} x_1 + C_{1, 1} x_2 + b_2$ of `planarAffineMap`. -/
theorem planarAffineMap_snd (C : Matrix (Fin 2) (Fin 2) ℝ) (b x : ℝ × ℝ) :
    (planarAffineMap C b x).2 = C 1 0 * x.1 + C 1 1 * x.2 + b.2 := rfl

/-- Matrix-vector representation of `planarAffineMap` via `Matrix.mulVec` on `![x.1, x.2]`. -/
theorem planarAffineMap_eq_mulVec (C : Matrix (Fin 2) (Fin 2) ℝ) (b x : ℝ × ℝ) :
    planarAffineMap C b x =
      ((C *ᵥ ![x.1, x.2]) 0 + b.1, (C *ᵥ ![x.1, x.2]) 1 + b.2) := by
  ext <;> simp [planarAffineMap_fst, planarAffineMap_snd, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Bridge between `planarAffineMap` and `EuclideanSpace ℝ (Fin 2)` via
`MeasureTheory.planarEuclideanEquiv`. -/
theorem planarEuclideanEquiv_planarAffineMap (C : Matrix (Fin 2) (Fin 2) ℝ) (b x : ℝ × ℝ) :
    MeasureTheory.planarEuclideanEquiv (planarAffineMap C b x) =
      WithLp.toLp 2 (C *ᵥ (MeasureTheory.planarEuclideanEquiv x).ofLp) +
        MeasureTheory.planarEuclideanEquiv b := by
  ext i
  fin_cases i <;>
    simp [planarAffineMap_fst, planarAffineMap_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Bridge between `planarAffineMap` and the $\ell^2$-product space `WithLp 2 (ℝ × ℝ)`. -/
theorem toLp_planarAffineMap (C : Matrix (Fin 2) (Fin 2) ℝ) (b x : ℝ × ℝ) :
    WithLp.toLp 2 (planarAffineMap C b x) =
      WithLp.toLp 2 (planarAffineMap C (0, 0) x) + WithLp.toLp 2 b := by
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp [planarAffineMap_fst, planarAffineMap_snd]

/-- With the identity matrix $C = 1$, `planarAffineMap` reduces to pure translation $x + b$. -/
@[simp, grind =]
theorem planarAffineMap_one (b x : ℝ × ℝ) :
    planarAffineMap 1 b x = (x.1 + b.1, x.2 + b.2) := by
  ext <;> simp [planarAffineMap_fst, planarAffineMap_snd]

/-- With $C = 1$ and $b = (0, 0)$, `planarAffineMap` is the identity on $\mathbb{R} \times
\mathbb{R}$. -/
@[grind =]
theorem planarAffineMap_one_zero (x : ℝ × ℝ) :
    planarAffineMap 1 (0, 0) x = x := by
  simp [planarAffineMap_one]

/-- Continuity of `planarAffineMap C b` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_planarAffineMap (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    Continuous (planarAffineMap C b) := by
  rw [planarAffineMap_def]
  fun_prop

/-- Inverse planar 2D affine map $y \mapsto C^{-1}(y - b)$ defined via the nonsingular $2 \times 2$
matrix inverse $C^{-1}$. -/
noncomputable def planarAffineInv (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (y : ℝ × ℝ) :
    ℝ × ℝ :=
  (C⁻¹ 0 0 * (y.1 - b.1) + C⁻¹ 0 1 * (y.2 - b.2),
    C⁻¹ 1 0 * (y.1 - b.1) + C⁻¹ 1 1 * (y.2 - b.2))

/-- Function-level unfolding of `planarAffineInv`. -/
lemma planarAffineInv_def (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    planarAffineInv C b = fun y : ℝ × ℝ ↦
      (C⁻¹ 0 0 * (y.1 - b.1) + C⁻¹ 0 1 * (y.2 - b.2),
        C⁻¹ 1 0 * (y.1 - b.1) + C⁻¹ 1 1 * (y.2 - b.2)) := rfl

/-- Pair-variable unfolding of `planarAffineInv`. -/
lemma planarAffineInv_eq (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ) :
    planarAffineInv C b y =
      (C⁻¹ 0 0 * (y.1 - b.1) + C⁻¹ 0 1 * (y.2 - b.2),
        C⁻¹ 1 0 * (y.1 - b.1) + C⁻¹ 1 1 * (y.2 - b.2)) := rfl

/-- Ordered-pair evaluation of `planarAffineInv`. -/
@[simp, grind =]
theorem planarAffineInv_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (y₁ y₂ : ℝ) :
    planarAffineInv C b (y₁, y₂) =
      (C⁻¹ 0 0 * (y₁ - b.1) + C⁻¹ 0 1 * (y₂ - b.2),
        C⁻¹ 1 0 * (y₁ - b.1) + C⁻¹ 1 1 * (y₂ - b.2)) := rfl

/-- First coordinate of `planarAffineInv`. -/
theorem planarAffineInv_fst (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ) :
    (planarAffineInv C b y).1 = C⁻¹ 0 0 * (y.1 - b.1) + C⁻¹ 0 1 * (y.2 - b.2) := rfl

/-- Second coordinate of `planarAffineInv`. -/
theorem planarAffineInv_snd (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ) :
    (planarAffineInv C b y).2 = C⁻¹ 1 0 * (y.1 - b.1) + C⁻¹ 1 1 * (y.2 - b.2) := rfl

/-- Expressing `planarAffineInv` as the linear map `planarAffineMap C⁻¹ (0, 0)` applied to $y - b$.
-/
theorem planarAffineInv_eq_planarAffineMap_sub (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ) :
    planarAffineInv C b y = planarAffineMap C⁻¹ (0, 0) (y.1 - b.1, y.2 - b.2) := by
  ext <;> simp [planarAffineInv_fst, planarAffineInv_snd]

/-- Euclidean-space bridge for `planarAffineInv` via `MeasureTheory.planarEuclideanEquiv`. -/
theorem planarEuclideanEquiv_planarAffineInv (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ) :
    MeasureTheory.planarEuclideanEquiv (planarAffineInv C b y) =
      WithLp.toLp 2 (C⁻¹ *ᵥ (MeasureTheory.planarEuclideanEquiv (y - b)).ofLp) := by
  ext i
  fin_cases i <;>
    simp [planarAffineInv_fst, planarAffineInv_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit $2 \times 2$ Cramer/adjugate formula for `planarAffineInv`. -/
theorem planarAffineInv_eq_cramer (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ) :
    planarAffineInv C b y =
      ((C 1 1 * (y.1 - b.1) - C 0 1 * (y.2 - b.2)) / C.det,
        (-C 1 0 * (y.1 - b.1) + C 0 0 * (y.2 - b.2)) / C.det) := by
  ext <;>
    simp [planarAffineInv_fst, planarAffineInv_snd, Matrix.inv_def, Matrix.adjugate_fin_two,
      div_eq_inv_mul] <;>
    ring

/-- Continuity of `planarAffineInv C b` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_planarAffineInv (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    Continuous (planarAffineInv C b) := by
  rw [planarAffineInv_def]
  fun_prop

/-- Right-inverse identity $\Gamma(\Gamma^{-1}(y)) = y$ whenever $\det C \neq 0$. -/
theorem planarAffineMap_planarAffineInv {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0)
    (b y : ℝ × ℝ) :
    planarAffineMap C b (planarAffineInv C b y) = y := by
  have hmul : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC)
  have h00 : C 0 0 * C⁻¹ 0 0 + C 0 1 * C⁻¹ 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 0) 0
  have h01 : C 0 0 * C⁻¹ 0 1 + C 0 1 * C⁻¹ 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 0) 1
  have h10 : C 1 0 * C⁻¹ 0 0 + C 1 1 * C⁻¹ 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 1) 0
  have h11 : C 1 0 * C⁻¹ 0 1 + C 1 1 * C⁻¹ 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 1) 1
  ext
  · rw [planarAffineMap_fst, planarAffineInv_fst, planarAffineInv_snd]
    linear_combination (y.1 - b.1) * h00 + (y.2 - b.2) * h01
  · rw [planarAffineMap_snd, planarAffineInv_fst, planarAffineInv_snd]
    linear_combination (y.1 - b.1) * h10 + (y.2 - b.2) * h11

/-- Left-inverse identity $\Gamma^{-1}(\Gamma(x)) = x$ whenever $\det C \neq 0$. -/
theorem planarAffineInv_planarAffineMap {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0)
    (b x : ℝ × ℝ) :
    planarAffineInv C b (planarAffineMap C b x) = x := by
  have hmul : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC)
  have h00 : C⁻¹ 0 0 * C 0 0 + C⁻¹ 0 1 * C 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 0) 0
  have h01 : C⁻¹ 0 0 * C 0 1 + C⁻¹ 0 1 * C 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 0) 1
  have h10 : C⁻¹ 1 0 * C 0 0 + C⁻¹ 1 1 * C 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 1) 0
  have h11 : C⁻¹ 1 0 * C 0 1 + C⁻¹ 1 1 * C 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 1) 1
  ext
  · rw [planarAffineInv_fst, planarAffineMap_fst, planarAffineMap_snd]
    linear_combination x.1 * h00 + x.2 * h01
  · rw [planarAffineInv_snd, planarAffineMap_fst, planarAffineMap_snd]
    linear_combination x.1 * h10 + x.2 * h11

/-- Bundled bijection on $\mathbb{R} \times \mathbb{R}$ induced by `planarAffineMap C b` and
`planarAffineInv C b` when `IsUnit C.det`. -/
noncomputable def planarAffineEquiv (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det)
    (b : ℝ × ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := planarAffineMap C b
  invFun := planarAffineInv C b
  left_inv := by exact planarAffineInv_planarAffineMap hC.ne_zero b
  right_inv := by exact planarAffineMap_planarAffineInv hC.ne_zero b

@[simp, grind =]
theorem planarAffineEquiv_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det)
    (b x : ℝ × ℝ) :
    planarAffineEquiv C hC b x = planarAffineMap C b x := rfl

@[simp, grind =]
theorem planarAffineEquiv_symm_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det)
    (b y : ℝ × ℝ) :
    (planarAffineEquiv C hC b).symm y = planarAffineInv C b y := rfl

/-- Bundled continuous $\mathbb{R}$-linear equivalence on $\mathbb{R} \times \mathbb{R}$ induced by
the linear part $x \mapsto C x$ when `IsUnit C.det`. -/
noncomputable def planarLinearEquiv (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := planarAffineMap C (0, 0)
      map_add' := by
        intro x y
        ext <;> simp [planarAffineMap_fst, planarAffineMap_snd] <;> ring
      map_smul' := by
        intro r x
        ext <;> simp [planarAffineMap_fst, planarAffineMap_snd] <;> ring
      invFun := planarAffineInv C (0, 0)
      left_inv := by exact planarAffineInv_planarAffineMap hC.ne_zero (0, 0)
      right_inv := by exact planarAffineMap_planarAffineInv hC.ne_zero (0, 0) }
  continuous_toFun := by exact continuous_planarAffineMap C (0, 0)
  continuous_invFun := by exact continuous_planarAffineInv C (0, 0)

@[simp, grind =]
theorem planarLinearEquiv_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det) (x : ℝ × ℝ) :
    planarLinearEquiv C hC x = planarAffineMap C (0, 0) x := rfl

@[simp, grind =]
theorem planarLinearEquiv_symm_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det)
    (y : ℝ × ℝ) :
    (planarLinearEquiv C hC).symm y = planarAffineInv C (0, 0) y := rfl

/-- Bundled homeomorphism of $\mathbb{R} \times \mathbb{R}$ induced by `planarAffineMap C b` and
`planarAffineInv C b` when `IsUnit C.det`. -/
noncomputable def planarAffineHomeomorph (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det)
    (b : ℝ × ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toEquiv := planarAffineEquiv C hC b
  continuous_toFun := by exact continuous_planarAffineMap C b
  continuous_invFun := by exact continuous_planarAffineInv C b

@[simp, grind =]
theorem planarAffineHomeomorph_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det)
    (b x : ℝ × ℝ) :
    planarAffineHomeomorph C hC b x = planarAffineMap C b x := rfl

@[simp, grind =]
theorem planarAffineHomeomorph_symm_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : IsUnit C.det)
    (b y : ℝ × ℝ) :
    (planarAffineHomeomorph C hC b).symm y = planarAffineInv C b y := rfl

end PlanarAffine

/-! ### Dynamic Planar Radon Operator and Modeling-Error Decomposition -/

section DynamicPlanarRadon

/-- Dynamic planar Radon operator $R^\Gamma f(\varphi, s) := R(f \circ \Gamma_\varphi)(\varphi, s)$
evaluating the planar Radon projection of the deformed object $x \mapsto f(\Gamma_\varphi(x))$ at
tomograph angle $\varphi$ and beam offset $s$. -/
noncomputable def dynamicPlanarRadon (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    ℝ :=
  MeasureTheory.planarRadonTransform (f ∘ Γ φ) φ s

/-- Definitional unfolding of `dynamicPlanarRadon` in terms of
`MeasureTheory.planarRadonTransform`. -/
lemma dynamicPlanarRadon_def (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    dynamicPlanarRadon Γ f φ s = MeasureTheory.planarRadonTransform (f ∘ Γ φ) φ s := rfl

/-- Line-integral evaluation of `dynamicPlanarRadon` along `MeasureTheory.planarRadonLinePoint`. -/
@[simp low, grind =]
theorem dynamicPlanarRadon_apply (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    dynamicPlanarRadon Γ f φ s =
      ∫ t : ℝ, f (Γ φ (MeasureTheory.planarRadonLinePoint φ s t)) := rfl

/-- Sinogram modeling-inexactness term $\eta(\varphi, s) := R^\Gamma f(\varphi, s) - R f(\varphi,
s)$ measuring the discrepancy between the dynamic Radon operator and the static Radon operator. -/
noncomputable def radonModelingError (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    ℝ :=
  dynamicPlanarRadon Γ f φ s - MeasureTheory.planarRadonTransform f φ s

/-- Definitional unfolding of `radonModelingError`. -/
lemma radonModelingError_def (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    radonModelingError Γ f φ s =
      dynamicPlanarRadon Γ f φ s - MeasureTheory.planarRadonTransform f φ s := rfl

/-- Integral-difference evaluation of `radonModelingError`. -/
@[simp low, grind =]
theorem radonModelingError_apply (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    radonModelingError Γ f φ s =
      (∫ t : ℝ, f (Γ φ (MeasureTheory.planarRadonLinePoint φ s t))) -
        ∫ t : ℝ, f (MeasureTheory.planarRadonLinePoint φ s t) := rfl

/-- Additive decomposition $R^\Gamma f(\varphi, s) = R f(\varphi, s) + \eta(\varphi, s)$ expressing
the dynamic sinogram as the static Radon sinogram plus the modeling error. -/
theorem dynamicPlanarRadon_eq_static_add_error (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (φ s : ℝ) :
    dynamicPlanarRadon Γ f φ s =
      MeasureTheory.planarRadonTransform f φ s + radonModelingError Γ f φ s := by
  rw [radonModelingError_def]
  ring

/-- When $\Gamma_\varphi = \mathrm{id}$ for all $\varphi$, `dynamicPlanarRadon` reduces to the
static planar Radon transform. -/
theorem dynamicPlanarRadon_id {Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} (hΓ : ∀ φ, Γ φ = id) (f : ℝ × ℝ → ℝ)
    (φ s : ℝ) :
    dynamicPlanarRadon Γ f φ s = MeasureTheory.planarRadonTransform f φ s := by
  rw [dynamicPlanarRadon_def, hΓ φ, Function.comp_id]

@[simp, grind =]
theorem dynamicPlanarRadon_id_const (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    dynamicPlanarRadon (fun _ ↦ id) f φ s = MeasureTheory.planarRadonTransform f φ s :=
  dynamicPlanarRadon_id (fun _ ↦ rfl) f φ s

/-- When $\Gamma_\varphi = \mathrm{id}$ for all $\varphi$, the modeling error `radonModelingError`
vanishes identically. -/
theorem radonModelingError_id {Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} (hΓ : ∀ φ, Γ φ = id) (f : ℝ × ℝ → ℝ)
    (φ s : ℝ) :
    radonModelingError Γ f φ s = 0 := by
  rw [radonModelingError_def, dynamicPlanarRadon_id hΓ, sub_self]

@[simp, grind =]
theorem radonModelingError_id_const (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    radonModelingError (fun _ ↦ id) f φ s = 0 :=
  radonModelingError_id (fun _ ↦ rfl) f φ s

/-- `dynamicPlanarRadon` maps the zero density to $0$. -/
@[simp, grind =]
theorem dynamicPlanarRadon_zero (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (φ s : ℝ) :
    dynamicPlanarRadon Γ (fun _ ↦ 0) φ s = 0 :=
  MeasureTheory.planarRadonTransform_zero φ s

/-- Scalar homogeneity of `dynamicPlanarRadon`. -/
theorem dynamicPlanarRadon_const_mul (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (c : ℝ) (f : ℝ × ℝ → ℝ)
    (φ s : ℝ) :
    dynamicPlanarRadon Γ (fun x ↦ c * f x) φ s = c * dynamicPlanarRadon Γ f φ s :=
  MeasureTheory.planarRadonTransform_const_mul c (f ∘ Γ φ) φ s

/-- Compatibility of `dynamicPlanarRadon` with negation. -/
@[simp]
theorem dynamicPlanarRadon_neg (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    dynamicPlanarRadon Γ (fun x ↦ -f x) φ s = -dynamicPlanarRadon Γ f φ s :=
  MeasureTheory.planarRadonTransform_neg (f ∘ Γ φ) φ s

/-- Additivity of `dynamicPlanarRadon` for deformed line-integrable densities. -/
theorem dynamicPlanarRadon_add (Γ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) {f₁ f₂ : ℝ × ℝ → ℝ} (φ s : ℝ)
    (hf₁ : MeasureTheory.Integrable
      (fun t : ℝ ↦ f₁ (Γ φ (MeasureTheory.planarRadonLinePoint φ s t))))
    (hf₂ : MeasureTheory.Integrable
      (fun t : ℝ ↦ f₂ (Γ φ (MeasureTheory.planarRadonLinePoint φ s t)))) :
    dynamicPlanarRadon Γ (fun x ↦ f₁ x + f₂ x) φ s =
      dynamicPlanarRadon Γ f₁ φ s + dynamicPlanarRadon Γ f₂ φ s :=
  MeasureTheory.planarRadonTransform_add φ s hf₁ hf₂

/-- Pure rigid-shift sinogram formula: under $\Gamma_\varphi(x) = x + b(\varphi)$,
$R^\Gamma f(\varphi, s) = R f(\varphi, s + b_1(\varphi)\cos\varphi + b_2(\varphi)\sin\varphi)$. -/
theorem dynamicPlanarRadon_shift (b : ℝ → ℝ × ℝ) (f : ℝ × ℝ → ℝ) (φ s : ℝ) :
    dynamicPlanarRadon (fun φ x ↦ (x.1 + (b φ).1, x.2 + (b φ).2)) f φ s =
      MeasureTheory.planarRadonTransform f φ
        (s + (b φ).1 * Real.cos φ + (b φ).2 * Real.sin φ) := by
  rw [dynamicPlanarRadon_def]
  have hfun : (f ∘ fun x : ℝ × ℝ ↦ (x.1 + (b φ).1, x.2 + (b φ).2)) =
      fun x : ℝ × ℝ ↦ f (x.1 - -(b φ).1, x.2 - -(b φ).2) := by
    ext x
    simp [sub_neg_eq_add]
  rw [hfun, MeasureTheory.planarRadonTransform_translate]
  congr 1
  ring

end DynamicPlanarRadon

/-! ### Constant-Speed Affine Motion Model -/

section ConstantSpeedMotion

/-- Constant-speed affine matrix trajectory $A(t) = I + \frac{t}{N - 1}(A - I)$ interpolating
linearly from $I$ at $t = 0$ to $A$ at $t = N - 1$. -/
noncomputable def constSpeedMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (t / ((N : ℝ) - 1)) • (A - 1)

/-- Definitional unfolding of `constSpeedMatrix`. -/
lemma constSpeedMatrix_def (A : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (t : ℝ) :
    constSpeedMatrix A N t = 1 + (t / ((N : ℝ) - 1)) • (A - 1) := rfl

/-- Entrywise evaluation of `constSpeedMatrix`. -/
@[simp, grind =]
theorem constSpeedMatrix_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (t : ℝ) (i j : Fin 2) :
    constSpeedMatrix A N t i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        (t / ((N : ℝ) - 1)) * (A i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := rfl

/-- Constant-speed translation trajectory $b(t) = \frac{t}{N - 1} b$ interpolating linearly from
$(0, 0)$ at $t = 0$ to $b$ at $t = N - 1$. -/
noncomputable def constSpeedShift (b : ℝ × ℝ) (N : ℕ) (t : ℝ) : ℝ × ℝ :=
  ((t / ((N : ℝ) - 1)) * b.1, (t / ((N : ℝ) - 1)) * b.2)

/-- Definitional unfolding of `constSpeedShift`. -/
lemma constSpeedShift_def (b : ℝ × ℝ) (N : ℕ) (t : ℝ) :
    constSpeedShift b N t = ((t / ((N : ℝ) - 1)) * b.1, (t / ((N : ℝ) - 1)) * b.2) := rfl

/-- Scalar-multiplication form $b(t) = \frac{t}{N - 1} \cdot b$ of `constSpeedShift`. -/
theorem constSpeedShift_eq_smul (b : ℝ × ℝ) (N : ℕ) (t : ℝ) :
    constSpeedShift b N t = (t / ((N : ℝ) - 1)) • b := rfl

@[simp, grind =]
theorem constSpeedShift_fst (b : ℝ × ℝ) (N : ℕ) (t : ℝ) :
    (constSpeedShift b N t).1 = (t / ((N : ℝ) - 1)) * b.1 := rfl

@[simp, grind =]
theorem constSpeedShift_snd (b : ℝ × ℝ) (N : ℕ) (t : ℝ) :
    (constSpeedShift b N t).2 = (t / ((N : ℝ) - 1)) * b.2 := rfl

/-- Constant-speed affine motion $\Gamma_t(x) = A(t) x + b(t)$ over $N$ scan steps. -/
noncomputable def constSpeedMotion (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (N : ℕ) (t : ℝ)
    (x : ℝ × ℝ) : ℝ × ℝ :=
  planarAffineMap (constSpeedMatrix A N t) (constSpeedShift b N t) x

/-- Definitional unfolding of `constSpeedMotion`. -/
lemma constSpeedMotion_def (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (N : ℕ) (t : ℝ)
    (x : ℝ × ℝ) :
    constSpeedMotion A b N t x =
      planarAffineMap (constSpeedMatrix A N t) (constSpeedShift b N t) x := rfl

/-- At initial scan time $t = 0$, `constSpeedMatrix` equals the $2 \times 2$ identity matrix $1$. -/
@[simp, grind =]
theorem constSpeedMatrix_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) :
    constSpeedMatrix A N 0 = 1 := by
  simp [constSpeedMatrix_def]

/-- At initial scan time $t = 0$, `constSpeedShift` equals $(0, 0)$. -/
@[simp, grind =]
theorem constSpeedShift_zero (b : ℝ × ℝ) (N : ℕ) :
    constSpeedShift b N 0 = (0, 0) := by
  simp [constSpeedShift_def]

/-- At initial scan time $t = 0$, `constSpeedMotion` fixes every point $x \in \mathbb{R} \times
\mathbb{R}$. -/
@[simp, grind =]
theorem constSpeedMotion_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (N : ℕ) (x : ℝ × ℝ) :
    constSpeedMotion A b N 0 x = x := by
  simp [constSpeedMotion_def]

private lemma cast_sub_one_ne_zero {N : ℕ} (hN : 2 ≤ N) : ((N : ℝ) - 1) ≠ 0 := by
  have hcast : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  linarith

/-- For $N \ge 2$, at final scan time $t = N - 1$, `constSpeedMatrix` reaches the target matrix
$A$. -/
theorem constSpeedMatrix_end {N : ℕ} (hN : 2 ≤ N) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    constSpeedMatrix A N ((N : ℝ) - 1) = A := by
  rw [constSpeedMatrix_def, div_self (cast_sub_one_ne_zero hN), one_smul, add_sub_cancel]

/-- For $N \ge 2$, at final scan time $t = N - 1$, `constSpeedShift` reaches the target shift $b$.
-/
theorem constSpeedShift_end {N : ℕ} (hN : 2 ≤ N) (b : ℝ × ℝ) :
    constSpeedShift b N ((N : ℝ) - 1) = b := by
  rw [constSpeedShift_eq_smul, div_self (cast_sub_one_ne_zero hN), one_smul]

/-- For $N \ge 2$, at final scan time $t = N - 1$, `constSpeedMotion` equals `planarAffineMap A b`.
-/
theorem constSpeedMotion_end {N : ℕ} (hN : 2 ≤ N) (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : ℝ × ℝ) :
    constSpeedMotion A b N ((N : ℝ) - 1) x = planarAffineMap A b x := by
  rw [constSpeedMotion_def, constSpeedMatrix_end hN, constSpeedShift_end hN]

/-- Exact affine interpolation identity: for $\alpha = t / (N - 1)$,
$\Gamma_t(x) = (1 - \alpha) x + \alpha (A x + b)$. -/
theorem constSpeedMotion_eq_interp (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (N : ℕ) (t : ℝ)
    (x : ℝ × ℝ) :
    constSpeedMotion A b N t x =
      (1 - t / ((N : ℝ) - 1)) • x + (t / ((N : ℝ) - 1)) • planarAffineMap A b x := by
  ext <;>
    simp [constSpeedMotion_def, planarAffineMap_fst, planarAffineMap_snd, constSpeedMatrix_apply,
      constSpeedShift_fst, constSpeedShift_snd] <;>
    ring

/-- Constant time-derivative of the first coordinate of `constSpeedMotion`. -/
theorem hasDerivAt_constSpeedMotion_fst (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (N : ℕ)
    (t : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (constSpeedMotion A b N s x).1)
      (((planarAffineMap A b x).1 - x.1) / ((N : ℝ) - 1)) t := by
  have hfun : (fun s : ℝ ↦ (constSpeedMotion A b N s x).1) =
      fun s : ℝ ↦ x.1 + s * (((planarAffineMap A b x).1 - x.1) / ((N : ℝ) - 1)) := by
    ext s
    rw [constSpeedMotion_eq_interp]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  rw [hfun]
  have hid :=
    ((hasDerivAt_id' t).mul_const
      (((planarAffineMap A b x).1 - x.1) / ((N : ℝ) - 1))).const_add x.1
  rwa [one_mul] at hid

/-- Constant time-derivative of the second coordinate of `constSpeedMotion`. -/
theorem hasDerivAt_constSpeedMotion_snd (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (N : ℕ)
    (t : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (constSpeedMotion A b N s x).2)
      (((planarAffineMap A b x).2 - x.2) / ((N : ℝ) - 1)) t := by
  have hfun : (fun s : ℝ ↦ (constSpeedMotion A b N s x).2) =
      fun s : ℝ ↦ x.2 + s * (((planarAffineMap A b x).2 - x.2) / ((N : ℝ) - 1)) := by
    ext s
    rw [constSpeedMotion_eq_interp]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hfun]
  have hid :=
    ((hasDerivAt_id' t).mul_const
      (((planarAffineMap A b x).2 - x.2) / ((N : ℝ) - 1))).const_add x.2
  rwa [one_mul] at hid

/-- Constant velocity vector $\frac{\mathrm{d}}{\mathrm{d}t}\Gamma_t(x) = \frac{1}{N - 1}((A x + b)
- x)$ of `constSpeedMotion` in $\mathbb{R} \times \mathbb{R}$. -/
theorem hasDerivAt_constSpeedMotion (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) (N : ℕ) (t : ℝ)
    (x : ℝ × ℝ) :
    HasDerivAt (fun s ↦ constSpeedMotion A b N s x)
      ((1 / ((N : ℝ) - 1)) • (planarAffineMap A b x - x)) t := by
  have hprod :=
    (hasDerivAt_constSpeedMotion_fst A b N t x).prodMk
      (hasDerivAt_constSpeedMotion_snd A b N t x)
  convert hprod using 1
  ext <;> simp [div_eq_inv_mul]

end ConstantSpeedMotion

/-! ### Four-Landmark $8 \times 6$ Overdetermined Linear System & Least-Squares Estimation -/

section LandmarkLeastSquares

/-- Packs the four entries of $A \in \mathbb{R}^{2 \times 2}$ and the two components of $b \in
\mathbb{R} \times \mathbb{R}$ into a six-parameter vector $\theta = (A_{0, 0}, A_{0, 1}, A_{1, 0},
A_{1, 1}, b_1, b_2) \in \mathbb{R}^6$. -/
def packAffineParams (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) : Fin 6 → ℝ :=
  ![A 0 0, A 0 1, A 1 0, A 1 1, b.1, b.2]

/-- Definitional unfolding of `packAffineParams`. -/
lemma packAffineParams_def (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    packAffineParams A b = ![A 0 0, A 0 1, A 1 0, A 1 1, b.1, b.2] := rfl

/-- Unpacks the $2 \times 2$ linear matrix $A$ from a six-parameter vector $\theta : \mathrm{Fin}\,6
\to \mathbb{R}$. -/
def unpackMatrix (θ : Fin 6 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then θ 0 else θ 1) else (if j = 0 then θ 2 else θ 3)

/-- Definitional unfolding of `unpackMatrix`. -/
lemma unpackMatrix_def (θ : Fin 6 → ℝ) :
    unpackMatrix θ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then θ 0 else θ 1) else (if j = 0 then θ 2 else θ 3) := rfl

@[simp, grind =] theorem unpackMatrix_zero_zero (θ : Fin 6 → ℝ) : unpackMatrix θ 0 0 = θ 0 := rfl
@[simp, grind =] theorem unpackMatrix_zero_one (θ : Fin 6 → ℝ) : unpackMatrix θ 0 1 = θ 1 := rfl
@[simp, grind =] theorem unpackMatrix_one_zero (θ : Fin 6 → ℝ) : unpackMatrix θ 1 0 = θ 2 := rfl
@[simp, grind =] theorem unpackMatrix_one_one (θ : Fin 6 → ℝ) : unpackMatrix θ 1 1 = θ 3 := rfl

/-- Unpacks the translation shift $(b_1, b_2) = (\theta_4, \theta_5)$ from $\theta :
\mathrm{Fin}\,6 \to \mathbb{R}$. -/
def unpackShift (θ : Fin 6 → ℝ) : ℝ × ℝ := (θ 4, θ 5)

/-- Definitional unfolding of `unpackShift`. -/
lemma unpackShift_def (θ : Fin 6 → ℝ) : unpackShift θ = (θ 4, θ 5) := rfl

@[simp, grind =] theorem unpackShift_fst (θ : Fin 6 → ℝ) : (unpackShift θ).1 = θ 4 := rfl
@[simp, grind =] theorem unpackShift_snd (θ : Fin 6 → ℝ) : (unpackShift θ).2 = θ 5 := rfl

@[simp, grind =]
theorem unpackMatrix_packAffineParams (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    unpackMatrix (packAffineParams A b) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem unpackShift_packAffineParams (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    unpackShift (packAffineParams A b) = b := rfl

@[simp, grind =]
theorem packAffineParams_unpack (θ : Fin 6 → ℝ) :
    packAffineParams (unpackMatrix θ) (unpackShift θ) = θ := by
  ext m
  fin_cases m <;> rfl

/-- Canonical bijection between planar affine motion parameters $(A, b) \in \mathbb{R}^{2 \times 2}
\times (\mathbb{R} \times \mathbb{R})$ and $\mathbb{R}^6$. -/
def affineParamsEquiv : (Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ)) ≃ (Fin 6 → ℝ) where
  toFun p := packAffineParams p.1 p.2
  invFun θ := (unpackMatrix θ, unpackShift θ)
  left_inv := by
    rintro ⟨A, b⟩
    simp
  right_inv := by
    intro θ
    exact packAffineParams_unpack θ

@[simp, grind =]
theorem affineParamsEquiv_apply (p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ)) :
    affineParamsEquiv p = packAffineParams p.1 p.2 := rfl

@[simp, grind =]
theorem affineParamsEquiv_symm_apply (θ : Fin 6 → ℝ) :
    affineParamsEquiv.symm θ = (unpackMatrix θ, unpackShift θ) := rfl

/-- The $8 \times 6$ four-landmark design matrix mapping $\theta \in \mathbb{R}^6$ to the stacked
coordinates $((A x_k + b)_1, (A x_k + b)_2)_{k \in \mathrm{Fin}\,4}$. -/
def landmarkDesignMatrix (x : Fin 4 → ℝ × ℝ) : Matrix (Fin 4 × Fin 2) (Fin 6) ℝ :=
  Matrix.of fun idx col ↦
    if idx.2 = 0 then
      ![(x idx.1).1, (x idx.1).2, 0, 0, 1, 0] col
    else
      ![0, 0, (x idx.1).1, (x idx.1).2, 0, 1] col

/-- Definitional unfolding of `landmarkDesignMatrix`. -/
lemma landmarkDesignMatrix_def (x : Fin 4 → ℝ × ℝ) :
    landmarkDesignMatrix x = Matrix.of fun idx col ↦
      if idx.2 = 0 then
        ![(x idx.1).1, (x idx.1).2, 0, 0, 1, 0] col
      else
        ![0, 0, (x idx.1).1, (x idx.1).2, 0, 1] col := rfl

/-- Stacked target 8-vector $((y_k)_1, (y_k)_2)_{k \in \mathrm{Fin}\,4}$ of observed final landmark
positions. -/
def landmarkTargetVec (y : Fin 4 → ℝ × ℝ) : Fin 4 × Fin 2 → ℝ :=
  fun idx ↦ if idx.2 = 0 then (y idx.1).1 else (y idx.1).2

/-- Definitional unfolding of `landmarkTargetVec`. -/
lemma landmarkTargetVec_def (y : Fin 4 → ℝ × ℝ) :
    landmarkTargetVec y = fun idx ↦ if idx.2 = 0 then (y idx.1).1 else (y idx.1).2 := rfl

@[simp, grind =]
theorem landmarkTargetVec_zero (y : Fin 4 → ℝ × ℝ) (k : Fin 4) :
    landmarkTargetVec y (k, 0) = (y k).1 := rfl

@[simp, grind =]
theorem landmarkTargetVec_one (y : Fin 4 → ℝ × ℝ) (k : Fin 4) :
    landmarkTargetVec y (k, 1) = (y k).2 := rfl

private lemma vec6_five (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    ![a₀, a₁, a₂, a₃, a₄, a₅] (5 : Fin 6) = a₅ := rfl

/-- Evaluation of row $(k, 0)$ of `landmarkDesignMatrix x *ᵥ θ`. -/
@[simp, grind =]
theorem landmarkDesignMatrix_mulVec_zero (x : Fin 4 → ℝ × ℝ) (θ : Fin 6 → ℝ) (k : Fin 4) :
    (landmarkDesignMatrix x *ᵥ θ) (k, 0) =
      (planarAffineMap (unpackMatrix θ) (unpackShift θ) (x k)).1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six, planarAffineMap_fst, unpackMatrix_zero_zero,
    unpackMatrix_zero_one, unpackShift_fst]
  simp only [landmarkDesignMatrix_def, Matrix.of_apply, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, vec6_five]
  ring

/-- Evaluation of row $(k, 1)$ of `landmarkDesignMatrix x *ᵥ θ`. -/
@[simp, grind =]
theorem landmarkDesignMatrix_mulVec_one (x : Fin 4 → ℝ × ℝ) (θ : Fin 6 → ℝ) (k : Fin 4) :
    (landmarkDesignMatrix x *ᵥ θ) (k, 1) =
      (planarAffineMap (unpackMatrix θ) (unpackShift θ) (x k)).2 := by
  have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six, planarAffineMap_snd, unpackMatrix_one_zero,
    unpackMatrix_one_one, unpackShift_snd]
  simp only [landmarkDesignMatrix_def, Matrix.of_apply, h10, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, vec6_five]
  ring

/-- Exact algebraic equivalence between the $8 \times 6$ linear system $M(x)\,\theta(A, b) = z(y)$
and the four planar landmark equations $A x_k + b = y_k$ ($k \in \mathrm{Fin}\,4$). -/
theorem landmarkDesignMatrix_mulVec_packAffineParams_eq_iff (x y : Fin 4 → ℝ × ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    landmarkDesignMatrix x *ᵥ packAffineParams A b = landmarkTargetVec y ↔
      ∀ k : Fin 4, planarAffineMap A b (x k) = y k := by
  constructor
  · intro h k
    have h0 := congr_fun h (k, 0)
    have h1 := congr_fun h (k, 1)
    simp only [landmarkDesignMatrix_mulVec_zero, landmarkDesignMatrix_mulVec_one,
      unpackMatrix_packAffineParams, unpackShift_packAffineParams, landmarkTargetVec_zero,
      landmarkTargetVec_one] at h0 h1
    exact Prod.ext h0 h1
  · intro h
    ext ⟨k, c⟩
    fin_cases c <;> simp [h k]

/-- Non-collinearity predicate $(x_1 - x_0)(y_2 - y_0) - (y_1 - y_0)(x_2 - x_0) \neq 0$ for three
planar points $p_0, p_1, p_2 \in \mathbb{R} \times \mathbb{R}$. -/
def AreNonCollinear (p₀ p₁ p₂ : ℝ × ℝ) : Prop :=
  (p₁.1 - p₀.1) * (p₂.2 - p₀.2) - (p₁.2 - p₀.2) * (p₂.1 - p₀.1) ≠ 0

/-- Definitional unfolding of `AreNonCollinear`. -/
lemma areNonCollinear_def (p₀ p₁ p₂ : ℝ × ℝ) :
    AreNonCollinear p₀ p₁ p₂ ↔
      (p₁.1 - p₀.1) * (p₂.2 - p₀.2) - (p₁.2 - p₀.2) * (p₂.1 - p₀.1) ≠ 0 := Iff.rfl

@[simp, grind =]
theorem areNonCollinear_iff (p₀ p₁ p₂ : ℝ × ℝ) :
    AreNonCollinear p₀ p₁ p₂ ↔
      (p₁.1 - p₀.1) * (p₂.2 - p₀.2) - (p₁.2 - p₀.2) * (p₂.1 - p₀.1) ≠ 0 := Iff.rfl

private lemma eq_zero_of_three_nonCollinear_eqs {p₀ p₁ p₂ : ℝ × ℝ} (hnc : AreNonCollinear p₀ p₁ p₂)
    {u v w : ℝ} (h0 : u * p₀.1 + v * p₀.2 + w = 0) (h1 : u * p₁.1 + v * p₁.2 + w = 0)
    (h2 : u * p₂.1 + v * p₂.2 + w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  let D : ℝ := (p₁.1 - p₀.1) * (p₂.2 - p₀.2) - (p₁.2 - p₀.2) * (p₂.1 - p₀.1)
  have hD : D ≠ 0 := hnc
  have huD : D * u = 0 := by
    dsimp only [D]
    linear_combination (p₂.2 - p₀.2) * (h1 - h0) - (p₁.2 - p₀.2) * (h2 - h0)
  have hvD : D * v = 0 := by
    dsimp only [D]
    linear_combination (p₁.1 - p₀.1) * (h2 - h0) - (p₂.1 - p₀.1) * (h1 - h0)
  have hu : u = 0 := (mul_eq_zero.mp huD).resolve_left hD
  have hv : v = 0 := (mul_eq_zero.mp hvD).resolve_left hD
  have hw : w = 0 := by linear_combination h0 - p₀.1 * hu - p₀.2 * hv
  exact ⟨hu, hv, hw⟩

/-- Whenever three of the four landmarks $x_{i_0}, x_{i_1}, x_{i_2}$ are non-collinear, the
$8 \times 6$ design matrix `landmarkDesignMatrix x` has injective `mulVec` (full column rank $6$).
-/
theorem injective_landmarkDesignMatrix_mulVec_of_triple {x : Fin 4 → ℝ × ℝ} {i₀ i₁ i₂ : Fin 4}
    (hnc : AreNonCollinear (x i₀) (x i₁) (x i₂)) :
    Function.Injective (landmarkDesignMatrix x).mulVec := by
  intro θ₁ θ₂ h
  have hsub : landmarkDesignMatrix x *ᵥ (θ₁ - θ₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hrow0 : ∀ k : Fin 4,
      (θ₁ - θ₂) 0 * (x k).1 + (θ₁ - θ₂) 1 * (x k).2 + (θ₁ - θ₂) 4 = 0 := by
    intro k
    simpa [planarAffineMap_fst] using congr_fun hsub (k, 0)
  have hrow1 : ∀ k : Fin 4,
      (θ₁ - θ₂) 2 * (x k).1 + (θ₁ - θ₂) 3 * (x k).2 + (θ₁ - θ₂) 5 = 0 := by
    intro k
    simpa [planarAffineMap_snd] using congr_fun hsub (k, 1)
  obtain ⟨hd0, hd1, hd4⟩ :=
    eq_zero_of_three_nonCollinear_eqs hnc (hrow0 i₀) (hrow0 i₁) (hrow0 i₂)
  obtain ⟨hd2, hd3, hd5⟩ :=
    eq_zero_of_three_nonCollinear_eqs hnc (hrow1 i₀) (hrow1 i₁) (hrow1 i₂)
  ext m
  fin_cases m
  · exact sub_eq_zero.mp hd0
  · exact sub_eq_zero.mp hd1
  · exact sub_eq_zero.mp hd2
  · exact sub_eq_zero.mp hd3
  · exact sub_eq_zero.mp hd4
  · exact sub_eq_zero.mp hd5

/-- Whenever landmarks $x_0, x_1, x_2$ are non-collinear, `(landmarkDesignMatrix x).mulVec` is
injective. -/
theorem injective_landmarkDesignMatrix_mulVec {x : Fin 4 → ℝ × ℝ}
    (hnc : AreNonCollinear (x 0) (x 1) (x 2)) :
    Function.Injective (landmarkDesignMatrix x).mulVec :=
  injective_landmarkDesignMatrix_mulVec_of_triple hnc

/-- The $6 \times 6$ Gram/normal matrix $G(x) := M(x)^\top M(x)$ of the four-landmark design
system. -/
def landmarkNormalMatrix (x : Fin 4 → ℝ × ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (landmarkDesignMatrix x)ᵀ * landmarkDesignMatrix x

/-- Definitional unfolding of `landmarkNormalMatrix`. -/
lemma landmarkNormalMatrix_def (x : Fin 4 → ℝ × ℝ) :
    landmarkNormalMatrix x = (landmarkDesignMatrix x)ᵀ * landmarkDesignMatrix x := rfl

/-- `landmarkNormalMatrix x` is positive semidefinite for every landmark configuration $x$. -/
theorem posSemidef_landmarkNormalMatrix (x : Fin 4 → ℝ × ℝ) :
    (landmarkNormalMatrix x).PosSemidef := by
  rw [landmarkNormalMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (landmarkDesignMatrix x)

/-- `landmarkNormalMatrix x` is symmetric for every landmark configuration $x$. -/
theorem isSymm_landmarkNormalMatrix (x : Fin 4 → ℝ × ℝ) :
    (landmarkNormalMatrix x).IsSymm := by
  rw [landmarkNormalMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Whenever $x_0, x_1, x_2$ are non-collinear, the $6 \times 6$ normal matrix
`landmarkNormalMatrix x` is symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_landmarkNormalMatrix {x : Fin 4 → ℝ × ℝ}
    (hnc : AreNonCollinear (x 0) (x 1) (x 2)) :
    (landmarkNormalMatrix x).PosDef := by
  rw [landmarkNormalMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.conjTranspose_mul_self (landmarkDesignMatrix x)
    (injective_landmarkDesignMatrix_mulVec hnc)

/-- Whenever $x_0, x_1, x_2$ are non-collinear, $\det(\mathrm{landmarkNormalMatrix}\,x) > 0$. -/
theorem det_landmarkNormalMatrix_pos {x : Fin 4 → ℝ × ℝ}
    (hnc : AreNonCollinear (x 0) (x 1) (x 2)) :
    0 < (landmarkNormalMatrix x).det :=
  (posDef_landmarkNormalMatrix hnc).det_pos

/-- Whenever $x_0, x_1, x_2$ are non-collinear, `landmarkNormalMatrix x` has unit determinant
(hence is nonsingular). -/
theorem isUnit_det_landmarkNormalMatrix {x : Fin 4 → ℝ × ℝ}
    (hnc : AreNonCollinear (x 0) (x 1) (x 2)) :
    IsUnit (landmarkNormalMatrix x).det :=
  isUnit_iff_ne_zero.mpr (det_landmarkNormalMatrix_pos hnc).ne'

/-- Sum-of-squared-residuals least-squares objective $\| M(x)\theta - z(y) \|_2^2$ on
$\mathbb{R}^6$. -/
def landmarkLeastSquaresObj (x y : Fin 4 → ℝ × ℝ) (θ : Fin 6 → ℝ) : ℝ :=
  ∑ idx : Fin 4 × Fin 2, ((landmarkDesignMatrix x *ᵥ θ) idx - landmarkTargetVec y idx) ^ 2

/-- Definitional unfolding of `landmarkLeastSquaresObj`. -/
lemma landmarkLeastSquaresObj_def (x y : Fin 4 → ℝ × ℝ) (θ : Fin 6 → ℝ) :
    landmarkLeastSquaresObj x y θ =
      ∑ idx : Fin 4 × Fin 2, ((landmarkDesignMatrix x *ᵥ θ) idx - landmarkTargetVec y idx) ^ 2 :=
  rfl

/-- Closed-form normal-equation least-squares estimator
$\hat\theta(x, y) := (M(x)^\top M(x))^{-1} M(x)^\top z(y)$. -/
noncomputable def landmarkLeastSquaresEst (x y : Fin 4 → ℝ × ℝ) : Fin 6 → ℝ :=
  (landmarkNormalMatrix x)⁻¹ *ᵥ ((landmarkDesignMatrix x)ᵀ *ᵥ landmarkTargetVec y)

/-- Definitional unfolding of `landmarkLeastSquaresEst`. -/
lemma landmarkLeastSquaresEst_def (x y : Fin 4 → ℝ × ℝ) :
    landmarkLeastSquaresEst x y =
      (landmarkNormalMatrix x)⁻¹ *ᵥ ((landmarkDesignMatrix x)ᵀ *ᵥ landmarkTargetVec y) := rfl

private lemma sum_mulVec_mul_eq_dotProduct_transpose_mulVec
    (M : Matrix (Fin 4 × Fin 2) (Fin 6) ℝ) (δ : Fin 6 → ℝ) (r : Fin 4 × Fin 2 → ℝ) :
    (∑ idx : Fin 4 × Fin 2, (M *ᵥ δ) idx * r idx) = δ ⬝ᵥ (Mᵀ *ᵥ r) := by
  change (M *ᵥ δ) ⬝ᵥ r = δ ⬝ᵥ (Mᵀ *ᵥ r)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma landmarkLeastSquaresObj_add_step (x y : Fin 4 → ℝ × ℝ) (θ₀ δ : Fin 6 → ℝ) :
    landmarkLeastSquaresObj x y (θ₀ + δ) =
      landmarkLeastSquaresObj x y θ₀ +
        2 * (δ ⬝ᵥ (landmarkNormalMatrix x *ᵥ θ₀ -
          (landmarkDesignMatrix x)ᵀ *ᵥ landmarkTargetVec y)) +
        ∑ idx : Fin 4 × Fin 2, ((landmarkDesignMatrix x *ᵥ δ) idx) ^ 2 := by
  have hterm : ∀ idx : Fin 4 × Fin 2,
      ((landmarkDesignMatrix x *ᵥ (θ₀ + δ)) idx - landmarkTargetVec y idx) ^ 2 =
        ((landmarkDesignMatrix x *ᵥ θ₀ - landmarkTargetVec y) idx) ^ 2 +
          2 * ((landmarkDesignMatrix x *ᵥ δ) idx *
            (landmarkDesignMatrix x *ᵥ θ₀ - landmarkTargetVec y) idx) +
          ((landmarkDesignMatrix x *ᵥ δ) idx) ^ 2 := by
    intro idx
    simp only [Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
    ring
  have hcross : (∑ idx : Fin 4 × Fin 2,
      (landmarkDesignMatrix x *ᵥ δ) idx *
        (landmarkDesignMatrix x *ᵥ θ₀ - landmarkTargetVec y) idx) =
      δ ⬝ᵥ (landmarkNormalMatrix x *ᵥ θ₀ -
        (landmarkDesignMatrix x)ᵀ *ᵥ landmarkTargetVec y) := by
    rw [sum_mulVec_mul_eq_dotProduct_transpose_mulVec]
    congr 1
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, landmarkNormalMatrix_def]
  rw [landmarkLeastSquaresObj_def, landmarkLeastSquaresObj_def]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
  rfl

/-- Exact equivalence between global minimization of `landmarkLeastSquaresObj x y` and the normal
equations $G(x) \hat\theta = M(x)^\top z(y)$. -/
theorem landmarkLeastSquaresObj_min_iff_normalEq (x y : Fin 4 → ℝ × ℝ) (θ₀ : Fin 6 → ℝ) :
    (∀ θ : Fin 6 → ℝ, landmarkLeastSquaresObj x y θ₀ ≤ landmarkLeastSquaresObj x y θ) ↔
      landmarkNormalMatrix x *ᵥ θ₀ = (landmarkDesignMatrix x)ᵀ *ᵥ landmarkTargetVec y := by
  let g : Fin 6 → ℝ :=
    landmarkNormalMatrix x *ᵥ θ₀ - (landmarkDesignMatrix x)ᵀ *ᵥ landmarkTargetVec y
  constructor
  · intro hmin
    by_contra hg_ne
    have hg_nz : g ≠ 0 := sub_ne_zero.mpr hg_ne
    have hS_pos : 0 < g ⬝ᵥ g := by
      have hex : ∃ i : Fin 6, g i ≠ 0 := Function.ne_iff.mp hg_nz
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (g i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    let Q : ℝ := ∑ idx : Fin 4 × Fin 2, ((landmarkDesignMatrix x *ᵥ g) idx) ^ 2
    have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg fun idx _ ↦ sq_nonneg _
    let t : ℝ := (g ⬝ᵥ g) / (Q + 1)
    have ht_pos : 0 < t := div_pos hS_pos (by linarith)
    have hstep := landmarkLeastSquaresObj_add_step x y θ₀ ((-t) • g)
    have hsq : (∑ idx : Fin 4 × Fin 2, ((landmarkDesignMatrix x *ᵥ ((-t) • g)) idx) ^ 2) =
        t ^ 2 * Q := by
      simp only [Q, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, neg_sq,
        Finset.mul_sum]
    have hdot : ((-t) • g) ⬝ᵥ g = -t * (g ⬝ᵥ g) := smul_dotProduct (-t) g g
    change _ = _ + 2 * (((-t) • g) ⬝ᵥ g) + _ at hstep
    rw [hdot, hsq] at hstep
    have hquad : 2 * (-t * (g ⬝ᵥ g)) + t ^ 2 * Q < 0 := by
      have hdenom : Q + 1 ≠ 0 := by linarith
      have hcalc : 2 * (-t * (g ⬝ᵥ g)) + t ^ 2 * Q =
          -((g ⬝ᵥ g) ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by
        dsimp only [t]
        field_simp [hdenom]
        ring
      rw [hcalc, neg_div]
      exact neg_lt_zero.mpr (div_pos (mul_pos (sq_pos_of_pos hS_pos) (by linarith))
        (sq_pos_of_pos (by linarith)))
    have hle := hmin (θ₀ + (-t) • g)
    linarith
  · intro hnorm θ
    have hstep := landmarkLeastSquaresObj_add_step x y θ₀ (θ - θ₀)
    rw [add_sub_cancel, hnorm, sub_self, dotProduct_zero, mul_zero, add_zero] at hstep
    have hnn : 0 ≤ ∑ idx : Fin 4 × Fin 2,
        ((landmarkDesignMatrix x *ᵥ (θ - θ₀)) idx) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Whenever $x_0, x_1, x_2$ are non-collinear, a parameter vector $\hat\theta \in \mathbb{R}^6$
satisfies the normal equations if and only if $\hat\theta = \mathrm{landmarkLeastSquaresEst}\,x\,y$.
-/
theorem landmarkNormalMatrix_mulVec_eq_iff {x : Fin 4 → ℝ × ℝ}
    (hnc : AreNonCollinear (x 0) (x 1) (x 2)) (y : Fin 4 → ℝ × ℝ) (θ : Fin 6 → ℝ) :
    landmarkNormalMatrix x *ᵥ θ = (landmarkDesignMatrix x)ᵀ *ᵥ landmarkTargetVec y ↔
      θ = landmarkLeastSquaresEst x y := by
  have hu : IsUnit (landmarkNormalMatrix x).det := isUnit_det_landmarkNormalMatrix hnc
  constructor
  · intro h
    rw [landmarkLeastSquaresEst_def, ← h, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · rintro rfl
    rw [landmarkLeastSquaresEst_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

/-- Whenever $x_0, x_1, x_2$ are non-collinear, `landmarkLeastSquaresEst x y` minimizes
`landmarkLeastSquaresObj x y` over all $\theta \in \mathbb{R}^6$. -/
theorem landmarkLeastSquaresEst_le {x : Fin 4 → ℝ × ℝ}
    (hnc : AreNonCollinear (x 0) (x 1) (x 2)) (y : Fin 4 → ℝ × ℝ) (θ : Fin 6 → ℝ) :
    landmarkLeastSquaresObj x y (landmarkLeastSquaresEst x y) ≤ landmarkLeastSquaresObj x y θ := by
  exact (landmarkLeastSquaresObj_min_iff_normalEq x y (landmarkLeastSquaresEst x y)).mpr
    ((landmarkNormalMatrix_mulVec_eq_iff hnc y (landmarkLeastSquaresEst x y)).mpr rfl) θ

/-- Whenever $x_0, x_1, x_2$ are non-collinear, `landmarkLeastSquaresEst x y` is the **unique**
global minimizer of `landmarkLeastSquaresObj x y` on $\mathbb{R}^6$. -/
theorem existsUnique_landmarkLeastSquaresObj_min {x : Fin 4 → ℝ × ℝ}
    (hnc : AreNonCollinear (x 0) (x 1) (x 2)) (y : Fin 4 → ℝ × ℝ) :
    ∃! θ_hat : Fin 6 → ℝ,
      ∀ θ : Fin 6 → ℝ, landmarkLeastSquaresObj x y θ_hat ≤ landmarkLeastSquaresObj x y θ := by
  refine ⟨landmarkLeastSquaresEst x y, landmarkLeastSquaresEst_le hnc y, fun θ₀ hθ₀ ↦ ?_⟩
  exact (landmarkNormalMatrix_mulVec_eq_iff hnc y θ₀).mp
    ((landmarkLeastSquaresObj_min_iff_normalEq x y θ₀).mp hθ₀)

/-- Exact parameter recovery: when $y_k = A x_k + b$ for all four landmarks and $x_0, x_1, x_2$ are
non-collinear, `landmarkLeastSquaresEst x y` equals `packAffineParams A b`. -/
theorem landmarkLeastSquaresEst_eq_packAffineParams {x y : Fin 4 → ℝ × ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ × ℝ} (hnc : AreNonCollinear (x 0) (x 1) (x 2))
    (hy : ∀ k : Fin 4, y k = planarAffineMap A b (x k)) :
    landmarkLeastSquaresEst x y = packAffineParams A b := by
  symm
  rw [← landmarkNormalMatrix_mulVec_eq_iff hnc y]
  have hsys : landmarkDesignMatrix x *ᵥ packAffineParams A b = landmarkTargetVec y :=
    (landmarkDesignMatrix_mulVec_packAffineParams_eq_iff x y A b).mpr fun k ↦ (hy k).symm
  rw [landmarkNormalMatrix_def, ← Matrix.mulVec_mulVec, hsys]

/-- Exact linear-matrix recovery: when $y_k = A x_k + b$ for all $k$ and $x_0, x_1, x_2$ are
non-collinear, `unpackMatrix (landmarkLeastSquaresEst x y) = A`. -/
theorem unpackMatrix_landmarkLeastSquaresEst {x y : Fin 4 → ℝ × ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ × ℝ} (hnc : AreNonCollinear (x 0) (x 1) (x 2))
    (hy : ∀ k : Fin 4, y k = planarAffineMap A b (x k)) :
    unpackMatrix (landmarkLeastSquaresEst x y) = A := by
  rw [landmarkLeastSquaresEst_eq_packAffineParams hnc hy, unpackMatrix_packAffineParams]

/-- Exact translation-shift recovery: when $y_k = A x_k + b$ for all $k$ and $x_0, x_1, x_2$ are
non-collinear, `unpackShift (landmarkLeastSquaresEst x y) = b`. -/
theorem unpackShift_landmarkLeastSquaresEst {x y : Fin 4 → ℝ × ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ × ℝ} (hnc : AreNonCollinear (x 0) (x 1) (x 2))
    (hy : ∀ k : Fin 4, y k = planarAffineMap A b (x k)) :
    unpackShift (landmarkLeastSquaresEst x y) = b := by
  rw [landmarkLeastSquaresEst_eq_packAffineParams hnc hy, unpackShift_packAffineParams]

end LandmarkLeastSquares

/-! ### Rectangle Landmarks & Pure-Shift Four-Corner Mean Estimator -/

section RectangleAndShiftEstimator

/-- Four counter-clockwise corner landmarks of an axis-aligned rectangle centered at
$c \in \mathbb{R} \times \mathbb{R}$ with width $w$ and height $h$. -/
noncomputable def rectLandmarks (c : ℝ × ℝ) (w h : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(c.1 - w / 2, c.2 - h / 2),
    (c.1 + w / 2, c.2 - h / 2),
    (c.1 + w / 2, c.2 + h / 2),
    (c.1 - w / 2, c.2 + h / 2)]

/-- Definitional unfolding of `rectLandmarks`. -/
lemma rectLandmarks_def (c : ℝ × ℝ) (w h : ℝ) :
    rectLandmarks c w h =
      ![(c.1 - w / 2, c.2 - h / 2),
        (c.1 + w / 2, c.2 - h / 2),
        (c.1 + w / 2, c.2 + h / 2),
        (c.1 - w / 2, c.2 + h / 2)] := rfl

@[simp, grind =]
theorem rectLandmarks_zero (c : ℝ × ℝ) (w h : ℝ) :
    rectLandmarks c w h 0 = (c.1 - w / 2, c.2 - h / 2) := rfl

@[simp, grind =]
theorem rectLandmarks_one (c : ℝ × ℝ) (w h : ℝ) :
    rectLandmarks c w h 1 = (c.1 + w / 2, c.2 - h / 2) := rfl

@[simp, grind =]
theorem rectLandmarks_two (c : ℝ × ℝ) (w h : ℝ) :
    rectLandmarks c w h 2 = (c.1 + w / 2, c.2 + h / 2) := rfl

@[simp, grind =]
theorem rectLandmarks_three (c : ℝ × ℝ) (w h : ℝ) :
    rectLandmarks c w h 3 = (c.1 - w / 2, c.2 + h / 2) := rfl

/-- For any rectangle of positive width $w > 0$ and height $h > 0$, its first three corners
`rectLandmarks c w h 0`, `rectLandmarks c w h 1`, and `rectLandmarks c w h 2` are non-collinear
(with oriented parallelogram area $w h > 0$). -/
theorem areNonCollinear_rectLandmarks (c : ℝ × ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    AreNonCollinear (rectLandmarks c w h 0) (rectLandmarks c w h 1) (rectLandmarks c w h 2) := by
  rw [areNonCollinear_iff]
  simp only [rectLandmarks_zero, rectLandmarks_one, rectLandmarks_two]
  have hdet : ((c.1 + w / 2 - (c.1 - w / 2)) * (c.2 + h / 2 - (c.2 - h / 2)) -
      (c.2 - h / 2 - (c.2 - h / 2)) * (c.1 + w / 2 - (c.1 - w / 2))) = w * h := by ring
  rw [hdet]
  exact (mul_pos hw hh).ne'

/-- For $w \ge 0$ and $h \ge 0$, all four corners `rectLandmarks c w h k` belong to the closed
axis-aligned rectangle $[c_1 - w / 2, c_1 + w / 2] \times [c_2 - h / 2, c_2 + h / 2]$. -/
theorem rectLandmarks_mem_Icc_prod (c : ℝ × ℝ) {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) (k : Fin 4) :
    rectLandmarks c w h k ∈
      Set.Icc (c.1 - w / 2) (c.1 + w / 2) ×ˢ Set.Icc (c.2 - h / 2) (c.2 + h / 2) := by
  fin_cases k
  · simp only [Fin.zero_eta, rectLandmarks_zero, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Fin.mk_one, rectLandmarks_one, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · change rectLandmarks c w h 2 ∈ _
    simp only [rectLandmarks_two, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · change rectLandmarks c w h 3 ∈ _
    simp only [rectLandmarks_three, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Pure-shift mean corner estimator $\hat b = \frac{1}{4}\sum_{k=0}^3 (y_k - x_k)$ computing the
average displacement across the four detected landmarks. -/
noncomputable def meanShiftEst (x y : Fin 4 → ℝ × ℝ) : ℝ × ℝ :=
  ((1 / 4 : ℝ) * ∑ k : Fin 4, ((y k).1 - (x k).1),
    (1 / 4 : ℝ) * ∑ k : Fin 4, ((y k).2 - (x k).2))

/-- Definitional unfolding of `meanShiftEst`. -/
lemma meanShiftEst_def (x y : Fin 4 → ℝ × ℝ) :
    meanShiftEst x y =
      ((1 / 4 : ℝ) * ∑ k : Fin 4, ((y k).1 - (x k).1),
        (1 / 4 : ℝ) * ∑ k : Fin 4, ((y k).2 - (x k).2)) := rfl

/-- Pure-shift least-squares objective $\sum_{k=0}^3 \| (x_k + b) - y_k \|_2^2$ on
$\mathbb{R} \times \mathbb{R}$. -/
def shiftLeastSquaresObj (x y : Fin 4 → ℝ × ℝ) (b : ℝ × ℝ) : ℝ :=
  ∑ k : Fin 4, (((x k).1 + b.1 - (y k).1) ^ 2 + ((x k).2 + b.2 - (y k).2) ^ 2)

/-- Definitional unfolding of `shiftLeastSquaresObj`. -/
lemma shiftLeastSquaresObj_def (x y : Fin 4 → ℝ × ℝ) (b : ℝ × ℝ) :
    shiftLeastSquaresObj x y b =
      ∑ k : Fin 4, (((x k).1 + b.1 - (y k).1) ^ 2 + ((x k).2 + b.2 - (y k).2) ^ 2) := rfl

/-- Quadratic completion-of-the-square identity for `shiftLeastSquaresObj` around `meanShiftEst`. -/
theorem shiftLeastSquaresObj_eq_min_add_sq (x y : Fin 4 → ℝ × ℝ) (b : ℝ × ℝ) :
    shiftLeastSquaresObj x y b =
      shiftLeastSquaresObj x y (meanShiftEst x y) +
        4 * ((b.1 - (meanShiftEst x y).1) ^ 2 + (b.2 - (meanShiftEst x y).2) ^ 2) := by
  simp only [shiftLeastSquaresObj_def, meanShiftEst_def, Fin.sum_univ_four]
  ring

/-- `meanShiftEst x y` minimizes `shiftLeastSquaresObj x y` over all $b \in \mathbb{R} \times
\mathbb{R}$. -/
theorem meanShiftEst_le (x y : Fin 4 → ℝ × ℝ) (b : ℝ × ℝ) :
    shiftLeastSquaresObj x y (meanShiftEst x y) ≤ shiftLeastSquaresObj x y b := by
  rw [shiftLeastSquaresObj_eq_min_add_sq x y b]
  nlinarith [sq_nonneg (b.1 - (meanShiftEst x y).1), sq_nonneg (b.2 - (meanShiftEst x y).2)]

/-- `meanShiftEst x y` is the **unique** global minimizer of `shiftLeastSquaresObj x y` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem existsUnique_shiftLeastSquaresObj_min (x y : Fin 4 → ℝ × ℝ) :
    ∃! b_hat : ℝ × ℝ, ∀ b : ℝ × ℝ, shiftLeastSquaresObj x y b_hat ≤ shiftLeastSquaresObj x y b := by
  refine ⟨meanShiftEst x y, meanShiftEst_le x y, fun b₀ hb₀ ↦ ?_⟩
  have hle := hb₀ (meanShiftEst x y)
  rw [shiftLeastSquaresObj_eq_min_add_sq x y b₀] at hle
  have h1 : b₀.1 - (meanShiftEst x y).1 = 0 := by
    nlinarith [sq_nonneg (b₀.1 - (meanShiftEst x y).1),
      sq_nonneg (b₀.2 - (meanShiftEst x y).2)]
  have h2 : b₀.2 - (meanShiftEst x y).2 = 0 := by
    nlinarith [sq_nonneg (b₀.1 - (meanShiftEst x y).1),
      sq_nonneg (b₀.2 - (meanShiftEst x y).2)]
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- Exact pure-shift recovery: whenever $y_k = x_k + b$ for all four landmarks $k \in
\mathrm{Fin}\,4$, `meanShiftEst x y = b`. -/
theorem meanShiftEst_of_shift {x y : Fin 4 → ℝ × ℝ} {b : ℝ × ℝ}
    (hy : ∀ k : Fin 4, y k = x k + b) :
    meanShiftEst x y = b := by
  ext <;>
    simp only [meanShiftEst_def, hy, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;>
    ring

end RectangleAndShiftEstimator

/-! ### Concrete Synthetic Shift and Stretch Phantom Motions -/

section SyntheticPhantoms

/-- Linear matrix $C_1(t) = I$ of the simulated pure-shift rectangle phantom. -/
def syntheticShiftMatrix : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1

/-- Definitional unfolding of `syntheticShiftMatrix`. -/
lemma syntheticShiftMatrix_def (N : ℕ) (t : ℝ) : syntheticShiftMatrix N t = 1 := rfl

@[simp, grind =]
theorem det_syntheticShiftMatrix (N : ℕ) (t : ℝ) : (syntheticShiftMatrix N t).det = 1 := by
  simp [syntheticShiftMatrix_def]

/-- Translation vector $b_1(t) = \frac{t}{N - 1}(51, 51)$ of the simulated pure-shift rectangle
phantom in pixel coordinates. -/
noncomputable def syntheticShiftVec (N : ℕ) (t : ℝ) : ℝ × ℝ :=
  constSpeedShift (51, 51) N t

/-- Definitional unfolding of `syntheticShiftVec`. -/
lemma syntheticShiftVec_def (N : ℕ) (t : ℝ) :
    syntheticShiftVec N t = constSpeedShift (51, 51) N t := rfl

/-- Simulated pure-shift phantom motion $\Gamma_{1, t}(x) = x + \frac{t}{N - 1}(51, 51)$. -/
noncomputable def syntheticShiftMotion (N : ℕ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  planarAffineMap (syntheticShiftMatrix N t) (syntheticShiftVec N t) x

/-- Definitional unfolding of `syntheticShiftMotion`. -/
lemma syntheticShiftMotion_def (N : ℕ) (t : ℝ) (x : ℝ × ℝ) :
    syntheticShiftMotion N t x =
      planarAffineMap (syntheticShiftMatrix N t) (syntheticShiftVec N t) x := rfl

/-- `syntheticShiftMotion` coincides with `constSpeedMotion 1 (51, 51) N t`. -/
theorem syntheticShiftMotion_eq_constSpeedMotion (N : ℕ) (t : ℝ) (x : ℝ × ℝ) :
    syntheticShiftMotion N t x = constSpeedMotion 1 (51, 51) N t x := by
  simp [syntheticShiftMotion_def, constSpeedMotion_def, constSpeedMatrix_def,
    syntheticShiftMatrix_def, syntheticShiftVec_def]

/-- Target horizontal stretch matrix $C = \mathrm{diag}(2, 1)$ of the simulated stretched-rectangle
phantom. -/
def stretchTargetMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]

/-- Definitional unfolding of `stretchTargetMatrix`. -/
lemma stretchTargetMatrix_def : stretchTargetMatrix = Matrix.diagonal ![2, 1] := rfl

@[simp, grind =] theorem stretchTargetMatrix_zero_zero : stretchTargetMatrix 0 0 = 2 := rfl
@[simp, grind =] theorem stretchTargetMatrix_zero_one : stretchTargetMatrix 0 1 = 0 := rfl
@[simp, grind =] theorem stretchTargetMatrix_one_zero : stretchTargetMatrix 1 0 = 0 := rfl
@[simp, grind =] theorem stretchTargetMatrix_one_one : stretchTargetMatrix 1 1 = 1 := rfl

/-- Time-dependent horizontal stretch matrix $C_2(t) = I + \frac{t}{N - 1}(\mathrm{diag}(2, 1) -
I)$. -/
noncomputable def syntheticStretchMatrix (N : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  constSpeedMatrix stretchTargetMatrix N t

/-- Definitional unfolding of `syntheticStretchMatrix`. -/
lemma syntheticStretchMatrix_def (N : ℕ) (t : ℝ) :
    syntheticStretchMatrix N t = constSpeedMatrix stretchTargetMatrix N t := rfl

/-- Simulated horizontal-stretch phantom motion $\Gamma_{2, t}(x) = C_2(t) x$. -/
noncomputable def syntheticStretchMotion (N : ℕ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  planarAffineMap (syntheticStretchMatrix N t) (0, 0) x

/-- Definitional unfolding of `syntheticStretchMotion`. -/
lemma syntheticStretchMotion_def (N : ℕ) (t : ℝ) (x : ℝ × ℝ) :
    syntheticStretchMotion N t x = planarAffineMap (syntheticStretchMatrix N t) (0, 0) x := rfl

/-- `syntheticStretchMotion` coincides with `constSpeedMotion stretchTargetMatrix (0, 0) N t`. -/
theorem syntheticStretchMotion_eq_constSpeedMotion (N : ℕ) (t : ℝ) (x : ℝ × ℝ) :
    syntheticStretchMotion N t x = constSpeedMotion stretchTargetMatrix (0, 0) N t x := by
  simp [syntheticStretchMotion_def, constSpeedMotion_def, constSpeedShift_def,
    syntheticStretchMatrix_def]

/-- Exact determinant formula $\det C_2(t) = 1 + \frac{t}{N - 1}$ for `syntheticStretchMatrix`. -/
@[simp, grind =]
theorem det_syntheticStretchMatrix (N : ℕ) (t : ℝ) :
    (syntheticStretchMatrix N t).det = 1 + t / ((N : ℝ) - 1) := by
  rw [Matrix.det_fin_two]
  simp [syntheticStretchMatrix_def, constSpeedMatrix_apply]
  ring

/-- For $N \ge 2$ and $t \in [0, N - 1]$, $\det C_2(t) \ge 1$. -/
theorem one_le_det_syntheticStretchMatrix {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) ((N : ℝ) - 1)) :
    1 ≤ (syntheticStretchMatrix N t).det := by
  rw [det_syntheticStretchMatrix]
  have hcast : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hdiv : 0 ≤ t / ((N : ℝ) - 1) := div_nonneg ht.1 (by linarith)
  linarith

/-- For $N \ge 2$ and $t \in [0, N - 1]$, $\det C_2(t) > 0$. -/
theorem det_syntheticStretchMatrix_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) ((N : ℝ) - 1)) :
    0 < (syntheticStretchMatrix N t).det :=
  lt_of_lt_of_le zero_lt_one (one_le_det_syntheticStretchMatrix hN ht)

/-- For $N \ge 2$ and $t \in [0, N - 1]$, `syntheticStretchMatrix N t` has unit determinant
(hence is invertible at every scan step). -/
theorem isUnit_det_syntheticStretchMatrix {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) ((N : ℝ) - 1)) :
    IsUnit (syntheticStretchMatrix N t).det :=
  isUnit_iff_ne_zero.mpr (det_syntheticStretchMatrix_pos hN ht).ne'

/-- Specialization to $N = 450$ scan angles: for every $t \in [0, 449]$,
$\det C_2(t) = 1 + t / 449 \ge 1 > 0$ and `syntheticStretchMatrix 450 t` is nonsingular. -/
theorem det_syntheticStretchMatrix_450 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 449) :
    (syntheticStretchMatrix 450 t).det = 1 + t / 449 ∧
      1 ≤ (syntheticStretchMatrix 450 t).det ∧
      0 < (syntheticStretchMatrix 450 t).det ∧
      IsUnit (syntheticStretchMatrix 450 t).det := by
  have h449 : ((450 : ℕ) : ℝ) - 1 = 449 := by norm_num
  have ht' : t ∈ Set.Icc (0 : ℝ) (((450 : ℕ) : ℝ) - 1) := by rwa [h449]
  have hN : 2 ≤ (450 : ℕ) := by decide
  refine ⟨?_, one_le_det_syntheticStretchMatrix hN ht', det_syntheticStretchMatrix_pos hN ht',
    isUnit_det_syntheticStretchMatrix hN ht'⟩
  rw [det_syntheticStretchMatrix, h449]

/-- Exact landmark motion recovery on rectangle corners `rectLandmarks c w h` ($w, h > 0$, $N \ge
2$) for `syntheticShiftMotion` via both the $8 \times 6$ least-squares estimator and the four-corner
mean shift estimator. -/
theorem syntheticShiftMotion_rectLandmarks_recovery (c : ℝ × ℝ) {w h : ℝ} (hw : 0 < w)
    (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N) :
    let x := rectLandmarks c w h
    let y := fun k ↦ syntheticShiftMotion N ((N : ℝ) - 1) (x k)
    unpackMatrix (landmarkLeastSquaresEst x y) = 1 ∧
      unpackShift (landmarkLeastSquaresEst x y) = (51, 51) ∧
      meanShiftEst x y = (51, 51) := by
  intro x y
  have hnc : AreNonCollinear (x 0) (x 1) (x 2) := areNonCollinear_rectLandmarks c hw hh
  have hy_aff : ∀ k : Fin 4, y k = planarAffineMap 1 (51, 51) (x k) := by
    intro k
    change syntheticShiftMotion N ((N : ℝ) - 1) (x k) = _
    rw [syntheticShiftMotion_eq_constSpeedMotion, constSpeedMotion_end hN]
  have hy_shift : ∀ k : Fin 4, y k = x k + (51, 51) := by
    intro k
    rw [hy_aff k, planarAffineMap_one]
    rfl
  exact ⟨unpackMatrix_landmarkLeastSquaresEst hnc hy_aff,
    unpackShift_landmarkLeastSquaresEst hnc hy_aff,
    meanShiftEst_of_shift hy_shift⟩

/-- Exact landmark motion recovery on rectangle corners `rectLandmarks c w h` ($w, h > 0$, $N \ge
2$) for `syntheticStretchMotion` via the $8 \times 6$ least-squares estimator. -/
theorem syntheticStretchMotion_rectLandmarks_recovery (c : ℝ × ℝ) {w h : ℝ} (hw : 0 < w)
    (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N) :
    let x := rectLandmarks c w h
    let y := fun k ↦ syntheticStretchMotion N ((N : ℝ) - 1) (x k)
    unpackMatrix (landmarkLeastSquaresEst x y) = stretchTargetMatrix ∧
      unpackShift (landmarkLeastSquaresEst x y) = (0, 0) := by
  intro x y
  have hnc : AreNonCollinear (x 0) (x 1) (x 2) := areNonCollinear_rectLandmarks c hw hh
  have hy_aff : ∀ k : Fin 4, y k = planarAffineMap stretchTargetMatrix (0, 0) (x k) := by
    intro k
    change syntheticStretchMotion N ((N : ℝ) - 1) (x k) = _
    rw [syntheticStretchMotion_eq_constSpeedMotion, constSpeedMotion_end hN]
  exact ⟨unpackMatrix_landmarkLeastSquaresEst hnc hy_aff,
    unpackShift_landmarkLeastSquaresEst hnc hy_aff⟩

/-- Specialization of `syntheticStretchMotion_rectLandmarks_recovery` to $N = 450$ scan angles. -/
theorem syntheticStretchMotion_rectLandmarks_recovery_450 (c : ℝ × ℝ) {w h : ℝ} (hw : 0 < w)
    (hh : 0 < h) :
    let x := rectLandmarks c w h
    let y := fun k ↦ syntheticStretchMotion 450 449 (x k)
    unpackMatrix (landmarkLeastSquaresEst x y) = stretchTargetMatrix ∧
      unpackShift (landmarkLeastSquaresEst x y) = (0, 0) := by
  have h449 : (449 : ℝ) = ((450 : ℕ) : ℝ) - 1 := by norm_num
  simpa only [h449] using syntheticStretchMotion_rectLandmarks_recovery c hw hh (by decide)

end SyntheticPhantoms

end Papers.arxiv_2403_08714

end
