module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Valerio d'Agostino, Sebastian
   Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel Ghiba, Robert J. Martin, Patrizio
   Neff, "A constitutive condition for idealized isotropic Cauchy elasticity involving the
   logarithmic strain", arXiv:2409.01811, https://arxiv.org/abs/2409.01811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.IncompressibleKinematics

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Continuum Kinematics, Zaremba–Jaumann Rate, and Stress Transport

Finite-strain continuum kinematics, objective corotational rates, and Lagrangian stress-rate
transport identities needed for the corotational stability postulate (`\eqref{ZJrate01}`,
`\eqref{eq.sigma}`, `\eqref{eqfirsteq01}`, `\eqref{eqleblond01}`, and the Kirchhoff-stress
counterparts `\eqref{eqappendix01}`, `\eqref{eqtau1}`, `\eqref{eqtau3}`).

## Main declarations (in `Papers.arxiv_2409_01811`)

- **Kinematic tensors**: `leftCauchyGreen`, `isSymm_leftCauchyGreen`,
  `posSemidef_leftCauchyGreen`, `posDef_leftCauchyGreen_of_isUnit`,
  `posDef_leftCauchyGreen_iff_isUnit`, `posDef_leftCauchyGreen_iff_det_ne_zero`,
  `velocityGrad`, `strainRate`, `vorticity`, `strainRate_add_vorticity`,
  `strainRate_sub_vorticity`, `isSymm_strainRate`, `transpose_vorticity`.
- **Objective rate and stress pullbacks**: `zarembaJaumannRate`,
  `isSymm_zarembaJaumannRate`, `cauchyFromPK2`, `kirchhoffFromPK2`, `cauchyFromPK1`,
  `cauchyFromPK2_eq_cauchyFromPK1`, `kirchhoffFromPK2_eq_det_smul_cauchyFromPK2`,
  `cauchyFromPK2_eq_inv_det_smul_kirchhoffFromPK2`, `quadraticCauchyRate`,
  `quadraticKirchhoffRate`, `quadraticCauchyRate_eq_quadraticKirchhoffRate_sub`.
- **Zaremba–Jaumann rotating frame (`\eqref{ZJrate01}`)**:
  `skew_of_mem_unitaryGroup_hasDerivAt`, `hasDerivAt_conj_eq_zarembaJaumannRate`,
  `zarembaJaumannRate_eq_conj_deriv`, `conj_eq_zarembaJaumannRate_of_hasDerivAt`,
  `exists_specialOrthogonal_rotatingFrame`.
- **Kinematics time derivatives**:
  `hasDerivAt_det_eq_det_mul_trace_strainRate`,
  `hasDerivAt_det_eq_det_mul_trace_strainRate_of_hasDerivAt`, `hasDerivAt_greenStVenant`,
  `greenStVenantRate_eq_transpose_mul_strainRate_mul`,
  `inv_transpose_mul_greenStVenantRate_mul_inv_eq_strainRate`, `hasDerivAt_leftCauchyGreen`.
- **Cauchy and Kirchhoff stress transport**:
  `hasDerivAt_cauchyFromPK2`, `zarembaJaumannRate_cauchyFromPK2`,
  `det_mul_inner_zarembaJaumannRate_cauchyFromPK2_eq`, `hasDerivAt_kirchhoffFromPK2`,
  `zarembaJaumannRate_kirchhoffFromPK2`, `inner_zarembaJaumannRate_kirchhoffFromPK2_eq`,
  `exists_det_mul_inner_zarembaJaumannRate_kirchhoffFromPK2_ne`.
- **Tangent motion witness**: `exists_curve_with_strainRate_fin3`.

## Source correspondence

- `Leblond.tex`, Section `\label{sec:leblond}`, Subsection
  `\label{sec3.01}` (lines 624–745): `\eqref{ZJrate01}`, `\eqref{eq.sigma}`, `\eqref{eqfirsteq01}`,
  and `\eqref{eqleblond01}`.
- `Leblond.tex`, Appendix `\label{appendixnotation}` (lines
  3618–3677) and Subsection `\label{appendixhill}` (lines 3783–3826, 3974–3985):
  `\eqref{eqappendix01}`, `\eqref{eqtau1}`, and `\eqref{eqtau3}`.

## Formalization Notes

- In `Leblond.tex`, equation `\eqref{eqappendix01}` (line 3814)
  writes an extra factor `J = det F` on the left-hand side (`J \langle D^{ZJ}/Dt[\tau], D \rangle`),
  carried over from the Cauchy-stress identity `\eqref{eqleblond01}`. Since `\tau = J \sigma`
  already absorbs `J`, line 3805 gives `D^{ZJ}/Dt[\tau] = F S₂' Fᵀ + D F S₂ Fᵀ + F S₂ Fᵀ D`
  without a `1 / J` prefactor, so the inner product equals `Q_{τ,hyp}(E')` without `J`
  (`inner_zarembaJaumannRate_kirchhoffFromPK2_eq`, witnessed by
  `exists_det_mul_inner_zarembaJaumannRate_kirchhoffFromPK2_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2409_01811

open Matrix
open scoped Matrix InnerProductSpace

/-! ### Private Dyson-Series and Matrix Calculus Helpers -/

section DysonHelpers

open scoped Matrix.Norms.L2Operator

private noncomputable def dysonRotatingFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℝ → Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ := (TauCeti.dysonSeries (-W) t)ᵀ

private lemma dysonRotatingFrame_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℝ → Matrix ι ι ℝ) : dysonRotatingFrame W 0 = 1 := by
  simp only [dysonRotatingFrame, TauCeti.dysonSeries_zero, transpose_one]

private lemma dysonRotatingFrame_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℝ → Matrix ι ι ℝ} (hW_cont : Continuous W) (hW_skew : ∀ t, (W t)ᵀ = -(W t)) (t : ℝ) :
    dysonRotatingFrame W t ∈ Matrix.unitaryGroup ι ℝ := by
  have hskew : ∀ s, star ((-W) s) = -((-W) s) := fun s ↦ by
    simp only [Pi.neg_apply, star_neg, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      hW_skew s]
  exact Matrix.transpose_mem_unitaryGroup_iff.mpr
    (TauCeti.dysonSeries_mem_unitary hW_cont.neg hskew t)

private lemma hasDerivAt_dysonRotatingFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℝ → Matrix ι ι ℝ} (hW_cont : Continuous W) (hW_skew : ∀ t, (W t)ᵀ = -(W t)) (t : ℝ) :
    HasDerivAt (dysonRotatingFrame W) (W t * dysonRotatingFrame W t) t := by
  have hV : HasDerivAt (TauCeti.dysonSeries (-W)) (-(TauCeti.dysonSeries (-W) t * W t)) t := by
    simpa only [Pi.neg_apply, Matrix.mul_neg] using TauCeti.hasDerivAt_dysonSeries hW_cont.neg t
  exact hV.star.congr_deriv (by
    simp only [star_neg, star_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      hW_skew t, Matrix.neg_mul, neg_neg, dysonRotatingFrame])

end DysonHelpers

section PrivateCalculusHelpers

private lemma unitary_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hQ

section ElementwiseNorm

open scoped Matrix.Norms.Elementwise

private lemma hasDerivAt_matrix_iff {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ} :
    HasDerivAt X X' t ↔ ∀ i j, HasDerivAt (fun s ↦ X s i j) (X' i j) t := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  change HasDerivAt (fun s (i : ι) (j : κ) ↦ X s i j) (fun i j ↦ X' i j) t ↔ _
  rw [hasDerivAt_pi]
  exact forall_congr' fun _ ↦ hasDerivAt_pi

private lemma hasDerivAt_mat_unique {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X₁' X₂' : Matrix ι κ ℝ} {t : ℝ}
    (h₁ : HasDerivAt X X₁' t) (h₂ : HasDerivAt X X₂' t) : X₁' = X₂' := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.unique h₁ h₂
private lemma hasDerivAt_mat_deriv {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ} (h : HasDerivAt X X' t) :
    deriv X t = X' := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.deriv h
private lemma hasDerivAt_mat_continuousAt {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ} (h : HasDerivAt X X' t) :
    ContinuousAt X t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.continuousAt h
private lemma hasDerivAt_mat_sub {ι κ : Type*} [Finite ι] [Finite κ]
    {A B : ℝ → Matrix ι κ ℝ} {A' B' : Matrix ι κ ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s - B s) (A' - B') t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.sub hA hB
private lemma hasDerivAt_mat_const_smul {ι κ : Type*} [Finite ι] [Finite κ]
    (c : ℝ) {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) : HasDerivAt (fun s ↦ c • X s) (c • X') t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.const_smul c hX
private lemma hasDerivAt_mat_smul {ι κ : Type*} [Finite ι] [Finite κ]
    {c : ℝ → ℝ} {c' : ℝ} {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ c s • X s) (c t • X' + c' • X t) t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.smul hc hX
private lemma hasDerivAt_mat_smul_const {ι κ : Type*} [Finite ι] [Finite κ]
    {c : ℝ → ℝ} {c' : ℝ} {t : ℝ} (hc : HasDerivAt c c' t) (X : Matrix ι κ ℝ) :
    HasDerivAt (fun s ↦ c s • X) (c' • X) t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.smul_const hc X
private lemma hasDerivAt_mat_const_add {ι κ : Type*} [Finite ι] [Finite κ]
    (C : Matrix ι κ ℝ) {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) : HasDerivAt (fun s ↦ C + X s) X' t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.const_add C hX
private lemma hasDerivAt_mat_const {ι κ : Type*} [Finite ι] [Finite κ]
    (t : ℝ) (C : Matrix ι κ ℝ) : HasDerivAt (fun _ : ℝ ↦ C) 0 t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact hasDerivAt_const t C
private lemma hasDerivAt_mat_congr_deriv {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X₁' X₂' : Matrix ι κ ℝ} {t : ℝ}
    (hX : HasDerivAt X X₁' t) (heq : X₁' = X₂') : HasDerivAt X X₂' t := by
  let : Fintype ι := Fintype.ofFinite ι; let : Fintype κ := Fintype.ofFinite κ
  exact HasDerivAt.congr_deriv hX heq

end ElementwiseNorm

private lemma hasDerivAt_matrix_transpose {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ℝ → Matrix ι κ ℝ} {X' : Matrix ι κ ℝ} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ (X s)ᵀ) X'ᵀ t :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_matrix_iff.mp hX j i

private lemma hasDerivAt_mat_mul {ι κ μ : Type*} [Finite ι] [Fintype κ] [Finite μ]
    {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ μ ℝ} {A' : Matrix ι κ ℝ} {B' : Matrix κ μ ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : κ, A s i k * B s k j)
      (∑ k : κ, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrix_iff.mp hA i k).mul (hasDerivAt_matrix_iff.mp hB k j)
  have hfun : (fun s ↦ (A s * B s) i j) = fun s ↦ ∑ k : κ, A s i k * B s k j := by
    funext s; simp only [Matrix.mul_apply]
  rw [hfun]
  refine hsum.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma inv_mul_self_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.det ≠ 0) : F⁻¹ * F = 1 :=
  Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF)
private lemma mul_inv_self_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.det ≠ 0) : F * F⁻¹ = 1 :=
  Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hF)
private lemma transpose_mul_inv_transpose_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.det ≠ 0) : Fᵀ * F⁻¹ᵀ = 1 := by
  rw [← transpose_mul, inv_mul_self_of_det_ne_zero hF, transpose_one]
private lemma inv_transpose_mul_transpose_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.det ≠ 0) : F⁻¹ᵀ * Fᵀ = 1 := by
  rw [← transpose_mul, mul_inv_self_of_det_ne_zero hF, transpose_one]
private lemma inv_rightCauchyGreen_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.det ≠ 0) : (Matrix.rightCauchyGreen F)⁻¹ = F⁻¹ * F⁻¹ᵀ := by
  rw [Matrix.rightCauchyGreen_def]
  have hmul : (F⁻¹ * F⁻¹ᵀ) * (Fᵀ * F) = 1 := by
    calc (F⁻¹ * F⁻¹ᵀ) * (Fᵀ * F) = F⁻¹ * (F⁻¹ᵀ * Fᵀ) * F := by simp only [Matrix.mul_assoc]
      _ = F⁻¹ * 1 * F := by rw [inv_transpose_mul_transpose_of_det_ne_zero hF]
      _ = 1 := by rw [Matrix.mul_one, inv_mul_self_of_det_ne_zero hF]
  exact Matrix.inv_eq_left_inv hmul

end PrivateCalculusHelpers

/-! ### 1. Kinematic Tensors, Objective Rate, and Stress Pullbacks -/

section LeftCauchyGreen

/-- The left Cauchy–Green (Finger) deformation tensor `B = F * Fᵀ` of a real matrix `F`. -/
def leftCauchyGreen {m n : Type*} [Fintype n] (F : Matrix m n ℝ) : Matrix m m ℝ := F * Fᵀ

theorem leftCauchyGreen_def {m n : Type*} [Fintype n] (F : Matrix m n ℝ) :
    leftCauchyGreen F = F * Fᵀ := by rfl
@[simp, grind =] theorem leftCauchyGreen_apply {m n : Type*} [Fintype n]
    (F : Matrix m n ℝ) (i j : m) :
    leftCauchyGreen F i j = ∑ k : n, F i k * F j k := by
  simp only [leftCauchyGreen_def, Matrix.mul_apply, transpose_apply]
@[simp, grind =] theorem leftCauchyGreen_zero {m n : Type*} [Fintype n] :
    leftCauchyGreen (0 : Matrix m n ℝ) = 0 := by simp [leftCauchyGreen_def]
@[simp, grind =] theorem leftCauchyGreen_one {n : Type*} [Fintype n] [DecidableEq n] :
    leftCauchyGreen (1 : Matrix n n ℝ) = 1 := by simp [leftCauchyGreen_def]
@[simp, grind =] theorem leftCauchyGreen_transpose {m n : Type*} [Fintype m]
    (F : Matrix m n ℝ) : leftCauchyGreen Fᵀ = Matrix.rightCauchyGreen F := by
  rw [leftCauchyGreen_def, transpose_transpose, Matrix.rightCauchyGreen_def]

/-- The left Cauchy–Green tensor `F * Fᵀ` is symmetric. -/
theorem isSymm_leftCauchyGreen {m n : Type*} [Fintype n] (F : Matrix m n ℝ) :
    (leftCauchyGreen F).IsSymm := by
  rw [IsSymm, leftCauchyGreen_def, transpose_mul, transpose_transpose]

/-- The left Cauchy–Green tensor `F * Fᵀ` is positive semidefinite. -/
theorem posSemidef_leftCauchyGreen {m n : Type*} [Finite m] [Fintype n] (F : Matrix m n ℝ) :
    (leftCauchyGreen F).PosSemidef := by
  rw [leftCauchyGreen_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose F

/-- For an invertible square real matrix `IsUnit F`, `leftCauchyGreen F` is positive definite. -/
theorem posDef_leftCauchyGreen_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : IsUnit F) : (leftCauchyGreen F).PosDef := by
  have hFT : IsUnit Fᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det F).mp hF
  have heq : leftCauchyGreen F = Matrix.rightCauchyGreen Fᵀ := by
    rw [← leftCauchyGreen_transpose, transpose_transpose]
  rw [heq]; exact Matrix.posDef_rightCauchyGreen_of_isUnit hFT

/-- For a square real matrix `F`, `leftCauchyGreen F` is positive definite iff `IsUnit F`. -/
theorem posDef_leftCauchyGreen_iff_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} : (leftCauchyGreen F).PosDef ↔ IsUnit F := by
  have heq : leftCauchyGreen F = Matrix.rightCauchyGreen Fᵀ := by
    rw [← leftCauchyGreen_transpose, transpose_transpose]
  rw [heq, Matrix.posDef_rightCauchyGreen_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_transpose]

/-- For a square real matrix `F`, `leftCauchyGreen F` is positive definite iff `F.det ≠ 0`. -/
theorem posDef_leftCauchyGreen_iff_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} : (leftCauchyGreen F).PosDef ↔ F.det ≠ 0 := by
  rw [posDef_leftCauchyGreen_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end LeftCauchyGreen

section VelocityStrainVorticity

/-- The spatial velocity gradient `L = F' * F⁻¹` associated with deformation gradient `F` and
material time derivative `F'`. -/
noncomputable def velocityGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F F' : Matrix ι ι ℝ) : Matrix ι ι ℝ := F' * F⁻¹

theorem velocityGrad_def {ι : Type*} [Fintype ι] [DecidableEq ι] (F F' : Matrix ι ι ℝ) :
    velocityGrad F F' = F' * F⁻¹ := by rfl
@[simp, grind =] theorem velocityGrad_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F F' : Matrix ι ι ℝ) (i j : ι) :
    velocityGrad F F' i j = ∑ k : ι, F' i k * F⁻¹ k j := by
  simp only [velocityGrad_def, Matrix.mul_apply]
@[simp, grind =] theorem velocityGrad_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F' : Matrix ι ι ℝ) : velocityGrad 1 F' = F' := by simp [velocityGrad_def]
@[simp, grind =] theorem velocityGrad_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) : velocityGrad F 0 = 0 := by simp [velocityGrad_def]

/-- The Eulerian rate-of-deformation (strain-rate) tensor `D = sym L = (1 / 2) • (L + Lᵀ)`. -/
noncomputable def strainRate {ι : Type*} (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.infinitesimalStrain L

theorem strainRate_def {ι : Type*} (L : Matrix ι ι ℝ) :
    strainRate L = Matrix.infinitesimalStrain L := by rfl
theorem strainRate_eq_half_add_transpose {ι : Type*} (L : Matrix ι ι ℝ) :
    strainRate L = (1 / 2 : ℝ) • (L + Lᵀ) := Matrix.infinitesimalStrain_def L
@[simp, grind =] theorem strainRate_apply {ι : Type*} (L : Matrix ι ι ℝ) (i j : ι) :
    strainRate L i j = (1 / 2 : ℝ) * (L i j + L j i) := Matrix.infinitesimalStrain_apply L i j
@[simp, grind =] theorem strainRate_zero {ι : Type*} : strainRate (0 : Matrix ι ι ℝ) = 0 :=
  Matrix.infinitesimalStrain_zero
@[simp, grind =] theorem trace_strainRate {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    (strainRate L).trace = L.trace := Matrix.trace_infinitesimalStrain L

/-- The strain-rate tensor `strainRate L` is symmetric. -/
theorem isSymm_strainRate {ι : Type*} (L : Matrix ι ι ℝ) : (strainRate L).IsSymm :=
  Matrix.isSymm_infinitesimalStrain L

/-- The vorticity (spin) tensor `W = sk L = (1 / 2) • (L - Lᵀ)`. -/
noncomputable def vorticity {ι : Type*} (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.infinitesimalRotation L

theorem vorticity_def {ι : Type*} (L : Matrix ι ι ℝ) :
    vorticity L = Matrix.infinitesimalRotation L := by rfl
theorem vorticity_eq_half_sub_transpose {ι : Type*} (L : Matrix ι ι ℝ) :
    vorticity L = (1 / 2 : ℝ) • (L - Lᵀ) := Matrix.infinitesimalRotation_def L
@[simp, grind =] theorem vorticity_apply {ι : Type*} (L : Matrix ι ι ℝ) (i j : ι) :
    vorticity L i j = (1 / 2 : ℝ) * (L i j - L j i) := Matrix.infinitesimalRotation_apply L i j
@[simp, grind =] theorem vorticity_zero {ι : Type*} : vorticity (0 : Matrix ι ι ℝ) = 0 :=
  Matrix.infinitesimalRotation_zero
@[simp, grind =] theorem trace_vorticity {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    (vorticity L).trace = 0 := Matrix.trace_infinitesimalRotation L

/-- The vorticity tensor `vorticity L` is skew-symmetric: `(vorticity L)ᵀ = -vorticity L`. -/
theorem transpose_vorticity {ι : Type*} (L : Matrix ι ι ℝ) : (vorticity L)ᵀ = -vorticity L :=
  Matrix.transpose_infinitesimalRotation L

/-- Additive decomposition of the spatial velocity gradient into strain rate and vorticity:
`strainRate L + vorticity L = L`. -/
theorem strainRate_add_vorticity {ι : Type*} (L : Matrix ι ι ℝ) : strainRate L + vorticity L = L :=
  Matrix.infinitesimalStrain_add_infinitesimalRotation L

/-- Transpose decomposition of the spatial velocity gradient:
`strainRate L - vorticity L = Lᵀ`. -/
theorem strainRate_sub_vorticity {ι : Type*} (L : Matrix ι ι ℝ) :
    strainRate L - vorticity L = Lᵀ := by
  rw [sub_eq_add_neg, ← (isSymm_strainRate L).eq, ← transpose_vorticity L,
    ← transpose_add, strainRate_add_vorticity]

end VelocityStrainVorticity

section ZarembaJaumannRate

/-- The Zaremba–Jaumann corotational objective rate `σ' + σ * W - W * σ` with respect to a spin
tensor `W`. -/
def zarembaJaumannRate {ι : Type*} [Fintype ι] (σ σ' W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  σ' + σ * W - W * σ

theorem zarembaJaumannRate_def {ι : Type*} [Fintype ι] (σ σ' W : Matrix ι ι ℝ) :
    zarembaJaumannRate σ σ' W = σ' + σ * W - W * σ := by rfl
@[simp, grind =] theorem zarembaJaumannRate_apply {ι : Type*} [Fintype ι]
    (σ σ' W : Matrix ι ι ℝ) (i j : ι) :
    zarembaJaumannRate σ σ' W i j =
      σ' i j + (∑ k : ι, σ i k * W k j) - ∑ k : ι, W i k * σ k j := by
  simp only [zarembaJaumannRate_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
@[simp, grind =] theorem zarembaJaumannRate_zero_spin {ι : Type*} [Fintype ι]
    (σ σ' : Matrix ι ι ℝ) : zarembaJaumannRate σ σ' 0 = σ' := by simp [zarembaJaumannRate_def]
@[simp, grind =] theorem trace_zarembaJaumannRate {ι : Type*} [Fintype ι]
    (σ σ' W : Matrix ι ι ℝ) : (zarembaJaumannRate σ σ' W).trace = σ'.trace := by
  rw [zarembaJaumannRate_def, trace_sub, trace_add, trace_mul_comm σ W, add_sub_cancel_right]

/-- The Zaremba–Jaumann rate preserves symmetry when `σ` and `σ'` are symmetric and `W` is
skew-symmetric. -/
theorem isSymm_zarembaJaumannRate {ι : Type*} [Fintype ι] {σ σ' W : Matrix ι ι ℝ}
    (hσ : σ.IsSymm) (hσ' : σ'.IsSymm) (hW : Wᵀ = -W) :
    (zarembaJaumannRate σ σ' W).IsSymm := by
  rw [IsSymm, zarembaJaumannRate_def, transpose_sub, transpose_add, transpose_mul, transpose_mul,
    hσ.eq, hσ'.eq, hW, Matrix.neg_mul, Matrix.mul_neg]
  abel

end ZarembaJaumannRate

section StressPullbacks

/-- The Kirchhoff stress tensor `τ = F * S₂ * Fᵀ` associated with deformation gradient `F` and
second Piola–Kirchhoff stress `S₂`. -/
def kirchhoffFromPK2 {ι : Type*} [Fintype ι] (F S₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ := F * S₂ * Fᵀ

theorem kirchhoffFromPK2_def {ι : Type*} [Fintype ι] (F S₂ : Matrix ι ι ℝ) :
    kirchhoffFromPK2 F S₂ = F * S₂ * Fᵀ := by rfl
@[simp, grind =] theorem kirchhoffFromPK2_apply {ι : Type*} [Fintype ι]
    (F S₂ : Matrix ι ι ℝ) (i j : ι) :
    kirchhoffFromPK2 F S₂ i j = ∑ k : ι, (∑ l : ι, F i l * S₂ l k) * F j k := by
  simp only [kirchhoffFromPK2_def, Matrix.mul_apply, transpose_apply]
@[simp, grind =] theorem kirchhoffFromPK2_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₂ : Matrix ι ι ℝ) : kirchhoffFromPK2 1 S₂ = S₂ := by simp [kirchhoffFromPK2_def]
@[simp, grind =] theorem kirchhoffFromPK2_zero_right {ι : Type*} [Fintype ι] (F : Matrix ι ι ℝ) :
    kirchhoffFromPK2 F 0 = 0 := by simp [kirchhoffFromPK2_def]

/-- Symmetry of `kirchhoffFromPK2 F S₂` when `S₂` is symmetric. -/
theorem isSymm_kirchhoffFromPK2 {ι : Type*} [Fintype ι] {F S₂ : Matrix ι ι ℝ}
    (hS₂ : S₂.IsSymm) : (kirchhoffFromPK2 F S₂).IsSymm := by
  rw [IsSymm, kirchhoffFromPK2_def, transpose_mul, transpose_mul, transpose_transpose, hS₂.eq,
    Matrix.mul_assoc]

/-- The Cauchy stress tensor `σ = (det F)⁻¹ • (F * S₂ * Fᵀ)` from the second Piola–Kirchhoff
stress `S₂` (Doyle–Ericksen push-forward). -/
noncomputable def cauchyFromPK2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F S₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ := (F.det)⁻¹ • (F * S₂ * Fᵀ)

theorem cauchyFromPK2_def {ι : Type*} [Fintype ι] [DecidableEq ι] (F S₂ : Matrix ι ι ℝ) :
    cauchyFromPK2 F S₂ = (F.det)⁻¹ • (F * S₂ * Fᵀ) := by rfl
@[simp, grind =] theorem cauchyFromPK2_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F S₂ : Matrix ι ι ℝ) (i j : ι) :
    cauchyFromPK2 F S₂ i j = (F.det)⁻¹ * ∑ k : ι, (∑ l : ι, F i l * S₂ l k) * F j k := by
  simp only [cauchyFromPK2_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
@[simp, grind =] theorem cauchyFromPK2_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₂ : Matrix ι ι ℝ) : cauchyFromPK2 1 S₂ = S₂ := by simp [cauchyFromPK2_def]
@[simp, grind =] theorem cauchyFromPK2_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) : cauchyFromPK2 F 0 = 0 := by simp [cauchyFromPK2_def]

/-- Symmetry of `cauchyFromPK2 F S₂` when `S₂` is symmetric. -/
theorem isSymm_cauchyFromPK2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F S₂ : Matrix ι ι ℝ} (hS₂ : S₂.IsSymm) : (cauchyFromPK2 F S₂).IsSymm := by
  rw [IsSymm, cauchyFromPK2_def, transpose_smul, transpose_mul, transpose_mul,
    transpose_transpose, hS₂.eq, Matrix.mul_assoc]

/-- The Cauchy stress tensor `σ = (det F)⁻¹ • (S₁ * Fᵀ)` from the first Piola–Kirchhoff stress
`S₁`. -/
noncomputable def cauchyFromPK1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F S₁ : Matrix ι ι ℝ) : Matrix ι ι ℝ := (F.det)⁻¹ • (S₁ * Fᵀ)

theorem cauchyFromPK1_def {ι : Type*} [Fintype ι] [DecidableEq ι] (F S₁ : Matrix ι ι ℝ) :
    cauchyFromPK1 F S₁ = (F.det)⁻¹ • (S₁ * Fᵀ) := by rfl
@[simp, grind =] theorem cauchyFromPK1_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F S₁ : Matrix ι ι ℝ) (i j : ι) :
    cauchyFromPK1 F S₁ i j = (F.det)⁻¹ * ∑ k : ι, S₁ i k * F j k := by
  simp only [cauchyFromPK1_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
@[simp, grind =] theorem cauchyFromPK1_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₁ : Matrix ι ι ℝ) : cauchyFromPK1 1 S₁ = S₁ := by simp [cauchyFromPK1_def]
@[simp, grind =] theorem cauchyFromPK1_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) : cauchyFromPK1 F 0 = 0 := by simp [cauchyFromPK1_def]

/-- Equivalence of the Cauchy push-forwards from PK1 and PK2 when `S₁ = F * S₂`. -/
theorem cauchyFromPK2_eq_cauchyFromPK1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F S₁ S₂ : Matrix ι ι ℝ} (hS : S₁ = F * S₂) : cauchyFromPK2 F S₂ = cauchyFromPK1 F S₁ := by
  rw [cauchyFromPK2_def, cauchyFromPK1_def, hS]

/-- Relation `kirchhoffFromPK2 F S₂ = F.det • cauchyFromPK2 F S₂` for invertible `F`. -/
theorem kirchhoffFromPK2_eq_det_smul_cauchyFromPK2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F S₂ : Matrix ι ι ℝ} (hF : F.det ≠ 0) :
    kirchhoffFromPK2 F S₂ = F.det • cauchyFromPK2 F S₂ := by
  rw [kirchhoffFromPK2_def, cauchyFromPK2_def, smul_inv_smul₀ hF]

/-- Relation `cauchyFromPK2 F S₂ = (F.det)⁻¹ • kirchhoffFromPK2 F S₂`. -/
theorem cauchyFromPK2_eq_inv_det_smul_kirchhoffFromPK2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F S₂ : Matrix ι ι ℝ) : cauchyFromPK2 F S₂ = (F.det)⁻¹ • kirchhoffFromPK2 F S₂ := by
  rw [cauchyFromPK2_def, kirchhoffFromPK2_def]

end StressPullbacks

section QuadraticRates

open scoped Matrix.Norms.Frobenius

/-- The Lagrangian quadratic rate form for the Cauchy stress corotational power:
`Q_hyp(E') = ⟪S₂', E'⟫_ℝ + 2 * tr(C⁻¹ * E' * S₂ * E') - ⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ`. -/
noncomputable def quadraticCauchyRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S₂ S₂' E' : Matrix ι ι ℝ) : ℝ :=
  ⟪S₂', E'⟫_ℝ + 2 * (C⁻¹ * E' * S₂ * E').trace - ⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ

theorem quadraticCauchyRate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S₂ S₂' E' : Matrix ι ι ℝ) :
    quadraticCauchyRate C S₂ S₂' E' =
      ⟪S₂', E'⟫_ℝ + 2 * (C⁻¹ * E' * S₂ * E').trace - ⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ := by rfl

/-- The Lagrangian quadratic rate form for the Kirchhoff stress corotational power:
`Q_{τ,hyp}(E') = ⟪S₂', E'⟫_ℝ + 2 * tr(C⁻¹ * E' * S₂ * E')`. -/
noncomputable def quadraticKirchhoffRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S₂ S₂' E' : Matrix ι ι ℝ) : ℝ :=
  ⟪S₂', E'⟫_ℝ + 2 * (C⁻¹ * E' * S₂ * E').trace

theorem quadraticKirchhoffRate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S₂ S₂' E' : Matrix ι ι ℝ) :
    quadraticKirchhoffRate C S₂ S₂' E' = ⟪S₂', E'⟫_ℝ + 2 * (C⁻¹ * E' * S₂ * E').trace := by rfl
@[simp, grind =] theorem quadraticKirchhoffRate_zero_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S₂ S₂' : Matrix ι ι ℝ) :
    quadraticKirchhoffRate C S₂ S₂' 0 = 0 := by simp [quadraticKirchhoffRate_def]
@[simp, grind =] theorem quadraticCauchyRate_zero_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S₂ S₂' : Matrix ι ι ℝ) :
    quadraticCauchyRate C S₂ S₂' 0 = 0 := by simp [quadraticCauchyRate_def]

/-- Relation between `quadraticCauchyRate` and `quadraticKirchhoffRate`. -/
theorem quadraticCauchyRate_eq_quadraticKirchhoffRate_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S₂ S₂' E' : Matrix ι ι ℝ) :
    quadraticCauchyRate C S₂ S₂' E' =
      quadraticKirchhoffRate C S₂ S₂' E' - ⟪C⁻¹, E'⟫_ℝ * ⟪S₂, E'⟫_ℝ := by
  rw [quadraticCauchyRate_def, quadraticKirchhoffRate_def]

end QuadraticRates

/-! ### 2. Zaremba–Jaumann Rotating Frame (`\eqref{ZJrate01}`) -/

section RotatingFrame

/-- If `Q` stays in `unitaryGroup ι ℝ` and satisfies `Q'(t) = W₀ * Q t`, then `W₀` is
skew-symmetric (`W₀ᵀ = -W₀`). -/
theorem skew_of_mem_unitaryGroup_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℝ → Matrix ι ι ℝ} {W₀ : Matrix ι ι ℝ} {t : ℝ}
    (hQ : ∀ s, Q s ∈ Matrix.unitaryGroup ι ℝ) (hQd : HasDerivAt Q (W₀ * Q t) t) :
    W₀ᵀ = -W₀ := by
  have hprod_const : (fun s ↦ Q s * (Q s)ᵀ) = fun _ ↦ (1 : Matrix ι ι ℝ) :=
    funext fun s ↦ unitary_mul_transpose_self (hQ s)
  have h0 : HasDerivAt (fun s ↦ Q s * (Q s)ᵀ) 0 t := by
    rw [hprod_const]; exact hasDerivAt_mat_const t (1 : Matrix ι ι ℝ)
  have hprod := hasDerivAt_mat_mul hQd (hasDerivAt_matrix_transpose hQd)
  have heq : (W₀ * Q t) * (Q t)ᵀ + Q t * (W₀ * Q t)ᵀ = 0 := hasDerivAt_mat_unique hprod h0
  have hsimp : W₀ + W₀ᵀ = 0 := by
    rwa [Matrix.mul_assoc, transpose_mul, ← Matrix.mul_assoc (Q t),
      unitary_mul_transpose_self (hQ t), Matrix.mul_one, Matrix.one_mul] at heq
  exact eq_neg_of_add_eq_zero_right hsimp

/-- Pullback differentiation identity (`\eqref{ZJrate01}`): along any orthogonal frame `Q`
satisfying `Q'(t) = W₀ * Q t`, the time derivative of `Qᵀ * σ * Q` is the orthogonal conjugation
of `zarembaJaumannRate (σ t) σ'₀ W₀`. -/
theorem hasDerivAt_conj_eq_zarembaJaumannRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q σ : ℝ → Matrix ι ι ℝ} {W₀ σ'₀ : Matrix ι ι ℝ} {t : ℝ}
    (hQ : ∀ s, Q s ∈ Matrix.unitaryGroup ι ℝ)
    (hQd : HasDerivAt Q (W₀ * Q t) t) (hσ : HasDerivAt σ σ'₀ t) :
    HasDerivAt (fun s ↦ (Q s)ᵀ * σ s * Q s)
      ((Q t)ᵀ * zarembaJaumannRate (σ t) σ'₀ W₀ * Q t) t := by
  have hW_skew : W₀ᵀ = -W₀ := skew_of_mem_unitaryGroup_hasDerivAt hQ hQd
  have hQT : HasDerivAt (fun s ↦ (Q s)ᵀ) (-(Q t)ᵀ * W₀) t := by
    refine hasDerivAt_mat_congr_deriv (hasDerivAt_matrix_transpose hQd) ?_
    rw [transpose_mul, hW_skew, Matrix.mul_neg, Matrix.neg_mul]
  have h1 : HasDerivAt (fun s ↦ (Q s)ᵀ * σ s) (-(Q t)ᵀ * W₀ * σ t + (Q t)ᵀ * σ'₀) t :=
    hasDerivAt_mat_mul hQT hσ
  refine hasDerivAt_mat_congr_deriv (hasDerivAt_mat_mul h1 hQd) ?_
  simp only [zarembaJaumannRate_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- Corotational rate identity (`\eqref{ZJrate01}`):
`zarembaJaumannRate (σ t) σ'₀ W₀ = Q t * deriv (fun s ↦ (Q s)ᵀ * σ s * Q s) t * (Q t)ᵀ`. -/
theorem zarembaJaumannRate_eq_conj_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q σ : ℝ → Matrix ι ι ℝ} {W₀ σ'₀ : Matrix ι ι ℝ} {t : ℝ}
    (hQ : ∀ s, Q s ∈ Matrix.unitaryGroup ι ℝ)
    (hQd : HasDerivAt Q (W₀ * Q t) t) (hσ : HasDerivAt σ σ'₀ t) :
    zarembaJaumannRate (σ t) σ'₀ W₀ =
      Q t * deriv (fun s ↦ (Q s)ᵀ * σ s * Q s) t * (Q t)ᵀ := by
  rw [hasDerivAt_mat_deriv (hasDerivAt_conj_eq_zarembaJaumannRate hQ hQd hσ)]
  calc zarembaJaumannRate (σ t) σ'₀ W₀
      = 1 * zarembaJaumannRate (σ t) σ'₀ W₀ * 1 := by simp only [Matrix.one_mul, Matrix.mul_one]
    _ = (Q t * (Q t)ᵀ) * zarembaJaumannRate (σ t) σ'₀ W₀ * (Q t * (Q t)ᵀ) := by
        rw [unitary_mul_transpose_self (hQ t)]
    _ = Q t * ((Q t)ᵀ * zarembaJaumannRate (σ t) σ'₀ W₀ * Q t) * (Q t)ᵀ := by
        simp only [Matrix.mul_assoc]

/-- Rotating-frame form of `zarembaJaumannRate`: if `s ↦ (Q s)ᵀ * σ s * Q s` has derivative `M` at
`t`, then `Q t * M * (Q t)ᵀ = zarembaJaumannRate (σ t) σ'₀ W₀`. -/
theorem conj_eq_zarembaJaumannRate_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q σ : ℝ → Matrix ι ι ℝ} {W₀ σ'₀ M : Matrix ι ι ℝ} {t : ℝ}
    (hQ : ∀ s, Q s ∈ Matrix.unitaryGroup ι ℝ)
    (hQd : HasDerivAt Q (W₀ * Q t) t) (hσ : HasDerivAt σ σ'₀ t)
    (hM : HasDerivAt (fun s ↦ (Q s)ᵀ * σ s * Q s) M t) :
    Q t * M * (Q t)ᵀ = zarembaJaumannRate (σ t) σ'₀ W₀ := by
  rw [← hasDerivAt_mat_deriv hM, ← zarembaJaumannRate_eq_conj_deriv hQ hQd hσ]

/-- Existence of a special-orthogonal rotating frame `Q(t) ∈ SO(ι)` solving `Q(0) = 1` and
`Q'(t) = W(t) * Q(t)` for any continuous skew-symmetric spin curve `W`, implementing the
Zaremba–Jaumann pullback identity at every time `t`. -/
theorem exists_specialOrthogonal_rotatingFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℝ → Matrix ι ι ℝ} (hW_cont : Continuous W) (hW_skew : ∀ t, (W t)ᵀ = -(W t)) :
    ∃ Q : ℝ → Matrix ι ι ℝ,
      Q 0 = 1 ∧
      (∀ t, Q t ∈ Matrix.specialOrthogonalGroup ι ℝ) ∧
      (∀ t, HasDerivAt Q (W t * Q t) t) ∧
      (∀ (σ : ℝ → Matrix ι ι ℝ) (σ'₀ : Matrix ι ι ℝ) (t : ℝ),
        HasDerivAt σ σ'₀ t →
        HasDerivAt (fun s ↦ (Q s)ᵀ * σ s * Q s)
          ((Q t)ᵀ * zarembaJaumannRate (σ t) σ'₀ (W t) * Q t) t ∧
        zarembaJaumannRate (σ t) σ'₀ (W t) =
          Q t * deriv (fun s ↦ (Q s)ᵀ * σ s * Q s) t * (Q t)ᵀ) := by
  let Q := dysonRotatingFrame W
  have hQ_unit : ∀ t, Q t ∈ Matrix.unitaryGroup ι ℝ :=
    dysonRotatingFrame_mem_unitaryGroup hW_cont hW_skew
  have hQ_deriv : ∀ t, HasDerivAt Q (W t * Q t) t := hasDerivAt_dysonRotatingFrame hW_cont hW_skew
  have hQ_cont : Continuous Q :=
    continuous_iff_continuousAt.mpr fun t ↦ hasDerivAt_mat_continuousAt (hQ_deriv t)
  have hsq : Set.EqOn ((fun s : ℝ ↦ (Q s).det) ^ 2) ((fun _ : ℝ ↦ (1 : ℝ)) ^ 2) Set.univ := by
    intro s _
    simp only [Pi.pow_apply]
    have hmul : Q s * (Q s)ᵀ = 1 := unitary_mul_transpose_self (hQ_unit s)
    calc (Q s).det ^ 2 = (Q s).det * (Q s)ᵀ.det := by rw [det_transpose, sq]
      _ = (Q s * (Q s)ᵀ).det := (det_mul _ _).symm
      _ = (1 : ℝ) ^ 2 := by rw [hmul, det_one, one_pow]
  have hdet_eq : Set.EqOn (fun s : ℝ ↦ (Q s).det) (fun _ : ℝ ↦ (1 : ℝ)) Set.univ :=
    isPreconnected_univ.eq_of_sq_eq hQ_cont.matrix_det.continuousOn continuous_const.continuousOn
      hsq (fun _ ↦ one_ne_zero) (Set.mem_univ (0 : ℝ)) (by
        simp only [Q, dysonRotatingFrame_zero, det_one])
  refine ⟨Q, dysonRotatingFrame_zero W, fun t ↦ ?_, hQ_deriv, fun σ σ'₀ t hσ ↦ ?_⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨hQ_unit t, hdet_eq (Set.mem_univ t)⟩
  · exact ⟨hasDerivAt_conj_eq_zarembaJaumannRate hQ_unit (hQ_deriv t) hσ,
      zarembaJaumannRate_eq_conj_deriv hQ_unit (hQ_deriv t) hσ⟩

end RotatingFrame

/-! ### 3. Time Derivatives of `det F`, `E`, and `B` -/

section KinematicDerivatives

/-- Jacobi's determinant derivative formula in 3D in terms of the strain rate
`D = strainRate (velocityGrad (F t) (F' t))`: `d/dt (det F) = det F * tr(D)`. -/
theorem hasDerivAt_det_eq_det_mul_trace_strainRate
    {F F' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t) (hU : IsUnit (F t).det) :
    HasDerivAt (fun s ↦ (F s).det)
      ((F t).det * (strainRate (velocityGrad (F t) (F' t))).trace) t := by
  rw [trace_strainRate, velocityGrad_def]
  exact (Elasticity.hasDerivAt_det_of_isUnit_fin3 hF hU).2

/-- Matrix-differentiable variant of `hasDerivAt_det_eq_det_mul_trace_strainRate`. -/
theorem hasDerivAt_det_eq_det_mul_trace_strainRate_of_hasDerivAt
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F'₀ : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s ↦ (F s).det)
      ((F t).det * (strainRate (velocityGrad (F t) F'₀)).trace) t :=
  hasDerivAt_det_eq_det_mul_trace_strainRate (F' := fun _ ↦ F'₀)
    (hasDerivAt_matrix_iff.mp hF) (isUnit_iff_ne_zero.mpr hdet)

/-- Time derivative of the Green–St. Venant strain tensor `E = (1 / 2) • (Fᵀ * F - 1)`:
`E'(t) = (1 / 2) • (F'₀ᵀ * F t + (F t)ᵀ * F'₀)`. -/
theorem hasDerivAt_greenStVenant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → Matrix ι ι ℝ} {F'₀ : Matrix ι ι ℝ} {t : ℝ} (hF : HasDerivAt F F'₀ t) :
    HasDerivAt (fun s ↦ Matrix.greenStVenant (F s))
      ((1 / 2 : ℝ) • (F'₀ᵀ * F t + (F t)ᵀ * F'₀)) t := by
  have hfun : (fun s ↦ Matrix.greenStVenant (F s)) =
      fun s ↦ (1 / 2 : ℝ) • ((F s)ᵀ * F s - 1) := funext fun s ↦ Matrix.greenStVenant_def (F s)
  rw [hfun]
  have hFTF : HasDerivAt (fun s ↦ (F s)ᵀ * F s) (F'₀ᵀ * F t + (F t)ᵀ * F'₀) t :=
    hasDerivAt_mat_mul (hasDerivAt_matrix_transpose hF) hF
  exact hasDerivAt_mat_congr_deriv (hasDerivAt_mat_const_smul (1 / 2 : ℝ)
    (hasDerivAt_mat_sub hFTF (hasDerivAt_mat_const t (1 : Matrix ι ι ℝ)))) (by rw [sub_zero])

/-- Pull-back relation between the material strain rate `E' = (1 / 2) • (F'ᵀ * F + Fᵀ * F')` and
the spatial strain rate `D = strainRate (velocityGrad F F')`: `E' = Fᵀ * D * F`. -/
theorem greenStVenantRate_eq_transpose_mul_strainRate_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F F' : Matrix ι ι ℝ) (hF : F.det ≠ 0) :
    (1 / 2 : ℝ) • (F'ᵀ * F + Fᵀ * F') = Fᵀ * strainRate (velocityGrad F F') * F := by
  rw [strainRate_eq_half_add_transpose, velocityGrad_def, transpose_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1; symm
  calc Fᵀ * (F' * F⁻¹) * F + Fᵀ * (F⁻¹ᵀ * F'ᵀ) * F
      = Fᵀ * F' * (F⁻¹ * F) + (Fᵀ * F⁻¹ᵀ) * F'ᵀ * F := by simp only [Matrix.mul_assoc]
    _ = Fᵀ * F' + F'ᵀ * F := by
        rw [inv_mul_self_of_det_ne_zero hF, transpose_mul_inv_transpose_of_det_ne_zero hF,
          Matrix.mul_one, Matrix.one_mul]
    _ = F'ᵀ * F + Fᵀ * F' := add_comm _ _

/-- Push-forward relation between the material strain rate `E' = (1 / 2) • (F'ᵀ * F + Fᵀ * F')`
and the spatial strain rate `D = strainRate (velocityGrad F F')`: `F⁻¹ᵀ * E' * F⁻¹ = D`. -/
theorem inv_transpose_mul_greenStVenantRate_mul_inv_eq_strainRate
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F F' : Matrix ι ι ℝ) (hF : F.det ≠ 0) :
    F⁻¹ᵀ * ((1 / 2 : ℝ) • (F'ᵀ * F + Fᵀ * F')) * F⁻¹ = strainRate (velocityGrad F F') := by
  rw [greenStVenantRate_eq_transpose_mul_strainRate_mul F F' hF]
  calc F⁻¹ᵀ * (Fᵀ * strainRate (velocityGrad F F') * F) * F⁻¹
      = (F⁻¹ᵀ * Fᵀ) * strainRate (velocityGrad F F') * (F * F⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = strainRate (velocityGrad F F') := by
        rw [inv_transpose_mul_transpose_of_det_ne_zero hF, mul_inv_self_of_det_ne_zero hF,
          Matrix.one_mul, Matrix.mul_one]

/-- Time derivative of the left Cauchy–Green tensor `B = F * Fᵀ`:
`B' = D * B + B * D + (W * B - B * W)`, where `D = strainRate L` and `W = vorticity L`. -/
theorem hasDerivAt_leftCauchyGreen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℝ → Matrix ι ι ℝ} {F'₀ : Matrix ι ι ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s ↦ leftCauchyGreen (F s))
      (strainRate (velocityGrad (F t) F'₀) * leftCauchyGreen (F t) +
        leftCauchyGreen (F t) * strainRate (velocityGrad (F t) F'₀) +
        (vorticity (velocityGrad (F t) F'₀) * leftCauchyGreen (F t) -
          leftCauchyGreen (F t) * vorticity (velocityGrad (F t) F'₀))) t := by
  have hfun : (fun s ↦ leftCauchyGreen (F s)) = fun s ↦ F s * (F s)ᵀ :=
    funext fun s ↦ leftCauchyGreen_def (F s)
  rw [hfun]
  refine hasDerivAt_mat_congr_deriv (hasDerivAt_mat_mul hF (hasDerivAt_matrix_transpose hF)) ?_
  set L := velocityGrad (F t) F'₀; set D := strainRate L; set W := vorticity L
  set B := leftCauchyGreen (F t)
  have hDW : D * B + B * D + (W * B - B * W) = (D + W) * B + B * (D - W) := by
    rw [Matrix.add_mul, Matrix.mul_sub]; abel
  rw [hDW, strainRate_add_vorticity, strainRate_sub_vorticity]
  have hLB : L * B = F'₀ * (F t)ᵀ := by
    simp only [L, B, velocityGrad_def, leftCauchyGreen_def]
    calc F'₀ * (F t)⁻¹ * (F t * (F t)ᵀ) = F'₀ * ((F t)⁻¹ * F t) * (F t)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = F'₀ * (F t)ᵀ := by rw [inv_mul_self_of_det_ne_zero hdet, Matrix.mul_one]
  have hBLT : B * Lᵀ = F t * F'₀ᵀ := by
    simp only [L, B, velocityGrad_def, leftCauchyGreen_def, transpose_mul]
    calc F t * (F t)ᵀ * ((F t)⁻¹ᵀ * F'₀ᵀ) = F t * ((F t)ᵀ * (F t)⁻¹ᵀ) * F'₀ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = F t * F'₀ᵀ := by rw [transpose_mul_inv_transpose_of_det_ne_zero hdet, Matrix.mul_one]
  rw [hLB, hBLT]

end KinematicDerivatives

/-! ### 4. Cauchy and Kirchhoff Stress Transport Formulas -/

section StressTransport

open scoped Matrix.Norms.Frobenius

private lemma trace_eq_right_transpose_inner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (Aᵀ * B).trace = ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]

private lemma inner_kirchhoff_pushforward_strainRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F F'₀ S₂ : Matrix ι ι ℝ} (hdet : F.det ≠ 0) :
    ⟪F * S₂ * Fᵀ, strainRate (velocityGrad F F'₀)⟫_ℝ =
      ⟪S₂, (1 / 2 : ℝ) • (F'₀ᵀ * F + Fᵀ * F'₀)⟫_ℝ := by
  rw [← inv_transpose_mul_greenStVenantRate_mul_inv_eq_strainRate F F'₀ hdet]
  set E' := (1 / 2 : ℝ) • (F'₀ᵀ * F + Fᵀ * F'₀)
  rw [← trace_eq_right_transpose_inner, ← trace_eq_right_transpose_inner,
    transpose_mul, transpose_mul, transpose_transpose]
  calc (F * (S₂ᵀ * Fᵀ) * (F⁻¹ᵀ * E' * F⁻¹)).trace
      = (F * (S₂ᵀ * (Fᵀ * F⁻¹ᵀ) * E') * F⁻¹).trace := by simp only [Matrix.mul_assoc]
    _ = (F⁻¹ * (F * (S₂ᵀ * (Fᵀ * F⁻¹ᵀ) * E'))).trace := trace_mul_comm _ _
    _ = ((F⁻¹ * F) * S₂ᵀ * (Fᵀ * F⁻¹ᵀ) * E').trace := by simp only [Matrix.mul_assoc]
    _ = (S₂ᵀ * E').trace := by
        rw [inv_mul_self_of_det_ne_zero hdet, transpose_mul_inv_transpose_of_det_ne_zero hdet,
          Matrix.one_mul, Matrix.mul_one]

private lemma trace_strainRate_eq_inner_inv_rightCauchyGreen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F F'₀ : Matrix ι ι ℝ} (hdet : F.det ≠ 0) :
    (strainRate (velocityGrad F F'₀)).trace =
      ⟪(Matrix.rightCauchyGreen F)⁻¹, (1 / 2 : ℝ) • (F'₀ᵀ * F + Fᵀ * F'₀)⟫_ℝ := by
  set E' := (1 / 2 : ℝ) • (F'₀ᵀ * F + Fᵀ * F'₀)
  rw [← inv_transpose_mul_greenStVenantRate_mul_inv_eq_strainRate F F'₀ hdet,
    ← trace_eq_right_transpose_inner, inv_rightCauchyGreen_eq hdet, transpose_mul,
    transpose_transpose]
  calc (F⁻¹ᵀ * E' * F⁻¹).trace = (F⁻¹ * (F⁻¹ᵀ * E')).trace := trace_mul_comm _ _
    _ = ((F⁻¹ᵀ)ᵀ * F⁻¹ᵀ * E').trace := by rw [transpose_transpose]; simp only [Matrix.mul_assoc]

private lemma inner_kirchhoff_symm_mul_strainRate_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F F'₀ S₂ S₂'₀ : Matrix ι ι ℝ} (hdet : F.det ≠ 0) :
    ⟪F * S₂'₀ * Fᵀ +
        strainRate (velocityGrad F F'₀) * (F * S₂ * Fᵀ) +
        (F * S₂ * Fᵀ) * strainRate (velocityGrad F F'₀),
      strainRate (velocityGrad F F'₀)⟫_ℝ =
      quadraticKirchhoffRate (Matrix.rightCauchyGreen F) S₂ S₂'₀
        ((1 / 2 : ℝ) • (F'₀ᵀ * F + Fᵀ * F'₀)) := by
  set E' := (1 / 2 : ℝ) • (F'₀ᵀ * F + Fᵀ * F'₀)
  set D := strainRate (velocityGrad F F'₀); set C := Matrix.rightCauchyGreen F
  have hD_symm : Dᵀ = D := (isSymm_strainRate _).eq
  have hD_eq : D = F⁻¹ᵀ * E' * F⁻¹ :=
    (inv_transpose_mul_greenStVenantRate_mul_inv_eq_strainRate F F'₀ hdet).symm
  have h1 : ⟪F * S₂'₀ * Fᵀ, D⟫_ℝ = ⟪S₂'₀, E'⟫_ℝ :=
    inner_kirchhoff_pushforward_strainRate (S₂ := S₂'₀) hdet
  have h2 : ⟪D * (F * S₂ * Fᵀ), D⟫_ℝ = (C⁻¹ * E' * S₂ * E').trace := by
    rw [real_inner_comm, ← trace_eq_right_transpose_inner, hD_symm, hD_eq]
    calc (F⁻¹ᵀ * E' * F⁻¹ * (F⁻¹ᵀ * E' * F⁻¹ * (F * S₂ * Fᵀ))).trace
        = (F⁻¹ᵀ * E' * (F⁻¹ * F⁻¹ᵀ) * E' * (F⁻¹ * F) * S₂ * Fᵀ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (F⁻¹ᵀ * (E' * C⁻¹ * E' * S₂) * Fᵀ).trace := by
            rw [inv_mul_self_of_det_ne_zero hdet, inv_rightCauchyGreen_eq hdet, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (Fᵀ * (F⁻¹ᵀ * (E' * C⁻¹ * E' * S₂))).trace := trace_mul_comm _ _
      _ = (E' * (C⁻¹ * E' * S₂)).trace := by
            rw [← Matrix.mul_assoc Fᵀ, transpose_mul_inv_transpose_of_det_ne_zero hdet,
              Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = (C⁻¹ * E' * S₂ * E').trace := trace_mul_comm _ _
  have h3 : ⟪(F * S₂ * Fᵀ) * D, D⟫_ℝ = (C⁻¹ * E' * S₂ * E').trace := by
    rw [real_inner_comm, ← trace_eq_right_transpose_inner, hD_symm, hD_eq]
    calc (F⁻¹ᵀ * E' * F⁻¹ * ((F * S₂ * Fᵀ) * (F⁻¹ᵀ * E' * F⁻¹))).trace
        = (F⁻¹ᵀ * E' * (F⁻¹ * F) * S₂ * (Fᵀ * F⁻¹ᵀ) * E' * F⁻¹).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((F⁻¹ᵀ * E' * S₂ * E') * F⁻¹).trace := by
            rw [inv_mul_self_of_det_ne_zero hdet, transpose_mul_inv_transpose_of_det_ne_zero hdet,
              Matrix.mul_one, Matrix.mul_one]
      _ = (F⁻¹ * (F⁻¹ᵀ * E' * S₂ * E')).trace := trace_mul_comm _ _
      _ = (C⁻¹ * E' * S₂ * E').trace := by
            rw [inv_rightCauchyGreen_eq hdet]; simp only [Matrix.mul_assoc]
  rw [inner_add_left, inner_add_left, h1, h2, h3, quadraticKirchhoffRate_def]; ring

/-- Time derivative of the Kirchhoff stress push-forward `τ = F * S₂ * Fᵀ`. -/
theorem hasDerivAt_kirchhoffFromPK2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F S₂ : ℝ → Matrix ι ι ℝ} {F'₀ S₂'₀ : Matrix ι ι ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hS₂ : HasDerivAt S₂ S₂'₀ t) (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s ↦ kirchhoffFromPK2 (F s) (S₂ s))
      (F t * S₂'₀ * (F t)ᵀ +
        velocityGrad (F t) F'₀ * (F t * S₂ t * (F t)ᵀ) +
        (F t * S₂ t * (F t)ᵀ) * (velocityGrad (F t) F'₀)ᵀ) t := by
  have hfun : (fun s ↦ kirchhoffFromPK2 (F s) (S₂ s)) = fun s ↦ F s * S₂ s * (F s)ᵀ :=
    funext fun s ↦ kirchhoffFromPK2_def (F s) (S₂ s)
  rw [hfun]
  have hFS : HasDerivAt (fun s ↦ F s * S₂ s) (F'₀ * S₂ t + F t * S₂'₀) t :=
    hasDerivAt_mat_mul hF hS₂
  refine hasDerivAt_mat_congr_deriv (hasDerivAt_mat_mul hFS (hasDerivAt_matrix_transpose hF)) ?_
  have hL : velocityGrad (F t) F'₀ * F t = F'₀ := by
    rw [velocityGrad_def, Matrix.mul_assoc, inv_mul_self_of_det_ne_zero hdet, Matrix.mul_one]
  have hLT : (F t)ᵀ * (velocityGrad (F t) F'₀)ᵀ = F'₀ᵀ := by rw [← transpose_mul, hL]
  symm
  calc F t * S₂'₀ * (F t)ᵀ +
        velocityGrad (F t) F'₀ * (F t * S₂ t * (F t)ᵀ) +
        (F t * S₂ t * (F t)ᵀ) * (velocityGrad (F t) F'₀)ᵀ
      = F t * S₂'₀ * (F t)ᵀ + (velocityGrad (F t) F'₀ * F t) * S₂ t * (F t)ᵀ +
          F t * S₂ t * ((F t)ᵀ * (velocityGrad (F t) F'₀)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = F t * S₂'₀ * (F t)ᵀ + F'₀ * S₂ t * (F t)ᵀ + F t * S₂ t * F'₀ᵀ := by rw [hL, hLT]
    _ = (F'₀ * S₂ t + F t * S₂'₀) * (F t)ᵀ + F t * S₂ t * F'₀ᵀ := by rw [Matrix.add_mul]; abel

/-- **Kirchhoff stress Zaremba–Jaumann transport formula** (line 3805):
`D^{ZJ}/Dt[τ] = F * S₂' * Fᵀ + D * (F * S₂ * Fᵀ) + (F * S₂ * Fᵀ) * D`. -/
theorem zarembaJaumannRate_kirchhoffFromPK2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F S₂ : ℝ → Matrix ι ι ℝ} {F'₀ S₂'₀ : Matrix ι ι ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hS₂ : HasDerivAt S₂ S₂'₀ t) (hdet : (F t).det ≠ 0) :
    zarembaJaumannRate (kirchhoffFromPK2 (F t) (S₂ t))
        (deriv (fun s ↦ kirchhoffFromPK2 (F s) (S₂ s)) t)
        (vorticity (velocityGrad (F t) F'₀)) =
      F t * S₂'₀ * (F t)ᵀ +
        strainRate (velocityGrad (F t) F'₀) * (F t * S₂ t * (F t)ᵀ) +
        (F t * S₂ t * (F t)ᵀ) * strainRate (velocityGrad (F t) F'₀) := by
  rw [hasDerivAt_mat_deriv (hasDerivAt_kirchhoffFromPK2 hF hS₂ hdet), zarembaJaumannRate_def,
    kirchhoffFromPK2_def]
  set L := velocityGrad (F t) F'₀; set D := strainRate L; set W := vorticity L
  have hL : L = D + W := (strainRate_add_vorticity L).symm
  have hLT : Lᵀ = D - W := (strainRate_sub_vorticity L).symm
  rw [hLT, hL, Matrix.add_mul, Matrix.mul_sub]; abel

/-- **Repaired Kirchhoff-stress corotational power identity** (`\eqref{eqappendix01}`,
`\eqref{eqtau1}`, `\eqref{eqtau3}`):
`⟪zarembaJaumannRate τ τ' W, D⟫_ℝ = quadraticKirchhoffRate C S₂ S₂' E'`.
Note that `\eqref{eqappendix01}` in the source preprint includes an extraneous factor `J = det F`
on the left-hand side; the identity holds as stated without `J`. -/
theorem inner_zarembaJaumannRate_kirchhoffFromPK2_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F S₂ : ℝ → Matrix ι ι ℝ} {F'₀ S₂'₀ : Matrix ι ι ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hS₂ : HasDerivAt S₂ S₂'₀ t) (hdet : (F t).det ≠ 0) :
    ⟪zarembaJaumannRate (kirchhoffFromPK2 (F t) (S₂ t))
        (deriv (fun s ↦ kirchhoffFromPK2 (F s) (S₂ s)) t)
        (vorticity (velocityGrad (F t) F'₀)),
      strainRate (velocityGrad (F t) F'₀)⟫_ℝ =
      quadraticKirchhoffRate (Matrix.rightCauchyGreen (F t)) (S₂ t) S₂'₀
        ((1 / 2 : ℝ) • (F'₀ᵀ * F t + (F t)ᵀ * F'₀)) := by
  rw [zarembaJaumannRate_kirchhoffFromPK2 hF hS₂ hdet]
  exact inner_kirchhoff_symm_mul_strainRate_eq hdet

/-- Time derivative of the 3D Cauchy stress push-forward `σ = (det F)⁻¹ • (F * S₂ * Fᵀ)`. -/
theorem hasDerivAt_cauchyFromPK2
    {F S₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F'₀ S₂'₀ : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hS₂ : HasDerivAt S₂ S₂'₀ t) (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s ↦ cauchyFromPK2 (F s) (S₂ s))
      ((F t).det⁻¹ • (F t * S₂'₀ * (F t)ᵀ +
        velocityGrad (F t) F'₀ * (F t * S₂ t * (F t)ᵀ) +
        (F t * S₂ t * (F t)ᵀ) * (velocityGrad (F t) F'₀)ᵀ -
        (strainRate (velocityGrad (F t) F'₀)).trace • (F t * S₂ t * (F t)ᵀ))) t := by
  have hfun : (fun s ↦ cauchyFromPK2 (F s) (S₂ s)) =
      fun s ↦ (F s).det⁻¹ • kirchhoffFromPK2 (F s) (S₂ s) :=
    funext fun s ↦ cauchyFromPK2_eq_inv_det_smul_kirchhoffFromPK2 (F s) (S₂ s)
  rw [hfun]
  have hJ : HasDerivAt (fun s ↦ (F s).det)
      ((F t).det * (strainRate (velocityGrad (F t) F'₀)).trace) t :=
    hasDerivAt_det_eq_det_mul_trace_strainRate_of_hasDerivAt hF hdet
  have hJinv : HasDerivAt (fun s ↦ (F s).det⁻¹)
      (-((F t).det⁻¹ * (strainRate (velocityGrad (F t) F'₀)).trace)) t := by
    refine (hJ.inv hdet).congr_deriv ?_; field_simp [hdet]
  refine hasDerivAt_mat_congr_deriv
    (hasDerivAt_mat_smul hJinv (hasDerivAt_kirchhoffFromPK2 hF hS₂ hdet)) ?_
  rw [kirchhoffFromPK2_def, smul_sub, smul_add, smul_add, neg_smul, smul_smul,
    mul_comm ((F t).det⁻¹)]
  abel

/-- **Cauchy stress Zaremba–Jaumann transport formula** (`\eqref{eqfirsteq01}`, line 684):
`D^{ZJ}/Dt[σ] = (det F)⁻¹ • (F S₂' Fᵀ + D (F S₂ Fᵀ) + (F S₂ Fᵀ) D - tr(D) (F S₂ Fᵀ))`. -/
theorem zarembaJaumannRate_cauchyFromPK2
    {F S₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F'₀ S₂'₀ : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hS₂ : HasDerivAt S₂ S₂'₀ t) (hdet : (F t).det ≠ 0) :
    zarembaJaumannRate (cauchyFromPK2 (F t) (S₂ t))
        (deriv (fun s ↦ cauchyFromPK2 (F s) (S₂ s)) t)
        (vorticity (velocityGrad (F t) F'₀)) =
      (F t).det⁻¹ • (F t * S₂'₀ * (F t)ᵀ +
        strainRate (velocityGrad (F t) F'₀) * (F t * S₂ t * (F t)ᵀ) +
        (F t * S₂ t * (F t)ᵀ) * strainRate (velocityGrad (F t) F'₀) -
        (strainRate (velocityGrad (F t) F'₀)).trace • (F t * S₂ t * (F t)ᵀ)) := by
  rw [hasDerivAt_mat_deriv (hasDerivAt_cauchyFromPK2 hF hS₂ hdet), zarembaJaumannRate_def,
    cauchyFromPK2_def]
  set L := velocityGrad (F t) F'₀; set D := strainRate L; set W := vorticity L
  have hL : L = D + W := (strainRate_add_vorticity L).symm
  have hLT : Lᵀ = D - W := (strainRate_sub_vorticity L).symm
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_sub, hLT, hL,
    Matrix.add_mul, Matrix.mul_sub]
  congr 1; abel

/-- **Cauchy-stress corotational power identity** (`\eqref{eqleblond01}`, lines 706–740):
`det F * ⟪zarembaJaumannRate σ σ' W, D⟫_ℝ = quadraticCauchyRate C S₂ S₂' E'`. -/
theorem det_mul_inner_zarembaJaumannRate_cauchyFromPK2_eq
    {F S₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F'₀ S₂'₀ : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : HasDerivAt F F'₀ t) (hS₂ : HasDerivAt S₂ S₂'₀ t) (hdet : (F t).det ≠ 0) :
    (F t).det * ⟪zarembaJaumannRate (cauchyFromPK2 (F t) (S₂ t))
        (deriv (fun s ↦ cauchyFromPK2 (F s) (S₂ s)) t)
        (vorticity (velocityGrad (F t) F'₀)),
      strainRate (velocityGrad (F t) F'₀)⟫_ℝ =
      quadraticCauchyRate (Matrix.rightCauchyGreen (F t)) (S₂ t) S₂'₀
        ((1 / 2 : ℝ) • (F'₀ᵀ * F t + (F t)ᵀ * F'₀)) := by
  rw [zarembaJaumannRate_cauchyFromPK2 hF hS₂ hdet, frobenius_inner_smul_left,
    RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul,
    inner_sub_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    inner_kirchhoff_symm_mul_strainRate_eq hdet,
    inner_kirchhoff_pushforward_strainRate hdet,
    trace_strainRate_eq_inner_inv_rightCauchyGreen hdet,
    quadraticCauchyRate_eq_quadraticKirchhoffRate_sub]

/-- Discrepancy witness for `\eqref{eqappendix01}`: for `F t = 2 • 1` (`det F = 8 ≠ 1`) and
`S₂ = 1`, `F'₀ = 2 • 1`, `S₂'₀ = 0`, the extra `det F` factor on the left-hand side of
`\eqref{eqappendix01}` yields `8 * ⟪D^{ZJ}/Dt[τ], D⟫_ℝ = 192 ≠ 24 = Q_{τ,hyp}(E')`. -/
theorem exists_det_mul_inner_zarembaJaumannRate_kirchhoffFromPK2_ne :
    ∃ (F S₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (F'₀ S₂'₀ : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ),
      (F t).det ≠ 0 ∧ HasDerivAt F F'₀ t ∧ HasDerivAt S₂ S₂'₀ t ∧
      (F t).det * ⟪zarembaJaumannRate (kirchhoffFromPK2 (F t) (S₂ t))
          (deriv (fun s ↦ kirchhoffFromPK2 (F s) (S₂ s)) t)
          (vorticity (velocityGrad (F t) F'₀)),
        strainRate (velocityGrad (F t) F'₀)⟫_ℝ ≠
        quadraticKirchhoffRate (Matrix.rightCauchyGreen (F t)) (S₂ t) S₂'₀
          ((1 / 2 : ℝ) • (F'₀ᵀ * F t + (F t)ᵀ * F'₀)) := by
  let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (2 + 2 * s) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let S₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let F'₀ : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hFderiv : HasDerivAt F F'₀ 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 + 2 * s) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 2
    simpa only [F, F'₀] using hasDerivAt_mat_smul_const hlin (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hF0 : (F 0).det ≠ 0 := by simp [F, Fintype.card_fin]
  refine ⟨F, S₂, F'₀, 0, 0, hF0, hFderiv, hasDerivAt_const 0 _, ?_⟩
  rw [inner_zarembaJaumannRate_kirchhoffFromPK2_eq hFderiv (hasDerivAt_const 0 _) hF0]
  have hq : quadraticKirchhoffRate (Matrix.rightCauchyGreen (F 0)) (S₂ 0) 0
      ((1 / 2 : ℝ) • (F'₀ᵀ * F 0 + (F 0)ᵀ * F'₀)) = 24 := by
    have hC : Matrix.rightCauchyGreen (F 0) = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [F, Matrix.rightCauchyGreen_apply, Fin.sum_univ_three] <;> norm_num
    have hCinv : (Matrix.rightCauchyGreen (F 0))⁻¹ =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [hC]; refine Matrix.inv_eq_left_inv (A := (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (B := (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hE' : (1 / 2 : ℝ) • (F'₀ᵀ * F 0 + (F 0)ᵀ * F'₀) =
        (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F, F'₀] <;> norm_num
    rw [quadraticKirchhoffRate_def, hCinv, hE']; simp [S₂, trace]; norm_num
  have hdet0 : (F 0).det = 8 := by simp [F, Fintype.card_fin]; norm_num
  rw [hq, hdet0]; norm_num

end StressTransport

/-! ### 5. Tangent Motion Witness (`Fin 3`) -/

section TangentMotion

/-- Given any invertible 3D deformation gradient `F₀` with `0 < F₀.det` and any symmetric rate
tensor `D₀`, the linear curve `F(t) = (1 + t • D₀) * F₀` passes through `F₀` at `t = 0` with
velocity `D₀ * F₀`, spatial strain rate `D₀`, zero vorticity, and left Cauchy–Green derivative
`D₀ * leftCauchyGreen F₀ + leftCauchyGreen F₀ * D₀`. -/
theorem exists_curve_with_strainRate_fin3
    {F₀ D₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : 0 < F₀.det) (hD₀ : D₀.IsSymm) :
    ∃ F : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      F 0 = F₀ ∧ HasDerivAt F (D₀ * F₀) 0 ∧
      strainRate (velocityGrad (F 0) (D₀ * F₀)) = D₀ ∧
      vorticity (velocityGrad (F 0) (D₀ * F₀)) = 0 ∧
      HasDerivAt (fun t ↦ leftCauchyGreen (F t))
        (D₀ * leftCauchyGreen F₀ + leftCauchyGreen F₀ * D₀) 0 := by
  let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ (1 + t • D₀) * F₀
  have hF_zero : F 0 = F₀ := by simp [F]
  have hF_deriv : HasDerivAt F (D₀ * F₀) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • D₀) D₀ 0 := by
      simpa only [one_smul, id_eq] using hasDerivAt_mat_smul_const (hasDerivAt_id' (0 : ℝ)) D₀
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t • D₀) D₀ 0 :=
      hasDerivAt_mat_const_add (1 : Matrix (Fin 3) (Fin 3) ℝ) h0
    simpa only [F] using hasDerivAt_mat_congr_deriv
      (hasDerivAt_mat_mul h1 (hasDerivAt_mat_const (0 : ℝ) F₀)) (by rw [Matrix.mul_zero, add_zero])
  have hL : velocityGrad (F 0) (D₀ * F₀) = D₀ := by
    rw [hF_zero, velocityGrad_def, Matrix.mul_assoc, mul_inv_self_of_det_ne_zero hF₀.ne',
      Matrix.mul_one]
  have hD : strainRate (velocityGrad (F 0) (D₀ * F₀)) = D₀ := by
    rw [hL, strainRate_def, Matrix.infinitesimalStrain_eq_self_of_isSymm hD₀]
  have hW : vorticity (velocityGrad (F 0) (D₀ * F₀)) = 0 := by
    rw [hL, vorticity_def, Matrix.infinitesimalRotation_eq_zero_of_isSymm hD₀]
  have hB : HasDerivAt (fun t ↦ leftCauchyGreen (F t))
      (D₀ * leftCauchyGreen F₀ + leftCauchyGreen F₀ * D₀) 0 := by
    have hB0 := hasDerivAt_leftCauchyGreen hF_deriv (by rw [hF_zero]; exact hF₀.ne')
    rw [hD, hW, hF_zero] at hB0
    simpa only [Matrix.zero_mul, Matrix.mul_zero, sub_self, add_zero] using hB0
  exact ⟨F, hF_zero, hF_deriv, hD, hW, hB⟩

end TangentMotion

end Papers.arxiv_2409_01811
