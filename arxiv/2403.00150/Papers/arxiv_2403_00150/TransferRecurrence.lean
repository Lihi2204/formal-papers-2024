module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Concepción Torres-Guzmán, Alfredo
   Díaz-de-Anda, Jesús Arriaga, "Exact closed forms for the transmittance of electromagnetic
   waves in one-dimensional anisotropic periodic media", arXiv:2403.00150 (v1),
   https://arxiv.org/abs/2403.00150v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.SymmetricTetranacci
public import PaperLib.LinearAlgebra.Matrix.QuarticPowerReduction
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2403_00150.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Transfer-Matrix ODE Solution, Method A/B Recurrences, and Dispersion Regimes

This module formalizes the constant-layer matrix-exponential differential equation solution, the
binary unit-cell concatenation, the Cayley-Hamilton tetranacci recurrence (Method A), the
symmetric dispersion relation and its real/complex phase regimes, and the Leumer closed-form
expressions (Method B) together with their exact equivalence to Method A and `T_c ^ N`.

## Main declarations

* `Papers.arxiv_2403_00150.hasDerivAt_layerTransfer_mulVec`,
  `Papers.arxiv_2403_00150.hasDerivAt_layerTransfer_ofReal_mulVec`: complex and real
  derivatives of the matrix-exponential transfer solution `z ↦ layerTransfer ω Δ z *ᵥ ψ₀`.
* `Papers.arxiv_2403_00150.eq_layerTransfer_mulVec_of_hasDerivAt_real`,
  `Papers.arxiv_2403_00150.eq_layerTransfer_mulVec_of_hasDerivAt_complex`,
  `Papers.arxiv_2403_00150.eq_layerTransfer_mulVec_of_hasDerivAt_Icc`: uniqueness of the
  first-order matrix ODE solution on `ℝ`, `ℂ`, and compact intervals `[a, b]`.
* `Papers.arxiv_2403_00150.unitCellTransfer_mulVec`,
  `Papers.arxiv_2403_00150.unitCell_solution_of_hasDerivAt`,
  `Papers.arxiv_2403_00150.nCell_solution_eq_pow`,
  `Papers.arxiv_2403_00150.nCell_ode_solution_eq_pow`: binary unit-cell transfer
  concatenation and `N`-cell propagation.
* `Papers.arxiv_2403_00150.methodACoeffs`, `Papers.arxiv_2403_00150.unitCell_cayleyHamilton`,
  `Papers.arxiv_2403_00150.unitCell_pow_methodA`,
  `Papers.arxiv_2403_00150.methodA_coupled_recurrence`,
  `Papers.arxiv_2403_00150.methodA_alpha_recurrence`: Cayley-Hamilton reduction and the
  Method A tetranacci recurrence for `T_c ^ N`.
* `Papers.arxiv_2403_00150.symmCharPoly`, `Papers.arxiv_2403_00150.dispersionS1`,
  `Papers.arxiv_2403_00150.dispersionS2`,
  `Papers.arxiv_2403_00150.dispersionS1_add_dispersionS2`,
  `Papers.arxiv_2403_00150.dispersionS1_mul_dispersionS2`,
  `Papers.arxiv_2403_00150.symmCharPoly_eq_mul`,
  `Papers.arxiv_2403_00150.isRoot_charpoly_exp_I_mul`,
  `Papers.arxiv_2403_00150.isRoot_charpoly_exp_neg_I_mul`: symmetric characteristic polynomial,
  quadratic trace splitting `s₁, s₂`, Vieta identities, and eigenvalues `exp (± i φ_ν)`.
* `Papers.arxiv_2403_00150.exists_real_cos_eq_half_of_abs_le_two`,
  `Papers.arxiv_2403_00150.exists_pureImag_cos_eq_half_iff`,
  `Papers.arxiv_2403_00150.not_exists_pureImag_cos_eq_half_of_lt_neg_two`,
  `Papers.arxiv_2403_00150.exists_pi_add_pureImag_cos_eq_half_of_le_neg_two`,
  `Papers.arxiv_2403_00150.erratum_line555_pureImaginary_counterexample`,
  `Papers.arxiv_2403_00150.dispersionS2_eq_star_dispersionS1_of_lt`,
  `Papers.arxiv_2403_00150.cos_star_eq_dispersionS2_half`: real and complex dispersion
  regimes, sharp repair for `s < -2`, and complex-conjugate pairing `s₂ = s₁*`, `φ₂ = φ₁*`.
* `Papers.arxiv_2403_00150.symmAlphaExt`,
  `Papers.arxiv_2403_00150.symmAlphaExt_eq_tetranacciAlpha`,
  `Papers.arxiv_2403_00150.existsUnique_symmAlphaExt_binet`,
  `Papers.arxiv_2403_00150.exists_symmAlphaExt_binet`,
  `Papers.arxiv_2403_00150.methodBXiDistinct`, `Papers.arxiv_2403_00150.methodBXiDeg`,
  `Papers.arxiv_2403_00150.methodBXiParabolic`,
  `Papers.arxiv_2403_00150.symmTransferFromSeq`,
  `Papers.arxiv_2403_00150.unitCell_pow_methodB_distinct`,
  `Papers.arxiv_2403_00150.unitCell_pow_methodB_deg_nonparabolic`,
  `Papers.arxiv_2403_00150.unitCell_pow_methodB_parabolic`: index-shifted symmetric
  tetranacci extension `α(n + 5) = ξ(n)`, Binet eigenmode expansion, Method B closed forms in
  all three spectral regimes, and equivalence with `T_c ^ N` and Method A for all `N ≥ 5`.

## Source correspondence

* Section 2, Eqs. (4)-(6): `hasDerivAt_layerTransfer_mulVec`,
  `hasDerivAt_layerTransfer_ofReal_mulVec`, `eq_layerTransfer_mulVec_of_hasDerivAt_real`,
  `eq_layerTransfer_mulVec_of_hasDerivAt_complex`,
  `eq_layerTransfer_mulVec_of_hasDerivAt_Icc`.
* Section 3, Eqs. (7)-(9): `unitCellTransfer_mulVec`,
  `unitCell_solution_of_hasDerivAt`, `nCell_solution_eq_pow`, `nCell_ode_solution_eq_pow`.
* Section 3, Eqs. (10)-(20) (, -, ,
  -, ): `methodACoeffs`,
  `unitCell_cayleyHamilton`, `unitCell_pow_methodA`, `methodA_coupled_recurrence`,
  `methodA_alpha_recurrence`.
* Section 5, Eqs. (30)-(35): `symmCharPoly`,
  `dispersionS1`, `dispersionS2`, `dispersionS1_add_dispersionS2`,
  `dispersionS1_mul_dispersionS2`, `symmCharPoly_eq_mul`, `isRoot_charpoly_exp_I_mul`,
  `isRoot_charpoly_exp_neg_I_mul`, `existsUnique_symmAlphaExt_binet`,
  `exists_symmAlphaExt_binet`, and the Section 5 real/complex regime theorems.
* Section 6, Eqs. (36)-(37) and Eqs. (49)-(50): `symmAlphaExt`,
  `symmAlphaExt_eq_tetranacciAlpha`, `methodBXiDistinct`, `methodBXiDeg`, `methodBXiParabolic`,
  `symmTransferFromSeq`, `unitCell_pow_methodB_distinct`,
  `unitCell_pow_methodB_deg_nonparabolic`, `unitCell_pow_methodB_parabolic`.

## Formalization Notes

* Section 5 (`arXiv:2403.00150v1`, line 555): the source prose asserts that in the regime of
  real `s_ν`, `|s_ν| > 2` implies `φ_ν` is pure imaginary. That holds when `s_ν > 2`, but fails
  when `s_ν < -2`, since `cos(i y) = cosh(y) ≥ 1` for every real `y` whereas `s_ν / 2 < -1`.
  Theorem `exists_pureImag_cos_eq_half_iff` characterizes pure imaginary solutions by `2 ≤ s`,
  `erratum_line555_pureImaginary_counterexample` exhibits an explicit unimodular symmetric
  `4 × 4` matrix with `s₁ = -3 < -2` and `s₂ = -4 < -2` admitting no pure imaginary `φ`, and
  `exists_pi_add_pureImag_cos_eq_half_of_le_neg_two` proves the sharp repair
  `φ = π + i y` with `y = arcosh(-s / 2)`.
-/

public section

namespace Papers.arxiv_2403_00150

open Matrix Polynomial

/-! ### 1. Constant-Layer Matrix Exponential ODE Solution and Unit-Cell Concatenation -/

section LayerODE

section MatrixNormOp

open scoped Matrix.Norms.Operator

private noncomputable def entryCLM (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm M i j)

private noncomputable def mulVecCLM (ψ₀ : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ →L[ℂ] (Fin 4 → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ ψ₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N ψ₀
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M ψ₀ }
    ‖ψ₀‖
    (fun M ↦ by
      change ‖M *ᵥ ψ₀‖ ≤ ‖ψ₀‖ * ‖M‖
      rw [mul_comm]
      exact Matrix.linfty_opNorm_mulVec M ψ₀)

private lemma hasDerivAt_exp_smul_mulVec (A : Matrix (Fin 4) (Fin 4) ℂ) (ψ₀ : Fin 4 → ℂ)
    (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ NormedSpace.exp (w • A) *ᵥ ψ₀)
      ((A * NormedSpace.exp (z • A)) *ᵥ ψ₀) z :=
  (mulVecCLM ψ₀).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const' A z)

private lemma hasDerivAt_exp_smul_right_entry (A : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4)
    (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (NormedSpace.exp (w • A)) i j)
      ((NormedSpace.exp (z • A) * A) i j) z :=
  (entryCLM i j).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const A z)

private lemma continuous_exp_smul_neg_sub_entry (A : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4)
    (a : ℝ) :
    Continuous fun t : ℝ ↦ (NormedSpace.exp ((-((t - a : ℝ) : ℂ)) • A)) i j := by
  refine (entryCLM i j).continuous.comp (NormedSpace.exp_continuous.comp ?_)
  exact ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg).smul
    continuous_const

end MatrixNormOp

private lemma layerTransfer_eq_exp_smul (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ) (w : ℂ) :
    layerTransfer ω Δ w = NormedSpace.exp (w • ((Complex.I * ω) • Δ)) := by
  rw [layerTransfer_def, smul_smul, mul_comm w (Complex.I * ω)]

/-- Differentiability of `w ↦ layerTransfer ω Δ w *ᵥ ψ₀` on `ℂ`. -/
theorem hasDerivAt_layerTransfer_mulVec (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ₀ : Fin 4 → ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ layerTransfer ω Δ w *ᵥ ψ₀)
      ((Complex.I * ω) • (Δ *ᵥ (layerTransfer ω Δ z *ᵥ ψ₀))) z := by
  have h := hasDerivAt_exp_smul_mulVec ((Complex.I * ω) • Δ) ψ₀ z
  have hd :
      (((Complex.I * ω) • Δ) * NormedSpace.exp (z • ((Complex.I * ω) • Δ))) *ᵥ ψ₀ =
        (Complex.I * ω) • (Δ *ᵥ (layerTransfer ω Δ z *ᵥ ψ₀)) := by
    rw [Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← layerTransfer_eq_exp_smul]
  rw [hd] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [layerTransfer_eq_exp_smul]

/-- Differentiability of `t ↦ layerTransfer ω Δ (t : ℂ) *ᵥ ψ₀` on `ℝ`. -/
theorem hasDerivAt_layerTransfer_ofReal_mulVec (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ₀ : Fin 4 → ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ layerTransfer ω Δ (t : ℂ) *ᵥ ψ₀)
      ((Complex.I * ω) • (Δ *ᵥ (layerTransfer ω Δ (z : ℂ) *ᵥ ψ₀))) z := by
  rw [hasDerivAt_pi]
  intro i
  exact HasDerivAt.comp_ofReal
    ((hasDerivAt_pi.mp (hasDerivAt_layerTransfer_mulVec ω Δ ψ₀ (z : ℂ))) i)

private lemma hasDerivAt_layerTransfer_neg_sub_entry (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin 4) (z₀ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ layerTransfer ω Δ (-(w - z₀)) i j)
      ((layerTransfer ω Δ (-(z - z₀)) * (-(Complex.I * ω) • Δ)) i j) z := by
  have hcomp :=
    (hasDerivAt_exp_smul_right_entry ((Complex.I * ω) • Δ) i j (-(z - z₀))).comp z
      ((hasDerivAt_id z).sub_const z₀).neg
  have hd :
      (NormedSpace.exp (-(z - z₀) • ((Complex.I * ω) • Δ)) * ((Complex.I * ω) • Δ)) i j *
          (-1 : ℂ) =
        (layerTransfer ω Δ (-(z - z₀)) * (-(Complex.I * ω) • Δ)) i j := by
    rw [← layerTransfer_eq_exp_smul, neg_smul, Matrix.mul_neg, mul_neg_one, Matrix.neg_apply]
  rw [hd] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [layerTransfer_eq_exp_smul]

private lemma cancel_layerTransfer_deriv_sum (ω : ℂ) (Δ M : Matrix (Fin 4) (Fin 4) ℂ)
    (v : Fin 4 → ℂ) (i : Fin 4) :
    ∑ j : Fin 4,
        ((M * (-(Complex.I * ω) • Δ)) i j * v j + M i j * ((Complex.I * ω) • (Δ *ᵥ v)) j) =
      0 := by
  rw [Finset.sum_add_distrib]
  have h1 :
      ∑ j : Fin 4, (M * (-(Complex.I * ω) • Δ)) i j * v j =
        -(Complex.I * ω) * ((M *ᵥ (Δ *ᵥ v)) i) := by
    have hm :
        ((M * (-(Complex.I * ω) • Δ)) *ᵥ v) i = -(Complex.I * ω) * ((M *ᵥ (Δ *ᵥ v)) i) := by
      rw [Matrix.mul_smul, neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      simp [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    simpa [Matrix.mulVec, dotProduct] using hm
  have h2 :
      ∑ j : Fin 4, M i j * ((Complex.I * ω) • (Δ *ᵥ v)) j =
        (Complex.I * ω) * ((M *ᵥ (Δ *ᵥ v)) i) := by
    have hm : (M *ᵥ ((Complex.I * ω) • (Δ *ᵥ v))) i = (Complex.I * ω) * ((M *ᵥ (Δ *ᵥ v)) i) := by
      rw [Matrix.mulVec_smul]
      simp [Pi.smul_apply, smul_eq_mul]
    simpa [Matrix.mulVec, dotProduct] using hm
  rw [h1, h2]
  ring

private lemma hasDerivAt_invLayer_mulVec_complex (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    {ψ : ℂ → Fin 4 → ℂ} {z z₀ : ℂ}
    (hψ : HasDerivAt ψ ((Complex.I * ω) • (Δ *ᵥ ψ z)) z) :
    HasDerivAt (fun w : ℂ ↦ layerTransfer ω Δ (-(w - z₀)) *ᵥ ψ w) 0 z := by
  rw [hasDerivAt_pi] at hψ ⊢
  intro i
  have hsum := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_layerTransfer_neg_sub_entry ω Δ i j z₀ z).mul (hψ j)
  rw [cancel_layerTransfer_deriv_sum ω Δ _ (ψ z) i] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [Matrix.mulVec, dotProduct]

private lemma hasDerivAt_invLayer_mulVec_real (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    {ψ : ℝ → Fin 4 → ℂ} {z z₀ : ℝ}
    (hψ : HasDerivAt ψ ((Complex.I * ω) • (Δ *ᵥ ψ z)) z) :
    HasDerivAt (fun t : ℝ ↦ layerTransfer ω Δ (-((t - z₀ : ℝ) : ℂ)) *ᵥ ψ t) 0 z := by
  rw [hasDerivAt_pi] at hψ ⊢
  intro i
  have hM : ∀ j : Fin 4,
      HasDerivAt (fun t : ℝ ↦ layerTransfer ω Δ (-((t - z₀ : ℝ) : ℂ)) i j)
        ((layerTransfer ω Δ (-((z - z₀ : ℝ) : ℂ)) * (-(Complex.I * ω) • Δ)) i j) z := by
    intro j
    simpa only [Complex.ofReal_sub] using
      (hasDerivAt_layerTransfer_neg_sub_entry ω Δ i j (z₀ : ℂ) (z : ℂ)).comp_ofReal
  have hsum := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hM j).mul (hψ j)
  rw [cancel_layerTransfer_deriv_sum ω Δ _ (ψ z) i] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [Matrix.mulVec, dotProduct]

/-- Uniqueness of the constant-layer transfer ODE solution along `ℝ`. -/
theorem eq_layerTransfer_mulVec_of_hasDerivAt_real (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    {ψ : ℝ → Fin 4 → ℂ} (hψ : ∀ z : ℝ, HasDerivAt ψ ((Complex.I * ω) • (Δ *ᵥ ψ z)) z)
    (z z₀ : ℝ) :
    ψ z = layerTransfer ω Δ ((z - z₀ : ℝ) : ℂ) *ᵥ ψ z₀ := by
  let g : ℝ → Fin 4 → ℂ := fun t ↦ layerTransfer ω Δ (-((t - z₀ : ℝ) : ℂ)) *ᵥ ψ t
  have hg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ hasDerivAt_invLayer_mulVec_real ω Δ (hψ t)
  have hconst :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) z z₀
  dsimp only [g] at hconst
  rw [sub_self, Complex.ofReal_zero, neg_zero, layerTransfer_zero, Matrix.one_mulVec] at hconst
  calc
    ψ z = (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ψ z := (Matrix.one_mulVec (ψ z)).symm
    _ = (layerTransfer ω Δ ((z - z₀ : ℝ) : ℂ) *
          layerTransfer ω Δ (-((z - z₀ : ℝ) : ℂ))) *ᵥ ψ z := by
      rw [← layerTransfer_add, add_neg_cancel, layerTransfer_zero]
    _ = layerTransfer ω Δ ((z - z₀ : ℝ) : ℂ) *ᵥ
          (layerTransfer ω Δ (-((z - z₀ : ℝ) : ℂ)) *ᵥ ψ z) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = layerTransfer ω Δ ((z - z₀ : ℝ) : ℂ) *ᵥ ψ z₀ := by rw [hconst]

/-- Uniqueness of the constant-layer transfer ODE solution on `ℂ`. -/
theorem eq_layerTransfer_mulVec_of_hasDerivAt_complex (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    {ψ : ℂ → Fin 4 → ℂ} (hψ : ∀ z : ℂ, HasDerivAt ψ ((Complex.I * ω) • (Δ *ᵥ ψ z)) z)
    (z z₀ : ℂ) :
    ψ z = layerTransfer ω Δ (z - z₀) *ᵥ ψ z₀ := by
  let g : ℂ → Fin 4 → ℂ := fun w ↦ layerTransfer ω Δ (-(w - z₀)) *ᵥ ψ w
  have hg : ∀ w : ℂ, HasDerivAt g 0 w := fun w ↦ hasDerivAt_invLayer_mulVec_complex ω Δ (hψ w)
  have hconst :=
    is_const_of_deriv_eq_zero (fun w ↦ (hg w).differentiableAt) (fun w ↦ (hg w).deriv) z z₀
  dsimp only [g] at hconst
  rw [sub_self, neg_zero, layerTransfer_zero, Matrix.one_mulVec] at hconst
  calc
    ψ z = (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ψ z := (Matrix.one_mulVec (ψ z)).symm
    _ = (layerTransfer ω Δ (z - z₀) * layerTransfer ω Δ (-(z - z₀))) *ᵥ ψ z := by
      rw [← layerTransfer_add, add_neg_cancel, layerTransfer_zero]
    _ = layerTransfer ω Δ (z - z₀) *ᵥ (layerTransfer ω Δ (-(z - z₀)) *ᵥ ψ z) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = layerTransfer ω Δ (z - z₀) *ᵥ ψ z₀ := by rw [hconst]

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_Ioo {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  have hre_c : ContinuousOn (fun t ↦ (f t).re) (Set.Icc a b) :=
    Complex.continuous_re.comp_continuousOn hc
  have him_c : ContinuousOn (fun t ↦ (f t).im) (Set.Icc a b) :=
    Complex.continuous_im.comp_continuousOn hc
  have hre_d : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t ↦ (f t).re) 0 t := fun t ht ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have him_d : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t ↦ (f t).im) 0 t := fun t ht ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  obtain ⟨_, _, hc₁⟩ := exists_hasDerivAt_eq_slope _ (fun _ ↦ 0) hab hre_c hre_d
  obtain ⟨_, _, hc₂⟩ := exists_hasDerivAt_eq_slope _ (fun _ ↦ 0) hab him_c him_d
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  exact Complex.ext
    (sub_eq_zero.mp ((div_eq_zero_iff.mp hc₁.symm).resolve_right hne))
    (sub_eq_zero.mp ((div_eq_zero_iff.mp hc₂.symm).resolve_right hne))

/-- Interval uniqueness of the constant-layer transfer ODE on `[a, b]` assuming continuity on
`[a, b]` and differentiability on `(a, b)`. -/
theorem eq_layerTransfer_mulVec_of_hasDerivAt_Icc (ω : ℂ) (Δ : Matrix (Fin 4) (Fin 4) ℂ)
    {ψ : ℝ → Fin 4 → ℂ} {a b : ℝ} (hcont : ContinuousOn ψ (Set.Icc a b))
    (hψ : ∀ z ∈ Set.Ioo a b, HasDerivAt ψ ((Complex.I * ω) • (Δ *ᵥ ψ z)) z)
    {z : ℝ} (hz : z ∈ Set.Icc a b) :
    ψ z = layerTransfer ω Δ ((z - a : ℝ) : ℂ) *ᵥ ψ a := by
  rcases eq_or_lt_of_le hz.1 with rfl | haz
  · simp
  let g : ℝ → Fin 4 → ℂ := fun t ↦ layerTransfer ω Δ (-((t - a : ℝ) : ℂ)) *ᵥ ψ t
  have hconst : g z = g a := by
    ext i
    have hci : ContinuousOn (fun t ↦ g t i) (Set.Icc a z) := by
      have hcψ := hcont.mono (Set.Icc_subset_Icc_right hz.2)
      change ContinuousOn (fun t ↦ ∑ j : Fin 4,
        layerTransfer ω Δ (-((t - a : ℝ) : ℂ)) i j * ψ t j) (Set.Icc a z)
      refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
      have hM : Continuous fun t : ℝ ↦ layerTransfer ω Δ (-((t - a : ℝ) : ℂ)) i j := by
        simpa only [layerTransfer_eq_exp_smul] using
          continuous_exp_smul_neg_sub_entry ((Complex.I * ω) • Δ) i j a
      exact hM.continuousOn.mul ((continuous_apply j).comp_continuousOn hcψ)
    have hdi : ∀ t ∈ Set.Ioo a z, HasDerivAt (fun t ↦ g t i) 0 t := fun t ht ↦
      (hasDerivAt_pi.mp (hasDerivAt_invLayer_mulVec_real ω Δ
        (hψ t ⟨ht.1, ht.2.trans_le hz.2⟩))) i
    exact eq_of_continuousOn_Icc_of_hasDerivAt_Ioo haz hci hdi
  dsimp only [g] at hconst
  rw [sub_self, Complex.ofReal_zero, neg_zero, layerTransfer_zero, Matrix.one_mulVec] at hconst
  calc
    ψ z = (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ ψ z := (Matrix.one_mulVec (ψ z)).symm
    _ = (layerTransfer ω Δ ((z - a : ℝ) : ℂ) *
          layerTransfer ω Δ (-((z - a : ℝ) : ℂ))) *ᵥ ψ z := by
      rw [← layerTransfer_add, add_neg_cancel, layerTransfer_zero]
    _ = layerTransfer ω Δ ((z - a : ℝ) : ℂ) *ᵥ
          (layerTransfer ω Δ (-((z - a : ℝ) : ℂ)) *ᵥ ψ z) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = layerTransfer ω Δ ((z - a : ℝ) : ℂ) *ᵥ ψ a := by rw [hconst]

/-- Applying two consecutive layer transfer matrices agrees with `unitCellTransfer`. -/
theorem unitCellTransfer_mulVec (ω : ℂ) (Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ₁ ℓ₂ : ℂ)
    (ψ₀ : Fin 4 → ℂ) :
    layerTransfer ω Δ₂ ℓ₂ *ᵥ (layerTransfer ω Δ₁ ℓ₁ *ᵥ ψ₀) =
      unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂ *ᵥ ψ₀ := by
  rw [unitCellTransfer_def, Matrix.mulVec_mulVec]

/-- Concatenation across a binary unit cell `[z₀, z₁]` and `[z₁, z₂]` with interface continuity
yields `ψ z₂ = unitCellTransfer ω Δ₁ Δ₂ (z₁ - z₀) (z₂ - z₁) *ᵥ ψ z₀`. -/
theorem unitCell_solution_of_hasDerivAt (ω : ℂ) (Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ)
    {ψ : ℝ → Fin 4 → ℂ} {z₀ z₁ z₂ : ℝ} (h01 : z₀ ≤ z₁) (h12 : z₁ ≤ z₂)
    (hc1 : ContinuousOn ψ (Set.Icc z₀ z₁)) (hc2 : ContinuousOn ψ (Set.Icc z₁ z₂))
    (hψ1 : ∀ z ∈ Set.Ioo z₀ z₁, HasDerivAt ψ ((Complex.I * ω) • (Δ₁ *ᵥ ψ z)) z)
    (hψ2 : ∀ z ∈ Set.Ioo z₁ z₂, HasDerivAt ψ ((Complex.I * ω) • (Δ₂ *ᵥ ψ z)) z) :
    ψ z₂ = unitCellTransfer ω Δ₁ Δ₂ ((z₁ - z₀ : ℝ) : ℂ) ((z₂ - z₁ : ℝ) : ℂ) *ᵥ ψ z₀ := by
  have hz1 : ψ z₁ = layerTransfer ω Δ₁ ((z₁ - z₀ : ℝ) : ℂ) *ᵥ ψ z₀ :=
    eq_layerTransfer_mulVec_of_hasDerivAt_Icc ω Δ₁ hc1 hψ1 ⟨h01, le_rfl⟩
  have hz2 : ψ z₂ = layerTransfer ω Δ₂ ((z₂ - z₁ : ℝ) : ℂ) *ᵥ ψ z₁ :=
    eq_layerTransfer_mulVec_of_hasDerivAt_Icc ω Δ₂ hc2 hψ2 ⟨h12, le_rfl⟩
  rw [hz2, hz1, unitCellTransfer_mulVec]

/-- Discrete `N`-cell propagation: iterating `unitCellTransfer` `N` times equals multiplying by
`(unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂) ^ N`. -/
theorem nCell_solution_eq_pow (ω : ℂ) (Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ) (ℓ₁ ℓ₂ : ℂ)
    {ψCell : ℕ → Fin 4 → ℂ} (N : ℕ)
    (hstep : ∀ k < N, ψCell (k + 1) = unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂ *ᵥ ψCell k) :
    ψCell N = (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂) ^ N *ᵥ ψCell 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hih := ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    rw [hstep N (Nat.lt_succ_self N), hih, pow_succ', Matrix.mulVec_mulVec]

/-- Continuous `N`-cell ODE propagation across `N` identical binary cells of layer thicknesses
`ℓ₁` and `ℓ₂`. -/
theorem nCell_ode_solution_eq_pow (ω : ℂ) (Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ)
    {ψ : ℝ → Fin 4 → ℂ} (z₀ : ℝ) {ℓ₁ ℓ₂ : ℝ} (h1 : 0 ≤ ℓ₁) (h2 : 0 ≤ ℓ₂) (N : ℕ)
    (hc1 : ∀ k < N,
      ContinuousOn ψ (Set.Icc (z₀ + k * (ℓ₁ + ℓ₂)) (z₀ + k * (ℓ₁ + ℓ₂) + ℓ₁)))
    (hc2 : ∀ k < N,
      ContinuousOn ψ (Set.Icc (z₀ + k * (ℓ₁ + ℓ₂) + ℓ₁) (z₀ + ((k + 1 : ℕ) : ℝ) * (ℓ₁ + ℓ₂))))
    (hψ1 : ∀ k < N, ∀ z ∈ Set.Ioo (z₀ + k * (ℓ₁ + ℓ₂)) (z₀ + k * (ℓ₁ + ℓ₂) + ℓ₁),
      HasDerivAt ψ ((Complex.I * ω) • (Δ₁ *ᵥ ψ z)) z)
    (hψ2 : ∀ k < N,
      ∀ z ∈ Set.Ioo (z₀ + k * (ℓ₁ + ℓ₂) + ℓ₁) (z₀ + ((k + 1 : ℕ) : ℝ) * (ℓ₁ + ℓ₂)),
      HasDerivAt ψ ((Complex.I * ω) • (Δ₂ *ᵥ ψ z)) z) :
    ψ (z₀ + (N : ℝ) * (ℓ₁ + ℓ₂)) =
      (unitCellTransfer ω Δ₁ Δ₂ (ℓ₁ : ℂ) (ℓ₂ : ℂ)) ^ N *ᵥ ψ z₀ := by
  let ψCell : ℕ → Fin 4 → ℂ := fun k ↦ ψ (z₀ + (k : ℝ) * (ℓ₁ + ℓ₂))
  have hstep : ∀ k < N,
      ψCell (k + 1) = unitCellTransfer ω Δ₁ Δ₂ (ℓ₁ : ℂ) (ℓ₂ : ℂ) *ᵥ ψCell k := by
    intro k hk
    dsimp only [ψCell]
    have h01 : z₀ + (k : ℝ) * (ℓ₁ + ℓ₂) ≤ z₀ + (k : ℝ) * (ℓ₁ + ℓ₂) + ℓ₁ := by linarith
    have h12 :
        z₀ + (k : ℝ) * (ℓ₁ + ℓ₂) + ℓ₁ ≤ z₀ + ((k + 1 : ℕ) : ℝ) * (ℓ₁ + ℓ₂) := by
      push_cast
      linarith
    have hcell :=
      unitCell_solution_of_hasDerivAt ω Δ₁ Δ₂ h01 h12 (hc1 k hk) (hc2 k hk)
        (hψ1 k hk) (hψ2 k hk)
    have hd1 : z₀ + (k : ℝ) * (ℓ₁ + ℓ₂) + ℓ₁ - (z₀ + (k : ℝ) * (ℓ₁ + ℓ₂)) = ℓ₁ := by ring
    have hd2 :
        z₀ + ((k + 1 : ℕ) : ℝ) * (ℓ₁ + ℓ₂) - (z₀ + (k : ℝ) * (ℓ₁ + ℓ₂) + ℓ₁) = ℓ₂ := by
      push_cast
      ring
    rw [hd1, hd2] at hcell
    simpa [Nat.cast_add, Nat.cast_one] using hcell
  have hpow := nCell_solution_eq_pow ω Δ₁ Δ₂ (ℓ₁ : ℂ) (ℓ₂ : ℂ) N hstep
  simpa [ψCell] using hpow

end LayerODE

/-! ### 2. Cayley-Hamilton Reduction and Method A Tetranacci Recurrence -/

section MethodA

/-- The four Method A power-reduction coefficients
`(α(N - 1), β(N - 2), γ(N - 3), δ(N - 4))` evaluated at the quartic Newton trace invariants
`(η, ζ, τ, δ₀)` of `T_c`. -/
noncomputable def methodACoeffs (T_c : Matrix (Fin 4) (Fin 4) ℂ) (N : ℕ) : ℂ × ℂ × ℂ × ℂ :=
  let η := Matrix.quarticEta T_c
  let ζ := Matrix.quarticZeta T_c
  let τ := Matrix.quarticTau T_c
  let δ₀ := Matrix.quarticDelta0 T_c
  (LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (N - 1),
   LinearRecurrence.tetranacciBeta η ζ τ δ₀ (N - 2),
   LinearRecurrence.tetranacciGamma η ζ τ δ₀ (N - 3),
   LinearRecurrence.tetranacciDelta η ζ τ δ₀ (N - 4))

/-- Definitional formula for `methodACoeffs`. -/
theorem methodACoeffs_def (T_c : Matrix (Fin 4) (Fin 4) ℂ) (N : ℕ) :
    methodACoeffs T_c N =
      (LinearRecurrence.tetranacciAlpha T_c.quarticEta T_c.quarticZeta
          T_c.quarticTau T_c.quarticDelta0 (N - 1),
       LinearRecurrence.tetranacciBeta T_c.quarticEta T_c.quarticZeta
          T_c.quarticTau T_c.quarticDelta0 (N - 2),
       LinearRecurrence.tetranacciGamma T_c.quarticEta T_c.quarticZeta
          T_c.quarticTau T_c.quarticDelta0 (N - 3),
       LinearRecurrence.tetranacciDelta T_c.quarticEta T_c.quarticZeta
          T_c.quarticTau T_c.quarticDelta0 (N - 4)) := by
  rfl

/-- Explicit trace formula for `T_c.quarticZeta` over `ℂ`. -/
theorem quarticZeta_eq_half_trace (T_c : Matrix (Fin 4) (Fin 4) ℂ) :
    T_c.quarticZeta = (1 / 2 : ℂ) * (T_c.trace ^ 2 - (T_c ^ 2).trace) := by
  rw [Matrix.quarticZeta_def, invOf_eq_inv, one_div]

/-- Explicit trace formula for `T_c.quarticTau` over `ℂ`. -/
theorem quarticTau_eq_sixth_trace (T_c : Matrix (Fin 4) (Fin 4) ℂ) :
    T_c.quarticTau =
      (1 / 6 : ℂ) * (T_c.trace ^ 3 - 3 * T_c.trace * (T_c ^ 2).trace + 2 * (T_c ^ 3).trace) := by
  rw [Matrix.quarticTau_def, invOf_eq_inv, invOf_eq_inv]
  ring

/-- Cayley-Hamilton identity for any complex `4 × 4` matrix `T_c` in Newton-trace form. -/
theorem unitCell_cayleyHamilton (T_c : Matrix (Fin 4) (Fin 4) ℂ) :
    T_c ^ 4 - T_c.quarticEta • T_c ^ 3 + T_c.quarticZeta • T_c ^ 2 -
        T_c.quarticTau • T_c + T_c.quarticDelta0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 :=
  Matrix.cayleyHamilton_fin_four T_c

/-- Method A power reduction for `T_c ^ N` (`N ≥ 4`) in terms of the coupled tetranacci
sequences `α, β, γ, δ`. -/
theorem unitCell_pow_methodA (T_c : Matrix (Fin 4) (Fin 4) ℂ) {N : ℕ} (hN : 4 ≤ N) :
    T_c ^ N =
      LinearRecurrence.tetranacciAlpha T_c.quarticEta T_c.quarticZeta
          T_c.quarticTau T_c.quarticDelta0 (N - 1) • T_c ^ 3 -
        LinearRecurrence.tetranacciBeta T_c.quarticEta T_c.quarticZeta
          T_c.quarticTau T_c.quarticDelta0 (N - 2) • T_c ^ 2 +
        LinearRecurrence.tetranacciGamma T_c.quarticEta T_c.quarticZeta
          T_c.quarticTau T_c.quarticDelta0 (N - 3) • T_c -
        LinearRecurrence.tetranacciDelta T_c.quarticEta T_c.quarticZeta
          T_c.quarticTau T_c.quarticDelta0 (N - 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  LinearRecurrence.matrix_pow_eq_tetranacci_linearComb T_c hN

/-- Method A power reduction expressed via `methodACoeffs`. -/
theorem unitCell_pow_methodACoeffs (T_c : Matrix (Fin 4) (Fin 4) ℂ) {N : ℕ} (hN : 4 ≤ N) :
    let c := methodACoeffs T_c N
    T_c ^ N =
      c.1 • T_c ^ 3 - c.2.1 • T_c ^ 2 + c.2.2.1 • T_c -
        c.2.2.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [methodACoeffs_def]
  exact unitCell_pow_methodA T_c hN

/-- Initial Method A coefficients at `N = 4`: `(α(3), β(2), γ(1), δ(0)) = (η, ζ, τ, δ₀)`. -/
@[simp]
theorem methodACoeffs_four (T_c : Matrix (Fin 4) (Fin 4) ℂ) :
    methodACoeffs T_c 4 =
      (T_c.quarticEta, T_c.quarticZeta, T_c.quarticTau, T_c.quarticDelta0) := by
  rw [methodACoeffs_def]
  simp

/-- At `N = 4`, Method A directly recovers the Cayley-Hamilton reduction of `T_c ^ 4`. -/
theorem unitCell_pow_four_methodA (T_c : Matrix (Fin 4) (Fin 4) ℂ) :
    T_c ^ 4 =
      T_c.quarticEta • T_c ^ 3 - T_c.quarticZeta • T_c ^ 2 +
        T_c.quarticTau • T_c - T_c.quarticDelta0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := unitCell_pow_methodACoeffs T_c (N := 4) (by norm_num)
  simpa only [methodACoeffs_four] using h

/-- Coupled four-sequence recurrence relations for `n ≥ 4`. -/
theorem methodA_coupled_recurrence (η ζ τ δ₀ : ℂ) {n : ℕ} (hn : 4 ≤ n) :
    LinearRecurrence.tetranacciAlpha η ζ τ δ₀ n =
        η * LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (n - 1) -
          LinearRecurrence.tetranacciBeta η ζ τ δ₀ (n - 2) ∧
      LinearRecurrence.tetranacciBeta η ζ τ δ₀ (n - 1) =
        ζ * LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (n - 1) -
          LinearRecurrence.tetranacciGamma η ζ τ δ₀ (n - 3) ∧
      LinearRecurrence.tetranacciGamma η ζ τ δ₀ (n - 2) =
        τ * LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (n - 1) -
          LinearRecurrence.tetranacciDelta η ζ τ δ₀ (n - 4) ∧
      LinearRecurrence.tetranacciDelta η ζ τ δ₀ (n - 3) =
        δ₀ * LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (n - 1) :=
  LinearRecurrence.tetranacci_coupled_recurrence_of_four_le η ζ τ δ₀ hn

/-- Pure fourth-order tetranacci recurrence satisfied by `tetranacciAlpha` for all `n ≥ 4`
(and in particular for `n ≥ 7`). -/
theorem methodA_alpha_recurrence (η ζ τ δ₀ : ℂ) {n : ℕ} (hn : 4 ≤ n) :
    LinearRecurrence.tetranacciAlpha η ζ τ δ₀ n =
      η * LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (n - 1) -
        ζ * LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (n - 2) +
        τ * LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (n - 3) -
        δ₀ * LinearRecurrence.tetranacciAlpha η ζ τ δ₀ (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simpa only [Nat.add_sub_cancel, show k + 4 - 1 = k + 3 by omega,
    show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega] using
    LinearRecurrence.tetranacciAlpha_add_four η ζ τ δ₀ k

/-- Seminal values `α(3), α(4), α(5), α(6)` as explicit polynomials in `(η, ζ, τ, δ₀)`. -/
theorem tetranacciAlpha_seminal (η ζ τ δ₀ : ℂ) :
    LinearRecurrence.tetranacciAlpha η ζ τ δ₀ 3 = η ∧
      LinearRecurrence.tetranacciAlpha η ζ τ δ₀ 4 = η ^ 2 - ζ ∧
      LinearRecurrence.tetranacciAlpha η ζ τ δ₀ 5 = η ^ 3 - 2 * η * ζ + τ ∧
      LinearRecurrence.tetranacciAlpha η ζ τ δ₀ 6 =
        η ^ 4 - 3 * η ^ 2 * ζ + 2 * η * τ + ζ ^ 2 - δ₀ := by
  have h3 : LinearRecurrence.tetranacciAlpha η ζ τ δ₀ 3 = η :=
    LinearRecurrence.tetranacciAlpha_three η ζ τ δ₀
  have h4 : LinearRecurrence.tetranacciAlpha η ζ τ δ₀ 4 = η ^ 2 - ζ := by
    rw [LinearRecurrence.tetranacciAlpha_add_four, LinearRecurrence.tetranacciAlpha_three,
      LinearRecurrence.tetranacciAlpha_two, LinearRecurrence.tetranacciAlpha_one,
      LinearRecurrence.tetranacciAlpha_zero]
    ring
  have h5 : LinearRecurrence.tetranacciAlpha η ζ τ δ₀ 5 = η ^ 3 - 2 * η * ζ + τ := by
    rw [show (5 : ℕ) = 1 + 4 by norm_num, LinearRecurrence.tetranacciAlpha_add_four, h4,
      LinearRecurrence.tetranacciAlpha_three, LinearRecurrence.tetranacciAlpha_two,
      LinearRecurrence.tetranacciAlpha_one]
    ring
  have h6 : LinearRecurrence.tetranacciAlpha η ζ τ δ₀ 6 =
      η ^ 4 - 3 * η ^ 2 * ζ + 2 * η * τ + ζ ^ 2 - δ₀ := by
    rw [show (6 : ℕ) = 2 + 4 by norm_num, LinearRecurrence.tetranacciAlpha_add_four, h5, h4,
      LinearRecurrence.tetranacciAlpha_three, LinearRecurrence.tetranacciAlpha_two]
    ring
  exact ⟨h3, h4, h5, h6⟩

end MethodA

/-! ### 3. Symmetric Dispersion Relation and Real/Complex Phase Regimes -/

section Dispersion

/-- Symmetric quartic characteristic polynomial `X ^ 4 - η X ^ 3 + ζ X ^ 2 - η X + 1` over `ℂ`. -/
noncomputable def symmCharPoly (η ζ : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ 4 - Polynomial.C η * Polynomial.X ^ 3 + Polynomial.C ζ * Polynomial.X ^ 2 -
    Polynomial.C η * Polynomial.X + 1

/-- Definitional formula for `symmCharPoly`. -/
theorem symmCharPoly_def (η ζ : ℂ) :
    symmCharPoly η ζ =
      Polynomial.X ^ 4 - Polynomial.C η * Polynomial.X ^ 3 + Polynomial.C ζ * Polynomial.X ^ 2 -
        Polynomial.C η * Polynomial.X + 1 := by
  rfl

/-- Evaluation of `symmCharPoly` at a complex number `w`. -/
@[simp]
theorem symmCharPoly_eval (η ζ w : ℂ) :
    (symmCharPoly η ζ).eval w = w ^ 4 - η * w ^ 3 + ζ * w ^ 2 - η * w + 1 := by
  rw [symmCharPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]

/-- First quadratic trace parameter `s₁ = (η + √(η^2 - 4(ζ - 2))) / 2`. -/
noncomputable def dispersionS1 (η ζ : ℂ) : ℂ :=
  (η + Complex.sqrt (η ^ 2 - 4 * (ζ - 2))) / 2

/-- Second quadratic trace parameter `s₂ = (η - √(η^2 - 4(ζ - 2))) / 2`. -/
noncomputable def dispersionS2 (η ζ : ℂ) : ℂ :=
  (η - Complex.sqrt (η ^ 2 - 4 * (ζ - 2))) / 2

/-- Definitional formula for `dispersionS1`. -/
theorem dispersionS1_def (η ζ : ℂ) :
    dispersionS1 η ζ = (η + Complex.sqrt (η ^ 2 - 4 * (ζ - 2))) / 2 := by
  rfl

/-- Definitional formula for `dispersionS2`. -/
theorem dispersionS2_def (η ζ : ℂ) :
    dispersionS2 η ζ = (η - Complex.sqrt (η ^ 2 - 4 * (ζ - 2))) / 2 := by
  rfl

/-- Difference `s₁ - s₂ = √(η^2 - 4(ζ - 2))`. -/
theorem dispersionS1_sub_dispersionS2 (η ζ : ℂ) :
    dispersionS1 η ζ - dispersionS2 η ζ = Complex.sqrt (η ^ 2 - 4 * (ζ - 2)) := by
  rw [dispersionS1_def, dispersionS2_def]
  ring

/-- Degeneracy criterion `s₁ = s₂ ↔ η^2 = 4(ζ - 2)`. -/
theorem dispersionS1_eq_dispersionS2_iff (η ζ : ℂ) :
    dispersionS1 η ζ = dispersionS2 η ζ ↔ η ^ 2 = 4 * (ζ - 2) := by
  rw [← sub_eq_zero, dispersionS1_sub_dispersionS2]
  constructor
  · intro h
    have hsq : Complex.sqrt (η ^ 2 - 4 * (ζ - 2)) ^ 2 = 0 := by rw [h]; ring
    rw [Complex.sq_sqrt] at hsq
    exact sub_eq_zero.mp hsq
  · intro h
    rw [h, sub_self, Complex.sqrt_zero]

/-- Vieta sum identity `s₁ + s₂ = η`. -/
theorem dispersionS1_add_dispersionS2 (η ζ : ℂ) :
    dispersionS1 η ζ + dispersionS2 η ζ = η := by
  rw [dispersionS1_def, dispersionS2_def]
  ring

/-- Vieta product identity `s₁ * s₂ = ζ - 2`. -/
theorem dispersionS1_mul_dispersionS2 (η ζ : ℂ) :
    dispersionS1 η ζ * dispersionS2 η ζ = ζ - 2 := by
  rw [dispersionS1_def, dispersionS2_def]
  have hsq : Complex.sqrt (η ^ 2 - 4 * (ζ - 2)) ^ 2 = η ^ 2 - 4 * (ζ - 2) :=
    Complex.sq_sqrt _
  linear_combination (norm := ring) (-1 / 4 : ℂ) * hsq

/-- Factorization of `symmCharPoly η ζ` into two reciprocal quadratics with middle
coefficients `s₁` and `s₂`. -/
theorem symmCharPoly_eq_mul (η ζ : ℂ) :
    symmCharPoly η ζ =
      (Polynomial.X ^ 2 - Polynomial.C (dispersionS1 η ζ) * Polynomial.X + 1) *
        (Polynomial.X ^ 2 - Polynomial.C (dispersionS2 η ζ) * Polynomial.X + 1) := by
  have hsum : Polynomial.C η = Polynomial.C (dispersionS1 η ζ + dispersionS2 η ζ) :=
    congrArg Polynomial.C (dispersionS1_add_dispersionS2 η ζ).symm
  have hprod : Polynomial.C ζ = Polynomial.C (dispersionS1 η ζ * dispersionS2 η ζ + 2) :=
    congrArg Polynomial.C (by linear_combination -(dispersionS1_mul_dispersionS2 η ζ))
  rw [symmCharPoly_def]
  conv_lhs => rw [hsum, hprod]
  simp only [map_add, map_mul, map_ofNat]
  ring

/-- If `cos φ = dispersionS1 η ζ / 2`, then `exp (± i φ)` annihilate `symmCharPoly η ζ`. -/
theorem aeval_exp_pm_I_symmCharPoly_of_s1 {η ζ φ : ℂ}
    (hφ : Complex.cos φ = dispersionS1 η ζ / 2) :
    Polynomial.aeval (Complex.exp (Complex.I * φ)) (symmCharPoly η ζ) = 0 ∧
      Polynomial.aeval (Complex.exp (-Complex.I * φ)) (symmCharPoly η ζ) = 0 := by
  have hs : 2 * Complex.cos φ = dispersionS1 η ζ := by rw [hφ]; ring
  have h1 := LinearRecurrence.exp_I_mul_sq_sub_add_one hs
  have h2 : Complex.exp (-Complex.I * φ) ^ 2 -
      dispersionS1 η ζ * Complex.exp (-Complex.I * φ) + 1 = 0 := by
    rw [show -Complex.I * φ = -(Complex.I * φ) by ring, Complex.exp_neg]
    exact LinearRecurrence.exp_neg_I_mul_sq_sub_add_one hs
  rw [symmCharPoly_eq_mul]
  constructor <;> simp only [map_mul, map_add, map_sub, map_pow, map_one,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  · rw [h1, zero_mul]
  · rw [h2, zero_mul]

/-- If `cos φ = dispersionS2 η ζ / 2`, then `exp (± i φ)` annihilate `symmCharPoly η ζ`. -/
theorem aeval_exp_pm_I_symmCharPoly_of_s2 {η ζ φ : ℂ}
    (hφ : Complex.cos φ = dispersionS2 η ζ / 2) :
    Polynomial.aeval (Complex.exp (Complex.I * φ)) (symmCharPoly η ζ) = 0 ∧
      Polynomial.aeval (Complex.exp (-Complex.I * φ)) (symmCharPoly η ζ) = 0 := by
  have hs : 2 * Complex.cos φ = dispersionS2 η ζ := by rw [hφ]; ring
  have h1 := LinearRecurrence.exp_I_mul_sq_sub_add_one hs
  have h2 : Complex.exp (-Complex.I * φ) ^ 2 -
      dispersionS2 η ζ * Complex.exp (-Complex.I * φ) + 1 = 0 := by
    rw [show -Complex.I * φ = -(Complex.I * φ) by ring, Complex.exp_neg]
    exact LinearRecurrence.exp_neg_I_mul_sq_sub_add_one hs
  rw [symmCharPoly_eq_mul]
  constructor <;> simp only [map_mul, map_add, map_sub, map_pow, map_one,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  · rw [h1, mul_zero]
  · rw [h2, mul_zero]

/-- For a unimodular (`det = 1`) symmetric (`η = τ`) `4 × 4` matrix `T_c`, its characteristic
polynomial coincides with `symmCharPoly T_c.quarticEta T_c.quarticZeta`. -/
theorem charpoly_eq_symmCharPoly {T_c : Matrix (Fin 4) (Fin 4) ℂ}
    (hsym : T_c.quarticEta = T_c.quarticTau) (hdet : T_c.det = 1) :
    T_c.charpoly = symmCharPoly T_c.quarticEta T_c.quarticZeta := by
  rw [Matrix.charpoly_fin_four_eq_newton, ← hsym, Matrix.quarticDelta0_def, hdet, map_one,
    symmCharPoly_def]

/-- `exp (i φ)` is a root of `T_c.charpoly` whenever `T_c` is symmetric (`η = τ`), unimodular
(`det = 1`), and `cos φ = s_ν / 2` for `ν = 1` or `2`. -/
theorem isRoot_charpoly_exp_I_mul {T_c : Matrix (Fin 4) (Fin 4) ℂ}
    (hsym : T_c.quarticEta = T_c.quarticTau) (hdet : T_c.det = 1) {φ : ℂ}
    (hφ : Complex.cos φ = dispersionS1 T_c.quarticEta T_c.quarticZeta / 2 ∨
      Complex.cos φ = dispersionS2 T_c.quarticEta T_c.quarticZeta / 2) :
    T_c.charpoly.IsRoot (Complex.exp (Complex.I * φ)) := by
  rw [Polynomial.IsRoot.def, charpoly_eq_symmCharPoly hsym hdet]
  rcases hφ with h1 | h2
  · simpa [Polynomial.aeval_def] using (aeval_exp_pm_I_symmCharPoly_of_s1 h1).1
  · simpa [Polynomial.aeval_def] using (aeval_exp_pm_I_symmCharPoly_of_s2 h2).1

/-- `exp (-i φ)` is a root of `T_c.charpoly` whenever `T_c` is symmetric (`η = τ`), unimodular
(`det = 1`), and `cos φ = s_ν / 2` for `ν = 1` or `2`. -/
theorem isRoot_charpoly_exp_neg_I_mul {T_c : Matrix (Fin 4) (Fin 4) ℂ}
    (hsym : T_c.quarticEta = T_c.quarticTau) (hdet : T_c.det = 1) {φ : ℂ}
    (hφ : Complex.cos φ = dispersionS1 T_c.quarticEta T_c.quarticZeta / 2 ∨
      Complex.cos φ = dispersionS2 T_c.quarticEta T_c.quarticZeta / 2) :
    T_c.charpoly.IsRoot (Complex.exp (-Complex.I * φ)) := by
  rw [Polynomial.IsRoot.def, charpoly_eq_symmCharPoly hsym hdet]
  rcases hφ with h1 | h2
  · simpa [Polynomial.aeval_def] using (aeval_exp_pm_I_symmCharPoly_of_s1 h1).2
  · simpa [Polynomial.aeval_def] using (aeval_exp_pm_I_symmCharPoly_of_s2 h2).2

private lemma complex_sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  open scoped ComplexOrder in
  have hle : (0 : ℂ) ≤ (x : ℂ) := Complex.zero_le_real.mpr hx
  simpa [Complex.ofReal_re] using Complex.sqrt_of_nonneg hle

/-- When `η, ζ : ℝ` satisfy `4 * (ζ - 2) ≤ η ^ 2`, both `dispersionS1` and `dispersionS2` are real
and equal `(η ± √(η ^ 2 - 4 * (ζ - 2))) / 2`. -/
theorem dispersionS_ofReal_eq {η ζ : ℝ} (hdisc : 4 * (ζ - 2) ≤ η ^ 2) :
    dispersionS1 (η : ℂ) (ζ : ℂ) =
        (((η + Real.sqrt (η ^ 2 - 4 * (ζ - 2))) / 2 : ℝ) : ℂ) ∧
      dispersionS2 (η : ℂ) (ζ : ℂ) =
        (((η - Real.sqrt (η ^ 2 - 4 * (ζ - 2))) / 2 : ℝ) : ℂ) := by
  have hEq : (η : ℂ) ^ 2 - 4 * ((ζ : ℂ) - 2) = ((η ^ 2 - 4 * (ζ - 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [dispersionS1_def, dispersionS2_def, hEq,
    complex_sqrt_ofReal_of_nonneg (sub_nonneg.mpr hdisc)]
  constructor <;> push_cast <;> ring

/-- Propagating band regime: when `s : ℝ` satisfies `|s| ≤ 2`, there exists `φ : ℝ` such that
`cos φ = s / 2`. -/
theorem exists_real_cos_eq_half_of_abs_le_two {s : ℝ} (hs : |s| ≤ 2) :
    ∃ φ : ℝ, Real.cos φ = s / 2 ∧ Complex.cos (φ : ℂ) = ((s / 2 : ℝ) : ℂ) := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  refine ⟨Real.arccos (s / 2), Real.cos_arccos (by linarith) (by linarith), ?_⟩
  rw [← Complex.ofReal_cos, Real.cos_arccos (by linarith) (by linarith)]

/-- Pure imaginary phase characterization for real `s`: `cos (i y) = s / 2` admits a real solution
`y : ℝ` if and only if `2 ≤ s`. -/
theorem exists_pureImag_cos_eq_half_iff (s : ℝ) :
    (∃ y : ℝ, Complex.cos ((y : ℂ) * Complex.I) = ((s / 2 : ℝ) : ℂ)) ↔ 2 ≤ s := by
  constructor
  · rintro ⟨y, hy⟩
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.ofReal_inj] at hy
    have h1 : 1 ≤ Real.cosh y := Real.one_le_cosh y
    linarith
  · intro hs
    refine ⟨Real.arcosh (s / 2), ?_⟩
    rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_arcosh (by linarith)]

/-- General pure imaginary characterization (`φ.re = 0`): a pure imaginary `φ : ℂ` satisfies
`cos φ = s / 2` if and only if `2 ≤ s`. -/
theorem exists_pureImag_re_zero_cos_eq_half_iff (s : ℝ) :
    (∃ φ : ℂ, φ.re = 0 ∧ Complex.cos φ = ((s / 2 : ℝ) : ℂ)) ↔ 2 ≤ s := by
  constructor
  · rintro ⟨φ, hre, hcos⟩
    have hφ : φ = (φ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
    rw [hφ] at hcos
    exact (exists_pureImag_cos_eq_half_iff s).mp ⟨φ.im, hcos⟩
  · intro hs
    obtain ⟨y, hy⟩ := (exists_pureImag_cos_eq_half_iff s).mpr hs
    exact ⟨(y : ℂ) * Complex.I, by simp, hy⟩

/-- When `2 < s`, there exists a real `y` such that `cos (i y) = s / 2`. -/
theorem exists_pureImag_cos_eq_half_of_two_lt {s : ℝ} (hs : 2 < s) :
    ∃ y : ℝ, Complex.cos ((y : ℂ) * Complex.I) = ((s / 2 : ℝ) : ℂ) :=
  (exists_pureImag_cos_eq_half_iff s).mpr hs.le

/-- When `s < -2`, no pure imaginary `φ` (`φ.re = 0`) satisfies `cos φ = s / 2`. -/
theorem not_exists_pureImag_cos_eq_half_of_lt_neg_two {s : ℝ} (hs : s < -2) :
    ¬ ∃ φ : ℂ, φ.re = 0 ∧ Complex.cos φ = ((s / 2 : ℝ) : ℂ) := by
  rw [exists_pureImag_re_zero_cos_eq_half_iff]
  linarith

/-- Sharp repair for `s ≤ -2` (including `s < -2`): taking `φ = π + i y` with
`y = arcosh (-s / 2)` yields `cos φ = s / 2` and `exp (± i φ) = -exp (∓ y)`. -/
theorem exists_pi_add_pureImag_cos_eq_half_of_le_neg_two {s : ℝ} (hs : s ≤ -2) :
    ∃ y : ℝ,
      Complex.cos ((Real.pi : ℂ) + (y : ℂ) * Complex.I) = ((s / 2 : ℝ) : ℂ) ∧
        Complex.exp (Complex.I * ((Real.pi : ℂ) + (y : ℂ) * Complex.I)) =
          (-(Real.exp (-y)) : ℂ) ∧
        Complex.exp (-Complex.I * ((Real.pi : ℂ) + (y : ℂ) * Complex.I)) =
          (-(Real.exp y) : ℂ) := by
  refine ⟨Real.arcosh (-s / 2), ?_, ?_, ?_⟩
  · rw [Complex.cos_add, Complex.cos_pi, Complex.sin_pi, zero_mul, sub_zero,
      Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_arcosh (by linarith)]
    push_cast
    ring
  · have he :
        Complex.I * ((Real.pi : ℂ) + (Real.arcosh (-s / 2) : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I + ((-Real.arcosh (-s / 2) : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [he, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    ring
  · have he :
        -Complex.I * ((Real.pi : ℂ) + (Real.arcosh (-s / 2) : ℂ) * Complex.I) =
          -((Real.pi : ℂ) * Complex.I) + ((Real.arcosh (-s / 2) : ℝ) : ℂ) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [he, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      ← Complex.ofReal_exp]
    ring

private lemma det_from2x2Blocks_diag (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (from2x2Blocks A 0 0 B).det = A.det * B.det := by
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have ha : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
      (1 : Fin 4).succAbove 2 = 3 ∧ (2 : Fin 4).succAbove 0 = 0 ∧
      (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧
      (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hp3 : (-1 : ℂ) ^ ((3 : Fin 4) : ℕ) = -1 := by norm_num
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove_zero,
    pow_zero, one_mul, hs2, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2, hp3]
  rw [from2x2Blocks_def, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.zero_apply]
  ring

/-- Counterexample for the claim that `|s_ν| > 2` implies pure imaginary `φ_ν`: exhibits a
unimodular symmetric `4 × 4` matrix `T_c` with real invariants `(η, ζ) = (-7, 14)` and real
parameters `s₁ = -3 < -2`, `s₂ = -4 < -2` admitting no pure imaginary `φ` (`φ.re = 0`), while
`φ_ν = π + i * arcosh (-s_ν / 2)` satisfies `cos φ_ν = s_ν / 2` and `exp (i φ_ν)` is an
eigenvalue of `T_c`. -/
theorem erratum_line555_pureImaginary_counterexample :
    ∃ T_c : Matrix (Fin 4) (Fin 4) ℂ,
      T_c.quarticEta = T_c.quarticTau ∧ T_c.det = 1 ∧
        T_c.quarticEta = (-7 : ℝ) ∧ T_c.quarticZeta = (14 : ℝ) ∧
        dispersionS1 T_c.quarticEta T_c.quarticZeta = (-3 : ℝ) ∧
        dispersionS2 T_c.quarticEta T_c.quarticZeta = (-4 : ℝ) ∧
        (¬ ∃ φ : ℂ, φ.re = 0 ∧
          Complex.cos φ = dispersionS1 T_c.quarticEta T_c.quarticZeta / 2) ∧
        (¬ ∃ φ : ℂ, φ.re = 0 ∧
          Complex.cos φ = dispersionS2 T_c.quarticEta T_c.quarticZeta / 2) ∧
        (∃ y₁ y₂ : ℝ,
          Complex.cos ((Real.pi : ℂ) + (y₁ : ℂ) * Complex.I) =
            dispersionS1 T_c.quarticEta T_c.quarticZeta / 2 ∧
          Complex.cos ((Real.pi : ℂ) + (y₂ : ℂ) * Complex.I) =
            dispersionS2 T_c.quarticEta T_c.quarticZeta / 2 ∧
          T_c.charpoly.IsRoot (Complex.exp (Complex.I * ((Real.pi : ℂ) + (y₁ : ℂ) * Complex.I))) ∧
          T_c.charpoly.IsRoot
            (Complex.exp (Complex.I * ((Real.pi : ℂ) + (y₂ : ℂ) * Complex.I)))) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(-3 : ℂ), 1; -1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(-4 : ℂ), 1; -1, 0]
  let T_c : Matrix (Fin 4) (Fin 4) ℂ := from2x2Blocks A 0 0 B
  have hdet : T_c.det = 1 := by
    rw [det_from2x2Blocks_diag]
    simp [A, B, Matrix.det_fin_two]
  have htr1 : T_c.trace = -7 := by
    rw [from2x2Blocks_trace]
    simp [A, B, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have hsq : T_c ^ 2 = from2x2Blocks (A * A) 0 0 (B * B) := by
    rw [sq, from2x2Blocks_mul]
    simp
  have hcb : T_c ^ 3 = from2x2Blocks (A * A * A) 0 0 (B * B * B) := by
    rw [pow_succ, hsq, from2x2Blocks_mul]
    simp
  have htr2 : (T_c ^ 2).trace = 21 := by
    rw [hsq, from2x2Blocks_trace]
    simp [A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have htr3 : (T_c ^ 3).trace = -70 := by
    rw [hcb, from2x2Blocks_trace]
    simp [A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hη : T_c.quarticEta = (-7 : ℝ) := by rw [Matrix.quarticEta_def, htr1]; norm_num
  have hζ : T_c.quarticZeta = (14 : ℝ) := by rw [quarticZeta_eq_half_trace, htr1, htr2]; norm_num
  have hτ : T_c.quarticTau = -7 := by rw [quarticTau_eq_sixth_trace, htr1, htr2, htr3]; norm_num
  have hsym : T_c.quarticEta = T_c.quarticTau := by rw [hη, hτ]; norm_num
  have hs := dispersionS_ofReal_eq (η := (-7 : ℝ)) (ζ := (14 : ℝ)) (by norm_num)
  have hsqrt1 : Real.sqrt ((-7 : ℝ) ^ 2 - 4 * (14 - 2)) = 1 := by norm_num
  rw [hsqrt1] at hs
  have hs1 : dispersionS1 T_c.quarticEta T_c.quarticZeta = (-3 : ℝ) := by
    rw [hη, hζ, hs.1]; norm_num
  have hs2 : dispersionS2 T_c.quarticEta T_c.quarticZeta = (-4 : ℝ) := by
    rw [hη, hζ, hs.2]; norm_num
  have hno1 :
      ¬ ∃ φ : ℂ, φ.re = 0 ∧ Complex.cos φ = dispersionS1 T_c.quarticEta T_c.quarticZeta / 2 := by
    rw [hs1, show ((-3 : ℝ) : ℂ) / 2 = (((-3 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring]
    exact not_exists_pureImag_cos_eq_half_of_lt_neg_two (s := (-3 : ℝ)) (by norm_num)
  have hno2 :
      ¬ ∃ φ : ℂ, φ.re = 0 ∧ Complex.cos φ = dispersionS2 T_c.quarticEta T_c.quarticZeta / 2 := by
    rw [hs2, show ((-4 : ℝ) : ℂ) / 2 = (((-4 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring]
    exact not_exists_pureImag_cos_eq_half_of_lt_neg_two (s := (-4 : ℝ)) (by norm_num)
  obtain ⟨y₁, hy₁, _, _⟩ :=
    exists_pi_add_pureImag_cos_eq_half_of_le_neg_two (s := (-3 : ℝ)) (by norm_num)
  obtain ⟨y₂, hy₂, _, _⟩ :=
    exists_pi_add_pureImag_cos_eq_half_of_le_neg_two (s := (-4 : ℝ)) (by norm_num)
  have hy₁' : Complex.cos ((Real.pi : ℂ) + (y₁ : ℂ) * Complex.I) =
      dispersionS1 T_c.quarticEta T_c.quarticZeta / 2 := by
    rw [hs1]; simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat] using hy₁
  have hy₂' : Complex.cos ((Real.pi : ℂ) + (y₂ : ℂ) * Complex.I) =
      dispersionS2 T_c.quarticEta T_c.quarticZeta / 2 := by
    rw [hs2]; simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat] using hy₂
  exact ⟨T_c, hsym, hdet, hη, hζ, hs1, hs2, hno1, hno2, y₁, y₂, hy₁', hy₂',
    isRoot_charpoly_exp_I_mul hsym hdet (Or.inl hy₁'),
    isRoot_charpoly_exp_I_mul hsym hdet (Or.inr hy₂')⟩

/-- Complex-band regime (`η^2 < 4(ζ - 2)` for real `η, ζ`): `s₂ = star s₁` (`s₁*`). -/
theorem dispersionS2_eq_star_dispersionS1_of_lt {η ζ : ℝ} (hdisc : η ^ 2 < 4 * (ζ - 2)) :
    dispersionS2 (η : ℂ) (ζ : ℂ) = star (dispersionS1 (η : ℂ) (ζ : ℂ)) := by
  have hd : 0 ≤ 4 * (ζ - 2) - η ^ 2 := (sub_pos.mpr hdisc).le
  have harg : ((η : ℂ) ^ 2 - 4 * ((ζ : ℂ) - 2)) = -((4 * (ζ - 2) - η ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hsqrt :
      Complex.sqrt ((η : ℂ) ^ 2 - 4 * ((ζ : ℂ) - 2)) =
        Complex.I * ((Real.sqrt (4 * (ζ - 2) - η ^ 2) : ℝ) : ℂ) := by
    open scoped ComplexOrder in
    have hnn : (0 : ℂ) ≤ ((4 * (ζ - 2) - η ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr hd
    rw [harg, Complex.sqrt_neg_of_nonneg hnn, complex_sqrt_ofReal_of_nonneg hd]
  rw [dispersionS1_def, dispersionS2_def, hsqrt]
  simp only [RCLike.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  ring

/-- In the complex-band regime (`η^2 < 4(ζ - 2)` for real `η, ζ`), if `cos φ₁ = s₁ / 2`, then
`φ₂ = star φ₁` satisfies `cos φ₂ = s₂ / 2`. -/
theorem cos_star_eq_dispersionS2_half {η ζ : ℝ} (hdisc : η ^ 2 < 4 * (ζ - 2)) {φ₁ : ℂ}
    (hφ1 : Complex.cos φ₁ = dispersionS1 (η : ℂ) (ζ : ℂ) / 2) :
    Complex.cos (star φ₁) = dispersionS2 (η : ℂ) (ζ : ℂ) / 2 := by
  rw [dispersionS2_eq_star_dispersionS1_of_lt hdisc]
  change Complex.cos (starRingEnd ℂ φ₁) = starRingEnd ℂ (dispersionS1 (η : ℂ) (ζ : ℂ)) / 2
  rw [Complex.cos_conj, hφ1, map_div₀, map_ofNat]

end Dispersion

/-! ### 4. Method B Closed Forms and Equivalence with Method A -/

section MethodB

/-- Two-sided symmetric tetranacci sequence `ξ : ℤ → ℂ` anchored by the seminal values
`ξ(-2) = α(3)`, `ξ(-1) = α(4)`, `ξ(0) = α(5)`, `ξ(1) = α(6)` so that `α(n + 5) = ξ(n)`. -/
noncomputable def symmAlphaExt (η ζ : ℂ) : ℤ → ℂ :=
  LinearRecurrence.symmTetranacciSeq η ζ
    (LinearRecurrence.tetranacciAlpha η ζ η 1 3)
    (LinearRecurrence.tetranacciAlpha η ζ η 1 4)
    (LinearRecurrence.tetranacciAlpha η ζ η 1 5)
    (LinearRecurrence.tetranacciAlpha η ζ η 1 6)

/-- Definitional formula for `symmAlphaExt`. -/
theorem symmAlphaExt_def (η ζ : ℂ) :
    symmAlphaExt η ζ =
      LinearRecurrence.symmTetranacciSeq η ζ
        (LinearRecurrence.tetranacciAlpha η ζ η 1 3)
        (LinearRecurrence.tetranacciAlpha η ζ η 1 4)
        (LinearRecurrence.tetranacciAlpha η ζ η 1 5)
        (LinearRecurrence.tetranacciAlpha η ζ η 1 6) := by
  rfl

/-- `symmAlphaExt η ζ` is a two-sided symmetric tetranacci sequence with parameters `η, ζ`. -/
theorem isSymmTetranacciSeq_symmAlphaExt (η ζ : ℂ) :
    LinearRecurrence.IsSymmTetranacciSeq η ζ (symmAlphaExt η ζ) := by
  rw [symmAlphaExt_def]
  exact LinearRecurrence.isSymmTetranacciSeq_symmTetranacciSeq η ζ _ _ _ _

@[simp]
theorem symmAlphaExt_neg_two (η ζ : ℂ) :
    symmAlphaExt η ζ (-2) = LinearRecurrence.tetranacciAlpha η ζ η 1 3 := by
  rw [symmAlphaExt_def, LinearRecurrence.symmTetranacciSeq_neg_two]

@[simp]
theorem symmAlphaExt_neg_one (η ζ : ℂ) :
    symmAlphaExt η ζ (-1) = LinearRecurrence.tetranacciAlpha η ζ η 1 4 := by
  rw [symmAlphaExt_def, LinearRecurrence.symmTetranacciSeq_neg_one]

@[simp]
theorem symmAlphaExt_zero (η ζ : ℂ) :
    symmAlphaExt η ζ 0 = LinearRecurrence.tetranacciAlpha η ζ η 1 5 := by
  rw [symmAlphaExt_def, LinearRecurrence.symmTetranacciSeq_zero]

@[simp]
theorem symmAlphaExt_one (η ζ : ℂ) :
    symmAlphaExt η ζ 1 = LinearRecurrence.tetranacciAlpha η ζ η 1 6 := by
  rw [symmAlphaExt_def, LinearRecurrence.symmTetranacciSeq_one]

@[simp]
theorem symmAlphaExt_neg_three (η ζ : ℂ) : symmAlphaExt η ζ (-3) = 1 := by
  have h := (isSymmTetranacciSeq_symmAlphaExt η ζ).step_sub (-3)
  rw [show (-3 + 4 : ℤ) = 1 by norm_num, show (-3 + 3 : ℤ) = 0 by norm_num,
    show (-3 + 2 : ℤ) = -1 by norm_num, show (-3 + 1 : ℤ) = -2 by norm_num,
    symmAlphaExt_one, symmAlphaExt_zero, symmAlphaExt_neg_one, symmAlphaExt_neg_two] at h
  obtain ⟨h3, h4, h5, h6⟩ := tetranacciAlpha_seminal η ζ η 1
  rw [h, h3, h4, h5, h6]
  ring

@[simp]
theorem symmAlphaExt_neg_four (η ζ : ℂ) : symmAlphaExt η ζ (-4) = 0 := by
  have h := (isSymmTetranacciSeq_symmAlphaExt η ζ).step_sub (-4)
  rw [show (-4 + 4 : ℤ) = 0 by norm_num, show (-4 + 3 : ℤ) = -1 by norm_num,
    show (-4 + 2 : ℤ) = -2 by norm_num, show (-4 + 1 : ℤ) = -3 by norm_num,
    symmAlphaExt_zero, symmAlphaExt_neg_one, symmAlphaExt_neg_two, symmAlphaExt_neg_three] at h
  obtain ⟨h3, h4, h5, _⟩ := tetranacciAlpha_seminal η ζ η 1
  rw [h, h3, h4, h5]
  ring

@[simp]
theorem symmAlphaExt_neg_five (η ζ : ℂ) : symmAlphaExt η ζ (-5) = 0 := by
  have h := (isSymmTetranacciSeq_symmAlphaExt η ζ).step_sub (-5)
  rw [show (-5 + 4 : ℤ) = -1 by norm_num, show (-5 + 3 : ℤ) = -2 by norm_num,
    show (-5 + 2 : ℤ) = -3 by norm_num, show (-5 + 1 : ℤ) = -4 by norm_num,
    symmAlphaExt_neg_one, symmAlphaExt_neg_two, symmAlphaExt_neg_three,
    symmAlphaExt_neg_four] at h
  obtain ⟨h3, h4, _, _⟩ := tetranacciAlpha_seminal η ζ η 1
  rw [h, h3, h4]
  ring

/-- Index-shift equivalence `ξ(k - 5) = α(k)` for all `k : ℕ`. -/
theorem symmAlphaExt_sub_five_eq_tetranacciAlpha (η ζ : ℂ) (k : ℕ) :
    symmAlphaExt η ζ ((k : ℤ) - 5) = LinearRecurrence.tetranacciAlpha η ζ η 1 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp
    · have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have h3 := ih (k + 3) (by omega)
      have hstep := (isSymmTetranacciSeq_symmAlphaExt η ζ).step_add ((k : ℤ) - 5)
      rw [show (k : ℤ) - 5 + 1 = ((k + 1 : ℕ) : ℤ) - 5 by push_cast; ring,
        show (k : ℤ) - 5 + 2 = ((k + 2 : ℕ) : ℤ) - 5 by push_cast; ring,
        show (k : ℤ) - 5 + 3 = ((k + 3 : ℕ) : ℤ) - 5 by push_cast; ring,
        show (k : ℤ) - 5 + 4 = ((k + 4 : ℕ) : ℤ) - 5 by push_cast; ring] at hstep
      rw [hstep, h0, h1, h2, h3, LinearRecurrence.tetranacciAlpha_add_four, one_mul]

/-- Shifted equivalence `ξ(k - 4) = α(k + 1)` for all `k : ℕ`. -/
theorem symmAlphaExt_eq_tetranacciAlpha (η ζ : ℂ) (k : ℕ) :
    symmAlphaExt η ζ ((k : ℤ) - 4) = LinearRecurrence.tetranacciAlpha η ζ η 1 (k + 1) := by
  have h := symmAlphaExt_sub_five_eq_tetranacciAlpha η ζ (k + 1)
  have he : ((k + 1 : ℕ) : ℤ) - 5 = (k : ℤ) - 4 := by push_cast; ring
  rwa [he] at h

/-- Method B distinct-root closed-form formula (`s₁ ≠ s₂`) for `ξ(n)`. -/
noncomputable def methodBXiDistinct (η ζ : ℂ) (n : ℤ) : ℂ :=
  let s₁ := dispersionS1 η ζ
  let s₂ := dispersionS2 η ζ
  let xm2 := symmAlphaExt η ζ (-2)
  let xm1 := symmAlphaExt η ζ (-1)
  let x0 := symmAlphaExt η ζ 0
  let x1 := symmAlphaExt η ζ 1
  (Polynomial.symmFibPoly ℂ s₂ n * (xm2 - s₁ * xm1 + x0) -
      Polynomial.symmFibPoly ℂ s₁ n * (xm2 - s₂ * xm1 + x0) +
      Polynomial.symmFibPoly ℂ s₁ (n + 1) * (xm1 - s₂ * x0 + x1) -
      Polynomial.symmFibPoly ℂ s₂ (n + 1) * (xm1 - s₁ * x0 + x1)) /
    (s₁ - s₂)

/-- Definitional formula for `methodBXiDistinct`. -/
theorem methodBXiDistinct_def (η ζ : ℂ) (n : ℤ) :
    methodBXiDistinct η ζ n =
      (Polynomial.symmFibPoly ℂ (dispersionS2 η ζ) n *
          (symmAlphaExt η ζ (-2) - dispersionS1 η ζ * symmAlphaExt η ζ (-1) +
            symmAlphaExt η ζ 0) -
        Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) n *
          (symmAlphaExt η ζ (-2) - dispersionS2 η ζ * symmAlphaExt η ζ (-1) +
            symmAlphaExt η ζ 0) +
        Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) (n + 1) *
          (symmAlphaExt η ζ (-1) - dispersionS2 η ζ * symmAlphaExt η ζ 0 +
            symmAlphaExt η ζ 1) -
        Polynomial.symmFibPoly ℂ (dispersionS2 η ζ) (n + 1) *
          (symmAlphaExt η ζ (-1) - dispersionS1 η ζ * symmAlphaExt η ζ 0 +
            symmAlphaExt η ζ 1)) /
      (dispersionS1 η ζ - dispersionS2 η ζ) := by
  rfl

/-- Method B degenerate non-parabolic closed-form formula (`s₁ = s₂`, `s₁ ^ 2 ≠ 4`) for `ξ(n)`. -/
noncomputable def methodBXiDeg (η ζ : ℂ) (n : ℤ) : ℂ :=
  let s := dispersionS1 η ζ
  let xm2 := symmAlphaExt η ζ (-2)
  let xm1 := symmAlphaExt η ζ (-1)
  let x0 := symmAlphaExt η ζ 0
  let x1 := symmAlphaExt η ζ 1
  (Polynomial.symmFibPoly ℂ s (n + 2) * ((n : ℂ) * x1 - 3 * ((n : ℂ) + 1) * s * x0) +
      Polynomial.symmFibPoly ℂ s (n + 1) *
        ((1 - (n : ℂ)) * xm2 + 2 * ((n : ℂ) + 2) * (s ^ 2 - 1) * x0) +
      Polynomial.symmFibPoly ℂ s n *
        (-((n : ℂ) + 2) * x1 + 2 * ((n : ℂ) - 1) * (s ^ 2 - 1) * xm1) +
      Polynomial.symmFibPoly ℂ s (n - 1) *
        (((n : ℂ) + 1) * xm2 - 3 * (n : ℂ) * s * xm1)) /
    (s ^ 2 - 4)

/-- Definitional formula for `methodBXiDeg`. -/
theorem methodBXiDeg_def (η ζ : ℂ) (n : ℤ) :
    methodBXiDeg η ζ n =
      (Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) (n + 2) *
          ((n : ℂ) * symmAlphaExt η ζ 1 -
            3 * ((n : ℂ) + 1) * dispersionS1 η ζ * symmAlphaExt η ζ 0) +
        Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) (n + 1) *
          ((1 - (n : ℂ)) * symmAlphaExt η ζ (-2) +
            2 * ((n : ℂ) + 2) * (dispersionS1 η ζ ^ 2 - 1) * symmAlphaExt η ζ 0) +
        Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) n *
          (-((n : ℂ) + 2) * symmAlphaExt η ζ 1 +
            2 * ((n : ℂ) - 1) * (dispersionS1 η ζ ^ 2 - 1) * symmAlphaExt η ζ (-1)) +
        Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) (n - 1) *
          (((n : ℂ) + 1) * symmAlphaExt η ζ (-2) -
            3 * (n : ℂ) * dispersionS1 η ζ * symmAlphaExt η ζ (-1))) /
      (dispersionS1 η ζ ^ 2 - 4) := by
  rfl

/-- Method B doubly degenerate parabolic closed-form formula (`s₁ = s₂`, `s₁ ^ 2 = 4`) for
`ξ(n)`. -/
noncomputable def methodBXiParabolic (η ζ : ℂ) (n : ℤ) : ℂ :=
  let s := dispersionS1 η ζ
  let xm2 := symmAlphaExt η ζ (-2)
  let xm1 := symmAlphaExt η ζ (-1)
  let x0 := symmAlphaExt η ζ 0
  let x1 := symmAlphaExt η ζ 1
  s * (((n : ℂ) + 1) * ((n : ℂ) + 3) * x0 * Polynomial.symmFibPoly ℂ s (n + 2) +
      (n : ℂ) * ((n : ℂ) + 2) * (x1 - 2 * s * x0) * Polynomial.symmFibPoly ℂ s (n + 1) +
      ((n : ℂ) ^ 2 - 1) * (2 * s * xm1 - xm2) * Polynomial.symmFibPoly ℂ s n +
      (n : ℂ) * (2 - (n : ℂ)) * xm1 * Polynomial.symmFibPoly ℂ s (n - 1)) / 12

/-- Definitional formula for `methodBXiParabolic`. -/
theorem methodBXiParabolic_def (η ζ : ℂ) (n : ℤ) :
    methodBXiParabolic η ζ n =
      dispersionS1 η ζ *
        (((n : ℂ) + 1) * ((n : ℂ) + 3) * symmAlphaExt η ζ 0 *
            Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) (n + 2) +
          (n : ℂ) * ((n : ℂ) + 2) * (symmAlphaExt η ζ 1 - 2 * dispersionS1 η ζ *
            symmAlphaExt η ζ 0) * Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) (n + 1) +
          ((n : ℂ) ^ 2 - 1) * (2 * dispersionS1 η ζ * symmAlphaExt η ζ (-1) -
            symmAlphaExt η ζ (-2)) * Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) n +
          (n : ℂ) * (2 - (n : ℂ)) * symmAlphaExt η ζ (-1) *
            Polynomial.symmFibPoly ℂ (dispersionS1 η ζ) (n - 1)) / 12 := by
  rfl

/-- Assemble `T_c ^ N` from a two-sided symmetric tetranacci sequence `ξ` using the shifted
indices `N - 6, N - 7, N - 8, N - 9` and the coupled coefficient relations. -/
noncomputable def symmTransferFromSeq (η ζ : ℂ) (ξ : ℤ → ℂ)
    (T_c : Matrix (Fin 4) (Fin 4) ℂ) (N : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ξ ((N : ℤ) - 6) • T_c ^ 3 -
    (ζ * ξ ((N : ℤ) - 7) - η * ξ ((N : ℤ) - 8) + ξ ((N : ℤ) - 9)) • T_c ^ 2 +
    (η * ξ ((N : ℤ) - 7) - ξ ((N : ℤ) - 8)) • T_c -
    ξ ((N : ℤ) - 7) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

/-- Definitional formula for `symmTransferFromSeq`. -/
theorem symmTransferFromSeq_def (η ζ : ℂ) (ξ : ℤ → ℂ) (T_c : Matrix (Fin 4) (Fin 4) ℂ)
    (N : ℕ) :
    symmTransferFromSeq η ζ ξ T_c N =
      ξ ((N : ℤ) - 6) • T_c ^ 3 -
        (ζ * ξ ((N : ℤ) - 7) - η * ξ ((N : ℤ) - 8) + ξ ((N : ℤ) - 9)) • T_c ^ 2 +
        (η * ξ ((N : ℤ) - 7) - ξ ((N : ℤ) - 8)) • T_c -
        ξ ((N : ℤ) - 7) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rfl

/-- When `T_c` is symmetric (`η = τ`) and unimodular (`det = 1`), evaluating `symmTransferFromSeq`
on `symmAlphaExt` matches Method A and `T_c ^ N` identically for all `N ≥ 5`. -/
theorem unitCell_pow_eq_symmTransferFromSeq_alpha {T_c : Matrix (Fin 4) (Fin 4) ℂ}
    (hsym : T_c.quarticEta = T_c.quarticTau) (hdet : T_c.det = 1) {N : ℕ} (hN : 5 ≤ N) :
    T_c ^ N =
      symmTransferFromSeq T_c.quarticEta T_c.quarticZeta
        (symmAlphaExt T_c.quarticEta T_c.quarticZeta) T_c N := by
  let η := T_c.quarticEta
  let ζ := T_c.quarticZeta
  have hpow := unitCell_pow_methodA T_c (show 4 ≤ N by omega)
  have hτ : T_c.quarticTau = η := hsym.symm
  have hδ : T_c.quarticDelta0 = 1 := by rw [Matrix.quarticDelta0_def, hdet]
  rw [hτ, hδ] at hpow
  have ha1 : LinearRecurrence.tetranacciAlpha η ζ η 1 (N - 1) =
      symmAlphaExt η ζ ((N : ℤ) - 6) := by
    rw [← symmAlphaExt_sub_five_eq_tetranacciAlpha]; congr 1; omega
  have ha2 : LinearRecurrence.tetranacciAlpha η ζ η 1 (N - 2) =
      symmAlphaExt η ζ ((N : ℤ) - 7) := by
    rw [← symmAlphaExt_sub_five_eq_tetranacciAlpha]; congr 1; omega
  have ha3 : LinearRecurrence.tetranacciAlpha η ζ η 1 (N - 3) =
      symmAlphaExt η ζ ((N : ℤ) - 8) := by
    rw [← symmAlphaExt_sub_five_eq_tetranacciAlpha]; congr 1; omega
  have ha4 : LinearRecurrence.tetranacciAlpha η ζ η 1 (N - 4) =
      symmAlphaExt η ζ ((N : ℤ) - 9) := by
    rw [← symmAlphaExt_sub_five_eq_tetranacciAlpha]; congr 1; omega
  have hδ_eq : LinearRecurrence.tetranacciDelta η ζ η 1 (N - 4) =
      symmAlphaExt η ζ ((N : ℤ) - 7) := by
    rw [LinearRecurrence.tetranacciDelta_def, one_mul, show N - 4 + 2 = N - 2 by omega, ha2]
  have hγ_eq : LinearRecurrence.tetranacciGamma η ζ η 1 (N - 3) =
      η * symmAlphaExt η ζ ((N : ℤ) - 7) - symmAlphaExt η ζ ((N : ℤ) - 8) := by
    rw [LinearRecurrence.tetranacciGamma_def, one_mul, show N - 3 + 1 = N - 2 by omega, ha2, ha3]
  have hβ_eq : LinearRecurrence.tetranacciBeta η ζ η 1 (N - 2) =
      ζ * symmAlphaExt η ζ ((N : ℤ) - 7) - η * symmAlphaExt η ζ ((N : ℤ) - 8) +
        symmAlphaExt η ζ ((N : ℤ) - 9) := by
    rw [show N - 2 = (N - 4) + 2 by omega, LinearRecurrence.tetranacciBeta_add_two,
      LinearRecurrence.tetranacciGamma_def, one_mul, show N - 4 + 2 = N - 2 by omega,
      show N - 4 + 1 = N - 3 by omega, ha2, ha3, ha4]
    ring
  rw [hpow, symmTransferFromSeq_def, ha1, hβ_eq, hγ_eq, hδ_eq]

/-- Equivalence between `symmAlphaExt` and the distinct-root Method B formula when `s₁ ≠ s₂`. -/
theorem symmAlphaExt_eq_methodBXiDistinct {η ζ : ℂ}
    (hne : dispersionS1 η ζ ≠ dispersionS2 η ζ) (n : ℤ) :
    symmAlphaExt η ζ n = methodBXiDistinct η ζ n := by
  have hξ : LinearRecurrence.IsSymmTetranacciSeq (dispersionS1 η ζ + dispersionS2 η ζ)
      (dispersionS1 η ζ * dispersionS2 η ζ + 2) (symmAlphaExt η ζ) := by
    have hsum := dispersionS1_add_dispersionS2 η ζ
    have hprod : dispersionS1 η ζ * dispersionS2 η ζ + 2 = ζ := by
      linear_combination dispersionS1_mul_dispersionS2 η ζ
    rw [hsum, hprod]
    exact isSymmTetranacciSeq_symmAlphaExt η ζ
  rw [methodBXiDistinct_def]
  exact LinearRecurrence.symmTetranacci_closedForm_of_ne hne hξ n

/-- Equivalence between `symmAlphaExt` and the degenerate non-parabolic Method B formula when
`s₁ = s₂` and `s₁ ^ 2 ≠ 4`. -/
theorem symmAlphaExt_eq_methodBXiDeg {η ζ : ℂ} (heq : dispersionS1 η ζ = dispersionS2 η ζ)
    (hsq : dispersionS1 η ζ ^ 2 ≠ 4) (n : ℤ) :
    symmAlphaExt η ζ n = methodBXiDeg η ζ n := by
  have hξ : LinearRecurrence.IsSymmTetranacciSeq (2 * dispersionS1 η ζ)
      (dispersionS1 η ζ ^ 2 + 2) (symmAlphaExt η ζ) := by
    have hsum : 2 * dispersionS1 η ζ = η := by
      linear_combination dispersionS1_add_dispersionS2 η ζ + heq
    have hprod : dispersionS1 η ζ ^ 2 + 2 = ζ := by
      have hm := dispersionS1_mul_dispersionS2 η ζ
      rw [← heq, ← sq] at hm
      linear_combination hm
    rw [hsum, hprod]
    exact isSymmTetranacciSeq_symmAlphaExt η ζ
  rw [methodBXiDeg_def]
  exact LinearRecurrence.symmTetranacci_closedForm_of_eq_of_sq_ne_four hsq hξ n

/-- Equivalence between `symmAlphaExt` and the parabolic Method B formula when `s₁ = s₂` and
`s₁ ^ 2 = 4`. -/
theorem symmAlphaExt_eq_methodBXiParabolic {η ζ : ℂ}
    (heq : dispersionS1 η ζ = dispersionS2 η ζ) (hsq : dispersionS1 η ζ ^ 2 = 4) (n : ℤ) :
    symmAlphaExt η ζ n = methodBXiParabolic η ζ n := by
  have hξ : LinearRecurrence.IsSymmTetranacciSeq (2 * dispersionS1 η ζ)
      (dispersionS1 η ζ ^ 2 + 2) (symmAlphaExt η ζ) := by
    have hsum : 2 * dispersionS1 η ζ = η := by
      linear_combination dispersionS1_add_dispersionS2 η ζ + heq
    have hprod : dispersionS1 η ζ ^ 2 + 2 = ζ := by
      have hm := dispersionS1_mul_dispersionS2 η ζ
      rw [← heq, ← sq] at hm
      linear_combination hm
    rw [hsum, hprod]
    exact isSymmTetranacciSeq_symmAlphaExt η ζ
  have : NeZero (12 : ℂ) := ⟨by norm_num⟩
  rw [methodBXiParabolic_def]
  exact LinearRecurrence.symmTetranacci_closedForm_of_eq_of_sq_eq_four hsq hξ n

/-- Unique Binet exponential expansion (Section 5, Eq. (31)) for `symmAlphaExt η ζ` given fixed
phases `φ₁, φ₂` with `cos φ_ν = s_ν / 2`, `s₁ ≠ s₂`, and `s_ν ^ 2 ≠ 4`. -/
theorem existsUnique_symmAlphaExt_binet {η ζ φ₁ φ₂ : ℂ}
    (hφ1 : Complex.cos φ₁ = dispersionS1 η ζ / 2)
    (hφ2 : Complex.cos φ₂ = dispersionS2 η ζ / 2)
    (hne : dispersionS1 η ζ ≠ dispersionS2 η ζ)
    (hs1 : dispersionS1 η ζ ^ 2 ≠ 4) (hs2 : dispersionS2 η ζ ^ 2 ≠ 4) :
    ∃! c : ℂ × ℂ × ℂ × ℂ, ∀ n : ℤ,
      symmAlphaExt η ζ n =
        c.1 * Complex.exp (Complex.I * φ₁ * n) +
          c.2.1 * Complex.exp (-Complex.I * φ₁ * n) +
          c.2.2.1 * Complex.exp (Complex.I * φ₂ * n) +
          c.2.2.2 * Complex.exp (-Complex.I * φ₂ * n) := by
  have h1 : 2 * Complex.cos φ₁ = dispersionS1 η ζ := by rw [hφ1]; ring
  have h2 : 2 * Complex.cos φ₂ = dispersionS2 η ζ := by rw [hφ2]; ring
  have hξ : LinearRecurrence.IsSymmTetranacciSeq (dispersionS1 η ζ + dispersionS2 η ζ)
      (dispersionS1 η ζ * dispersionS2 η ζ + 2) (symmAlphaExt η ζ) := by
    have hsum := dispersionS1_add_dispersionS2 η ζ
    have hprod : dispersionS1 η ζ * dispersionS2 η ζ + 2 = ζ := by
      linear_combination dispersionS1_mul_dispersionS2 η ζ
    rw [hsum, hprod]
    exact isSymmTetranacciSeq_symmAlphaExt η ζ
  exact LinearRecurrence.existsUnique_symmTetranacci_binet h1 h2 hne hs1 hs2 hξ

/-- Existence of Bloch phases `φ₁, φ₂` and unique Binet exponential coefficients for
`symmAlphaExt η ζ` (and hence `α(n + 5) = ξ(n)`) whenever `s₁ ≠ s₂` and `s_ν ^ 2 ≠ 4`. -/
theorem exists_symmAlphaExt_binet {η ζ : ℂ} (hne : dispersionS1 η ζ ≠ dispersionS2 η ζ)
    (hs1 : dispersionS1 η ζ ^ 2 ≠ 4) (hs2 : dispersionS2 η ζ ^ 2 ≠ 4) :
    ∃ φ₁ φ₂ : ℂ,
      Complex.cos φ₁ = dispersionS1 η ζ / 2 ∧ Complex.cos φ₂ = dispersionS2 η ζ / 2 ∧
      ∃! c : ℂ × ℂ × ℂ × ℂ, ∀ n : ℤ,
        symmAlphaExt η ζ n =
          c.1 * Complex.exp (Complex.I * φ₁ * n) +
            c.2.1 * Complex.exp (-Complex.I * φ₁ * n) +
            c.2.2.1 * Complex.exp (Complex.I * φ₂ * n) +
            c.2.2.2 * Complex.exp (-Complex.I * φ₂ * n) := by
  obtain ⟨φ₁, hφ1⟩ := Complex.cos_surjective (dispersionS1 η ζ / 2)
  obtain ⟨φ₂, hφ2⟩ := Complex.cos_surjective (dispersionS2 η ζ / 2)
  exact ⟨φ₁, φ₂, hφ1, hφ2, existsUnique_symmAlphaExt_binet hφ1 hφ2 hne hs1 hs2⟩

private lemma symmTransferFromSeq_congr (η ζ : ℂ) {ξ₁ ξ₂ : ℤ → ℂ} (h : ∀ n : ℤ, ξ₁ n = ξ₂ n)
    (T_c : Matrix (Fin 4) (Fin 4) ℂ) (N : ℕ) :
    symmTransferFromSeq η ζ ξ₁ T_c N = symmTransferFromSeq η ζ ξ₂ T_c N := by
  rw [symmTransferFromSeq_def, symmTransferFromSeq_def, h, h, h, h]

/-- Method B equals `T_c ^ N` (and Method A) in the distinct-root regime (`s₁ ≠ s₂`) for any
unimodular symmetric `4 × 4` matrix `T_c` and all `N ≥ 5`. -/
theorem unitCell_pow_methodB_distinct {T_c : Matrix (Fin 4) (Fin 4) ℂ}
    (hsym : T_c.quarticEta = T_c.quarticTau) (hdet : T_c.det = 1)
    (hne : dispersionS1 T_c.quarticEta T_c.quarticZeta ≠
      dispersionS2 T_c.quarticEta T_c.quarticZeta)
    {N : ℕ} (hN : 5 ≤ N) :
    T_c ^ N =
      symmTransferFromSeq T_c.quarticEta T_c.quarticZeta
        (methodBXiDistinct T_c.quarticEta T_c.quarticZeta) T_c N := by
  rw [unitCell_pow_eq_symmTransferFromSeq_alpha hsym hdet hN]
  exact symmTransferFromSeq_congr _ _ (symmAlphaExt_eq_methodBXiDistinct hne) T_c N

/-- Method B equals `T_c ^ N` (and Method A) in the degenerate non-parabolic regime
(`s₁ = s₂`, `s₁ ^ 2 ≠ 4`) for any unimodular symmetric `4 × 4` matrix `T_c` and all `N ≥ 5`. -/
theorem unitCell_pow_methodB_deg_nonparabolic {T_c : Matrix (Fin 4) (Fin 4) ℂ}
    (hsym : T_c.quarticEta = T_c.quarticTau) (hdet : T_c.det = 1)
    (heq : dispersionS1 T_c.quarticEta T_c.quarticZeta =
      dispersionS2 T_c.quarticEta T_c.quarticZeta)
    (hsq : dispersionS1 T_c.quarticEta T_c.quarticZeta ^ 2 ≠ 4)
    {N : ℕ} (hN : 5 ≤ N) :
    T_c ^ N =
      symmTransferFromSeq T_c.quarticEta T_c.quarticZeta
        (methodBXiDeg T_c.quarticEta T_c.quarticZeta) T_c N := by
  rw [unitCell_pow_eq_symmTransferFromSeq_alpha hsym hdet hN]
  exact symmTransferFromSeq_congr _ _ (symmAlphaExt_eq_methodBXiDeg heq hsq) T_c N

/-- Method B equals `T_c ^ N` (and Method A) in the doubly degenerate parabolic regime
(`s₁ = s₂`, `s₁ ^ 2 = 4`) for any unimodular symmetric `4 × 4` matrix `T_c` and all `N ≥ 5`. -/
theorem unitCell_pow_methodB_parabolic {T_c : Matrix (Fin 4) (Fin 4) ℂ}
    (hsym : T_c.quarticEta = T_c.quarticTau) (hdet : T_c.det = 1)
    (heq : dispersionS1 T_c.quarticEta T_c.quarticZeta =
      dispersionS2 T_c.quarticEta T_c.quarticZeta)
    (hsq : dispersionS1 T_c.quarticEta T_c.quarticZeta ^ 2 = 4)
    {N : ℕ} (hN : 5 ≤ N) :
    T_c ^ N =
      symmTransferFromSeq T_c.quarticEta T_c.quarticZeta
        (methodBXiParabolic T_c.quarticEta T_c.quarticZeta) T_c N := by
  rw [unitCell_pow_eq_symmTransferFromSeq_alpha hsym hdet hN]
  exact symmTransferFromSeq_congr _ _ (symmAlphaExt_eq_methodBXiParabolic heq hsq) T_c N

/-- Direct equivalence between Method A (`methodACoeffs`) and Method B in all three spectral
regimes for any unimodular symmetric `4 × 4` matrix `T_c` and all `N ≥ 5`. -/
theorem methodB_eq_methodA {T_c : Matrix (Fin 4) (Fin 4) ℂ}
    (hsym : T_c.quarticEta = T_c.quarticTau) (hdet : T_c.det = 1) {N : ℕ} (hN : 5 ≤ N) :
    let η := T_c.quarticEta
    let ζ := T_c.quarticZeta
    let c := methodACoeffs T_c N
    let methodA := c.1 • T_c ^ 3 - c.2.1 • T_c ^ 2 + c.2.2.1 • T_c -
      c.2.2.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    if dispersionS1 η ζ ≠ dispersionS2 η ζ then
      symmTransferFromSeq η ζ (methodBXiDistinct η ζ) T_c N = methodA
    else if dispersionS1 η ζ ^ 2 ≠ 4 then
      symmTransferFromSeq η ζ (methodBXiDeg η ζ) T_c N = methodA
    else
      symmTransferFromSeq η ζ (methodBXiParabolic η ζ) T_c N = methodA := by
  dsimp only
  have hA := (unitCell_pow_methodACoeffs T_c (show 4 ≤ N by omega)).symm
  split_ifs with hne hsq
  · rw [← unitCell_pow_methodB_distinct hsym hdet hne hN, hA]
  · rw [← unitCell_pow_methodB_deg_nonparabolic hsym hdet (not_ne_iff.mp hne) hsq hN, hA]
  · rw [← unitCell_pow_methodB_parabolic hsym hdet (not_ne_iff.mp hne) (not_ne_iff.mp hsq) hN, hA]

end MethodB

end Papers.arxiv_2403_00150
