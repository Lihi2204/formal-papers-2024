module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2408_15913.SpectralSaddlePoint

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Nonlinear Rodrigues Rotation Update and `RotateAndIntegrate`

This module formalizes Section 5.1.2 of Maxian and Donev (`arXiv:2408.15913v3`) under
standard Lean axioms: the smooth 3D Rodrigues rotation formula, its equivalence to quaternion
axis-angle rotation, infinite smoothness (`ContDiff ℝ ⊤`), global Lipschitz and quadratic Taylor
bounds around `ω = 0`, and the nonlinear `RotateAndIntegrate` fiber update with exact
inextensibility preservation and first-order kinematic consistency.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v3`),
Section 5.1.2 (lines 661--668).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Topology InnerProductSpace Nat

namespace Papers.arxiv_2408_15913

/-! ### 3. Nonlinear Rodrigues Rotation Update and `RotateAndIntegrate` -/

section RodriguesAndRotateAndIntegrate

private lemma dotProduct_self_nonneg' {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Smooth three-dimensional Rodrigues rotation of vector `τ` by rotation vector `ω` (with angle
$\theta = \|\omega\|_2$ and unit axis $\omega / \theta$ for $\omega \ne 0$, and identity at
$\omega = 0$). -/
def rodriguesRotate (τ ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if ω = 0 then τ
  else
    let θ := Real.sqrt (ω ⬝ᵥ ω)
    Real.cos θ • τ + (Real.sin θ / θ) • (ω ⨯₃ τ) +
      ((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω)

/-- Definitional unfolding of `rodriguesRotate`. -/
theorem rodriguesRotate_def (τ ω : Fin 3 → ℝ) :
    rodriguesRotate τ ω =
      if ω = 0 then τ
      else
        let θ := Real.sqrt (ω ⬝ᵥ ω)
        Real.cos θ • τ + (Real.sin θ / θ) • (ω ⨯₃ τ) +
          ((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω) := by rfl

/-- Rotation by the zero vector fixes every vector. -/
@[simp, grind =] theorem rodriguesRotate_zero_right (τ : Fin 3 → ℝ) :
    rodriguesRotate τ 0 = τ := by simp [rodriguesRotate_def]

/-- Rotating the zero vector returns zero for any rotation vector `ω`. -/
@[simp, grind =] theorem rodriguesRotate_zero_left (ω : Fin 3 → ℝ) :
    rodriguesRotate 0 ω = 0 := by
  rw [rodriguesRotate_def]
  split_ifs <;> simp

/-- Every axis vector `ω` is fixed by rotation about itself. -/
theorem rodriguesRotate_self (ω : Fin 3 → ℝ) : rodriguesRotate ω ω = ω := by
  rw [rodriguesRotate_def]
  split_ifs with h
  · rfl
  · have hdot : ω ⬝ᵥ ω ≠ 0 := fun h0 ↦ h (dotProduct_self_eq_zero.mp h0)
    dsimp only
    rw [cross_self, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hdot,
      ← add_smul, add_sub_cancel, one_smul]

/-- Linearity of `rodriguesRotate · ω` in the rotated vector `τ`. -/
theorem rodriguesRotate_add (τ₁ τ₂ ω : Fin 3 → ℝ) :
    rodriguesRotate (τ₁ + τ₂) ω = rodriguesRotate τ₁ ω + rodriguesRotate τ₂ ω := by
  rw [rodriguesRotate_def, rodriguesRotate_def, rodriguesRotate_def]
  split_ifs
  · rfl
  · simp only [smul_add, map_add, dotProduct_add, add_smul]
    abel

/-- Homogeneity of `rodriguesRotate · ω` in the rotated vector `τ`. -/
theorem rodriguesRotate_smul (c : ℝ) (τ ω : Fin 3 → ℝ) :
    rodriguesRotate (c • τ) ω = c • rodriguesRotate τ ω := by
  rw [rodriguesRotate_def, rodriguesRotate_def]
  split_ifs
  · rfl
  · simp only [map_smul, dotProduct_smul, smul_eq_mul, smul_add, smul_smul]
    module

/-- Equivalence between `rodriguesRotate τ ω` (for `ω ≠ 0`) and `Quaternion.rotMatrix` of the
unit axis-angle quaternion `Quaternion.axisAngle θ (θ⁻¹ • ω)` from
`PaperLib.Algebra.Quaternion.AttitudeRotation`. -/
theorem rodriguesRotate_eq_rotMatrix_axisAngle (τ : Fin 3 → ℝ) {ω : Fin 3 → ℝ} (hω : ω ≠ 0) :
    let θ := Real.sqrt (ω ⬝ᵥ ω)
    rodriguesRotate τ ω =
      Quaternion.rotMatrix (Quaternion.axisAngle θ (θ⁻¹ • ω)) *ᵥ τ := by
  intro θ
  have hdot_pos : 0 < ω ⬝ᵥ ω :=
    lt_of_le_of_ne (dotProduct_self_nonneg' ω)
      (Ne.symm fun h0 ↦ hω (dotProduct_self_eq_zero.mp h0))
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hdot_pos
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  have hθ_sq : θ ^ 2 = ω ⬝ᵥ ω := Real.sq_sqrt hdot_pos.le
  have hu : (θ⁻¹ • ω) ⬝ᵥ (θ⁻¹ • ω) = 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hθ_sq]
    field_simp
  rw [Quaternion.rotMatrix_axisAngle_mulVec hu θ τ, rodriguesRotate_def, ite_eq_right_iff.mpr
    (fun h ↦ False.elim (hω h))]
  dsimp only
  congr 1
  · congr 1
    have hsm : (θ⁻¹ • ω) ⨯₃ τ = θ⁻¹ • (ω ⨯₃ τ) := by simp
    rw [hsm, smul_smul, div_eq_mul_inv]
  · simp only [smul_dotProduct, smul_eq_mul, smul_smul]
    congr 1
    have hden : (1 - Real.cos (Real.sqrt (ω ⬝ᵥ ω))) / (ω ⬝ᵥ ω) = (1 - Real.cos θ) / θ ^ 2 := by
      rw [← hθ_sq, Real.sqrt_sq hθ_pos.le]
    rw [hden]
    field_simp [hθ_ne]

/-- Orthogonal inner-product preservation: `rodriguesRotate τ₁ ω ⬝ᵥ rodriguesRotate τ₂ ω =
τ₁ ⬝ᵥ τ₂` for all `τ₁, τ₂, ω : Fin 3 → ℝ`. -/
theorem dotProduct_rodriguesRotate (τ₁ τ₂ ω : Fin 3 → ℝ) :
    rodriguesRotate τ₁ ω ⬝ᵥ rodriguesRotate τ₂ ω = τ₁ ⬝ᵥ τ₂ := by
  by_cases hω : ω = 0
  · subst hω; simp
  · let θ := Real.sqrt (ω ⬝ᵥ ω)
    have hdot_pos : 0 < ω ⬝ᵥ ω :=
      lt_of_le_of_ne (dotProduct_self_nonneg' ω)
        (Ne.symm fun h0 ↦ hω (dotProduct_self_eq_zero.mp h0))
    have hθ_sq : θ ^ 2 = ω ⬝ᵥ ω := Real.sq_sqrt hdot_pos.le
    have hθ_ne : θ ≠ 0 := (Real.sqrt_pos.mpr hdot_pos).ne'
    have hu : (θ⁻¹ • ω) ⬝ᵥ (θ⁻¹ • ω) = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hθ_sq]
      field_simp
    rw [rodriguesRotate_eq_rotMatrix_axisAngle τ₁ hω, rodriguesRotate_eq_rotMatrix_axisAngle τ₂ hω]
    exact Quaternion.dotProduct_rotMatrix_mulVec (Quaternion.normSq_axisAngle hu θ) τ₁ τ₂

/-- **Exact norm preservation under Rodrigues rotation** for all `τ, ω : Fin 3 → ℝ`. -/
@[simp, grind =] theorem dotProduct_rodriguesRotate_self (τ ω : Fin 3 → ℝ) :
    rodriguesRotate τ ω ⬝ᵥ rodriguesRotate τ ω = τ ⬝ᵥ τ :=
  dotProduct_rodriguesRotate τ τ ω

/-! #### Entire Power-Series Representation, `ContDiff ℝ ⊤`, and Bounds for `rodriguesRotate` -/

private noncomputable def rodCoeff0 (n : ℕ) : ℝ := (-1 : ℝ) ^ n / ((2 * n)! : ℝ)
private noncomputable def rodCoeff1 (n : ℕ) : ℝ := (-1 : ℝ) ^ n / ((2 * n + 1)! : ℝ)
private noncomputable def rodCoeff2 (n : ℕ) : ℝ := (-1 : ℝ) ^ n / ((2 * n + 2)! : ℝ)

private noncomputable def rodSeries0 : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ rodCoeff0
private noncomputable def rodSeries1 : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ rodCoeff1
private noncomputable def rodSeries2 : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ rodCoeff2

private lemma radius_ofScalars_even_shift_top (k : ℕ) :
    (FormalMultilinearSeries.ofScalars ℝ
      (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + k)! : ℝ))).radius = ⊤ := by
  let c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((2 * n + k)! : ℝ)
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ c
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    exact div_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · have hratio : (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) =
        fun n : ℕ ↦ ((2 * (n : ℝ) + k + 1) * (2 * (n : ℝ) + k + 2))⁻¹ := by
      ext n
      simp only [c, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        Nat.abs_cast]
      have hfac : (2 * (n + 1) + k)! = (2 * n + k + 2) * (2 * n + k + 1) * (2 * n + k)! := by
        rw [show 2 * (n + 1) + k = (2 * n + k + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]; ring
      rw [hfac, Nat.cast_mul, Nat.cast_mul]
      have hf0 : ((2 * n + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1 : (2 * (n : ℝ) + k + 1) ≠ 0 := by positivity
      have h2 : (2 * (n : ℝ) + k + 2) ≠ 0 := by positivity
      field_simp [hf0, h1, h2]
      push_cast; ring
    rw [hratio]
    refine Filter.Tendsto.inv_tendsto_atTop ?_
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + k + 1)) Filter.atTop Filter.atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).atTop_add tendsto_const_nhds
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + k + 2)) Filter.atTop Filter.atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).atTop_add tendsto_const_nhds
    exact h1.atTop_mul_atTop₀ h2

private lemma contDiff_rodSum (k : ℕ) :
    ContDiff ℝ ⊤
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + k)! : ℝ))).sum := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + k)! : ℝ))
  have hrad : p.radius = ⊤ := radius_ofScalars_even_shift_top k
  have hp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := hrad ▸ p.hasFPowerSeriesOnBall (hrad ▸ by simp)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    simpa [Metric.eball_top] using hp.analyticOnNhd
  exact han.contDiff

private lemma rodSum0_sq (θ : ℝ) : rodSeries0.sum (θ ^ 2) = Real.cos θ := by
  change FormalMultilinearSeries.ofScalarsSum rodCoeff0 (θ ^ 2) = Real.cos θ
  rw [FormalMultilinearSeries.ofScalars_sum_eq, Real.cos_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [rodCoeff0, smul_eq_mul, ← pow_mul]; ring

private lemma rodSum1_sq {θ : ℝ} (hθ : θ ≠ 0) : rodSeries1.sum (θ ^ 2) = Real.sin θ / θ := by
  have hs : rodSeries1.sum (θ ^ 2) * θ = Real.sin θ := by
    change FormalMultilinearSeries.ofScalarsSum rodCoeff1 (θ ^ 2) * θ = Real.sin θ
    rw [FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_right, Real.sin_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [rodCoeff1, smul_eq_mul, pow_add, pow_one, ← pow_mul]; ring
  exact eq_div_of_mul_eq hθ hs

private lemma rodSum2_sq {θ : ℝ} (hθ : θ ≠ 0) :
    rodSeries2.sum (θ ^ 2) = (1 - Real.cos θ) / θ ^ 2 := by
  have hs : rodSeries2.sum (θ ^ 2) * θ ^ 2 = 1 - Real.cos θ := by
    change FormalMultilinearSeries.ofScalarsSum rodCoeff2 (θ ^ 2) * θ ^ 2 = 1 - Real.cos θ
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    have hsum : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * θ ^ (2 * n) / ((2 * n)! : ℝ) :=
      (Real.hasSum_cos θ).summable
    have h0 := hsum.tsum_eq_zero_add
    have hshift :
        (∑' n : ℕ, rodCoeff2 n • (θ ^ 2) ^ n) * θ ^ 2 =
          -(∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * θ ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ)) := by
      rw [← tsum_mul_right, ← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      simp only [rodCoeff2, smul_eq_mul, pow_succ, show 2 * (n + 1) = 2 * n + 2 by omega]
      ring
    rw [hshift, Real.cos_eq_tsum, h0]
    simp only [mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  exact eq_div_of_mul_eq (pow_ne_zero 2 hθ) hs

private lemma rodSum_zero (k : ℕ) :
    (FormalMultilinearSeries.ofScalars ℝ
      (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + k)! : ℝ))).sum 0 = 1 / (k ! : ℝ) := by
  change FormalMultilinearSeries.ofScalarsSum
    (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + k)! : ℝ)) (0 : ℝ) = _
  rw [FormalMultilinearSeries.ofScalarsSum_zero]
  simp

private lemma rodriguesRotate_eq_rodSeries (τ ω : Fin 3 → ℝ) :
    rodriguesRotate τ ω =
      rodSeries0.sum (ω ⬝ᵥ ω) • τ + rodSeries1.sum (ω ⬝ᵥ ω) • (ω ⨯₃ τ) +
        rodSeries2.sum (ω ⬝ᵥ ω) • ((ω ⬝ᵥ τ) • ω) := by
  by_cases hω : ω = 0
  · subst hω
    have h0 : rodSeries0.sum 0 = 1 := by
      change (FormalMultilinearSeries.ofScalars ℝ
        (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 0)! : ℝ))).sum 0 = 1
      simpa using rodSum_zero 0
    simp [h0]
  · have hdot_pos : 0 < ω ⬝ᵥ ω :=
      lt_of_le_of_ne (dotProduct_self_nonneg' ω)
        (Ne.symm fun h0 ↦ hω (dotProduct_self_eq_zero.mp h0))
    let θ := Real.sqrt (ω ⬝ᵥ ω)
    have hθ_ne : θ ≠ 0 := (Real.sqrt_pos.mpr hdot_pos).ne'
    have hθ_sq : θ ^ 2 = ω ⬝ᵥ ω := Real.sq_sqrt hdot_pos.le
    rw [rodriguesRotate_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hω h))]
    dsimp only
    change Real.cos θ • τ + (Real.sin θ / θ) • (ω ⨯₃ τ) +
        ((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω) = _
    rw [← hθ_sq, rodSum0_sq, rodSum1_sq hθ_ne, rodSum2_sq hθ_ne]

/-- **Infinite smoothness (`ContDiff ℝ ⊤`) of `rodriguesRotate τ`** on all of `Fin 3 → ℝ`. -/
theorem contDiff_rodriguesRotate (τ : Fin 3 → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rodriguesRotate τ) := by
  have hfn : rodriguesRotate τ = fun ω : Fin 3 → ℝ ↦
      rodSeries0.sum (ω ⬝ᵥ ω) • τ + rodSeries1.sum (ω ⬝ᵥ ω) • (ω ⨯₃ τ) +
        rodSeries2.sum (ω ⬝ᵥ ω) • ((ω ⬝ᵥ τ) • ω) :=
    funext (rodriguesRotate_eq_rodSeries τ)
  rw [hfn]
  let pcoord (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hdot_diff : ContDiff ℝ n (fun ω : Fin 3 → ℝ ↦ ω ⬝ᵥ ω) := by
    simp_rw [dotProduct]
    exact ContDiff.sum fun i _ ↦ (pcoord i).contDiff.mul (pcoord i).contDiff
  have htau_diff : ContDiff ℝ n (fun ω : Fin 3 → ℝ ↦ ω ⬝ᵥ τ) := by
    simp_rw [dotProduct]
    exact ContDiff.sum fun i _ ↦ (pcoord i).contDiff.mul contDiff_const
  have hcross_diff : ContDiff ℝ n (fun ω : Fin 3 → ℝ ↦ ω ⨯₃ τ) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp only [cross_apply]
    · exact ((pcoord 1).contDiff.mul contDiff_const).sub ((pcoord 2).contDiff.mul contDiff_const)
    · exact ((pcoord 2).contDiff.mul contDiff_const).sub ((pcoord 0).contDiff.mul contDiff_const)
    · exact ((pcoord 0).contDiff.mul contDiff_const).sub ((pcoord 1).contDiff.mul contDiff_const)
  have hf0 : ContDiff ℝ n (fun ω : Fin 3 → ℝ ↦ rodSeries0.sum (ω ⬝ᵥ ω)) :=
    (contDiff_rodSum 0).of_le le_top |>.comp hdot_diff
  have hf1 : ContDiff ℝ n (fun ω : Fin 3 → ℝ ↦ rodSeries1.sum (ω ⬝ᵥ ω)) :=
    (contDiff_rodSum 1).of_le le_top |>.comp hdot_diff
  have hf2 : ContDiff ℝ n (fun ω : Fin 3 → ℝ ↦ rodSeries2.sum (ω ⬝ᵥ ω)) :=
    (contDiff_rodSum 2).of_le le_top |>.comp hdot_diff
  exact ((hf0.smul contDiff_const).add (hf1.smul hcross_diff)).add
    (hf2.smul (htau_diff.smul contDiff_id))

private lemma one_sub_cos_eq_two_sin_sq (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.cos_sq_add_sin_sq (θ / 2)]

private lemma abs_one_sub_cos_le_abs (θ : ℝ) : |1 - Real.cos θ| ≤ |θ| := by
  have hpos : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  rw [abs_of_nonneg hpos, one_sub_cos_eq_two_sin_sq]
  have h1 : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  calc 2 * Real.sin (θ / 2) ^ 2
      = 2 * (|Real.sin (θ / 2)| * |Real.sin (θ / 2)|) := by rw [← sq, sq_abs]
    _ ≤ 2 * (1 * |θ / 2|) := by gcongr
    _ = |θ| := by rw [one_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring

private lemma abs_one_sub_cos_le_sq_div_two (θ : ℝ) : |1 - Real.cos θ| ≤ θ ^ 2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)), one_sub_cos_eq_two_sin_sq]
  have h2 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  rw [sq_abs, sq_abs] at h2
  calc 2 * Real.sin (θ / 2) ^ 2 ≤ 2 * (θ / 2) ^ 2 := by gcongr
    _ = θ ^ 2 / 2 := by ring

private lemma abs_sin_sub_self_le_sq {θ : ℝ} (hθ : 0 ≤ θ) : |Real.sin θ - θ| ≤ θ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t
  have hdiff : ∀ t ∈ Set.Icc 0 θ, DifferentiableAt ℝ g t := fun t _ ↦
    Real.differentiableAt_sin.sub differentiableAt_id
  have hbound : ∀ t ∈ Set.Icc 0 θ, ‖deriv g t‖ ≤ θ := fun t ht ↦ by
    have hd : deriv g t = Real.cos t - 1 := ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).deriv
    rw [hd, Real.norm_eq_abs, abs_sub_comm]
    exact (abs_one_sub_cos_le_abs t).trans
      (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hmv := (convex_Icc 0 θ).norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (Set.left_mem_Icc.mpr hθ) (Set.right_mem_Icc.mpr hθ)
  simpa [g, Real.norm_eq_abs, abs_of_nonneg hθ, sq] using hmv

private lemma abs_sin_div_sub_one_le {θ : ℝ} (hθ : 0 < θ) : |Real.sin θ / θ - 1| ≤ θ := by
  rw [show Real.sin θ / θ - 1 = (Real.sin θ - θ) / θ by field_simp [hθ.ne'], abs_div,
    abs_of_pos hθ]
  exact div_le_of_le_mul₀ hθ.le (by positivity)
    (by simpa [sq] using abs_sin_sub_self_le_sq hθ.le)

private lemma dotProduct_euc_norm (u v : Fin 3 → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hcs := real_inner_mul_inner_self_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have h1 : ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have h2 : ⟪WithLp.toLp 2 u, WithLp.toLp 2 u⟫_ℝ = u ⬝ᵥ u := by
    rw [EuclideanSpace.inner_toLp_toLp]; rfl
  have h3 : ⟪WithLp.toLp 2 v, WithLp.toLp 2 v⟫_ℝ = v ⬝ᵥ v := by
    rw [EuclideanSpace.inner_toLp_toLp]; rfl
  rw [h1, h2, h3] at hcs
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (dotProduct_self_nonneg' u), Real.sq_sqrt (dotProduct_self_nonneg' v)]
    linarith [sq (u ⬝ᵥ v)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

private lemma sqrt_dotProduct_self_le_norm (u : Fin 3 → ℝ) :
    Real.sqrt (u ⬝ᵥ u) ≤ 2 * ‖u‖ := by
  have hsum : u ⬝ᵥ u ≤ 3 * ‖u‖ ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]
    have h0 : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp (norm_le_pi_norm u 0)).1
        (abs_le.mp (norm_le_pi_norm u 0)).2
    have h1 : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp (norm_le_pi_norm u 1)).1
        (abs_le.mp (norm_le_pi_norm u 1)).2
    have h2 : u 2 ^ 2 ≤ ‖u‖ ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp (norm_le_pi_norm u 2)).1
        (abs_le.mp (norm_le_pi_norm u 2)).2
    linarith [sq (u 0), sq (u 1), sq (u 2)]
  calc Real.sqrt (u ⬝ᵥ u) ≤ Real.sqrt (4 * ‖u‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖u‖])
    _ = 2 * ‖u‖ := by
        rw [show (4 : ℝ) * ‖u‖ ^ 2 = (2 * ‖u‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private lemma norm_le_sqrt_dotProduct_self (u : Fin 3 → ℝ) :
    ‖u‖ ≤ Real.sqrt (u ⬝ᵥ u) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hi : u i ^ 2 ≤ u ⬝ᵥ u := by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (f := fun j ↦ u j * u j) (fun j _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hi

private lemma norm_cross_le (ω τ : Fin 3 → ℝ) : ‖ω ⨯₃ τ‖ ≤ 2 * ‖ω‖ * ‖τ‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hω : ∀ j, |ω j| ≤ ‖ω‖ := fun j ↦ norm_le_pi_norm ω j
  have hτ : ∀ j, |τ j| ≤ ‖τ‖ := fun j ↦ norm_le_pi_norm τ j
  fin_cases i <;> simp only [Real.norm_eq_abs, cross_apply]
  · calc |ω 1 * τ 2 - ω 2 * τ 1| ≤ |ω 1 * τ 2| + |ω 2 * τ 1| := abs_sub _ _
      _ = |ω 1| * |τ 2| + |ω 2| * |τ 1| := by simp [abs_mul]
      _ ≤ ‖ω‖ * ‖τ‖ + ‖ω‖ * ‖τ‖ := by
          gcongr <;> [exact hω 1; exact hτ 2; exact hω 2; exact hτ 1]
      _ = 2 * ‖ω‖ * ‖τ‖ := by ring
  · calc |ω 2 * τ 0 - ω 0 * τ 2| ≤ |ω 2 * τ 0| + |ω 0 * τ 2| := abs_sub _ _
      _ = |ω 2| * |τ 0| + |ω 0| * |τ 2| := by simp [abs_mul]
      _ ≤ ‖ω‖ * ‖τ‖ + ‖ω‖ * ‖τ‖ := by
          gcongr <;> [exact hω 2; exact hτ 0; exact hω 0; exact hτ 2]
      _ = 2 * ‖ω‖ * ‖τ‖ := by ring
  · calc |ω 0 * τ 1 - ω 1 * τ 0| ≤ |ω 0 * τ 1| + |ω 1 * τ 0| := abs_sub _ _
      _ = |ω 0| * |τ 1| + |ω 1| * |τ 0| := by simp [abs_mul]
      _ ≤ ‖ω‖ * ‖τ‖ + ‖ω‖ * ‖τ‖ := by
          gcongr <;> [exact hω 0; exact hτ 1; exact hω 1; exact hτ 0]
      _ = 2 * ‖ω‖ * ‖τ‖ := by ring

/-- Global first-order Lipschitz bound for `rodriguesRotate τ` around `ω = 0`. -/
theorem norm_rodriguesRotate_sub_self_le (τ ω : Fin 3 → ℝ) :
    ‖rodriguesRotate τ ω - τ‖ ≤ 8 * ‖τ‖ * ‖ω‖ := by
  by_cases hω : ω = 0
  · subst hω; simp
  · have hdot_pos : 0 < ω ⬝ᵥ ω :=
      lt_of_le_of_ne (dotProduct_self_nonneg' ω)
        (Ne.symm (fun h0 ↦ hω (dotProduct_self_eq_zero.mp h0)))
    let θ := Real.sqrt (ω ⬝ᵥ ω)
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hdot_pos
    have hθ_sq : θ ^ 2 = ω ⬝ᵥ ω := Real.sq_sqrt hdot_pos.le
    have hθ_le : θ ≤ 2 * ‖ω‖ := sqrt_dotProduct_self_le_norm ω
    have hτ_le : Real.sqrt (τ ⬝ᵥ τ) ≤ 2 * ‖τ‖ := sqrt_dotProduct_self_le_norm τ
    have hsub : rodriguesRotate τ ω - τ =
        (Real.cos θ - 1) • τ + (Real.sin θ / θ) • (ω ⨯₃ τ) +
          ((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω) := by
      rw [rodriguesRotate_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hω h))]
      dsimp only
      simp only [sub_smul, one_smul]; abel
    rw [hsub]
    have h1 : ‖(Real.cos θ - 1) • τ‖ ≤ 2 * ‖τ‖ * ‖ω‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      have h1c : |1 - Real.cos θ| ≤ θ := by
        simpa only [abs_of_pos hθ_pos] using abs_one_sub_cos_le_abs θ
      calc |1 - Real.cos θ| * ‖τ‖ ≤ θ * ‖τ‖ := mul_le_mul_of_nonneg_right h1c (norm_nonneg _)
        _ ≤ (2 * ‖ω‖) * ‖τ‖ := by gcongr
        _ = 2 * ‖τ‖ * ‖ω‖ := by ring
    have h2 : ‖(Real.sin θ / θ) • (ω ⨯₃ τ)‖ ≤ 2 * ‖τ‖ * ‖ω‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hθ_pos]
      have hsinc : |Real.sin θ| / θ ≤ 1 :=
        (div_le_one hθ_pos).mpr (by simpa [abs_of_pos hθ_pos] using Real.abs_sin_le_abs (x := θ))
      calc (|Real.sin θ| / θ) * ‖ω ⨯₃ τ‖ ≤ 1 * (2 * ‖ω‖ * ‖τ‖) :=
            mul_le_mul hsinc (norm_cross_le ω τ) (norm_nonneg _) (by norm_num)
        _ = 2 * ‖τ‖ * ‖ω‖ := by ring
    have h3 : ‖((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω)‖ ≤ 4 * ‖τ‖ * ‖ω‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
        abs_of_pos hdot_pos]
      have hω_le_θ : ‖ω‖ ≤ θ := norm_le_sqrt_dotProduct_self ω
      have hdot_le : |ω ⬝ᵥ τ| ≤ θ * (2 * ‖τ‖) :=
        (dotProduct_euc_norm ω τ).trans (mul_le_mul_of_nonneg_left hτ_le hθ_pos.le)
      have h1c : |1 - Real.cos θ| ≤ θ := by
        simpa only [abs_of_pos hθ_pos] using abs_one_sub_cos_le_abs θ
      calc (|1 - Real.cos θ| / (ω ⬝ᵥ ω)) * (|ω ⬝ᵥ τ| * ‖ω‖)
          ≤ (θ / θ ^ 2) * (θ * (2 * ‖τ‖) * θ) := by
            rw [← hθ_sq]
            refine mul_le_mul (div_le_div_of_nonneg_right h1c (sq_nonneg θ))
              (mul_le_mul hdot_le hω_le_θ (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = θ * (2 * ‖τ‖) := by field_simp [hθ_pos.ne']
        _ ≤ (2 * ‖ω‖) * (2 * ‖τ‖) := by gcongr
        _ = 4 * ‖τ‖ * ‖ω‖ := by ring
    have h12 : ‖(Real.cos θ - 1) • τ + (Real.sin θ / θ) • (ω ⨯₃ τ)‖ ≤
        ‖(Real.cos θ - 1) • τ‖ + ‖(Real.sin θ / θ) • (ω ⨯₃ τ)‖ := norm_add_le _ _
    calc ‖(Real.cos θ - 1) • τ + (Real.sin θ / θ) • (ω ⨯₃ τ) +
          ((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω)‖
        ≤ ‖(Real.cos θ - 1) • τ + (Real.sin θ / θ) • (ω ⨯₃ τ)‖ +
          ‖((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω)‖ := norm_add_le _ _
      _ ≤ (2 * ‖τ‖ * ‖ω‖ + 2 * ‖τ‖ * ‖ω‖) + 4 * ‖τ‖ * ‖ω‖ := by linarith
      _ = 8 * ‖τ‖ * ‖ω‖ := by ring

/-- Global quadratic first-order Taylor error bound for `rodriguesRotate τ` at `ω = 0`. -/
theorem norm_rodriguesRotate_sub_taylor1_le (τ ω : Fin 3 → ℝ) :
    ‖rodriguesRotate τ ω - τ - (ω ⨯₃ τ)‖ ≤ 18 * ‖τ‖ * ‖ω‖ ^ 2 := by
  by_cases hω : ω = 0
  · subst hω; simp
  · have hdot_pos : 0 < ω ⬝ᵥ ω :=
      lt_of_le_of_ne (dotProduct_self_nonneg' ω)
        (Ne.symm (fun h0 ↦ hω (dotProduct_self_eq_zero.mp h0)))
    let θ := Real.sqrt (ω ⬝ᵥ ω)
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hdot_pos
    have hθ_sq : θ ^ 2 = ω ⬝ᵥ ω := Real.sq_sqrt hdot_pos.le
    have hθ_le : θ ≤ 2 * ‖ω‖ := sqrt_dotProduct_self_le_norm ω
    have hτ_le : Real.sqrt (τ ⬝ᵥ τ) ≤ 2 * ‖τ‖ := sqrt_dotProduct_self_le_norm τ
    have hsub : rodriguesRotate τ ω - τ - (ω ⨯₃ τ) =
        (Real.cos θ - 1) • τ + (Real.sin θ / θ - 1) • (ω ⨯₃ τ) +
          ((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω) := by
      rw [rodriguesRotate_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hω h))]
      dsimp only
      simp only [sub_smul, one_smul]; abel
    rw [hsub]
    have h1 : ‖(Real.cos θ - 1) • τ‖ ≤ 2 * ‖τ‖ * ‖ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      calc |1 - Real.cos θ| * ‖τ‖ ≤ (θ ^ 2 / 2) * ‖τ‖ := by
            gcongr; exact abs_one_sub_cos_le_sq_div_two θ
        _ ≤ ((2 * ‖ω‖) ^ 2 / 2) * ‖τ‖ := by gcongr
        _ = 2 * ‖τ‖ * ‖ω‖ ^ 2 := by ring
    have h2 : ‖(Real.sin θ / θ - 1) • (ω ⨯₃ τ)‖ ≤ 4 * ‖τ‖ * ‖ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.sin θ / θ - 1| * ‖ω ⨯₃ τ‖
          ≤ θ * (2 * ‖ω‖ * ‖τ‖) :=
            mul_le_mul (abs_sin_div_sub_one_le hθ_pos) (norm_cross_le ω τ) (norm_nonneg _)
              hθ_pos.le
        _ ≤ (2 * ‖ω‖) * (2 * ‖ω‖ * ‖τ‖) := by gcongr
        _ = 4 * ‖τ‖ * ‖ω‖ ^ 2 := by ring
    have h3 : ‖((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω)‖ ≤ 12 * ‖τ‖ * ‖ω‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hdot_pos]
      have h1cos : |1 - Real.cos θ| / (ω ⬝ᵥ ω) ≤ 1 / 2 := by
        rw [← hθ_sq, div_le_div_iff₀ (sq_pos_of_pos hθ_pos) two_pos]
        linarith [abs_one_sub_cos_le_sq_div_two θ]
      have hdot_le : |ω ⬝ᵥ τ| ≤ 4 * ‖ω‖ * ‖τ‖ := by
        have hdot0 : |ω ⬝ᵥ τ| ≤ (2 * ‖ω‖) * (2 * ‖τ‖) :=
          (dotProduct_euc_norm ω τ).trans (mul_le_mul hθ_le hτ_le (Real.sqrt_nonneg _)
            (by positivity))
        linarith
      calc (|1 - Real.cos θ| / (ω ⬝ᵥ ω)) * (|ω ⬝ᵥ τ| * ‖ω‖)
          ≤ (1 / 2) * (4 * ‖ω‖ * ‖τ‖ * ‖ω‖) :=
            mul_le_mul h1cos (mul_le_mul_of_nonneg_right hdot_le (norm_nonneg _))
              (by positivity) (by positivity)
        _ = 2 * ‖τ‖ * ‖ω‖ ^ 2 := by ring
        _ ≤ 12 * ‖τ‖ * ‖ω‖ ^ 2 := by nlinarith [norm_nonneg τ, sq_nonneg ‖ω‖]
    have h12 : ‖(Real.cos θ - 1) • τ + (Real.sin θ / θ - 1) • (ω ⨯₃ τ)‖ ≤
        ‖(Real.cos θ - 1) • τ‖ + ‖(Real.sin θ / θ - 1) • (ω ⨯₃ τ)‖ := norm_add_le _ _
    calc ‖(Real.cos θ - 1) • τ + (Real.sin θ / θ - 1) • (ω ⨯₃ τ) +
          ((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω)‖
        ≤ ‖(Real.cos θ - 1) • τ + (Real.sin θ / θ - 1) • (ω ⨯₃ τ)‖ +
          ‖((1 - Real.cos θ) / (ω ⬝ᵥ ω)) • ((ω ⬝ᵥ τ) • ω)‖ := norm_add_le _ _
      _ ≤ (2 * ‖τ‖ * ‖ω‖ ^ 2 + 4 * ‖τ‖ * ‖ω‖ ^ 2) + 12 * ‖τ‖ * ‖ω‖ ^ 2 := by linarith
      _ = 18 * ‖τ‖ * ‖ω‖ ^ 2 := by ring

/-- Exact Fréchet derivative of `rodriguesRotate τ` at `ω = 0`:
`dω ↦ -(τ ⨯₃ dω) = dω ⨯₃ τ`. -/
theorem hasFDerivAt_rodriguesRotate_zero (τ : Fin 3 → ℝ) :
    HasFDerivAt (rodriguesRotate τ)
      (-(TauCeti.crossProductMatrix ℝ τ).mulVecLin.toContinuousLinearMap) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have heval : ∀ ω : Fin 3 → ℝ,
      (-(TauCeti.crossProductMatrix ℝ τ).mulVecLin.toContinuousLinearMap) ω = ω ⨯₃ τ := fun ω ↦ by
    rw [neg_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, TauCeti.crossProductMatrix_mulVec, ← cross_anticomm, neg_neg]
  by_cases hτ : ‖τ‖ = 0
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hτ0 : τ = 0 := norm_eq_zero.mp hτ
    subst hτ0
    simp only [zero_add, rodriguesRotate_zero_left]
    rw [heval ω]
    simp only [map_zero, sub_self, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg ω)
  · have hτ_pos : 0 < ‖τ‖ := lt_of_le_of_ne (norm_nonneg τ) (Ne.symm hτ)
    have hr : 0 < c / (18 * ‖τ‖) := div_pos hc (mul_pos (by norm_num) hτ_pos)
    refine Metric.eventually_nhds_iff.mpr ⟨c / (18 * ‖τ‖), hr, fun {ω} hω ↦ ?_⟩
    rw [dist_zero_right] at hω
    have hbnd := norm_rodriguesRotate_sub_taylor1_le τ ω
    rw [zero_add, rodriguesRotate_zero_right, heval]
    calc ‖rodriguesRotate τ ω - τ - (ω ⨯₃ τ)‖
        ≤ 18 * ‖τ‖ * ‖ω‖ ^ 2 := hbnd
      _ = (18 * ‖τ‖ * ‖ω‖) * ‖ω‖ := by ring
      _ ≤ (18 * ‖τ‖ * (c / (18 * ‖τ‖))) * ‖ω‖ := by gcongr
      _ = c * ‖ω‖ := by field_simp [hτ]

/-- First-order directional derivative of `rodriguesRotate τ (dt • Ω)` at `dt = 0`:
`(d/dt)|_{t=0} rodriguesRotate τ (t • Ω) = Ω ⨯₃ τ`. -/
theorem hasDerivAt_rodriguesRotate_smul (τ Ω : Fin 3 → ℝ) :
    HasDerivAt (fun dt : ℝ ↦ rodriguesRotate τ (dt • Ω)) (Ω ⨯₃ τ) 0 := by
  have hrod : HasFDerivAt (rodriguesRotate τ)
      (-(TauCeti.crossProductMatrix ℝ τ).mulVecLin.toContinuousLinearMap) ((0 : ℝ) • Ω) := by
    rw [zero_smul]
    exact hasFDerivAt_rodriguesRotate_zero τ
  have hcomp := hrod.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const Ω)
  have hval : (-(TauCeti.crossProductMatrix ℝ τ).mulVecLin.toContinuousLinearMap) Ω = Ω ⨯₃ τ := by
    rw [neg_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, TauCeti.crossProductMatrix_mulVec, ← cross_anticomm, neg_neg]
  simpa only [Function.comp_def, id_eq, one_smul, hval] using hcomp

/-- Full nonlinear update $\mathrm{RotateAndIntegrate}(\boldsymbol{\mathcal{X}},
\boldsymbol{\tau}, \mathbf{X}_{\mathrm{MP}}, \boldsymbol{\delta})$ rotating each tangent vector
$\boldsymbol{\tau}_p$ by $\boldsymbol{\delta}_p^{\Omega}$, translating the midpoint
$\mathbf{X}_{\mathrm{MP}}$ by $\boldsymbol{\delta}^{\mathrm{MP}}$, and integrating via
$\boldsymbol{\mathcal{X}}$. -/
def rotateAndIntegrate {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (δ : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    (Fin N → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin (N + 1) × Fin 3 → ℝ) :=
  let τ_new : Fin N → Fin 3 → ℝ := fun p ↦ rodriguesRotate (τ p) (fun i ↦ δ (Sum.inl (p, i)))
  let Xmp_new : Fin 3 → ℝ := Xmp + (fun i ↦ δ (Sum.inr i))
  let X_new : Fin (N + 1) × Fin 3 → ℝ := 𝒳 *ᵥ Sum.elim (fun q ↦ τ_new q.1 q.2) Xmp_new
  (τ_new, Xmp_new, X_new)

/-- Position projection of `rotateAndIntegrate`. -/
def rotateAndIntegratePos {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ)
    (δ : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    Fin (N + 1) × Fin 3 → ℝ :=
  (rotateAndIntegrate 𝒳 τ Xmp δ).2.2

/-- Definitional unfolding of `rotateAndIntegrate`. -/
theorem rotateAndIntegrate_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ) (δ : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    rotateAndIntegrate 𝒳 τ Xmp δ =
      let τ_new : Fin N → Fin 3 → ℝ := fun p ↦ rodriguesRotate (τ p) (fun i ↦ δ (Sum.inl (p, i)))
      let Xmp_new : Fin 3 → ℝ := Xmp + (fun i ↦ δ (Sum.inr i))
      (τ_new, Xmp_new, 𝒳 *ᵥ Sum.elim (fun q ↦ τ_new q.1 q.2) Xmp_new) := by rfl

/-- Definitional unfolding of `rotateAndIntegratePos`. -/
theorem rotateAndIntegratePos_def {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ) (δ : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    rotateAndIntegratePos 𝒳 τ Xmp δ =
      𝒳 *ᵥ Sum.elim (fun q ↦ rodriguesRotate (τ q.1) (fun i ↦ δ (Sum.inl (q.1, i))) q.2)
        (Xmp + (fun i ↦ δ (Sum.inr i))) := by rfl

/-- At zero increment `δ = 0`, `rotateAndIntegrate` returns `(τ, Xmp, 𝒳 *ᵥ (τ ⊕ Xmp))`. -/
@[simp, grind =] theorem rotateAndIntegrate_zero {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ) :
    rotateAndIntegrate 𝒳 τ Xmp 0 =
      (τ, Xmp, 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp) := by
  have hz : (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 := rfl
  simp [rotateAndIntegrate_def, hz]

/-- At zero increment `δ = 0`, `rotateAndIntegratePos` returns `𝒳 *ᵥ (τ ⊕ Xmp)`. -/
@[simp, grind =] theorem rotateAndIntegratePos_zero {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ) :
    rotateAndIntegratePos 𝒳 τ Xmp 0 = 𝒳 *ᵥ Sum.elim (fun q ↦ τ q.1 q.2) Xmp := by
  have hz : (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 := rfl
  simp [rotateAndIntegratePos_def, hz]

/-- **Exact inextensibility preservation of `rotateAndIntegrate`.**
Whenever every input tangent vector has unit norm (`τ p ⬝ᵥ τ p = 1`), the updated tangent vectors
produced by `rotateAndIntegrate 𝒳 τ Xmp δ` have exact unit norm identically for every `δ` (and in
particular for every `δ = dt • α`). -/
theorem rotateAndIntegrate_unit_tangents {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    {τ : Fin N → Fin 3 → ℝ} (hτ : ∀ p : Fin N, τ p ⬝ᵥ τ p = 1) (Xmp : Fin 3 → ℝ)
    (δ : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) (p : Fin N) :
    (rotateAndIntegrate 𝒳 τ Xmp δ).1 p ⬝ᵥ (rotateAndIntegrate 𝒳 τ Xmp δ).1 p = 1 := by
  simp only [rotateAndIntegrate_def, dotProduct_rodriguesRotate_self]
  exact hτ p

/-- **First-order kinematic consistency of `rotateAndIntegratePos` at `dt = 0`**:
`(d/dt)|_{t=0} rotateAndIntegratePos 𝒳 τ Xmp (t • α) = kinematicMatrix 𝒳 τ *ᵥ α`. -/
theorem hasDerivAt_rotateAndIntegratePos_smul {N : ℕ}
    (𝒳 : Matrix (Fin (N + 1) × Fin 3) ((Fin N × Fin 3) ⊕ Fin 3) ℝ)
    (τ : Fin N → Fin 3 → ℝ) (Xmp : Fin 3 → ℝ) (α : (Fin N × Fin 3) ⊕ Fin 3 → ℝ) :
    HasDerivAt (fun dt : ℝ ↦ rotateAndIntegratePos 𝒳 τ Xmp (dt • α))
      (kinematicMatrix 𝒳 τ *ᵥ α) 0 := by
  let Ω : Fin N × Fin 3 → ℝ := fun q ↦ α (Sum.inl q)
  let Ump : Fin 3 → ℝ := fun i ↦ α (Sum.inr i)
  have hα : α = Sum.elim Ω Ump := by ext (q | i) <;> rfl
  let u : ℝ → ((Fin N × Fin 3) ⊕ Fin 3 → ℝ) := fun dt ↦
    Sum.elim (fun q ↦ rodriguesRotate (τ q.1) (dt • fun i ↦ Ω (q.1, i)) q.2) (Xmp + dt • Ump)
  have hu_coord : ∀ r : (Fin N × Fin 3) ⊕ Fin 3,
      HasDerivAt (fun dt ↦ u dt r)
        (Sum.elim (-(crossBlockMatrix τ *ᵥ Ω)) Ump r) 0 := by
    rintro (⟨p, j⟩ | i)
    · have hrod := hasDerivAt_pi.mp (hasDerivAt_rodriguesRotate_smul (τ p) (fun i ↦ Ω (p, i))) j
      have hneg : ((fun i ↦ Ω (p, i)) ⨯₃ τ p) j =
          (-(crossBlockMatrix τ *ᵥ Ω)) (p, j) := by
        simp only [Pi.neg_apply, crossBlockMatrix_mulVec]
        rw [← cross_anticomm, Pi.neg_apply]
      simpa only [u, Sum.elim_inl, hneg] using hrod
    · have hmp : HasDerivAt (fun dt : ℝ ↦ Xmp i + dt * Ump i) (Ump i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Ump i)).const_add (Xmp i)
      simpa only [u, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hmp
  have hu : HasDerivAt u (Sum.elim (-(crossBlockMatrix τ *ᵥ Ω)) Ump) 0 :=
    hasDerivAt_pi.mpr hu_coord
  have hX : HasDerivAt (fun dt : ℝ ↦ 𝒳 *ᵥ u dt)
      (𝒳 *ᵥ Sum.elim (-(crossBlockMatrix τ *ᵥ Ω)) Ump) 0 := by
    have hcomp := (𝒳.mulVecLin.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 hu
    simpa [Function.comp_def] using hcomp
  have hpos_eq : (fun dt : ℝ ↦ rotateAndIntegratePos 𝒳 τ Xmp (dt • α)) =
      fun dt : ℝ ↦ 𝒳 *ᵥ u dt := by
    ext dt (⟨p, j⟩ | i)
    · rfl
    · simp only [rotateAndIntegratePos_def, u]; rfl
  have hkin_eq : 𝒳 *ᵥ Sum.elim (-(crossBlockMatrix τ *ᵥ Ω)) Ump = kinematicMatrix 𝒳 τ *ᵥ α := by
    conv_rhs => rw [hα, kinematicMatrix_mulVec_sumElim]
  rw [hpos_eq]
  exact hkin_eq ▸ hX

end RodriguesAndRotateAndIntegrate

end Papers.arxiv_2408_15913
