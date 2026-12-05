/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Bonavia, S. Chockalingam, T. Cohen,
   "On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit",
   arXiv:2411.04948 (v1), https://arxiv.org/abs/2411.04948. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04948.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases

/-!
# Isomorphic Growth Limit for General Ellipsoidal Inclusions

Formalizes Sections 4.1–4.2 (asymptotic kinematics and free energy, Eqs. (40)–(42)) and
Appendix B (Eqs. (B.1a)–(B.5)) of Bonavia, Chockalingam, and Cohen (`arXiv:2411.04948v1`),
covering the large-growth (`Δ → ∞`) isomorphic limit kinematics, elastic invariants, ellipsoidal
volume integration, asymptotic energy limit, and the Eq. (B.4b) counterexample in Appendix B.

## Main results

* `Papers.arxiv_2411_04948.hasDerivAt_log_isoMatrixAlpha`,
  `Papers.arxiv_2411_04948.tendsto_isoMatrixAlpha_div_self`,
  `Papers.arxiv_2411_04948.tendsto_matrixAlphaODE_ratio_iso`,
  `Papers.arxiv_2411_04948.tendsto_isoMatrixAlpha_rescaled`,
  `Papers.arxiv_2411_04948.isoFullset_logDerivs_zero`,
  `Papers.arxiv_2411_04948.isoInclusionAlpha_totIncomp`,
  `Papers.arxiv_2411_04948.isoMatrixAlpha_totIncomp`: asymptotic radial kinematics, ODE
  integrand equivalence (Eq. (40)), and constant-aspect-ratio identities (Eqs. (41a)–(41c)).
* `Papers.arxiv_2411_04948.tensorInvariant1_isoInclusion`,
  `Papers.arxiv_2411_04948.isoInclusion_deformGrad_eq`,
  `Papers.arxiv_2411_04948.deformationMatrix_isoMatrixDeform_eq`,
  `Papers.arxiv_2411_04948.tensorInvariant1_isoMatrixFe_eq`: inclusion and corrected
  quadratic matrix elastic invariants.
* `Papers.arxiv_2411_04948.erratum2_printedI1MatIso_ne`: witness refuting the printed linear
  `X₁ X₂` invariant in Appendix B, Eq. (B.4b).
* `Papers.arxiv_2411_04948.isoBox₃`, `Papers.arxiv_2411_04948.isoBox₃_def`,
  `Papers.arxiv_2411_04948.volumeIntegral_isoMatrix_eq`,
  `Papers.arxiv_2411_04948.isoMatrixEnergy_eq_radial_integral`,
  `Papers.arxiv_2411_04948.isoMatrixEnergy_closed_form`,
  `Papers.arxiv_2411_04948.tendsto_normalized_isoTotalEnergy`: 3D ellipsoidal volume
  integration (Eq. (B.2)), 1D radial reduction (Eq. (B.5)), and `Δ → ∞` convergence to
  `isoPsiTotal` (Eq. (42)).
-/

public section

namespace Papers.arxiv_2411_04948

noncomputable section

open MeasureTheory Filter Set Real Matrix
open scoped Topology Interval

private lemma rpow_one_third_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← rpow_natCast _ 2, ← rpow_mul hx]; norm_num

private def diagCLE (d : Fin 3 → ℝ) (hd : ∀ j, d j ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ d j * x j
      invFun := fun y ↦ WithLp.toLp 2 fun j ↦ y j / d j
      left_inv := fun x ↦ by ext j; simp [mul_div_cancel_left₀ _ (hd j)]
      right_inv := fun y ↦ by ext j; simp [mul_div_cancel₀ _ (hd j)]
      map_add' := fun x y ↦ by ext j; simp [mul_add]
      map_smul' := fun c x ↦ by ext j; simp [mul_left_comm] }

private lemma diagCLE_apply (d : Fin 3 → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : diagCLE d hd x j = d j * x j := rfl

private lemma diagCLE_symm_apply (d : Fin 3 → ℝ) (hd : ∀ j, d j ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : (diagCLE d hd).symm y j = y j / d j := rfl

private def e3MeasEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × ℝ × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private lemma volume_preserving_e3 :
    MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2)))
      volume (volume.prod (volume.prod volume)) := by
  rw [show (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2))) = e3MeasEquiv by ext w <;> rfl]
  exact ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).comp (PiLp.volume_preserving_ofLp (Fin 3)))

private lemma e3_measurableEmbedding :
    MeasurableEmbedding (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2))) := by
  rw [show (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2))) = e3MeasEquiv by ext w <;> rfl]
  exact e3MeasEquiv.measurableEmbedding

private lemma volume_preserving_e3_lvu :
    MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 2, w 1)))
      volume (volume.prod (volume.prod volume)) :=
  ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_e3

private lemma e3_lvu_measurableEmbedding :
    MeasurableEmbedding (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 2, w 1))) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)).measurableEmbedding.comp
    e3_measurableEmbedding

/-! ### 1. Isomorphic Limit Kinematics -/

/-- Matrix radial parameter `α(Λ) = (Λ³ + Δ / (φ₂ φ₃))^(1/3)` in the isomorphic limit. -/
def isoMatrixAlpha (Δ φ₂ φ₃ Λ : ℝ) : ℝ :=
  (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `isoMatrixAlpha`. -/
theorem isoMatrixAlpha_def (Δ φ₂ φ₃ Λ : ℝ) :
    isoMatrixAlpha Δ φ₂ φ₃ Λ = (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) := by rfl

/-- Inclusion radial parameter `α(Λ) = λ* (Φ₀₂ Φ₀₃ / (φ₂ φ₃))^(1/3) Λ` in the isomorphic
limit. -/
def isoInclusionAlpha (lamStar Φ₀₂ Φ₀₃ φ₂ φ₃ Λ : ℝ) : ℝ :=
  lamStar * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) * Λ

/-- Definitional unfolding of `isoInclusionAlpha`. -/
theorem isoInclusionAlpha_def (lamStar Φ₀₂ Φ₀₃ φ₂ φ₃ Λ : ℝ) :
    isoInclusionAlpha lamStar Φ₀₂ Φ₀₃ φ₂ φ₃ Λ =
      lamStar * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) * Λ := by rfl

theorem isoMatrixAlpha_pos {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 < Λ) : 0 < isoMatrixAlpha Δ φ₂ φ₃ Λ := by
  rw [isoMatrixAlpha_def]; exact rpow_pos_of_pos (by positivity) _

theorem hasDerivAt_isoMatrixAlpha {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 < Λ) :
    HasDerivAt (isoMatrixAlpha Δ φ₂ φ₃)
      (Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)) Λ := by
  have hu : 0 < Λ ^ 3 + Δ / (φ₂ * φ₃) := by positivity
  refine ((Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hu.ne')).comp Λ
    ((hasDerivAt_pow 3 Λ).add_const (Δ / (φ₂ * φ₃)))).congr_deriv ?_
  norm_num; ring

theorem deriv_isoMatrixAlpha {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 < Λ) :
    deriv (isoMatrixAlpha Δ φ₂ φ₃) Λ = Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ) :=
  (hasDerivAt_isoMatrixAlpha hΔ hφ₂ hφ₃ hΛ).deriv

theorem deriv_isoMatrixAlpha_div {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 < Λ) :
    deriv (isoMatrixAlpha Δ φ₂ φ₃) Λ / isoMatrixAlpha Δ φ₂ φ₃ Λ =
      (φ₂ * φ₃ * Λ ^ 2) / (Δ + φ₂ * φ₃ * Λ ^ 3) := by
  have hu : 0 < Λ ^ 3 + Δ / (φ₂ * φ₃) := by positivity
  rw [deriv_isoMatrixAlpha hΔ hφ₂ hφ₃ hΛ, isoMatrixAlpha_def]
  have hr : (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ) / (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) =
      (Λ ^ 3 + Δ / (φ₂ * φ₃))⁻¹ := by
    rw [← rpow_sub hu]; norm_num [rpow_neg_one]
  rw [mul_div_assoc, hr, ← div_eq_mul_inv]; field_simp; ring

theorem hasDerivAt_log_isoMatrixAlpha {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 < Λ) :
    HasDerivAt (fun x ↦ Real.log (isoMatrixAlpha Δ φ₂ φ₃ x))
      ((φ₂ * φ₃ * Λ ^ 2) / (Δ + φ₂ * φ₃ * Λ ^ 3)) Λ :=
  ((hasDerivAt_isoMatrixAlpha hΔ hφ₂ hφ₃ hΛ).log
    (isoMatrixAlpha_pos hΔ hφ₂ hφ₃ hΛ).ne').congr_deriv <| by
    rw [← deriv_isoMatrixAlpha hΔ hφ₂ hφ₃ hΛ]; exact deriv_isoMatrixAlpha_div hΔ hφ₂ hφ₃ hΛ

theorem isoMatrixAlpha_incomp {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 < Λ) :
    (isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ) ^ 2 * deriv (isoMatrixAlpha Δ φ₂ φ₃) Λ = 1 := by
  have hu : 0 < Λ ^ 3 + Δ / (φ₂ * φ₃) := by positivity
  rw [deriv_isoMatrixAlpha hΔ hφ₂ hφ₃ hΛ, isoMatrixAlpha_def, div_pow]
  have hmul : ((Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) ^ 2 *
      (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ) = 1 := by
    rw [← rpow_natCast _ 2, ← rpow_mul hu.le, ← rpow_add hu]; norm_num
  trans (((Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) ^ 2 *
      (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)) * (Λ ^ 2 / Λ ^ 2)
  · ring
  · rw [hmul, div_self (pow_ne_zero 2 hΛ.ne'), mul_one]

theorem tendsto_isoMatrixAlpha_div_self (Δ φ₂ φ₃ : ℝ) :
    Tendsto (fun Λ ↦ isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ) atTop (𝓝 1) := by
  have hpow : Tendsto (fun Λ : ℝ ↦ (Λ ^ 3)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).inv_tendsto_atTop
  have hsum : Tendsto (fun Λ : ℝ ↦ 1 + (Δ / (φ₂ * φ₃)) * (Λ ^ 3)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hpow.const_mul (Δ / (φ₂ * φ₃)))
  have h1 : Tendsto (fun Λ : ℝ ↦ (1 + (Δ / (φ₂ * φ₃)) * (Λ ^ 3)⁻¹) ^ (1 / 3 : ℝ))
      atTop (𝓝 1) := by simpa using hsum.rpow_const (Or.inl one_ne_zero)
  refine h1.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ), hsum.eventually (Ioi_mem_nhds one_pos)] with Λ hΛ hpos
  have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
  rw [isoMatrixAlpha_def,
    show Λ ^ 3 + Δ / (φ₂ * φ₃) = Λ ^ 3 * (1 + (Δ / (φ₂ * φ₃)) * (Λ ^ 3)⁻¹) by
      rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 3 hΛ0), mul_one],
    mul_rpow (pow_nonneg hΛ.le 3) hpos.le, ← rpow_natCast Λ 3, ← rpow_mul hΛ.le]
  norm_num [mul_div_cancel_left₀ _ hΛ0]

/-- Asymptotic equivalence of the matrix radial ODE integrand (Section 4.1, Eq. (40)):
if `Φ₂(Λ) → Φinf₂ > 0`, `Φ₃(Λ) → Φinf₃ > 0`, and `Λ(Δ) → ∞`, the finite-`Δ` integrand ratio over
the constant far-field integrand converges to `1`. -/
theorem tendsto_matrixAlphaODE_ratio_iso {Φ₂ Φ₃ Λ : ℝ → ℝ} {Φinf₂ Φinf₃ : ℝ}
    (hΦ₂ : Tendsto Φ₂ atTop (𝓝 Φinf₂)) (hΦ₃ : Tendsto Φ₃ atTop (𝓝 Φinf₃))
    (hinf₂ : 0 < Φinf₂) (hinf₃ : 0 < Φinf₃) (hΛ : Tendsto Λ atTop atTop) :
    Tendsto
      (fun Δ ↦
        (Φ₂ (Λ Δ) * Φ₃ (Λ Δ) * Λ Δ ^ 2 / (Δ + Φ₂ (Λ Δ) * Φ₃ (Λ Δ) * Λ Δ ^ 3)) /
          (Φinf₂ * Φinf₃ * Λ Δ ^ 2 / (Δ + Φinf₂ * Φinf₃ * Λ Δ ^ 3)))
      atTop (𝓝 1) := by
  let a : ℝ → ℝ := fun Δ ↦ Φ₂ (Λ Δ) * Φ₃ (Λ Δ)
  let aInf : ℝ := Φinf₂ * Φinf₃
  have haInf : 0 < aInf := mul_pos hinf₂ hinf₃
  have ha : Tendsto a atTop (𝓝 aInf) := (hΦ₂.comp hΛ).mul (hΦ₃.comp hΛ)
  have herr_norm : Tendsto (fun Δ ↦ ‖aInf - a Δ‖ * (2 / aInf)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := aInf)).sub ha).norm.mul_const (2 / aInf)
  have herr :
      Tendsto (fun Δ ↦ (aInf - a Δ) * (Λ Δ ^ 3 / (Δ + a Δ * Λ Δ ^ 3))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_norm
    filter_upwards [Ioi_mem_atTop (0 : ℝ), hΛ.eventually (Ioi_mem_atTop (0 : ℝ)),
      ha.eventually (Ioi_mem_nhds (half_lt_self haInf))] with Δ (hΔ : 0 < Δ) hΛΔ haΔ
    have ha_pos : 0 < a Δ := lt_trans (half_pos haInf) haΔ
    have hden : (aInf / 2) * Λ Δ ^ 3 ≤ Δ + a Δ * Λ Δ ^ 3 := by
      have hle : (aInf / 2) * Λ Δ ^ 3 ≤ a Δ * Λ Δ ^ 3 :=
        mul_le_mul_of_nonneg_right haΔ.le (pow_nonneg hΛΔ.le 3)
      linarith
    have hfrac_le : Λ Δ ^ 3 / (Δ + a Δ * Λ Δ ^ 3) ≤ 2 / aInf := by
      rw [div_le_div_iff₀ (by positivity) haInf]; nlinarith
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ Λ Δ ^ 3 / (Δ + a Δ * Λ Δ ^ 3) by positivity)]
    exact mul_le_mul_of_nonneg_left hfrac_le (norm_nonneg _)
  have hprod :
      Tendsto (fun Δ ↦ (a Δ / aInf) * (1 + (aInf - a Δ) * (Λ Δ ^ 3 / (Δ + a Δ * Λ Δ ^ 3))))
        atTop (𝓝 1) := by
    simpa [div_self haInf.ne'] using (ha.div_const aInf).mul (tendsto_const_nhds.add herr)
  refine hprod.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ), hΛ.eventually (Ioi_mem_atTop (0 : ℝ)),
    ha.eventually (Ioi_mem_nhds (half_lt_self haInf))] with Δ (hΔ : 0 < Δ) hΛΔ haΔ
  have ha_pos : 0 < a Δ := lt_trans (half_pos haInf) haΔ
  have hden₁ : Δ + a Δ * Λ Δ ^ 3 ≠ 0 := by positivity
  have hden₂ : Δ + aInf * Λ Δ ^ 3 ≠ 0 := by positivity
  dsimp only [a, aInf] at hden₁ hden₂ ⊢
  field_simp [haInf.ne', hΛΔ.ne', hden₁, hden₂]; ring

/-- Rescaled isomorphic radial parameter limit (Eqs. (40) and (41c)):
along `Λ = s Δ^(1/3)` with `s > 0`, `isoMatrixAlpha Δ φ₂ φ₃ Λ / Δ^(1/3)` converges to
`(s^3 + 1 / (φ₂ φ₃))^(1/3)` as `Δ → ∞`. -/
theorem tendsto_isoMatrixAlpha_rescaled {φ₂ φ₃ s : ℝ} (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hs : 0 < s) :
    Tendsto
      (fun Δ : ℝ ↦ isoMatrixAlpha Δ φ₂ φ₃ (s * Δ ^ (1 / 3 : ℝ)) / Δ ^ (1 / 3 : ℝ))
      atTop (𝓝 ((s ^ 3 + 1 / (φ₂ * φ₃)) ^ (1 / 3 : ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Δ (hΔ : 0 < Δ)
  have hΔpow : (Δ ^ (1 / 3 : ℝ)) ^ 3 = Δ := by
    rw [← rpow_natCast _ 3, ← rpow_mul hΔ.le]; norm_num
  have hΔrpos : 0 < Δ ^ (1 / 3 : ℝ) := rpow_pos_of_pos hΔ _
  rw [isoMatrixAlpha_def, mul_pow, hΔpow,
    show s ^ 3 * Δ + Δ / (φ₂ * φ₃) = Δ * (s ^ 3 + 1 / (φ₂ * φ₃)) by ring,
    mul_rpow hΔ.le (by positivity), mul_div_cancel_left₀ _ hΔrpos.ne']

/-- Constant-aspect-ratio identities in the isomorphic limit (Eqs. (41a)–(41c) and Appendix B):
constant `Φ_J` and `φ_J` yield vanishing logarithmic derivatives `γ_J = 0` and `β_J = 0`, and hence
normalizing factor `Γ = 1`. -/
theorem isoFullset_logDerivs_zero (φJ Λ : ℝ) (α : ℝ → ℝ) (φ₂ φ₃ A₁ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    aspectLogDeriv (fun _ ↦ φJ) Λ = 0 ∧
      deformedAspectLogDeriv (fun _ ↦ φJ) α Λ = 0 ∧
      gammaCapital 0 0 φ₂ φ₃ A₁ Λ X = 1 := by
  simp [aspectLogDeriv_def, deformedAspectLogDeriv_def, gammaCapital_def]

/-- Volume conservation (Eq. (20)) inside the inclusion (Eq. (41c)) for `isoInclusionAlpha`. -/
theorem isoInclusionAlpha_totIncomp {lamStar Φ₀₂ Φ₀₃ φ₂ φ₃ Λ : ℝ} (hΦ₀₂ : 0 ≤ Φ₀₂)
    (hΦ₀₃ : 0 ≤ Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    φ₂ * φ₃ * isoInclusionAlpha lamStar Φ₀₂ Φ₀₃ φ₂ φ₃ Λ ^ 3 =
      lamStar ^ 3 * Φ₀₂ * Φ₀₃ * Λ ^ 3 := by
  have hr : ((Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) ^ 3 = Φ₀₂ * Φ₀₃ / (φ₂ * φ₃) := by
    rw [← rpow_natCast _ 3, ← rpow_mul (by positivity)]; norm_num
  rw [isoInclusionAlpha_def, mul_pow, mul_pow, hr]; field_simp

/-- Volume conservation (Eq. (20)) inside the matrix (Eq. (41c)) for `isoMatrixAlpha`. -/
theorem isoMatrixAlpha_totIncomp {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 ≤ Λ) :
    φ₂ * φ₃ * isoMatrixAlpha Δ φ₂ φ₃ Λ ^ 3 = φ₂ * φ₃ * Λ ^ 3 + Δ := by
  have hr : ((Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) ^ 3 = Λ ^ 3 + Δ / (φ₂ * φ₃) := by
    rw [← rpow_natCast _ 3, ← rpow_mul (by positivity)]; norm_num
  rw [isoMatrixAlpha_def, hr]; field_simp

/-! ### 2. Inclusion & Matrix Elastic Invariants and Erratum 2 -/

/-- Diagonal elastic deformation gradient `F^e` inside the inclusion in the isomorphic limit. -/
def isoInclusionFe (Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![(Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ),
      (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (1 / 3 : ℝ),
      (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (1 / 3 : ℝ)]

/-- Definitional unfolding of `isoInclusionFe`. -/
theorem isoInclusionFe_def (Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ) :
    isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃ =
      Matrix.diagonal
        ![(Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ),
          (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (1 / 3 : ℝ),
          (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (1 / 3 : ℝ)] := by rfl

theorem det_isoInclusionFe {Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) : (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃).det = 1 := by
  rw [isoInclusionFe_def, Matrix.det_diagonal, Fin.prod_univ_three]
  change (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) * (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (1 / 3 : ℝ) *
      (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (1 / 3 : ℝ) = 1
  rw [← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) (by positivity),
    show (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) * (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) *
      (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) = 1 by field_simp, one_rpow]

/-- First invariant `I₁ = tr(B)` inside the inclusion in the isomorphic limit (Eq. (B.4a)). -/
theorem tensorInvariant1_isoInclusion {Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    Elasticity.tensorInvariant1 (leftCauchyGreen (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃)) =
      (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) +
        (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ) +
        (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ) := by
  rw [tensorInvariant1_leftCauchyGreen, isoInclusionFe_def]
  simp only [Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [rpow_one_third_sq (by positivity), rpow_one_third_sq (by positivity),
    rpow_one_third_sq (by positivity)]

/-- Relation between `isoPsiInclusion` and `Elasticity.tensorInvariant1` inside the inclusion. -/
theorem isoPsiInclusion_eq_tensorInvariant1_sub_three {Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂)
    (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ =
      Elasticity.tensorInvariant1 (leftCauchyGreen (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃)) - 3 := by
  rw [isoPsiInclusion_def, tensorInvariant1_isoInclusion hΦ₀₂ hΦ₀₃ hφ₂ hφ₃]

/-- Inclusion deformation gradient matrix `F = λ* F^e` in the isomorphic limit. -/
theorem isoInclusion_deformGrad_eq {lamStar Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hlam : 0 < lamStar)
    (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    {Λ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΛ : ∀ Y, Λ Y ≠ 0) (X : EuclideanSpace ℝ (Fin 3)) :
    Matrix.deformationMatrix
        (ellipsoidalDeform (isoInclusionAlpha lamStar Φ₀₂ Φ₀₃ φ₂ φ₃)
          (fun _ ↦ φ₂) (fun _ ↦ φ₃) (fun _ ↦ Φ₀₂) (fun _ ↦ Φ₀₃) Λ) X =
      lamStar • isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃ := by
  let c : ℝ := (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
  let d : Fin 3 → ℝ := ![lamStar * c, lamStar * (φ₂ / Φ₀₂) * c, lamStar * (φ₃ / Φ₀₃) * c]
  have hc_pos : 0 < c := by positivity
  have hd_ne : ∀ j, d j ≠ 0 := fun j ↦ by fin_cases j <;> dsimp [d] <;> positivity
  let L := (diagCLE d hd_ne).toContinuousLinearMap
  have hfun : ellipsoidalDeform (isoInclusionAlpha lamStar Φ₀₂ Φ₀₃ φ₂ φ₃)
      (fun _ ↦ φ₂) (fun _ ↦ φ₃) (fun _ ↦ Φ₀₂) (fun _ ↦ Φ₀₃) Λ = L := by
    ext Y j; rw [ellipsoidalDeform_apply, isoInclusionAlpha_def]
    change _ * (lamStar * c * Λ Y / Λ Y) * Y j = diagCLE d hd_ne Y j
    rw [mul_div_cancel_right₀ _ (hΛ Y), diagCLE_apply]
    fin_cases j
    · simp only [Fin.zero_eta, aspectVec_zero, div_one, one_mul, d, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, aspectVec_one, d, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    · simp only [Fin.reduceFinMk, aspectVec_two, d, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; ring
  have hmul : ∀ {a b r : ℝ}, 0 < a → 0 < b → 0 < r →
      (a / b) * r ^ (1 / 3 : ℝ) = ((a / b) ^ 3 * r) ^ (1 / 3 : ℝ) := by
    intro a b r ha hb hr
    conv_lhs =>
      rw [show a / b = ((a / b) ^ 3) ^ (1 / 3 : ℝ) by
        rw [← rpow_natCast _ 3, ← rpow_mul (by positivity)]; norm_num]
    rw [← mul_rpow (by positivity) hr.le]
  have hd1 : (φ₂ / Φ₀₂) * c = (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (1 / 3 : ℝ) := by
    rw [hmul hφ₂ hΦ₀₂ (by positivity : 0 < Φ₀₂ * Φ₀₃ / (φ₂ * φ₃))]; congr 1; field_simp
  have hd2 : (φ₃ / Φ₀₃) * c = (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (1 / 3 : ℝ) := by
    rw [hmul hφ₃ hΦ₀₃ (by positivity : 0 < Φ₀₂ * Φ₀₃ / (φ₂ * φ₃))]; congr 1; field_simp
  have hdiag : ∀ i : Fin 3, d i = lamStar * (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃) i i := fun i ↦ by
    fin_cases i
    · rfl
    · change lamStar * (φ₂ / Φ₀₂) * c = lamStar * (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (1 / 3 : ℝ)
      rw [mul_assoc, hd1]
    · change lamStar * (φ₃ / Φ₀₃) * c = lamStar * (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (1 / 3 : ℝ)
      rw [mul_assoc, hd2]
  ext j k
  rw [deformationMatrix_apply_eq, hfun, L.fderiv, Matrix.smul_apply, smul_eq_mul]
  change diagCLE d hd_ne (EuclideanSpace.basisFun (Fin 3) ℝ k) j = _
  rw [diagCLE_apply]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases hjk : j = k
  · subst hjk; simp [hdiag j]
  · simp [hjk, isoInclusionFe_def]

/-- Dimensionless ellipsoidal radial coordinate `Λ(X) = √(X₀² + (X₁/φ₂)² + (X₂/φ₃)²) / A₁`
in the isomorphic matrix regime. -/
def isoRefLambda (A₁ φ₂ φ₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (X 0 ^ 2 + (X 1 / φ₂) ^ 2 + (X 2 / φ₃) ^ 2) / A₁

/-- Definitional unfolding of `isoRefLambda`. -/
theorem isoRefLambda_def (A₁ φ₂ φ₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    isoRefLambda A₁ φ₂ φ₃ X =
      Real.sqrt (X 0 ^ 2 + (X 1 / φ₂) ^ 2 + (X 2 / φ₃) ^ 2) / A₁ := by rfl

/-- Isomorphic-limit matrix deformation `χ(X) = (α(Λ(X)) / Λ(X)) • X`. -/
def isoMatrixDeform (A₁ Δ φ₂ φ₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (isoMatrixAlpha Δ φ₂ φ₃ (isoRefLambda A₁ φ₂ φ₃ X) / isoRefLambda A₁ φ₂ φ₃ X) • X

/-- Definitional unfolding of `isoMatrixDeform`. -/
theorem isoMatrixDeform_def (A₁ Δ φ₂ φ₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    isoMatrixDeform A₁ Δ φ₂ φ₃ X =
      (isoMatrixAlpha Δ φ₂ φ₃ (isoRefLambda A₁ φ₂ φ₃ X) / isoRefLambda A₁ φ₂ φ₃ X) • X := by rfl

theorem isoMatrixDeform_eq_ellipsoidalDeform {A₁ Δ φ₂ φ₃ : ℝ} (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0)
    (X : EuclideanSpace ℝ (Fin 3)) :
    ellipsoidalDeform (isoMatrixAlpha Δ φ₂ φ₃) (fun _ ↦ φ₂) (fun _ ↦ φ₃)
      (fun _ ↦ φ₂) (fun _ ↦ φ₃) (isoRefLambda A₁ φ₂ φ₃) X = isoMatrixDeform A₁ Δ φ₂ φ₃ X := by
  ext j; rw [ellipsoidalDeform_apply, isoMatrixDeform_def]
  fin_cases j <;> simp [PiLp.smul_apply, smul_eq_mul, hφ₂, hφ₃]

/-- Explicit matrix deformation gradient `F_{jk}` (Eq. (26) with `γ_J = 0, Γ = 1`) in the
isomorphic matrix regime. -/
def isoMatrixFe (A₁ Δ φ₂ φ₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Λ := isoRefLambda A₁ φ₂ φ₃ X
  let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
  let lam := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
  Matrix.of fun j k ↦
    lamBar * (if j = k then 1 else 0) +
      ((lam - lamBar) / (A₁ ^ 2 * Λ ^ 2)) * (X j * X k / aspectVec φ₂ φ₃ k ^ 2)

/-- Definitional unfolding of `isoMatrixFe`. -/
theorem isoMatrixFe_def (A₁ Δ φ₂ φ₃ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    isoMatrixFe A₁ Δ φ₂ φ₃ X =
      let Λ := isoRefLambda A₁ φ₂ φ₃ X
      let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
      let lam := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
      Matrix.of fun j k ↦
        lamBar * (if j = k then 1 else 0) +
          ((lam - lamBar) / (A₁ ^ 2 * Λ ^ 2)) * (X j * X k / aspectVec φ₂ φ₃ k ^ 2) := by rfl

private lemma isoRefQuad_pos {φ₂ φ₃ : ℝ} (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    {X : EuclideanSpace ℝ (Fin 3)} (hX : X ≠ 0) :
    0 < X 0 ^ 2 + (X 1 / φ₂) ^ 2 + (X 2 / φ₃) ^ 2 := by
  by_contra hle; push Not at hle
  have h0 : X 0 ^ 2 + (X 1 / φ₂) ^ 2 + (X 2 / φ₃) ^ 2 = 0 := le_antisymm hle (by positivity)
  apply hX; ext j; fin_cases j
  · simp; nlinarith [sq_nonneg (X 1 / φ₂), sq_nonneg (X 2 / φ₃)]
  · have : (X 1 / φ₂) ^ 2 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 2 / φ₃)]
    exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp this)).resolve_right hφ₂.ne'
  · have : (X 2 / φ₃) ^ 2 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1 / φ₂)]
    exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp this)).resolve_right hφ₃.ne'

private lemma isoRefLambda_pos {A₁ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    {X : EuclideanSpace ℝ (Fin 3)} (hX : X ≠ 0) : 0 < isoRefLambda A₁ φ₂ φ₃ X := by
  rw [isoRefLambda_def]; exact div_pos (Real.sqrt_pos.mpr (isoRefQuad_pos hφ₂ hφ₃ hX)) hA₁

private lemma hasFDerivAt_isoRefLambda {A₁ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) {X : EuclideanSpace ℝ (Fin 3)} (hX : X ≠ 0) :
    let Λ := isoRefLambda A₁ φ₂ φ₃ X
    HasFDerivAt (isoRefLambda A₁ φ₂ φ₃)
      (∑ k : Fin 3, (X k / (A₁ ^ 2 * Λ * aspectVec φ₂ φ₃ k ^ 2)) •
        EuclideanSpace.proj (𝕜 := ℝ) k) X := by
  have hq_pos := isoRefQuad_pos hφ₂ hφ₃ hX
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := X)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := X)
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt (x := X)
  refine ((((hp0.pow 2).add ((hp1.mul_const φ₂⁻¹).pow 2)).add
    ((hp2.mul_const φ₃⁻¹).pow 2)).sqrt hq_pos.ne' |>.mul_const A₁⁻¹).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [Fin.sum_univ_three, add_apply, smul_apply, Pi.add_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, aspectVec_zero, aspectVec_one, aspectVec_two, one_pow, mul_one, isoRefLambda_def]
  have hsq : Real.sqrt (X 0 ^ 2 + (X 1 / φ₂) ^ 2 + (X 2 / φ₃) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hq_pos).ne'
  simp_rw [← div_eq_mul_inv (X 1) φ₂, ← div_eq_mul_inv (X 2) φ₃]
  norm_num [nsmul_eq_mul] at hsq ⊢; field_simp [hsq, hA₁.ne', hφ₂.ne', hφ₃.ne']

private lemma hasFDerivAt_isoMatrixDeform {A₁ Δ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hΔ : 0 ≤ Δ)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) {X : EuclideanSpace ℝ (Fin 3)} (hX : X ≠ 0) :
    let Λ := isoRefLambda A₁ φ₂ φ₃ X
    let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
    let lam := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
    let LΛ := ∑ k : Fin 3, (X k / (A₁ ^ 2 * Λ * aspectVec φ₂ φ₃ k ^ 2)) •
      EuclideanSpace.proj (𝕜 := ℝ) k
    HasFDerivAt (isoMatrixDeform A₁ Δ φ₂ φ₃)
      (((lam - lamBar) / Λ) • LΛ.smulRight X + lamBar • ContinuousLinearMap.id ℝ _) X := by
  intro Λ lamBar lam LΛ
  have hΛ : 0 < Λ := isoRefLambda_pos hA₁ hφ₂ hφ₃ hX
  have hd_div : HasDerivAt (fun t ↦ isoMatrixAlpha Δ φ₂ φ₃ t / t) ((lam - lamBar) / Λ) Λ :=
    ((hasDerivAt_isoMatrixAlpha hΔ hφ₂ hφ₃ hΛ).div (hasDerivAt_id Λ) hΛ.ne').congr_deriv
      (by dsimp [lam, lamBar]; field_simp)
  have hd_comp : HasFDerivAt ((fun t ↦ isoMatrixAlpha Δ φ₂ φ₃ t / t) ∘ isoRefLambda A₁ φ₂ φ₃)
      (((lam - lamBar) / Λ) • LΛ) X :=
    hd_div.comp_hasFDerivAt X (hasFDerivAt_isoRefLambda hA₁ hφ₂ hφ₃ hX)
  refine (hd_comp.smul (hasFDerivAt_id X)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [lamBar, Λ, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul,
    add_comm]

/-- Deformation gradient matrix of `isoMatrixDeform A₁ Δ φ₂ φ₃` equals `isoMatrixFe A₁ Δ φ₂ φ₃`
away from the origin. -/
theorem deformationMatrix_isoMatrixDeform_eq {A₁ Δ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hΔ : 0 ≤ Δ)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) {X : EuclideanSpace ℝ (Fin 3)} (hX : X ≠ 0) :
    Matrix.deformationMatrix (isoMatrixDeform A₁ Δ φ₂ φ₃) X = isoMatrixFe A₁ Δ φ₂ φ₃ X := by
  ext j k
  rw [deformationMatrix_apply_eq, (hasFDerivAt_isoMatrixDeform hA₁ hΔ hφ₂ hφ₃ hX).fderiv,
    isoMatrixFe_def]
  simp only [Matrix.of_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_id', id_eq, FunLike.coe_sum, Finset.sum_apply,
    EuclideanSpace.coe_proj, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hjk : j = k <;> simp [hjk] <;> ring

theorem det_isoMatrixFe {A₁ Δ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) {X : EuclideanSpace ℝ (Fin 3)} (hX : X ≠ 0) :
    (isoMatrixFe A₁ Δ φ₂ φ₃ X).det = 1 := by
  let Λ := isoRefLambda A₁ φ₂ φ₃ X
  have hΛ : 0 < Λ := isoRefLambda_pos hA₁ hφ₂ hφ₃ hX
  have hAΛ : A₁ ^ 2 * Λ ^ 2 = X 0 ^ 2 + (X 1 / φ₂) ^ 2 + (X 2 / φ₃) ^ 2 := by
    dsimp [Λ]; rw [isoRefLambda_def, div_pow, mul_div_cancel₀ _ (by positivity),
      Real.sq_sqrt (by positivity)]
  have hincomp : (isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ) ^ 2 *
      (Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)) = 1 := by
    rw [← deriv_isoMatrixAlpha hΔ hφ₂ hφ₃ hΛ]; exact isoMatrixAlpha_incomp hΔ hφ₂ hφ₃ hΛ
  rw [isoMatrixFe_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
    aspectVec_zero, aspectVec_one, aspectVec_two, one_pow, div_one, mul_one, mul_zero, zero_add]
  set b := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
  set l := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
  set s := (l - b) / (A₁ ^ 2 * Λ ^ 2)
  have hdet : (b + s * (X 0 * X 0)) * (b + s * (X 1 * X 1 / φ₂ ^ 2)) *
        (b + s * (X 2 * X 2 / φ₃ ^ 2)) -
        (b + s * (X 0 * X 0)) * (s * (X 1 * X 2 / φ₃ ^ 2)) * (s * (X 2 * X 1 / φ₂ ^ 2)) -
        s * (X 0 * X 1 / φ₂ ^ 2) * (s * (X 1 * X 0)) * (b + s * (X 2 * X 2 / φ₃ ^ 2)) +
        s * (X 0 * X 1 / φ₂ ^ 2) * (s * (X 1 * X 2 / φ₃ ^ 2)) * (s * (X 2 * X 0)) +
        s * (X 0 * X 2 / φ₃ ^ 2) * (s * (X 1 * X 0)) * (s * (X 2 * X 1 / φ₂ ^ 2)) -
        s * (X 0 * X 2 / φ₃ ^ 2) * (b + s * (X 1 * X 1 / φ₂ ^ 2)) * (s * (X 2 * X 0)) =
      b ^ 2 * (b + s * (X 0 ^ 2 + (X 1 / φ₂) ^ 2 + (X 2 / φ₃) ^ 2)) := by ring
  rw [hdet, ← hAΛ]
  dsimp [s]; rw [div_mul_cancel₀ _ (by positivity), add_sub_cancel]; exact hincomp

/-- Corrected first invariant `I₁ = tr(B)` of the matrix deformation in the isomorphic limit
(quadratic in the spatial coordinates `X₀, X₁, X₂`, correcting Appendix B, Eq. (B.4b)). -/
theorem tensorInvariant1_isoMatrixFe_eq {A₁ Δ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hΔ : 0 ≤ Δ)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) {X : EuclideanSpace ℝ (Fin 3)} (hX : X ≠ 0) :
    let Λ := isoRefLambda A₁ φ₂ φ₃ X
    let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
    let lam := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
    Elasticity.tensorInvariant1 (leftCauchyGreen (isoMatrixFe A₁ Δ φ₂ φ₃ X)) =
      ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 4 * X 0 ^ 2 * X 1 ^ 2 +
        (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 4 * X 0 ^ 2 * X 2 ^ 2 +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 / (φ₂ ^ 2 * φ₃ ^ 2) * X 1 ^ 2 * X 2 ^ 2) *
        (lam - lamBar) ^ 2 / (A₁ ^ 4 * Λ ^ 4) +
        (2 * lamBar ^ 2 + 1 / lamBar ^ 4) := by
  intro Λ lamBar lam
  have hΛ : 0 < Λ := isoRefLambda_pos hA₁ hφ₂ hφ₃ hX
  have hlamBar_pos : 0 < lamBar := div_pos (isoMatrixAlpha_pos hΔ hφ₂ hφ₃ hΛ) hΛ
  have hlam_eq : lam = 1 / lamBar ^ 2 := eq_one_div_of_mul_eq_one_right <| by
    dsimp [lamBar, lam]; rw [← deriv_isoMatrixAlpha hΔ hφ₂ hφ₃ hΛ]
    exact isoMatrixAlpha_incomp hΔ hφ₂ hφ₃ hΛ
  have hAΛ : A₁ ^ 2 * Λ ^ 2 = X 0 ^ 2 + X 1 ^ 2 / φ₂ ^ 2 + X 2 ^ 2 / φ₃ ^ 2 := by
    dsimp [Λ]; rw [isoRefLambda_def, div_pow, mul_div_cancel₀ _ (by positivity),
      Real.sq_sqrt (by positivity)]; ring
  rw [tensorInvariant1_leftCauchyGreen, isoMatrixFe_def]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
    aspectVec_zero, aspectVec_one, aspectVec_two, one_pow, div_one, mul_one, mul_zero, zero_add]
  have hsum_eq :
      (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 / φ₂ ^ 4 + X 2 ^ 2 / φ₃ ^ 4) =
      (X 0 ^ 2 + X 1 ^ 2 / φ₂ ^ 2 + X 2 ^ 2 / φ₃ ^ 2) ^ 2 +
      ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 4 * X 0 ^ 2 * X 1 ^ 2 +
        (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 4 * X 0 ^ 2 * X 2 ^ 2 +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 / (φ₂ ^ 2 * φ₃ ^ 2) * X 1 ^ 2 * X 2 ^ 2) := by
    field_simp; ring
  set s := (lam - lamBar) / (A₁ ^ 2 * Λ ^ 2)
  trans 3 * lamBar ^ 2 + 2 * lamBar * s * (X 0 ^ 2 + X 1 ^ 2 / φ₂ ^ 2 + X 2 ^ 2 / φ₃ ^ 2) +
    s ^ 2 * ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 / φ₂ ^ 4 + X 2 ^ 2 / φ₃ ^ 4))
  · ring
  · rw [hsum_eq, ← hAΛ]; dsimp [s]; rw [hlam_eq]; field_simp; ring

/-- The literal printed expression for `I₁` in the matrix (Appendix B, Eq. (B.4b)), using linear
terms `X₁ X₂`, `X₁ X₃`, `X₂ X₃` instead of quadratic `X₁² X₂²`, `X₁² X₃²`, `X₂² X₃²`. -/
def printedI1MatIso (A₁ φ₂ φ₃ lam lamBar Λ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 3 * (X 0 * X 1) +
    (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 3 * (X 0 * X 2) +
    (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * (X 1 * X 2) / (φ₂ * φ₃)) *
    (lam - lamBar) ^ 2 / (A₁ ^ 2 * Λ ^ 2) + (2 * lamBar ^ 2 + 1 / lamBar ^ 4)

/-- Definitional unfolding of `printedI1MatIso`. -/
theorem printedI1MatIso_def (A₁ φ₂ φ₃ lam lamBar Λ : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    printedI1MatIso A₁ φ₂ φ₃ lam lamBar Λ X =
      ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 3 * (X 0 * X 1) +
        (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 3 * (X 0 * X 2) +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * (X 1 * X 2) / (φ₂ * φ₃)) *
        (lam - lamBar) ^ 2 / (A₁ ^ 2 * Λ ^ 2) + (2 * lamBar ^ 2 + 1 / lamBar ^ 4) := by rfl

/-- Erratum 2 counterexample: at `A₁ = 1, φ₂ = 2, φ₃ = 1, Δ = 1` and `X = ![1, -1, 0]` in
`matrixRegion 1 2 1`, the printed linear formula (Appendix B, Eq. (B.4b)) strictly underestimates
`2 λbar² + 1 / λbar⁴` and disagrees with `tr(F^e (F^e)^T)`. -/
theorem erratum2_printedI1MatIso_ne :
    let A₁ : ℝ := 1; let φ₂ : ℝ := 2; let φ₃ : ℝ := 1; let Δ : ℝ := 1
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
    let Λ := isoRefLambda A₁ φ₂ φ₃ X
    let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
    let lam := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
    X ∈ matrixRegion A₁ φ₂ φ₃ ∧
      printedI1MatIso A₁ φ₂ φ₃ lam lamBar Λ X <
        Elasticity.tensorInvariant1
          (leftCauchyGreen (Matrix.deformationMatrix (isoMatrixDeform A₁ Δ φ₂ φ₃) X)) := by
  intro A₁ φ₂ φ₃ Δ X Λ lamBar lam
  have hXne : X ≠ 0 := fun h0 ↦ by simpa [X] using congrFun (congrArg WithLp.ofLp h0) 0
  refine ⟨by rw [mem_matrixRegion_iff, ellipsoidQuad_def]; simp [X, A₁, φ₂, φ₃]; norm_num, ?_⟩
  rw [deformationMatrix_isoMatrixDeform_eq (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hXne,
    tensorInvariant1_isoMatrixFe_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hXne,
    printedI1MatIso_def]
  have hΛ : 0 < Λ := isoRefLambda_pos (by norm_num) (by norm_num) (by norm_num) hXne
  have hlam_ne : lam ≠ lamBar := fun heq ↦ by
    have hincomp : lamBar ^ 2 * lam = 1 := by
      dsimp [lamBar, lam]
      rw [← deriv_isoMatrixAlpha (by norm_num) (by norm_num) (by norm_num) hΛ]
      exact isoMatrixAlpha_incomp (by norm_num) (by norm_num) (by norm_num) hΛ
    have hgt : 1 < lamBar := by
      dsimp [lamBar]; rw [one_lt_div hΛ, isoMatrixAlpha_def]
      calc Λ = (Λ ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← rpow_natCast Λ 3, ← rpow_mul hΛ.le]; norm_num
        _ < (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) :=
            rpow_lt_rpow (pow_nonneg hΛ.le 3) (by norm_num [Δ, φ₂, φ₃]) (by norm_num)
    rw [heq] at hincomp; nlinarith [sq_nonneg lamBar]
  have hdiff : 0 < (lam - lamBar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlam_ne)
  have h1 : (-9 / 8 : ℝ) * (lam - lamBar) ^ 2 / (1 ^ 2 * Λ ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have h2 : 0 < (9 / 16 : ℝ) * (lam - lamBar) ^ 2 / (1 ^ 4 * Λ ^ 4) := by positivity
  simp only [show X 0 = 1 from rfl, show X 1 = -1 from rfl, show X 2 = 0 from rfl,
    show A₁ = 1 from rfl, show φ₂ = 2 from rfl, show φ₃ = 1 from rfl] at *
  norm_num at *; dsimp only [Λ, lamBar, lam, A₁, φ₂, φ₃, Δ] at h1 h2 ⊢; linarith

/-- Erratum 2 integral consequence: the linear anisotropic terms of `printedI1MatIso` integrate
to zero over `(u, v) ∈ (0, 2π) × (0, π)`. -/
theorem erratum2_printedI1MatIso_anisotropic_integral_eq_zero (φ₂ φ₃ : ℝ) :
    ∫ u in (0 : ℝ)..(2 * π), ∫ v in (0 : ℝ)..π,
      sin v * ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 * (sin v ^ 2 * cos u * sin u) +
        (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 * (sin v * cos v * cos u) +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * (sin v * cos v * sin u)) = 0 := by
  have hu1 : ∫ u in (0 : ℝ)..(2 * π), cos u * sin u = 0 := by
    simp_rw [mul_comm (cos _) (sin _)]; rw [integral_sin_mul_cos₁]; simp
  have hrew : ∀ u v : ℝ,
      sin v * ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 * (sin v ^ 2 * cos u * sin u) +
        (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 * (sin v * cos v * cos u) +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * (sin v * cos v * sin u)) =
      ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 * (cos u * sin u) * sin v ^ 3 +
        (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 * cos u * (sin v ^ 2 * cos v)) +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * sin u * (sin v ^ 2 * cos v) := fun _ _ ↦ by ring
  have hinner : ∀ u : ℝ,
      (∫ v in (0 : ℝ)..π,
        sin v * ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 * (sin v ^ 2 * cos u * sin u) +
          (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 * (sin v * cos v * cos u) +
          (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * (sin v * cos v * sin u))) =
      ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 * (4 / 3)) * (cos u * sin u) +
        ((φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 * (∫ v in (0 : ℝ)..π, sin v ^ 2 * cos v)) * cos u +
        ((φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * (∫ v in (0 : ℝ)..π, sin v ^ 2 * cos v)) * sin u := fun u ↦ by
    simp_rw [hrew u]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sin_pow_three]; norm_num; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hu1, integral_cos, integral_sin]; simp

/-! ### 3. Volume Parameterization, Radial Integration & `Δ → ∞` Limit -/

/-- Ellipsoidal spherical-coordinate parameterization `(Λ, u, v) ↦ A₁ Λ (sin v cos u,
φ₂ sin v sin u, φ₃ cos v)` (Eq. (B.1a)). -/
def isoRefParam (A₁ φ₂ φ₃ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![A₁ * w 0 * sin (w 2) * cos (w 1),
      A₁ * φ₂ * w 0 * sin (w 2) * sin (w 1),
      A₁ * φ₃ * w 0 * cos (w 2)]

/-- Definitional unfolding of `isoRefParam`. -/
theorem isoRefParam_def (A₁ φ₂ φ₃ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    isoRefParam A₁ φ₂ φ₃ w =
      WithLp.toLp 2
        ![A₁ * w 0 * sin (w 2) * cos (w 1),
          A₁ * φ₂ * w 0 * sin (w 2) * sin (w 1),
          A₁ * φ₃ * w 0 * cos (w 2)] := by rfl

private def unitSphereParam (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![sin v * cos u, sin v * sin u, cos v]

private lemma norm_unitSphereParam (u v : ℝ) : ‖unitSphereParam u v‖ = 1 := by
  have hsq : ‖unitSphereParam u v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [unitSphereParam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    calc (sin v * cos u) ^ 2 + (sin v * sin u) ^ 2 + cos v ^ 2
        = sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) + cos v ^ 2 := by ring
      _ = 1 := by rw [cos_sq_add_sin_sq, mul_one, sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (unitSphereParam u v)]

private lemma unitSphereParam_injOn {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 (2 * π)) (hv₁ : v₁ ∈ Ioo 0 π)
    (hu₂ : u₂ ∈ Ioo 0 (2 * π)) (hv₂ : v₂ ∈ Ioo 0 π)
    (h : unitSphereParam u₁ v₁ = unitSphereParam u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h2 : cos v₁ = cos v₂ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
  have hv : v₁ = v₂ := Real.injOn_cos (Ioo_subset_Icc_self hv₁) (Ioo_subset_Icc_self hv₂) h2
  subst hv
  have hsinv : 0 < sin v₁ := Real.sin_pos_of_pos_of_lt_pi hv₁.1 hv₁.2
  have hcos : cos u₁ = cos u₂ :=
    mul_left_cancel₀ hsinv.ne' (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h)
  have hsin : sin u₁ = sin u₂ :=
    mul_left_cancel₀ hsinv.ne' (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h)
  rcases le_or_gt 0 (sin u₁) with hs | hs
  · have hle : ∀ {u : ℝ}, u ∈ Ioo 0 (2 * π) → 0 ≤ sin u → u ≤ π := by
      intro u hu hsu; by_contra hgt
      have hp : 0 < sin (u - π) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_not_ge hgt]) (by linarith [hu.2])
      rw [Real.sin_sub_pi] at hp; linarith
    exact ⟨Real.injOn_cos ⟨hu₁.1.le, hle hu₁ hs⟩ ⟨hu₂.1.le, hle hu₂ (hsin ▸ hs)⟩ hcos, rfl⟩
  · have hgt : ∀ {u : ℝ}, u ∈ Ioo 0 (2 * π) → sin u < 0 → π < u := fun hu hsu ↦
      by_contra fun hle ↦
        hsu.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (le_of_not_gt hle))
    have hu₁' := hgt hu₁ hs; have hu₂' := hgt hu₂ (hsin ▸ hs)
    have hcos' : cos (2 * π - u₁) = cos (2 * π - u₂) := by simpa [Real.cos_two_pi_sub] using hcos
    have heq := Real.injOn_cos ⟨by linarith [hu₁.2], by linarith⟩
      ⟨by linarith [hu₂.2], by linarith⟩ hcos'
    exact ⟨by linarith, rfl⟩

private lemma unitSphereParam_surj {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ = 1)
    (hcut : ¬ (y 1 = 0 ∧ 0 ≤ y 0)) :
    ∃ u ∈ Ioo 0 (2 * π), ∃ v ∈ Ioo 0 π, unitSphereParam u v = y := by
  have hy2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h1 : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
  have hr2_pos : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h01 : y 0 ^ 2 + y 1 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hcut ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith [sq_nonneg (y 1)]⟩
  obtain ⟨hy2_gt, hy2_lt1⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one (y 2)).mp (by linarith))
  let v := Real.arccos (y 2)
  have hv : v ∈ Ioo 0 π := ⟨Real.arccos_pos.mpr hy2_lt1, Real.arccos_lt_pi.mpr hy2_gt⟩
  have hcosv : cos v = y 2 := Real.cos_arccos hy2_gt.le hy2_lt1.le
  let r₂ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr hr2_pos
  have hsinv : sin v = r₂ := by dsimp [v, r₂]; rw [Real.sin_arccos]; congr 1; linarith
  let z : ℂ := ⟨y 0 / r₂, y 1 / r₂⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]
      rw [show y 0 / r₂ * (y 0 / r₂) + y 1 / r₂ * (y 1 / r₂) =
            (y 0 ^ 2 + y 1 ^ 2) / r₂ ^ 2 by ring,
        Real.sq_sqrt hr2_pos.le, div_self hr2_pos.ne']
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_norm
  have harg_ne : Complex.arg z ≠ 0 := by
    rw [ne_eq, Complex.arg_eq_zero_iff]; rintro ⟨hre, him⟩
    exact hcut ⟨(div_eq_zero_iff.mp him).resolve_right hr₂.ne',
      (div_nonneg_iff.mp hre).elim (·.1) (fun h ↦ absurd hr₂ h.2.not_gt)⟩
  let u := if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * π
  have hu : u ∈ Ioo 0 (2 * π) := by
    have hmem := Complex.arg_mem_Ioc z; dsimp [u]; split_ifs with hpos
    · exact ⟨hpos, lt_of_le_of_lt hmem.2 (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne (not_lt.mp hpos) harg_ne]⟩
  have hcosu : cos u = y 0 / r₂ := by
    have h0 := Complex.cos_arg hz_ne; rw [hz_norm, div_one] at h0
    dsimp [u]; split_ifs; exacts [h0, by simpa [Real.cos_add_two_pi] using h0]
  have hsinu : sin u = y 1 / r₂ := by
    have h0 := Complex.sin_arg z; rw [hz_norm, div_one] at h0
    dsimp [u]; split_ifs; exacts [h0, by simpa [Real.sin_add_two_pi] using h0]
  refine ⟨u, hu, v, hv, ?_⟩; ext j
  fin_cases j <;> simp [unitSphereParam, hsinv, hcosu, hsinu, hcosv, mul_div_cancel₀ _ hr₂.ne']

/-- Open coordinate box `(1, ∞) × (0, 2π) × (0, π)` parameterizing the exterior matrix
domain `matrixRegion` under `isoRefParam`. -/
def isoBox₃ : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | w 0 ∈ Ioi 1 ∧ w 1 ∈ Ioo 0 (2 * π) ∧ w 2 ∈ Ioo 0 π}

/-- Definitional unfolding of `isoBox₃`. -/
theorem isoBox₃_def :
    isoBox₃ = {w : EuclideanSpace ℝ (Fin 3) |
      w 0 ∈ Ioi 1 ∧ w 1 ∈ Ioo 0 (2 * π) ∧ w 2 ∈ Ioo 0 π} := by rfl

/-- Membership characterization for `isoBox₃`. -/
@[simp]
theorem mem_isoBox₃_iff {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ isoBox₃ ↔ w 0 ∈ Ioi 1 ∧ w 1 ∈ Ioo 0 (2 * π) ∧ w 2 ∈ Ioo 0 π := by
  exact Iff.rfl

private lemma measurableSet_isoBox₃ : MeasurableSet isoBox₃ := by
  have hm : ∀ k : Fin 3, ∀ s : Set ℝ, MeasurableSet s →
      MeasurableSet {w : EuclideanSpace ℝ (Fin 3) | w k ∈ s} := fun k _ hs ↦
    hs.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable
  rw [isoBox₃_def]
  exact (hm 0 _ measurableSet_Ioi).inter
    ((hm 1 _ measurableSet_Ioo).inter (hm 2 _ measurableSet_Ioo))

private lemma isoRefParam_eq_diagCLE {A₁ φ₂ φ₃ : ℝ} (hA₁ : A₁ ≠ 0) (hφ₂ : φ₂ ≠ 0)
    (hφ₃ : φ₃ ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    let d : Fin 3 → ℝ := ![A₁, A₁ * φ₂, A₁ * φ₃]
    let hd : ∀ j, d j ≠ 0 := fun j ↦ by fin_cases j <;> simp [d, hA₁, hφ₂, hφ₃]
    isoRefParam A₁ φ₂ φ₃ w = diagCLE d hd (w 0 • unitSphereParam (w 1) (w 2)) := by
  intro d hd; ext j; rw [isoRefParam_def, diagCLE_apply]
  fin_cases j <;> simp [d, unitSphereParam, mul_assoc]

private lemma injOn_isoRefParam {A₁ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    InjOn (isoRefParam A₁ φ₂ φ₃) isoBox₃ := by
  intro w₁ hw₁ w₂ hw₂ heq
  rw [isoRefParam_eq_diagCLE hA₁.ne' hφ₂.ne' hφ₃.ne',
    isoRefParam_eq_diagCLE hA₁.ne' hφ₂.ne' hφ₃.ne'] at heq
  have hvec : (w₁ 0) • unitSphereParam (w₁ 1) (w₁ 2) =
      (w₂ 0) • unitSphereParam (w₂ 1) (w₂ 2) := (diagCLE _ _).injective heq
  have hnorm : w₁ 0 = w₂ 0 := by
    simpa [norm_smul, norm_unitSphereParam, abs_of_pos (lt_trans one_pos hw₁.1),
      abs_of_pos (lt_trans one_pos hw₂.1)] using congrArg norm hvec
  have huv := unitSphereParam_injOn hw₁.2.1 hw₁.2.2 hw₂.2.1 hw₂.2.2
    (smul_right_injective _ (lt_trans one_pos hw₂.1).ne' (hnorm ▸ hvec))
  ext j; fin_cases j <;> simp [hnorm, huv.1, huv.2]

private lemma hasFDerivAt_isoRefParam (A₁ φ₂ φ₃ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    let Λ := w 0; let u := w 1; let v := w 2
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
    let p2 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
    let df0 := (A₁ * sin v * cos u) • p0 + (-(A₁ * Λ * sin v * sin u)) • p1 +
      (A₁ * Λ * cos v * cos u) • p2
    let df1 := (A₁ * φ₂ * sin v * sin u) • p0 + (A₁ * φ₂ * Λ * sin v * cos u) • p1 +
      (A₁ * φ₂ * Λ * cos v * sin u) • p2
    let df2 := (A₁ * φ₃ * cos v) • p0 + (-(A₁ * φ₃ * Λ * sin v)) • p2
    HasFDerivAt (isoRefParam A₁ φ₂ φ₃)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![df0, df1, df2])) w := by
  intro Λ u v p0 p1 p2 df0 df1 df2
  have hp0 := p0.hasFDerivAt (x := w); have hp1 := p1.hasFDerivAt (x := w)
  have hp2 := p2.hasFDerivAt (x := w)
  have hpi : HasFDerivAt (fun x (j : Fin 3) ↦ isoRefParam A₁ φ₂ φ₃ x j)
      (ContinuousLinearMap.pi ![df0, df1, df2]) w :=
    hasFDerivAt_pi.mpr fun j ↦ by
      fin_cases j
      · exact (((hp0.const_mul A₁).mul hp2.sin).mul hp1.cos).congr_fderiv
          (ContinuousLinearMap.ext fun z ↦ by simp [df0, Λ, u, v, p0, p1, p2]; ring)
      · exact (((hp0.const_mul (A₁ * φ₂)).mul hp2.sin).mul hp1.sin).congr_fderiv
          (ContinuousLinearMap.ext fun z ↦ by simp [df1, Λ, u, v, p0, p1, p2]; ring)
      · exact ((hp0.const_mul (A₁ * φ₃)).mul hp2.cos).congr_fderiv
          (ContinuousLinearMap.ext fun z ↦ by simp [df2, Λ, v, p0, p2]; ring)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp w hpi

private lemma abs_det_fderiv_isoRefParam {A₁ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ isoBox₃) :
    |(fderiv ℝ (isoRefParam A₁ φ₂ φ₃) w).det| = A₁ ^ 3 * φ₂ * φ₃ * w 0 ^ 2 * sin (w 2) := by
  have hd := hasFDerivAt_isoRefParam A₁ φ₂ φ₃ w
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (fderiv ℝ (isoRefParam A₁ φ₂ φ₃) w : _ →ₗ[ℝ] _), Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hd.fderiv,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.pi_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ite_true, ite_false, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add,
    sub_zero]
  have hsinv := Real.sin_pos_of_pos_of_lt_pi hw.2.2.1 hw.2.2.2
  have hΛ : 0 < w 0 := lt_trans one_pos hw.1
  set c₁ := cos (w 1); set s₁ := sin (w 1); set c₂ := cos (w 2); set s₂ := sin (w 2)
  trans |-(A₁ ^ 3 * φ₂ * φ₃ * w 0 ^ 2 * s₂) *
      (s₂ ^ 2 * (c₁ ^ 2 + s₁ ^ 2) + c₂ ^ 2 * (c₁ ^ 2 + s₁ ^ 2))|
  · congr 1; ring
  · rw [cos_sq_add_sin_sq (w 1), mul_one, mul_one, sin_sq_add_cos_sq (w 2), mul_one,
      abs_neg, abs_of_nonneg (by positivity)]

private lemma isoRefParam_image_ae_eq_matrixRegion {A₁ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    (isoRefParam A₁ φ₂ φ₃ '' isoBox₃ : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[volume]
      matrixRegion A₁ φ₂ φ₃ := by
  let d : Fin 3 → ℝ := ![A₁, A₁ * φ₂, A₁ * φ₃]
  have hd : ∀ j, d j ≠ 0 := fun j ↦ by fin_cases j <;> dsimp [d] <;> positivity
  let L := diagCLE d hd
  have hnorm_quad : ∀ X : EuclideanSpace ℝ (Fin 3),
      ‖L.symm X‖ ^ 2 = ellipsoidQuad A₁ (A₁ * φ₂) (A₁ * φ₃) X := fun X ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ellipsoidQuad_def]
    simp [L, diagCLE_symm_apply, d]
  have hsub : isoRefParam A₁ φ₂ φ₃ '' isoBox₃ ⊆ matrixRegion A₁ φ₂ φ₃ := by
    rintro X ⟨w, hw, rfl⟩
    rw [mem_matrixRegion_iff, ← hnorm_quad, isoRefParam_eq_diagCLE hA₁.ne' hφ₂.ne' hφ₃.ne' w,
      L.symm_apply_apply, norm_smul, Real.norm_eq_abs, norm_unitSphereParam, mul_one, sq_abs]
    have hΛ1 : 1 < w 0 := hw.1; nlinarith
  have hdiff_sub : matrixRegion A₁ φ₂ φ₃ \ (isoRefParam A₁ φ₂ φ₃ '' isoBox₃) ⊆
      (L '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∪
        {X : EuclideanSpace ℝ (Fin 3) | X 1 = 0} := by
    intro X ⟨hX, hnot⟩
    by_cases hX1 : X 1 = 0
    · exact Or.inr hX1
    · have hnorm_ge : 1 ≤ ‖L.symm X‖ ^ 2 := by rw [hnorm_quad]; exact mem_matrixRegion_iff.mp hX
      have hnorm_pos : 0 < ‖L.symm X‖ := by nlinarith [norm_nonneg (L.symm X)]
      by_cases hnorm_eq : ‖L.symm X‖ = 1
      · exact Or.inl ⟨L.symm X, by simpa [Metric.mem_sphere, dist_zero_right] using hnorm_eq,
          L.apply_symm_apply X⟩
      · exfalso
        have hΛ_gt : 1 < ‖L.symm X‖ :=
          lt_of_le_of_ne (by nlinarith [norm_nonneg (L.symm X)]) (Ne.symm hnorm_eq)
        let y := (‖L.symm X‖)⁻¹ • L.symm X
        have hy_norm : ‖y‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hy_cut : ¬ (y 1 = 0 ∧ 0 ≤ y 0) := fun ⟨hy1, _⟩ ↦ hX1 <| by
          have h2' : L.symm X 1 = 0 :=
            (mul_eq_zero.mp hy1).resolve_left (inv_pos.mpr hnorm_pos).ne'
          rw [diagCLE_symm_apply] at h2'
          exact (div_eq_zero_iff.mp h2').resolve_right (hd 1)
        obtain ⟨u, hu, v, hv, huv⟩ := unitSphereParam_surj hy_norm hy_cut
        apply hnot; refine ⟨WithLp.toLp 2 ![‖L.symm X‖, u, v], ⟨hΛ_gt, hu, hv⟩, ?_⟩
        rw [isoRefParam_eq_diagCLE hA₁.ne' hφ₂.ne' hφ₃.ne']
        change L (‖L.symm X‖ • unitSphereParam u v) = X
        rw [huv]; dsimp [y]; rw [smul_inv_smul₀ hnorm_pos.ne', L.apply_symm_apply]
  have hnull_sph : volume (L '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      L.differentiable.differentiableOn (Measure.addHaar_sphere volume 0 1)
  have hnull_hyp : volume {X : EuclideanSpace ℝ (Fin 3) | X 1 = 0} = 0 := by
    have hs : NullMeasurableSet {x : Fin 3 → ℝ | x 1 = 0} volume :=
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const).nullMeasurableSet
    change volume (WithLp.ofLp ⁻¹' {x : Fin 3 → ℝ | x 1 = 0}) = 0
    rw [(PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage hs]
    exact Measure.pi_hyperplane (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 1 0
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null hdiff_sub (measure_union_null hnull_sph hnull_hyp)⟩

private lemma setIntegral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Ioc_eq_integral_Ioo]

/-- Ellipsoidal spherical-coordinate volume integral formula over the exterior matrix domain
`matrixRegion` (Appendix B, Eq. (B.2)). -/
theorem volumeIntegral_isoMatrix_eq {A₁ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : IntegrableOn
      (fun w : EuclideanSpace ℝ (Fin 3) ↦
        w 0 ^ 2 * sin (w 2) * g (isoRefParam A₁ φ₂ φ₃ w)) isoBox₃) :
    ∫ X in matrixRegion A₁ φ₂ φ₃, g X =
      A₁ ^ 3 * φ₂ * φ₃ *
        ∫ Λ in Ioi (1 : ℝ), ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
          Λ ^ 2 * sin v * g (isoRefParam A₁ φ₂ φ₃ (WithLp.toLp 2 ![Λ, u, v])) := by
  rw [setIntegral_congr_set (isoRefParam_image_ae_eq_matrixRegion hA₁ hφ₂ hφ₃).symm]
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_isoBox₃
    (fun w _ ↦ (hasFDerivAt_isoRefParam A₁ φ₂ φ₃ w).hasFDerivWithinAt)
    (injOn_isoRefParam hA₁ hφ₂ hφ₃) g
  have hjac' : ∫ X in isoRefParam A₁ φ₂ φ₃ '' isoBox₃, g X =
      (A₁ ^ 3 * φ₂ * φ₃) *
        ∫ w in isoBox₃, w 0 ^ 2 * sin (w 2) * g (isoRefParam A₁ φ₂ φ₃ w) := by
    rw [hjac, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_isoBox₃ fun w hw ↦ ?_
    rw [← (hasFDerivAt_isoRefParam A₁ φ₂ φ₃ w).fderiv, smul_eq_mul,
      abs_det_fderiv_isoRefParam hA₁ hφ₂ hφ₃ hw]; ring
  let e : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun w ↦ (w 0, (w 2, w 1))
  let F : ℝ × ℝ × ℝ → ℝ := fun z ↦
    z.1 ^ 2 * sin z.2.1 * g (isoRefParam A₁ φ₂ φ₃ (WithLp.toLp 2 ![z.1, z.2.2, z.2.1]))
  have hFe : ∀ w : EuclideanSpace ℝ (Fin 3),
      F (e w) = w 0 ^ 2 * sin (w 2) * g (isoRefParam A₁ φ₂ φ₃ w) := fun w ↦ by
    have hw : WithLp.toLp 2 ![w 0, w 1, w 2] = w := by ext j; fin_cases j <;> rfl
    simp [F, e, hw]
  have hFe' : F ∘ e = fun w ↦ w 0 ^ 2 * sin (w 2) * g (isoRefParam A₁ φ₂ φ₃ w) := funext hFe
  have hbox : isoBox₃ = e ⁻¹' (Ioi (1 : ℝ) ×ˢ (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) (2 * π))) := by
    ext w; simp only [mem_isoBox₃_iff, mem_preimage, mem_prod, e]; tauto
  have hi : IntegrableOn F (Ioi (1 : ℝ) ×ˢ (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) (2 * π)))
      (volume.prod (volume.prod volume)) :=
    (volume_preserving_e3_lvu.integrableOn_comp_preimage e3_lvu_measurableEmbedding).mp
      (by rw [← hbox, hFe']; exact hg)
  have hi_ae : ∀ᵐ Λ ∂(volume.restrict (Ioi (1 : ℝ))),
      IntegrableOn (fun p : ℝ × ℝ ↦ F (Λ, p)) (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) (2 * π))
        (volume.prod volume) := by
    have hi' : Integrable F ((volume.restrict (Ioi (1 : ℝ))).prod
        (volume.restrict (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) (2 * π)))) := by
      rw [Measure.prod_restrict]; exact hi.integrable
    exact hi'.prod_right_ae
  rw [hjac']; congr 1
  calc ∫ w in isoBox₃, w 0 ^ 2 * sin (w 2) * g (isoRefParam A₁ φ₂ φ₃ w)
      = ∫ w in e ⁻¹' (Ioi (1 : ℝ) ×ˢ (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) (2 * π))), F (e w) := by
          rw [← hbox]; exact setIntegral_congr_fun measurableSet_isoBox₃ fun w _ ↦ (hFe w).symm
    _ = ∫ z in Ioi (1 : ℝ) ×ˢ (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) (2 * π)), F z
          ∂(volume.prod (volume.prod volume)) :=
        volume_preserving_e3_lvu.setIntegral_preimage_emb e3_lvu_measurableEmbedding F _
    _ = ∫ Λ in Ioi (1 : ℝ), ∫ p in Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) (2 * π), F (Λ, p)
          ∂(volume.prod volume) := setIntegral_prod F hi
    _ = ∫ Λ in Ioi (1 : ℝ), ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
          Λ ^ 2 * sin v * g (isoRefParam A₁ φ₂ φ₃ (WithLp.toLp 2 ![Λ, u, v])) := by
        refine integral_congr_ae (hi_ae.mono fun Λ hΛ ↦ ?_)
        dsimp only; rw [setIntegral_prod (fun p ↦ F (Λ, p)) hΛ]; dsimp only [F]
        simp_rw [setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π)]
        exact setIntegral_Ioo_eq_interval pi_pos.le _

/-! ### 3b. Volume Integration & `Δ → ∞` Energy Limit -/

/-- Total matrix elastic free energy `Ψ_M = (μ / 2) ∫_{matrixRegion A₁ φ₂ φ₃} (I₁ - 3)`
(Eq. (31)). -/
def isoMatrixEnergy (μ A₁ Δ φ₂ φ₃ : ℝ) : ℝ :=
  (μ / 2) * ∫ X in matrixRegion A₁ φ₂ φ₃,
    Elasticity.tensorInvariant1 (leftCauchyGreen (isoMatrixFe A₁ Δ φ₂ φ₃ X)) - 3

/-- Definitional unfolding of `isoMatrixEnergy`. -/
theorem isoMatrixEnergy_def (μ A₁ Δ φ₂ φ₃ : ℝ) :
    isoMatrixEnergy μ A₁ Δ φ₂ φ₃ =
      (μ / 2) * ∫ X in matrixRegion A₁ φ₂ φ₃,
        Elasticity.tensorInvariant1 (leftCauchyGreen (isoMatrixFe A₁ Δ φ₂ φ₃ X)) - 3 := by rfl

private def isoRadialFactor (Δ φ₂ φ₃ Λ : ℝ) : ℝ :=
  let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
  let lam := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
  (lam - lamBar) ^ 2 * Λ ^ 2

private def isoIsoFactor (Δ φ₂ φ₃ Λ : ℝ) : ℝ :=
  let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
  (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3) * Λ ^ 2

/-- Sum of squared aspect-ratio anisotropy terms
`(φ₂² - 1)²/φ₂² + (φ₃² - 1)²/φ₃² + (φ₂/φ₃ - φ₃/φ₂)²`. -/
def isoAnisoCoeff (φ₂ φ₃ : ℝ) : ℝ :=
  (φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 + (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 + (φ₂ / φ₃ - φ₃ / φ₂) ^ 2

/-- Definitional unfolding of `isoAnisoCoeff`. -/
theorem isoAnisoCoeff_def (φ₂ φ₃ : ℝ) :
    isoAnisoCoeff φ₂ φ₃ =
      (φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 + (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 + (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 := by
  rfl

private lemma hasDerivAt_isoRadialAntideriv {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) (hΛ : 0 < Λ) :
    let c := Δ / (φ₂ * φ₃)
    HasDerivAt (fun x ↦ c * x * (x ^ 3 + c) ^ (-1 / 3 : ℝ)) (isoRadialFactor Δ φ₂ φ₃ Λ) Λ := by
  intro c
  have hc : 0 ≤ c := by positivity
  have hu : 0 < Λ ^ 3 + c := by positivity
  have hd2 := (Real.hasDerivAt_rpow_const (p := (-1 / 3 : ℝ)) (Or.inl hu.ne')).comp Λ
    ((hasDerivAt_pow 3 Λ).add_const c)
  refine (((hasDerivAt_id Λ).const_mul c).mul hd2).congr_deriv ?_
  have hr4 : (Λ ^ 3 + c) ^ (-1 / 3 : ℝ) = (Λ ^ 3 + c) * (Λ ^ 3 + c) ^ (-4 / 3 : ℝ) := by
    rw [← rpow_one_add' hu.le (by norm_num : (1 : ℝ) + (-4 / 3) ≠ 0)]; norm_num
  have hr2 : (Λ ^ 3 + c) ^ (1 / 3 : ℝ) = (Λ ^ 3 + c) * (Λ ^ 3 + c) ^ (-2 / 3 : ℝ) := by
    rw [← rpow_one_add' hu.le (by norm_num : (1 : ℝ) + (-2 / 3) ≠ 0)]; norm_num
  have hrsq : ((Λ ^ 3 + c) ^ (-2 / 3 : ℝ)) ^ 2 = (Λ ^ 3 + c) ^ (-4 / 3 : ℝ) := by
    rw [← rpow_natCast _ 2, ← rpow_mul hu.le]; norm_num
  dsimp [isoRadialFactor, Function.comp]; rw [isoMatrixAlpha_def]
  change _ = (Λ ^ 2 * (Λ ^ 3 + c) ^ (-2 / 3 : ℝ) - (Λ ^ 3 + c) ^ (1 / 3 : ℝ) / Λ) ^ 2 * Λ ^ 2
  rw [hr2, show (-1 / 3 - 1 : ℝ) = (-4 / 3 : ℝ) by norm_num, hr4, ← hrsq]
  norm_num; field_simp; ring

private lemma tendsto_isoRadialAntideriv {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun Λ : ℝ ↦ c * Λ * (Λ ^ 3 + c) ^ (-1 / 3 : ℝ)) atTop (𝓝 c) := by
  have hinv : Tendsto (fun Λ : ℝ ↦ c * (Λ ^ 3)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).inv_tendsto_atTop).const_mul c
  have h1 : Tendsto (fun Λ : ℝ ↦ c * (1 + c * (Λ ^ 3)⁻¹) ^ (-1 / 3 : ℝ)) atTop (𝓝 c) := by
    have hr : Tendsto (fun x : ℝ ↦ x ^ (-1 / 3 : ℝ)) (𝓝 1) (𝓝 1) := by
      simpa using (continuousAt_rpow_const (1 : ℝ) (-1 / 3 : ℝ) (Or.inl one_ne_zero)).tendsto
    simpa using (hr.comp (by simpa using tendsto_const_nhds.add hinv)).const_mul c
  refine h1.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Λ (hΛ : 0 < Λ)
  have hadd : Λ ^ 3 + c = Λ ^ 3 * (1 + c * (Λ ^ 3)⁻¹) := by
    rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 3 hΛ.ne'), mul_one]
  have hlam : (Λ ^ 3) ^ (-1 / 3 : ℝ) = Λ⁻¹ := by
    rw [← rpow_natCast Λ 3, ← rpow_mul hΛ.le]; norm_num [rpow_neg_one]
  rw [hadd, mul_rpow (pow_nonneg hΛ.le 3) (by positivity), hlam]; field_simp

private lemma integrableOn_isoRadialFactor {Δ φ₂ φ₃ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) : IntegrableOn (isoRadialFactor Δ φ₂ φ₃) (Ioi 1) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun Λ hΛ ↦ hasDerivAt_isoRadialAntideriv hΔ hφ₂ hφ₃ (lt_of_lt_of_le one_pos hΛ))
    (fun _ _ ↦ by dsimp [isoRadialFactor]; positivity)
    (tendsto_isoRadialAntideriv (by positivity : 0 ≤ Δ / (φ₂ * φ₃)))

private lemma integral_isoRadialFactor {Δ φ₂ φ₃ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) :
    ∫ Λ in Ioi 1, isoRadialFactor Δ φ₂ φ₃ Λ =
      (Δ / (φ₂ * φ₃)) * (1 - (1 + Δ / (φ₂ * φ₃)) ^ (-1 / 3 : ℝ)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun Λ hΛ ↦ hasDerivAt_isoRadialAntideriv hΔ hφ₂ hφ₃ (lt_of_lt_of_le one_pos hΛ))
    (fun _ _ ↦ by dsimp [isoRadialFactor]; positivity)
    (tendsto_isoRadialAntideriv (by positivity : 0 ≤ Δ / (φ₂ * φ₃)))]
  norm_num; ring

private lemma hasDerivAt_isoIsoAntideriv {c Λ : ℝ} (hc : 0 ≤ c) (hΛ : 0 < Λ) :
    HasDerivAt
      (fun x ↦ x * (x ^ 3 + c) ^ (2 / 3 : ℝ) - x ^ 3 + c * x * (x ^ 3 + c) ^ (-1 / 3 : ℝ))
      ((2 * ((Λ ^ 3 + c) ^ (1 / 3 : ℝ) / Λ) ^ 2 + 1 / ((Λ ^ 3 + c) ^ (1 / 3 : ℝ) / Λ) ^ 4 - 3) *
        Λ ^ 2) Λ := by
  have hu : 0 < Λ ^ 3 + c := by positivity
  have hd_u := (hasDerivAt_pow 3 Λ).add_const c
  have hd_p1 := (hasDerivAt_id Λ).mul
    ((Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hu.ne')).comp Λ hd_u)
  have hd_p3 := ((hasDerivAt_id Λ).const_mul c).mul
    ((Real.hasDerivAt_rpow_const (p := (-1 / 3 : ℝ)) (Or.inl hu.ne')).comp Λ hd_u)
  refine ((hd_p1.sub (hasDerivAt_pow 3 Λ)).add hd_p3).congr_deriv ?_
  have hr23 : (Λ ^ 3 + c) ^ (2 / 3 : ℝ) = (Λ ^ 3 + c) ^ 2 * (Λ ^ 3 + c) ^ (-4 / 3 : ℝ) := by
    rw [← rpow_natCast _ 2, ← rpow_add hu]; norm_num
  have hr_m13 : (Λ ^ 3 + c) ^ (-1 / 3 : ℝ) = (Λ ^ 3 + c) * (Λ ^ 3 + c) ^ (-4 / 3 : ℝ) := by
    rw [← rpow_one_add' hu.le (by norm_num : (1 : ℝ) + (-4 / 3) ≠ 0)]; norm_num
  have hsq13 : ((Λ ^ 3 + c) ^ (1 / 3 : ℝ)) ^ 2 = (Λ ^ 3 + c) ^ (2 / 3 : ℝ) := by
    rw [← rpow_natCast _ 2, ← rpow_mul hu.le]; norm_num
  have hpow4 : ((Λ ^ 3 + c) ^ (1 / 3 : ℝ)) ^ 4 = ((Λ ^ 3 + c) ^ (-4 / 3 : ℝ))⁻¹ := by
    rw [← rpow_natCast _ 4, ← rpow_mul hu.le, ← rpow_neg hu.le]; norm_num
  dsimp [Function.comp]
  rw [div_pow, div_pow, hsq13, hpow4, show (2 / 3 - 1 : ℝ) = (-1 / 3 : ℝ) by norm_num,
    show (-1 / 3 - 1 : ℝ) = (-4 / 3 : ℝ) by norm_num, hr23, hr_m13]
  norm_num; field_simp; ring

private lemma tendsto_isoIsoAntideriv {c : ℝ} (hc : 0 ≤ c) :
    Tendsto
      (fun x : ℝ ↦ x * (x ^ 3 + c) ^ (2 / 3 : ℝ) - x ^ 3 + c * x * (x ^ 3 + c) ^ (-1 / 3 : ℝ))
      atTop (𝓝 ((5 / 3 : ℝ) * c)) := by
  have hzero : Tendsto (fun x : ℝ ↦ c * (x ^ 3)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).inv_tendsto_atTop).const_mul c
  have hc1 := tendsto_isoRadialAntideriv hc
  by_cases hc0 : c = 0
  · subst hc0
    refine (by simp : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 ((5 / 3 : ℝ) * 0))).congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
    rw [add_zero, zero_mul, zero_mul, add_zero, ← rpow_natCast x 3, ← rpow_mul hx.le]
    norm_num [rpow_two]; ring
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hd_g : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (2 / 3 : ℝ)) (2 / 3 : ℝ) 0 := by
      simpa using ((hasDerivAt_id 0).const_add 1).rpow_const (p := (2 / 3 : ℝ))
        (Or.inl (by norm_num : (1 + 0 : ℝ) ≠ 0))
    have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ * ((1 + s) ^ (2 / 3 : ℝ) - 1))
        (𝓝[≠] 0) (𝓝 (2 / 3 : ℝ)) := by simpa [smul_eq_mul] using hd_g.tendsto_slope_zero
    have htend_neq : Tendsto (fun x : ℝ ↦ c * (x ^ 3)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzero, by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
        exact mem_compl_singleton_iff.mpr
          (mul_ne_zero hcpos.ne' (inv_ne_zero (pow_ne_zero 3 hx.ne')))⟩
    have hc2 : Tendsto (fun x : ℝ ↦ x * (x ^ 3 + c) ^ (2 / 3 : ℝ) - x ^ 3) atTop
        (𝓝 ((2 / 3 : ℝ) * c)) := by
      have hmul : Tendsto (fun x : ℝ ↦ c * ((c * (x ^ 3)⁻¹)⁻¹ *
          ((1 + c * (x ^ 3)⁻¹) ^ (2 / 3 : ℝ) - 1))) atTop (𝓝 ((2 / 3 : ℝ) * c)) := by
        simpa [mul_comm] using (hslope.comp htend_neq).const_mul c
      refine hmul.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
      have hadd : x ^ 3 + c = x ^ 3 * (1 + c * (x ^ 3)⁻¹) := by
        rw [mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 3 hx.ne'), mul_one]
      have hx2 : (x ^ 3) ^ (2 / 3 : ℝ) = x ^ 2 := by
        rw [← rpow_natCast x 3, ← rpow_mul hx.le]; norm_num [rpow_two]
      rw [hadd, mul_rpow (pow_nonneg hx.le 3) (by positivity), hx2]; field_simp
    simpa [show (2 / 3 : ℝ) * c + c = (5 / 3 : ℝ) * c by ring] using hc2.add hc1

private lemma isoIsoFactor_nonneg {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 < Λ) : 0 ≤ isoIsoFactor Δ φ₂ φ₃ Λ := by
  have hα : 0 < isoMatrixAlpha Δ φ₂ φ₃ Λ := isoMatrixAlpha_pos hΔ hφ₂ hφ₃ hΛ
  set lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
  have hb : 0 < lamBar := div_pos hα hΛ
  dsimp [isoIsoFactor]
  rw [show 2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3 =
    ((lamBar ^ 2 - 1) ^ 2 * (2 * lamBar ^ 2 + 1)) / lamBar ^ 4 by field_simp; ring]
  positivity

private lemma hasDerivAt_isoIsoFactor {Δ φ₂ φ₃ Λ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (hΛ : 0 < Λ) :
    let c := Δ / (φ₂ * φ₃)
    HasDerivAt
      (fun x ↦ x * (x ^ 3 + c) ^ (2 / 3 : ℝ) - x ^ 3 + c * x * (x ^ 3 + c) ^ (-1 / 3 : ℝ))
      (isoIsoFactor Δ φ₂ φ₃ Λ) Λ :=
  (hasDerivAt_isoIsoAntideriv (by positivity : 0 ≤ Δ / (φ₂ * φ₃)) hΛ).congr_deriv
    (by dsimp [isoIsoFactor, isoMatrixAlpha_def]; rfl)

private lemma integrableOn_isoIsoFactor {Δ φ₂ φ₃ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) : IntegrableOn (isoIsoFactor Δ φ₂ φ₃) (Ioi 1) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ hΛ ↦ hasDerivAt_isoIsoFactor hΔ hφ₂ hφ₃ (lt_of_lt_of_le one_pos hΛ))
    (fun _ hΛ ↦ isoIsoFactor_nonneg hΔ hφ₂ hφ₃ (lt_trans one_pos hΛ))
    (tendsto_isoIsoAntideriv (by positivity : 0 ≤ Δ / (φ₂ * φ₃)))

private lemma integral_isoIsoFactor {Δ φ₂ φ₃ : ℝ} (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    ∫ Λ in Ioi 1, isoIsoFactor Δ φ₂ φ₃ Λ =
      (5 / 3 : ℝ) * (Δ / (φ₂ * φ₃)) + 1 - (1 + Δ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) -
        (Δ / (φ₂ * φ₃)) * (1 + Δ / (φ₂ * φ₃)) ^ (-1 / 3 : ℝ) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ hΛ ↦ hasDerivAt_isoIsoFactor hΔ hφ₂ hφ₃ (lt_of_lt_of_le one_pos hΛ))
    (fun _ hΛ ↦ isoIsoFactor_nonneg hΔ hφ₂ hφ₃ (lt_trans one_pos hΛ))
    (tendsto_isoIsoAntideriv (by positivity : 0 ≤ Δ / (φ₂ * φ₃)))]
  norm_num; ring

private lemma intervalIntegral_cos_sq_two_pi : ∫ u in (0 : ℝ)..(2 * π), cos u ^ 2 = π := by
  have h := integral_cos_sq (a := 0) (b := 2 * π)
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero] at h; linarith

private lemma intervalIntegral_sin_sq_two_pi : ∫ u in (0 : ℝ)..(2 * π), sin u ^ 2 = π := by
  have h := integral_sin_sq (a := 0) (b := 2 * π)
  simp only [Real.sin_two_pi, Real.sin_zero, zero_mul, sub_zero] at h; linarith

private def isoAngularAniso (φ₂ φ₃ : ℝ) (u v : ℝ) : ℝ :=
  sin v * ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 * (sin v ^ 4 * cos u ^ 2 * sin u ^ 2) +
    (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 * (sin v ^ 2 * cos v ^ 2 * cos u ^ 2) +
    (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * (sin v ^ 2 * cos v ^ 2 * sin u ^ 2))

private lemma isoAngularAniso_integral_u (φ₂ φ₃ v : ℝ) :
    ∫ u in (0 : ℝ)..(2 * π), isoAngularAniso φ₂ φ₃ u v =
      (φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 * (π / 4) * sin v ^ 5 +
        ((φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 + (φ₂ / φ₃ - φ₃ / φ₂) ^ 2) * π *
          (sin v ^ 3 * cos v ^ 2) := by
  have hu1 : ∫ u in (0 : ℝ)..(2 * π), cos u ^ 2 * sin u ^ 2 = π / 4 := by
    have h := integral_sin_sq_mul_cos_sq (a := 0) (b := 2 * π)
    rw [show sin (4 * (2 * π)) = 0 by
      rw [show (4 : ℝ) * (2 * π) = (8 : ℕ) * π by ring]; exact Real.sin_nat_mul_pi 8,
      mul_zero, Real.sin_zero] at h
    rw [show (fun u : ℝ ↦ cos u ^ 2 * sin u ^ 2) = fun u ↦ sin u ^ 2 * cos u ^ 2 by ext; ring, h]
    ring
  have hrew : ∀ u : ℝ, isoAngularAniso φ₂ φ₃ u v =
      ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 * sin v ^ 5 * (cos u ^ 2 * sin u ^ 2) +
        (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 * (sin v ^ 3 * cos v ^ 2) * cos u ^ 2) +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 * (sin v ^ 3 * cos v ^ 2) * sin u ^ 2 := fun u ↦ by
    dsimp [isoAngularAniso]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hu1, intervalIntegral_cos_sq_two_pi,
    intervalIntegral_sin_sq_two_pi]
  ring

private lemma sphere_trig_integrals (φ₂ φ₃ : ℝ) :
    (∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π), isoAngularAniso φ₂ φ₃ u v) =
      (4 * π / 15) * isoAnisoCoeff φ₂ φ₃ := by
  simp_rw [isoAngularAniso_integral_u]
  have hv1 : ∫ v in (0 : ℝ)..π, sin v ^ 5 = 16 / 15 := by
    have h5 := @integral_sin_pow_odd 2; norm_num [Finset.prod_range_succ] at h5; exact h5
  have hv2 : ∫ v in (0 : ℝ)..π, sin v ^ 3 * cos v ^ 2 = 4 / 15 := by
    have h := integral_sin_pow_odd_mul_cos_pow (a := 0) (b := π) 1 2
    norm_num [Real.cos_zero, Real.cos_pi] at h
    rw [h, show (fun u : ℝ ↦ u ^ 2 * (1 - u ^ 2)) = fun u ↦ u ^ 2 - u ^ 4 by ext u; ring,
      intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable (μ := volume) _ _)
        ((continuous_pow 4).intervalIntegrable (μ := volume) _ _)]
    norm_num
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hv1, hv2,
    isoAnisoCoeff_def]
  ring

private lemma sphere_trig_const_integral :
    (∫ v in (0 : ℝ)..π, ∫ _u in (0 : ℝ)..(2 * π), sin v) = 4 * π := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, integral_sin]; norm_num; ring

private lemma integrableOn_isoAngularAniso (φ₂ φ₃ : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ isoAngularAniso φ₂ φ₃ p.1 p.2)
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ isoAngularAniso φ₂ φ₃ p.1 p.2) := by
    dsimp [isoAngularAniso]; fun_prop
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma integrableOn_sin_snd :
    IntegrableOn (fun p : ℝ × ℝ ↦ sin p.2) (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) :=
  ((continuous_sin.comp continuous_snd).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma isoMatrixEnergy_eq_integral_refParam {μ A₁ Δ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁)
    (hΔ : 0 ≤ Δ) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    isoMatrixEnergy μ A₁ Δ φ₂ φ₃ =
      (μ / 2) * A₁ ^ 3 * φ₂ * φ₃ *
        ∫ Λ in Ioi 1, ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
          (isoRadialFactor Δ φ₂ φ₃ Λ * isoAngularAniso φ₂ φ₃ u v +
            isoIsoFactor Δ φ₂ φ₃ Λ * sin v) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun X ↦
    Elasticity.tensorInvariant1 (leftCauchyGreen (isoMatrixFe A₁ Δ φ₂ φ₃ X)) - 3
  have hpull_pts : ∀ {Λ : ℝ}, 0 < Λ → ∀ u v : ℝ,
      Λ ^ 2 * sin v * g (isoRefParam A₁ φ₂ φ₃ (WithLp.toLp 2 ![Λ, u, v])) =
        isoRadialFactor Δ φ₂ φ₃ Λ * isoAngularAniso φ₂ φ₃ u v +
          isoIsoFactor Δ φ₂ φ₃ Λ * sin v := by
    intro Λ hΛ u v
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Λ, u, v]
    have hΛ_eq : isoRefLambda A₁ φ₂ φ₃ (isoRefParam A₁ φ₂ φ₃ w) = Λ := by
      rw [isoRefLambda_def, isoRefParam_def]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hsq_eq : (A₁ * Λ * sin v * cos u) ^ 2 + (A₁ * φ₂ * Λ * sin v * sin u / φ₂) ^ 2 +
          (A₁ * φ₃ * Λ * cos v / φ₃) ^ 2 = (A₁ * Λ) ^ 2 := by
        rw [show A₁ * φ₂ * Λ * sin v * sin u / φ₂ = A₁ * Λ * sin v * sin u by field_simp,
          show A₁ * φ₃ * Λ * cos v / φ₃ = A₁ * Λ * cos v by field_simp]
        calc (A₁ * Λ * sin v * cos u) ^ 2 + (A₁ * Λ * sin v * sin u) ^ 2 +
              (A₁ * Λ * cos v) ^ 2
            = (A₁ * Λ) ^ 2 * (sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) + cos v ^ 2) := by ring
          _ = (A₁ * Λ) ^ 2 := by rw [cos_sq_add_sin_sq, mul_one, sin_sq_add_cos_sq, mul_one]
      rw [hsq_eq, Real.sqrt_sq (mul_pos hA₁ hΛ).le, mul_div_cancel_left₀ _ hA₁.ne']
    have hXne : isoRefParam A₁ φ₂ φ₃ w ≠ 0 := fun h0 ↦
      hΛ.ne' <| by rw [← hΛ_eq, h0, isoRefLambda_def]; simp
    dsimp [g]
    rw [tensorInvariant1_isoMatrixFe_eq hA₁ hΔ hφ₂ hφ₃ hXne, hΛ_eq, isoRefParam_def]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp [isoRadialFactor, isoIsoFactor, isoAngularAniso]
    field_simp; ring
  have hi : IntegrableOn (fun z : ℝ × ℝ × ℝ ↦
      isoRadialFactor Δ φ₂ φ₃ z.1 * isoAngularAniso φ₂ φ₃ z.2.1 z.2.2 +
        isoIsoFactor Δ φ₂ φ₃ z.1 * sin z.2.2)
      (Ioi 1 ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π)) (volume.prod (volume.prod volume)) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact ((integrableOn_isoRadialFactor hΔ hφ₂ hφ₃).mul_prod
      (integrableOn_isoAngularAniso φ₂ φ₃)).add
      ((integrableOn_isoIsoFactor hΔ hφ₂ hφ₃).mul_prod integrableOn_sin_snd)
  have hbox : isoBox₃ = (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 0, (w 1, w 2))) ⁻¹'
      (Ioi 1 ×ˢ (Ioo 0 (2 * π) ×ˢ Ioo 0 π)) := by ext w; simp [mem_isoBox₃_iff, mem_prod]
  have hg : IntegrableOn (fun w : EuclideanSpace ℝ (Fin 3) ↦
      w 0 ^ 2 * sin (w 2) * g (isoRefParam A₁ φ₂ φ₃ w)) isoBox₃ := by
    have hi_box : IntegrableOn (fun w : EuclideanSpace ℝ (Fin 3) ↦
        isoRadialFactor Δ φ₂ φ₃ (w 0) * isoAngularAniso φ₂ φ₃ (w 1) (w 2) +
          isoIsoFactor Δ φ₂ φ₃ (w 0) * sin (w 2)) isoBox₃ := by
      rw [hbox]
      exact (volume_preserving_e3.integrableOn_comp_preimage e3_measurableEmbedding).mpr hi
    refine hi_box.congr_fun (fun w hw ↦ ?_) measurableSet_isoBox₃
    have hw_eq : WithLp.toLp 2 ![w 0, w 1, w 2] = w := by ext j; fin_cases j <;> rfl
    simpa [hw_eq] using (hpull_pts (lt_trans one_pos (mem_isoBox₃_iff.mp hw).1) (w 1) (w 2)).symm
  rw [isoMatrixEnergy_def]
  change (μ / 2) * ∫ X in matrixRegion A₁ φ₂ φ₃, g X = _
  rw [volumeIntegral_isoMatrix_eq hA₁ hφ₂ hφ₃ hg, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun Λ hΛ ↦
    intervalIntegral.integral_congr fun v _ ↦
      intervalIntegral.integral_congr fun u _ ↦ hpull_pts (lt_trans one_pos hΛ) u v

private lemma isoRadial_add_isoIso_eq (Δ φ₂ φ₃ : ℝ) :
    (fun Λ : ℝ ↦ (4 * π / 15) * isoAnisoCoeff φ₂ φ₃ * isoRadialFactor Δ φ₂ φ₃ Λ +
        (4 * π) * isoIsoFactor Δ φ₂ φ₃ Λ) =
      (fun Λ : ℝ ↦
        let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
        let lam := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
        ((4 * π / 15) * isoAnisoCoeff φ₂ φ₃ * (lam - lamBar) ^ 2 +
          (4 * π) * (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3)) * Λ ^ 2) := by
  ext Λ; dsimp [isoRadialFactor, isoIsoFactor]; ring

theorem isoMatrixEnergy_eq_radial_integral {μ A₁ Δ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hΔ : 0 ≤ Δ)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    isoMatrixEnergy μ A₁ Δ φ₂ φ₃ =
      (μ / 2) * φ₂ * φ₃ * A₁ ^ 3 * ∫ Λ in Ioi 1,
        let lamBar := isoMatrixAlpha Δ φ₂ φ₃ Λ / Λ
        let lam := Λ ^ 2 * (Λ ^ 3 + Δ / (φ₂ * φ₃)) ^ (-2 / 3 : ℝ)
        ((4 * π / 15) * isoAnisoCoeff φ₂ φ₃ * (lam - lamBar) ^ 2 +
          (4 * π) * (2 * lamBar ^ 2 + 1 / lamBar ^ 4 - 3)) * Λ ^ 2 := by
  rw [isoMatrixEnergy_eq_integral_refParam hA₁ hΔ hφ₂ hφ₃]
  have hcont_aniso : ∀ v : ℝ, Continuous (fun u : ℝ ↦ isoAngularAniso φ₂ φ₃ u v) := fun v ↦ by
    dsimp [isoAngularAniso]; fun_prop
  have hrhs : ∀ Λ : ℝ,
      (∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
        (isoRadialFactor Δ φ₂ φ₃ Λ * isoAngularAniso φ₂ φ₃ u v +
          isoIsoFactor Δ φ₂ φ₃ Λ * sin v)) =
      (4 * π / 15) * isoAnisoCoeff φ₂ φ₃ * isoRadialFactor Δ φ₂ φ₃ Λ +
        (4 * π) * isoIsoFactor Δ φ₂ φ₃ Λ := fun Λ ↦ by
    have hinner : ∀ v : ℝ,
        (∫ u in (0 : ℝ)..(2 * π),
          (isoRadialFactor Δ φ₂ φ₃ Λ * isoAngularAniso φ₂ φ₃ u v +
            isoIsoFactor Δ φ₂ φ₃ Λ * sin v)) =
        isoRadialFactor Δ φ₂ φ₃ Λ * (∫ u in (0 : ℝ)..(2 * π), isoAngularAniso φ₂ φ₃ u v) +
          isoIsoFactor Δ φ₂ φ₃ Λ * (∫ _u in (0 : ℝ)..(2 * π), sin v) := fun v ↦ by
      rw [intervalIntegral.integral_add
          (((hcont_aniso v).intervalIntegrable 0 (2 * π)).const_mul _)
          (continuous_const.intervalIntegrable 0 (2 * π)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have huc : Continuous (fun v : ℝ ↦ ∫ u in (0 : ℝ)..(2 * π), isoAngularAniso φ₂ φ₃ u v) := by
      simp_rw [isoAngularAniso_integral_u]; fun_prop
    have hsc : Continuous (fun v : ℝ ↦ ∫ _u in (0 : ℝ)..(2 * π), sin v) := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; fun_prop
    rw [intervalIntegral.integral_add ((huc.intervalIntegrable 0 π).const_mul _)
        ((hsc.intervalIntegrable 0 π).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      sphere_trig_integrals φ₂ φ₃, sphere_trig_const_integral]; ring
  simp_rw [hrhs]; rw [← isoRadial_add_isoIso_eq]; ring

theorem isoMatrixEnergy_closed_form {μ A₁ Δ φ₂ φ₃ : ℝ} (hA₁ : 0 < A₁) (hΔ : 0 ≤ Δ)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    let c := Δ / (φ₂ * φ₃)
    isoMatrixEnergy μ A₁ Δ φ₂ φ₃ =
      (μ / 2) * (4 * π / 3) * A₁ ^ 3 *
        ((1 / 5 : ℝ) * isoAnisoCoeff φ₂ φ₃ * Δ * (1 - (1 + c) ^ (-1 / 3 : ℝ)) +
          5 * Δ + 3 * φ₂ * φ₃ - 3 * φ₂ * φ₃ * (1 + c) ^ (2 / 3 : ℝ) -
          3 * Δ * (1 + c) ^ (-1 / 3 : ℝ)) := by
  intro c
  rw [isoMatrixEnergy_eq_radial_integral hA₁ hΔ hφ₂ hφ₃, ← isoRadial_add_isoIso_eq,
    integral_add ((integrableOn_isoRadialFactor hΔ hφ₂ hφ₃).const_mul _)
      ((integrableOn_isoIsoFactor hΔ hφ₂ hφ₃).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_isoRadialFactor hΔ hφ₂ hφ₃, integral_isoIsoFactor hΔ hφ₂ hφ₃]
  dsimp [c]; field_simp; ring

/-- Total free energy `Ψ = Ψ_M + (μ / 2) * (J*_I V⁰) * Ψ̃_I` (Eqs. (31) and (B.5)). -/
def isoTotalEnergy (μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ Δ : ℝ) : ℝ :=
  isoMatrixEnergy μ A₁ Δ φ₂ φ₃ +
    (μ / 2) * (A₁ ^ 3 * (4 * π / 3) * (Φ₀₂ * Φ₀₃ + Δ)) * isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃

/-- Definitional unfolding of `isoTotalEnergy`. -/
theorem isoTotalEnergy_def (μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ Δ : ℝ) :
    isoTotalEnergy μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ Δ =
      isoMatrixEnergy μ A₁ Δ φ₂ φ₃ +
        (μ / 2) * (A₁ ^ 3 * (4 * π / 3) * (Φ₀₂ * Φ₀₃ + Δ)) * isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ := by
  rfl

theorem tendsto_normalized_isoTotalEnergy {μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hμ : μ ≠ 0) (hA₁ : 0 < A₁)
    (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    Tendsto
      (fun Δ ↦ 2 * isoTotalEnergy μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ Δ /
        (μ * grownVolume A₁ Φ₀₂ Φ₀₃ (1 + Δ / (Φ₀₂ * Φ₀₃))))
      atTop (𝓝 (isoPsiTotal Φ₀₂ Φ₀₃ φ₂ φ₃)) := by
  have hpi : (4 * π / 3 : ℝ) ≠ 0 := by positivity
  have hinv_c : Tendsto (fun Δ : ℝ ↦ (1 + Δ / (φ₂ * φ₃)) ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring] using
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    exact h0.comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const (mul_pos hφ₂ hφ₃)))
  have hdiv_zero : Tendsto (fun Δ : ℝ ↦ (Φ₀₂ * Φ₀₃ + Δ)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left atTop (Φ₀₂ * Φ₀₃) tendsto_id).inv_tendsto_atTop
  have hratio_one : Tendsto (fun Δ : ℝ ↦ Δ / (Φ₀₂ * Φ₀₃ + Δ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun Δ : ℝ ↦ 1 - Φ₀₂ * Φ₀₃ * (Φ₀₂ * Φ₀₃ + Δ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv_zero.const_mul (Φ₀₂ * Φ₀₃))
    refine hsub.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Δ (hΔ : 0 < Δ)
    have hpos : 0 < Φ₀₂ * Φ₀₃ + Δ := by positivity
    field_simp; ring
  have h23_zero : Tendsto (fun Δ : ℝ ↦ (1 + Δ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) / (Φ₀₂ * Φ₀₃ + Δ))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun Δ : ℝ ↦ (1 + Δ / (φ₂ * φ₃)) / (Φ₀₂ * Φ₀₃ + Δ)) atTop
        (𝓝 (φ₂ * φ₃)⁻¹) := by
      have hsum : Tendsto (fun Δ : ℝ ↦ (Φ₀₂ * Φ₀₃ + Δ)⁻¹ +
          (φ₂ * φ₃)⁻¹ * (Δ / (Φ₀₂ * Φ₀₃ + Δ))) atTop (𝓝 (φ₂ * φ₃)⁻¹) := by
        simpa using hdiv_zero.add (hratio_one.const_mul (φ₂ * φ₃)⁻¹)
      refine hsum.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Δ (hΔ : 0 < Δ)
      have hpos : 0 < Φ₀₂ * Φ₀₃ + Δ := by positivity
      field_simp [hpos.ne', hφ₂.ne', hφ₃.ne']
    have h23 : Tendsto (fun Δ : ℝ ↦
        (1 + Δ / (φ₂ * φ₃)) ^ (-1 / 3 : ℝ) * ((1 + Δ / (φ₂ * φ₃)) / (Φ₀₂ * Φ₀₃ + Δ)))
        atTop (𝓝 0) := by simpa using hinv_c.mul hlin
    refine h23.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Δ (hΔ : 0 < Δ)
    have hp : 0 < 1 + Δ / (φ₂ * φ₃) := by positivity
    rw [mul_div_assoc', ← rpow_add_one hp.ne', show (-1 / 3 + 1 : ℝ) = (2 / 3 : ℝ) by norm_num]
  have hM : Tendsto (fun Δ : ℝ ↦
      ((1 / 5 : ℝ) * isoAnisoCoeff φ₂ φ₃ * (Δ / (Φ₀₂ * Φ₀₃ + Δ)) *
        (1 - (1 + Δ / (φ₂ * φ₃)) ^ (-1 / 3 : ℝ)) +
        5 * (Δ / (Φ₀₂ * Φ₀₃ + Δ)) + 3 * φ₂ * φ₃ * (Φ₀₂ * Φ₀₃ + Δ)⁻¹ -
        3 * φ₂ * φ₃ * ((1 + Δ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) / (Φ₀₂ * Φ₀₃ + Δ)) -
        3 * (Δ / (Φ₀₂ * Φ₀₃ + Δ)) * (1 + Δ / (φ₂ * φ₃)) ^ (-1 / 3 : ℝ)))
      atTop (𝓝 (isoPsiMatrix φ₂ φ₃)) := by
    have hlim :=
      ((((hratio_one.const_mul ((1 / 5 : ℝ) * isoAnisoCoeff φ₂ φ₃)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_c)).add
        (hratio_one.const_mul 5)).add (hdiv_zero.const_mul (3 * φ₂ * φ₃))).sub
        (h23_zero.const_mul (3 * φ₂ * φ₃)) |>.sub ((hratio_one.const_mul 3).mul hinv_c)
    convert hlim using 2; rw [isoPsiMatrix_def, isoAnisoCoeff_def]; ring
  have htot := hM.add (tendsto_const_nhds (x := isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃))
  rw [← isoPsiTotal_def] at htot
  refine htot.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with Δ (hΔ : 0 < Δ)
  rw [isoTotalEnergy_def, isoMatrixEnergy_closed_form hA₁ hΔ.le hφ₂ hφ₃, grownVolume_def,
    inclusionVolume_def,
    show (1 + Δ / (Φ₀₂ * Φ₀₃)) * ((4 * π / 3) * A₁ ^ 3 * Φ₀₂ * Φ₀₃) =
      (4 * π / 3) * A₁ ^ 3 * (Φ₀₂ * Φ₀₃ + Δ) by field_simp]
  field_simp

end

end Papers.arxiv_2411_04948
