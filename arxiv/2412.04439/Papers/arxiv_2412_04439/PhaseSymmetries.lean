module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04439.ViscosityRegions

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp

/-!
# Viscosity Difference Ratios, Umbilic Ellipse, and Phase Symmetries

Formalizes the viscosity-difference quantities and coordinate-permutation symmetries of Section 4.3
of `arXiv:2412.04439` (*Structure of undercompressive shock waves in three-phase flow in porous
media* by L. F. Lozano, I. Ledoino, B. J. Plohr, and D. Marchesin):

1. **Viscosity difference ratios and umbilic ellipse**: `effViscMinus`, `viscRatioMinus`,
   `mixedContactEllipse`, the sharp bound `(ν_Γ^-)^2 / ν_Γ < ν_Γ`, and the exact equivalence
   `(ν_G^-)^2 / ν_G ≤ 8 ↔ mixedContactEllipse (umbilicPoint) ≤ 0` (`Remark` after
   `lemm:MixedContact`).
2. **Water–oil swap and cyclic phase symmetries**: covariance of `satTriangle`, `coreyFlux`,
   `SatisfiesRankineHugoniot`, `coreyJacobian`, `slowSpeed`, `fastSpeed`, `invState`,
   `umbilicPoint`, and flanking type-II regions under `swapWO` (`w ↔ o`) and `rotState`
   (`(w, o, g) ↦ (o, g, w)`).

## Main declarations

* `effViscMinus`, `viscRatioMinus`, `mixedContactEllipse`, `viscRatioMinus_sq_div_viscRatio_lt`,
  `viscRatioMinus_gas_sq_div_le_eight_iff`, `viscRatioMinus_gas_sq_div_eq_eight_iff`.
* `swapWO`, `rotState`, `InFlankingTypeIIRegion`, `coreyFlux_swapWO`,
  `satisfiesRankineHugoniot_swapWO_iff`, `slowSpeed_swapWO`, `fastSpeed_swapWO`,
  `coreyFlux_rotState`, `satisfiesRankineHugoniot_rotState_iff`, `slowSpeed_rotState`,
  `fastSpeed_rotState`, `rotState_inFlankingTypeIIRegion`.

## Source correspondence

* `main.tex` Section 4.3 (Definition of `ν_Γ^-`, `Remark` on the
  mixed-contact umbilic ellipse, and cyclic symmetry `Remark` on `[W, E]` and `[O, B]`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Viscosity Difference Ratios and Umbilic Ellipse -/

section ViscosityDifference

/-- Signed effective viscosity difference `μ_{αβ}^- = μ_α - μ_β` associated with invariant
vertex `Γ ∈ {G, W, O}`. -/
def effViscMinus (μw μo μg : ℝ) : InvariantVertex → ℝ
  | .gas => μw - μo
  | .water => μo - μg
  | .oil => μw - μg

@[simp] lemma effViscMinus_gas (μw μo μg : ℝ) : effViscMinus μw μo μg .gas = μw - μo := (rfl)
@[simp] lemma effViscMinus_water (μw μo μg : ℝ) : effViscMinus μw μo μg .water = μo - μg := (rfl)
@[simp] lemma effViscMinus_oil (μw μo μg : ℝ) : effViscMinus μw μo μg .oil = μw - μg := (rfl)

/-- Signed viscosity difference ratio `ν_Γ^- = μ_{αβ}^- / μ_γ`. -/
def viscRatioMinus (μw μo μg : ℝ) (Γ : InvariantVertex) : ℝ :=
  effViscMinus μw μo μg Γ / gammaVisc μw μo μg Γ

lemma viscRatioMinus_def (μw μo μg : ℝ) (Γ : InvariantVertex) :
    viscRatioMinus μw μo μg Γ = effViscMinus μw μo μg Γ / gammaVisc μw μo μg Γ := (rfl)

@[simp] lemma viscRatioMinus_apply (μw μo μg : ℝ) (Γ : InvariantVertex) :
    viscRatioMinus μw μo μg Γ = effViscMinus μw μo μg Γ / gammaVisc μw μo μg Γ := (rfl)

lemma viscRatioMinus_sq_div_viscRatio_eq {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    (viscRatioMinus μw μo μg Γ) ^ 2 / viscRatio μw μo μg Γ =
      (effViscMinus μw μo μg Γ) ^ 2 / (gammaVisc μw μo μg Γ * effVisc μw μo μg Γ) := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  have hgam := (gammaVisc_pos hμw hμo hμg Γ).ne'
  simp only [viscRatioMinus_apply, viscRatio_apply]; field_simp [heff, hgam]

/-- Strict inequality `(ν_Γ^-)^2 / ν_Γ < ν_Γ` for positive viscosities. -/
theorem viscRatioMinus_sq_div_viscRatio_lt {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    (viscRatioMinus μw μo μg Γ) ^ 2 / viscRatio μw μo μg Γ < viscRatio μw μo μg Γ := by
  have heff := effVisc_pos hμw hμo hμg Γ
  have hgam := gammaVisc_pos hμw hμo hμg Γ
  have hsq : (effViscMinus μw μo μg Γ) ^ 2 < (effVisc μw μo μg Γ) ^ 2 := by
    cases Γ
    · simp only [effViscMinus_gas, effVisc_gas]; nlinarith
    · simp only [effViscMinus_water, effVisc_water]; nlinarith
    · simp only [effViscMinus_oil, effVisc_oil]; nlinarith
  have hden : 0 < gammaVisc μw μo μg Γ * effVisc μw μo μg Γ := mul_pos hgam heff
  rw [viscRatioMinus_sq_div_viscRatio_eq hμw hμo hμg Γ, viscRatio_apply]
  calc (effViscMinus μw μo μg Γ) ^ 2 / (gammaVisc μw μo μg Γ * effVisc μw μo μg Γ)
      < (effVisc μw μo μg Γ) ^ 2 / (gammaVisc μw μo μg Γ * effVisc μw μo μg Γ) :=
        div_lt_div_of_pos_right hsq hden
    _ = effVisc μw μo μg Γ / gammaVisc μw μo μg Γ := by
        field_simp [hgam.ne', heff.ne']

/-- Ellipse quadratic `9 u_w^2 + 14 u_w u_o + 9 u_o^2 - 8 u_w - 8 u_o` bounding the mixed
double contact region in umbilic coordinates (`Remark` after `lemm:MixedContact`). -/
def mixedContactEllipse (U : Fin 2 → ℝ) : ℝ :=
  9 * (U 0) ^ 2 + 14 * (U 0) * (U 1) + 9 * (U 1) ^ 2 - 8 * (U 0) - 8 * (U 1)

lemma mixedContactEllipse_def :
    mixedContactEllipse = fun U ↦
      9 * (U 0) ^ 2 + 14 * (U 0) * (U 1) + 9 * (U 1) ^ 2 - 8 * (U 0) - 8 * (U 1) := (rfl)

@[simp] lemma mixedContactEllipse_apply (U : Fin 2 → ℝ) :
    mixedContactEllipse U =
      9 * (U 0) ^ 2 + 14 * (U 0) * (U 1) + 9 * (U 1) ^ 2 - 8 * (U 0) - 8 * (U 1) := (rfl)

/-- Exact relation `mixedContactEllipse (umbilicPoint) = ((μ_w - μ_o)^2 - 8 μ_g (μ_w + μ_o)) /
(μ_w + μ_o + μ_g)^2`. -/
theorem mixedContactEllipse_umbilicPoint {μw μo μg : ℝ} (hsum : μw + μo + μg ≠ 0) :
    mixedContactEllipse (umbilicPoint μw μo μg) =
      ((μw - μo) ^ 2 - 8 * μg * (μw + μo)) / (μw + μo + μg) ^ 2 := by
  simp only [mixedContactEllipse_apply, umbilicPoint_zero, umbilicPoint_one]
  field_simp [hsum]; ring

/-- Umbilic-ellipse characterization of `(ν_G^-)^2 / ν_G ≤ 8` (`Remark` after `lemm:MixedContact`).
-/
theorem viscRatioMinus_gas_sq_div_le_eight_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) :
    (viscRatioMinus μw μo μg .gas) ^ 2 / viscRatio μw μo μg .gas ≤ 8 ↔
      mixedContactEllipse (umbilicPoint μw μo μg) ≤ 0 := by
  have hsum : 0 < μw + μo + μg := by linarith
  have hwo : 0 < μg * (μw + μo) := by positivity
  have hsq : 0 < (μw + μo + μg) ^ 2 := sq_pos_of_pos hsum
  rw [viscRatioMinus_sq_div_viscRatio_eq hμw hμo hμg .gas, effViscMinus_gas, gammaVisc_gas,
    effVisc_gas, div_le_iff₀ hwo, mixedContactEllipse_umbilicPoint hsum.ne', div_le_iff₀ hsq,
    zero_mul]
  constructor <;> intro h <;> linarith

/-- Boundary equality `(ν_G^-)^2 / ν_G = 8 ↔ mixedContactEllipse (umbilicPoint) = 0`. -/
theorem viscRatioMinus_gas_sq_div_eq_eight_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) :
    (viscRatioMinus μw μo μg .gas) ^ 2 / viscRatio μw μo μg .gas = 8 ↔
      mixedContactEllipse (umbilicPoint μw μo μg) = 0 := by
  have hsum : 0 < μw + μo + μg := by linarith
  have hwo : 0 < μg * (μw + μo) := by positivity
  rw [viscRatioMinus_sq_div_viscRatio_eq hμw hμo hμg .gas, effViscMinus_gas, gammaVisc_gas,
    effVisc_gas, div_eq_iff hwo.ne', mixedContactEllipse_umbilicPoint hsum.ne',
    div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hsum.ne')]
  constructor <;> intro h <;> linarith

end ViscosityDifference

/-! ### 2. Water–Oil Swap and Cyclic Phase Symmetries -/

section Symmetries

/-- Water–oil coordinate swap `U ↦ (s_o, s_w)`. -/
def swapWO (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![U 1, U 0]

@[simp] lemma swapWO_zero (U : Fin 2 → ℝ) : swapWO U 0 = U 1 := (rfl)
@[simp] lemma swapWO_one (U : Fin 2 → ℝ) : swapWO U 1 = U 0 := (rfl)
@[simp] lemma swapWO_swapWO (U : Fin 2 → ℝ) : swapWO (swapWO U) = U := by
  ext i; fin_cases i <;> rfl
lemma swapWO_injective : Function.Injective swapWO := fun u v h ↦ by
  simpa [swapWO_swapWO] using congrArg swapWO h
lemma satGas_swapWO (U : Fin 2 → ℝ) : satGas (swapWO U) = satGas U := by
  simp [satGas_apply]; ring

lemma swapWO_mem_satTriangle_iff {U : Fin 2 → ℝ} :
    swapWO U ∈ satTriangle ↔ U ∈ satTriangle := by
  simp only [mem_satTriangle_iff, swapWO_zero, swapWO_one]
  constructor <;> rintro ⟨h0, h1, hs⟩ <;> exact ⟨h1, h0, by linarith⟩

lemma coreyFlux_swapWO (μw μo μg : ℝ) (U : Fin 2 → ℝ) :
    coreyFlux μo μw μg (swapWO U) = swapWO (coreyFlux μw μo μg U) := by
  have hT : totalMobility μo μw μg (swapWO U) = totalMobility μw μo μg U := by
    simp only [totalMobility_apply, swapWO_zero, swapWO_one, satGas_swapWO]; ring
  ext i; fin_cases i <;>
    simp only [Fin.reduceFinMk, coreyFlux_zero, coreyFlux_one, coreyFracW_apply, coreyFracO_apply,
      swapWO_zero, swapWO_one, hT]

lemma satisfiesRankineHugoniot_swapWO_iff (μw μo μg σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) :
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μo μw μg) σ
        (swapWO Uminus) (swapWO Uplus) ↔
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus := by
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, MeasureTheory.satisfiesRankineHugoniot_iff,
    coreyFlux_swapWO, coreyFlux_swapWO]
  have hlin : swapWO (coreyFlux μw μo μg Uplus) - swapWO (coreyFlux μw μo μg Uminus) =
      swapWO (coreyFlux μw μo μg Uplus - coreyFlux μw μo μg Uminus) := by
    ext i; fin_cases i <;> simp [Pi.sub_apply]
  have hsmul : σ • (swapWO Uplus - swapWO Uminus) = swapWO (σ • (Uplus - Uminus)) := by
    ext i; fin_cases i <;> simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin, hsmul, swapWO_injective.eq_iff]

private lemma coreyJacobian_swapWO_eq {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    coreyJacobian μo μw μg (swapWO U) = S * coreyJacobian μw μo μg U * S := by
  intro S
  let fS : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := S.mulVecLin.toContinuousLinearMap
  have hfS : ∀ V : Fin 2 → ℝ, fS V = swapWO V := fun V ↦ by
    ext i; fin_cases i <;> simp [fS, S, dotProduct, Fin.sum_univ_two]
  have hfnL : (fun V ↦ swapWO (coreyFlux μw μo μg V)) = fS ∘ coreyFlux μw μo μg :=
    funext fun V ↦ (hfS _).symm
  have hL : HasFDerivAt (fun V ↦ swapWO (coreyFlux μw μo μg V))
      (fS.comp (coreyJacobian μw μo μg U).mulVecLin.toContinuousLinearMap) U := by
    rw [hfnL]
    exact fS.hasFDerivAt.comp U
      (hasFDerivAt_coreyFlux hμw.ne' hμo.ne' hμg.ne' (totalMobility_pos hμw hμo hμg U).ne')
  have hfnR : (fun V ↦ swapWO (coreyFlux μw μo μg V)) = coreyFlux μo μw μg ∘ swapWO :=
    funext fun V ↦ (coreyFlux_swapWO μw μo μg V).symm
  have hfS_deriv : HasFDerivAt swapWO fS U := by
    rw [show swapWO = fun V ↦ fS V from funext fun V ↦ (hfS V).symm]; exact fS.hasFDerivAt
  have hR : HasFDerivAt (fun V ↦ swapWO (coreyFlux μw μo μg V))
      ((coreyJacobian μo μw μg (swapWO U)).mulVecLin.toContinuousLinearMap.comp fS) U := by
    rw [hfnR]
    exact (hasFDerivAt_coreyFlux hμo.ne' hμw.ne' hμg.ne'
      (totalMobility_pos hμo hμw hμg (swapWO U)).ne').comp U hfS_deriv
  have hSS : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  ext i j
  have hv := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L (S *ᵥ Pi.single j 1) i)
    (hR.unique hL)
  change (coreyJacobian μo μw μg (swapWO U) *ᵥ (S *ᵥ (S *ᵥ Pi.single j 1))) i =
    (S *ᵥ (coreyJacobian μw μo μg U *ᵥ (S *ᵥ Pi.single j 1))) i at hv
  have h1 : S *ᵥ (S *ᵥ Pi.single j 1) = Pi.single j 1 := by
    simp only [Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec]
  rw [h1] at hv
  simp only [Matrix.mulVec_mulVec] at hv
  simpa [Matrix.mulVec_single, Matrix.mul_assoc] using hv

private lemma coreyJacobian_swapWO_trace_det {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    (coreyJacobian μo μw μg (swapWO U)).trace = (coreyJacobian μw μo μg U).trace ∧
      (coreyJacobian μo μw μg (swapWO U)).det = (coreyJacobian μw μo μg U).det := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hSS : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hdS : S.det = -1 := by simp [S, Matrix.det_fin_two]
  have hJ := coreyJacobian_swapWO_eq hμw hμo hμg U
  refine ⟨?_, ?_⟩
  · rw [hJ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
  · rw [hJ, Matrix.det_mul, Matrix.det_mul, hdS]; ring

theorem slowSpeed_swapWO {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    slowSpeed μo μw μg (swapWO U) = slowSpeed μw μo μg U := by
  obtain ⟨htr, hdet⟩ := coreyJacobian_swapWO_trace_det hμw hμo hμg U
  simp [slowSpeed_apply, jacDiscr_apply, htr, hdet]

theorem fastSpeed_swapWO {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    fastSpeed μo μw μg (swapWO U) = fastSpeed μw μo μg U := by
  obtain ⟨htr, hdet⟩ := coreyJacobian_swapWO_trace_det hμw hμo hμg U
  simp [fastSpeed_apply, jacDiscr_apply, htr, hdet]

lemma invState_gas_swapWO (μw μo μg s : ℝ) :
    swapWO (invState μw μo μg .gas s) = invState μo μw μg .gas s := by
  ext i; fin_cases i <;> simp [add_comm]

/-- Cyclic coordinate permutation `(s_w, s_o, s_g) ↦ (s_o, s_g, s_w)`, mapping `[W, E]` to
`[G, D]`, `[O, B]` to `[W, E]`, `regionIIO` to `regionIIW`, and `regionIIG` to `regionIIO`. -/
def rotState (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![U 1, satGas U]

@[simp] lemma rotState_zero (U : Fin 2 → ℝ) : rotState U 0 = U 1 := (rfl)
@[simp] lemma rotState_one (U : Fin 2 → ℝ) : rotState U 1 = satGas U := (rfl)
lemma satGas_rotState (U : Fin 2 → ℝ) : satGas (rotState U) = U 0 := by
  simp [satGas_apply]

lemma rotState_injective : Function.Injective rotState := fun u v h ↦ by
  have h0 : satGas (rotState u) = satGas (rotState v) := congrArg satGas h
  have h1 : rotState u 0 = rotState v 0 := congrFun h 0
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1

lemma rotState_leftInverse (V : Fin 2 → ℝ) : rotState ![satGas V, V 0] = V := by
  ext i; fin_cases i
  · simp
  · simp [satGas_apply]; ring

lemma rotState_mem_satTriangle_iff {U : Fin 2 → ℝ} :
    rotState U ∈ satTriangle ↔ U ∈ satTriangle := by
  simp only [mem_satTriangle_iff, rotState_zero, rotState_one, satGas_apply]
  constructor <;> rintro ⟨ha, hb, hc⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

lemma coreyFlux_rotState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    coreyFlux μo μg μw (rotState U) = rotState (coreyFlux μw μo μg U) := by
  have hTw : totalMobility μo μg μw (rotState U) = totalMobility μw μo μg U := by
    simp only [totalMobility_apply, rotState_zero, rotState_one, satGas_rotState]; ring
  have hT := (totalMobility_pos hμw hμo hμg U).ne'
  ext i; fin_cases i
  · simp only [Fin.reduceFinMk, coreyFlux_zero, coreyFracW_apply, rotState_zero, coreyFlux_one,
      coreyFracO_apply, hTw]
  · simp only [Fin.reduceFinMk, coreyFlux_one, coreyFracO_apply, rotState_one, hTw]
    have hsum := coreyFrac_sum_eq_one hT
    simp only [coreyFracW_apply, coreyFracO_apply, coreyFracG_apply, satGas_apply] at hsum
    simp only [satGas_apply, coreyFlux_zero, coreyFlux_one, coreyFracW_apply, coreyFracO_apply]
    linarith

theorem satisfiesRankineHugoniot_rotState_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (σ : ℝ) (Uminus Uplus : Fin 2 → ℝ) :
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μo μg μw) σ
        (rotState Uminus) (rotState Uplus) ↔
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ Uminus Uplus := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, -1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, -1], ![1, 0]]
  have hPiP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hlin : ∀ A B : Fin 2 → ℝ, rotState A - rotState B = P *ᵥ (A - B) := fun A B ↦ by
    ext i; fin_cases i <;>
      simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, satGas_apply]; ring
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, MeasureTheory.satisfiesRankineHugoniot_iff,
    coreyFlux_rotState hμw hμo hμg, coreyFlux_rotState hμw hμo hμg, hlin, hlin,
    ← Matrix.mulVec_smul]
  constructor
  · intro h
    have hm := congrArg (fun v ↦ Pinv *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, hPiP] using hm
  · intro h; simp [h]

private lemma coreyJacobian_rotState_eq {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, -1]]
    let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, -1], ![1, 0]]
    coreyJacobian μo μg μw (rotState U) = P * coreyJacobian μw μo μg U * Pinv := by
  intro P Pinv
  let fP : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := P.mulVecLin.toContinuousLinearMap
  have hrot : ∀ V : Fin 2 → ℝ, rotState V = fP V + ![0, 1] := fun V ↦ by
    ext i; fin_cases i <;> simp [fP, P, dotProduct, Fin.sum_univ_two, satGas_apply]; ring
  have hPP : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hfrot : HasFDerivAt rotState fP U := by
    rw [show rotState = fun V ↦ fP V + ![0, 1] from funext hrot]
    exact fP.hasFDerivAt.add_const _
  have hL : HasFDerivAt (fun V ↦ rotState (coreyFlux μw μo μg V))
      (fP.comp (coreyJacobian μw μo μg U).mulVecLin.toContinuousLinearMap) U := by
    rw [show (fun V ↦ rotState (coreyFlux μw μo μg V)) =
      fun V ↦ fP (coreyFlux μw μo μg V) + ![0, 1] from funext fun V ↦ hrot _]
    exact (fP.hasFDerivAt.comp U (hasFDerivAt_coreyFlux hμw.ne' hμo.ne' hμg.ne'
      (totalMobility_pos hμw hμo hμg U).ne')).add_const _
  have hR : HasFDerivAt (fun V ↦ rotState (coreyFlux μw μo μg V))
      ((coreyJacobian μo μg μw (rotState U)).mulVecLin.toContinuousLinearMap.comp fP) U := by
    rw [show (fun V ↦ rotState (coreyFlux μw μo μg V)) =
      fun V ↦ coreyFlux μo μg μw (rotState V) from
      funext fun V ↦ (coreyFlux_rotState hμw hμo hμg V).symm]
    exact (hasFDerivAt_coreyFlux hμo.ne' hμg.ne' hμw.ne'
      (totalMobility_pos hμo hμg hμw (rotState U)).ne').comp U hfrot
  ext i j
  have hv := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L (Pinv *ᵥ Pi.single j 1) i)
    (hR.unique hL)
  change (coreyJacobian μo μg μw (rotState U) *ᵥ (P *ᵥ (Pinv *ᵥ Pi.single j 1))) i =
    (P *ᵥ (coreyJacobian μw μo μg U *ᵥ (Pinv *ᵥ Pi.single j 1))) i at hv
  have h1 : P *ᵥ (Pinv *ᵥ Pi.single j 1) = Pi.single j 1 := by
    simp only [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
  rw [h1] at hv
  simp only [Matrix.mulVec_mulVec] at hv
  simpa [Matrix.mulVec_single, Matrix.mul_assoc] using hv

private lemma coreyJacobian_rotState_trace_det {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    (coreyJacobian μo μg μw (rotState U)).trace = (coreyJacobian μw μo μg U).trace ∧
      (coreyJacobian μo μg μw (rotState U)).det = (coreyJacobian μw μo μg U).det := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, -1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, -1], ![1, 0]]
  have hPiP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hdP : P.det = 1 := by simp [P, Matrix.det_fin_two]
  have hdPinv : Pinv.det = 1 := by simp [Pinv, Matrix.det_fin_two]
  have hJ := coreyJacobian_rotState_eq hμw hμo hμg U
  refine ⟨?_, ?_⟩
  · rw [hJ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPiP, Matrix.one_mul]
  · rw [hJ, Matrix.det_mul, Matrix.det_mul, hdP, hdPinv]; ring

theorem slowSpeed_rotState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    slowSpeed μo μg μw (rotState U) = slowSpeed μw μo μg U := by
  obtain ⟨htr, hdet⟩ := coreyJacobian_rotState_trace_det hμw hμo hμg U
  simp [slowSpeed_apply, jacDiscr_apply, htr, hdet]

theorem fastSpeed_rotState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (U : Fin 2 → ℝ) :
    fastSpeed μo μg μw (rotState U) = fastSpeed μw μo μg U := by
  obtain ⟨htr, hdet⟩ := coreyJacobian_rotState_trace_det hμw hμo hμg U
  simp [fastSpeed_apply, jacDiscr_apply, htr, hdet]

lemma rotState_invState_water {μw μo μg : ℝ} (hog : μo + μg ≠ 0) (s : ℝ) :
    rotState (invState μw μo μg .water s) = invState μo μg μw .gas s := by
  ext i; fin_cases i
  · simp
  · simp only [Fin.reduceFinMk, rotState_one, satGas_invState_water hog, invState_gas_one]

lemma rotState_invState_oil {μw μo μg : ℝ} (hwg : μw + μg ≠ 0) (s : ℝ) :
    rotState (invState μw μo μg .oil s) = invState μo μg μw .water s := by
  ext i; fin_cases i
  · simp
  · simp only [Fin.reduceFinMk, rotState_one, satGas_invState_oil hwg, invState_water_one,
      add_comm]

lemma rotState_umbilicPoint {μw μo μg : ℝ} (hsum : μw + μo + μg ≠ 0) :
    rotState (umbilicPoint μw μo μg) = umbilicPoint μo μg μw := by
  ext i; fin_cases i
  · simp [add_comm, add_left_comm]
  · simp only [Fin.reduceFinMk, rotState_one, satGas_umbilicPoint hsum, umbilicPoint_one,
      add_comm, add_left_comm]

/-- Hypothesis predicate matching the two type-II regions flanking invariant vertex `Γ`:
`II_O ∪ II_W` for `G`, `II_G ∪ II_O` for `W`, and `II_W ∪ II_G` for `O`. -/
def InFlankingTypeIIRegion (μw μo μg : ℝ) : InvariantVertex → Prop
  | .gas => umbilicPoint μw μo μg ∈ regionIIO ∨ umbilicPoint μw μo μg ∈ regionIIW
  | .water => umbilicPoint μw μo μg ∈ regionIIG ∨ umbilicPoint μw μo μg ∈ regionIIO
  | .oil => umbilicPoint μw μo μg ∈ regionIIW ∨ umbilicPoint μw μo μg ∈ regionIIG

@[simp] lemma inFlankingTypeIIRegion_gas (μw μo μg : ℝ) :
    InFlankingTypeIIRegion μw μo μg .gas ↔
      umbilicPoint μw μo μg ∈ regionIIO ∨ umbilicPoint μw μo μg ∈ regionIIW := (Iff.rfl)
@[simp] lemma inFlankingTypeIIRegion_water (μw μo μg : ℝ) :
    InFlankingTypeIIRegion μw μo μg .water ↔
      umbilicPoint μw μo μg ∈ regionIIG ∨ umbilicPoint μw μo μg ∈ regionIIO := (Iff.rfl)
@[simp] lemma inFlankingTypeIIRegion_oil (μw μo μg : ℝ) :
    InFlankingTypeIIRegion μw μo μg .oil ↔
      umbilicPoint μw μo μg ∈ regionIIW ∨ umbilicPoint μw μo μg ∈ regionIIG := (Iff.rfl)

lemma rotState_region_water_to_gas {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) :
    InFlankingTypeIIRegion μw μo μg .water → InFlankingTypeIIRegion μo μg μw .gas := by
  have hsum : 0 < μw + μo + μg := by linarith
  have hsum' : 0 < μo + μg + μw := by linarith
  have hum' : umbilicPoint μo μg μw ∈ satTriangle :=
    satTriangleInterior_subset (umbilicPoint_mem_satTriangleInterior hμo hμg hμw)
  rw [inFlankingTypeIIRegion_water, inFlankingTypeIIRegion_gas]
  rintro (hG | hO)
  · left; refine mem_regionIIO_iff.mpr ⟨hum', ?_⟩
    have hlt := (mem_regionIIG_iff.mp hG).2
    rw [umbilicPoint_one, lt_div_iff₀ hsum']
    rw [umbilicPoint_zero, umbilicPoint_one, ← add_div, div_lt_iff₀ hsum] at hlt; linarith
  · right; refine mem_regionIIW_iff.mpr ⟨hum', ?_⟩
    have hlt := (mem_regionIIO_iff.mp hO).2
    rw [umbilicPoint_zero, lt_div_iff₀ hsum']
    rw [umbilicPoint_one, lt_div_iff₀ hsum] at hlt; linarith

lemma rotState_region_oil_to_water {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) :
    InFlankingTypeIIRegion μw μo μg .oil → InFlankingTypeIIRegion μo μg μw .water := by
  have hsum : 0 < μw + μo + μg := by linarith
  have hsum' : 0 < μo + μg + μw := by linarith
  have hum' : umbilicPoint μo μg μw ∈ satTriangle :=
    satTriangleInterior_subset (umbilicPoint_mem_satTriangleInterior hμo hμg hμw)
  rw [inFlankingTypeIIRegion_oil, inFlankingTypeIIRegion_water]
  rintro (hW | hG)
  · left; refine mem_regionIIG_iff.mpr ⟨hum', ?_⟩
    have hlt := (mem_regionIIW_iff.mp hW).2
    rw [umbilicPoint_zero, umbilicPoint_one, ← add_div, div_lt_iff₀ hsum']
    rw [umbilicPoint_zero, lt_div_iff₀ hsum] at hlt; linarith
  · right; refine mem_regionIIO_iff.mpr ⟨hum', ?_⟩
    have hlt := (mem_regionIIG_iff.mp hG).2
    rw [umbilicPoint_one, lt_div_iff₀ hsum']
    rw [umbilicPoint_zero, umbilicPoint_one, ← add_div, div_lt_iff₀ hsum] at hlt; linarith

end Symmetries

end Papers.arxiv_2412_04439
