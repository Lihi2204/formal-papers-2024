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

public import Papers.arxiv_2412_04439.MixedContact

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-!
# Non-Classical Undercompressive Shocks along Invariant Lines

Formalizes the invariant-line non-classical shock classification of Section 5 of `arXiv:2412.04439`
(*Structure of undercompressive shock waves in three-phase flow in porous media* by L. F. Lozano,
I. Ledoino, B. J. Plohr, and D. Marchesin):

1. **Reduced shock speed and 1D viscous-profile criterion**: `invShockSpeed`, `invProfileQuad`,
   and the theorem `isRescaledViscousProfile_id_of_rh_le_lambdaB` showing that for any
   `0 ≤ sL < sM ≤ 1` satisfying Rankine–Hugoniot at speed `0 < σ ≤ λ_b(sL)`, one also gets
   `λ_b(sM) < σ` and an explicit monotone 2D viscous profile along `[Γ, B]`.
2. **Characteristic endpoint formulas and polynomial factorizations**: `sSState`
   (`\eqref{eq:x1x20}`), `polyA` (`\eqref{eq:x1x22A}`), `sFAState`, `polyB`
   (`\eqref{eq:x1x25A}`), `sFBState`, `polyQ` (`\eqref{eq:x1x23}`), and `sB2Star`.
3. **Undercompressive intervals (`1 < ν_Γ ≤ 8`)**: `thm_x1x2` (`1 < ν_Γ ≤ 8`; see
   `ReducedSharpness` for `cor_x1x2r8`, `cor_x1x2r8_of_viscRatioMinus`, and `thm_x1x2x32`).

## Main declarations

* `invShockSpeed`, `invProfileQuad`, `isRescaledViscousProfile_id_of_rh_le_lambdaB`.
* `sSState`, `sSState_den_pos`, `polyQ`, `polyA`, `sFAState`, `polyB`, `sFBState`, `sB2Star`.
* `thm_x1x2`.

## Source correspondence

* `main.tex` Section 5 (`\label{section:TransMap}`, `\eqref{eq:x1x2}`–`\eqref{eq:discX2}`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Reduced Shock Speed and 1D Viscous-Profile Criterion -/

section ReducedShockAndProfile

/-- Explicit shock speed `σ(s₁; s₂) = ν (s₁ + s₂ - 2 s₁ s₂) / (D(s₁) D(s₂))` along an invariant
line from `\eqref{identity0}`. -/
def invShockSpeed (ν s₁ s₂ : ℝ) : ℝ :=
  (s₁ + s₂ - 2 * s₁ * s₂) * ν / (reducedDenom ν s₁ * reducedDenom ν s₂)

lemma invShockSpeed_def :
    invShockSpeed =
      fun ν s₁ s₂ ↦ (s₁ + s₂ - 2 * s₁ * s₂) * ν / (reducedDenom ν s₁ * reducedDenom ν s₂) :=
  (rfl)

@[simp] lemma invShockSpeed_apply (ν s₁ s₂ : ℝ) :
    invShockSpeed ν s₁ s₂ =
      (s₁ + s₂ - 2 * s₁ * s₂) * ν / (reducedDenom ν s₁ * reducedDenom ν s₂) := (rfl)

lemma invShockSpeed_comm (ν s₁ s₂ : ℝ) :
    invShockSpeed ν s₁ s₂ = invShockSpeed ν s₂ s₁ := by
  simp only [invShockSpeed_apply]; ring

lemma invShockSpeed_pos {ν s₁ s₂ : ℝ} (hν : 0 < ν) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂)
    (hs₂ : s₂ ≤ 1) : 0 < invShockSpeed ν s₁ s₂ := by
  have hden : 0 < reducedDenom ν s₁ * reducedDenom ν s₂ :=
    mul_pos (reducedDenom_pos hν s₁) (reducedDenom_pos hν s₂)
  have hnum : 0 < s₁ + s₂ - 2 * s₁ * s₂ := by
    have heq : s₁ + s₂ - 2 * s₁ * s₂ = s₁ * (1 - s₂) + s₂ * (1 - s₁) := by ring
    rw [heq]
    have h1 : 0 ≤ s₁ * (1 - s₂) := mul_nonneg hs₁ (sub_nonneg.mpr hs₂)
    have h2 : 0 < s₂ * (1 - s₁) := mul_pos (hs₁.trans_lt hs₁₂) (by linarith)
    linarith
  exact div_pos (mul_pos hnum hν) hden

theorem satisfiesRankineHugoniot_reducedFlux_invShockSpeed {ν : ℝ} (hν : 0 < ν) (s₁ s₂ : ℝ) :
    MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν) (invShockSpeed ν s₁ s₂) s₁ s₂ := by
  apply reducedRH_of_identity hν
  have hD₁ := (reducedDenom_pos hν s₁).ne'
  have hD₂ := (reducedDenom_pos hν s₂).ne'
  rw [invShockSpeed_apply]; field_simp [hν.ne', hD₁, hD₂]; ring

theorem invShockSpeed_eq_of_rh {ν σ s₁ s₂ : ℝ} (hν : 0 < ν) (hne : s₁ ≠ s₂)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν) σ s₁ s₂) :
    σ = invShockSpeed ν s₁ s₂ := by
  have hid := (reducedRH_identity_iff hν hne).mp hRH
  have hden : reducedDenom ν s₁ * reducedDenom ν s₂ ≠ 0 :=
    mul_ne_zero (reducedDenom_pos hν s₁).ne' (reducedDenom_pos hν s₂).ne'
  have hmul : σ * (reducedDenom ν s₁ * reducedDenom ν s₂) = (s₁ + s₂ - 2 * s₁ * s₂) * ν := by
    field_simp [hν.ne'] at hid; linarith
  rw [invShockSpeed_apply, eq_div_iff hden]; exact hmul

theorem satisfiesRankineHugoniot_invState_invShockSpeed {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s₁ s₂ : ℝ) :
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
        (invShockSpeed (viscRatio μw μo μg Γ) s₁ s₂)
        (invState μw μo μg Γ s₁) (invState μw μo μg Γ s₂) :=
  (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ _ s₁ s₂).mpr
    (satisfiesRankineHugoniot_reducedFlux_invShockSpeed (viscRatio_pos hμw hμo hμg Γ) s₁ s₂)

/-- Quadratic numerator `ν (x + sL - 2 x sL) - σ D(sL) D(x)` governing the sign of
`reducedFlux ν x - reducedFlux ν sL - σ (x - sL)`. -/
def invProfileQuad (ν σ sL x : ℝ) : ℝ :=
  ν * (x + sL - 2 * x * sL) - σ * reducedDenom ν sL * reducedDenom ν x

lemma invProfileQuad_def :
    invProfileQuad =
      fun ν σ sL x ↦ ν * (x + sL - 2 * x * sL) - σ * reducedDenom ν sL * reducedDenom ν x :=
  (rfl)

@[simp] lemma invProfileQuad_apply (ν σ sL x : ℝ) :
    invProfileQuad ν σ sL x =
      ν * (x + sL - 2 * x * sL) - σ * reducedDenom ν sL * reducedDenom ν x := (rfl)

lemma reducedFlux_sub_sub_eq {ν : ℝ} (hν : 0 < ν) (σ sL x : ℝ) :
    reducedFlux ν x - reducedFlux ν sL - σ * (x - sL) =
      (x - sL) * invProfileQuad ν σ sL x / (reducedDenom ν sL * reducedDenom ν x) := by
  have hDL := (reducedDenom_pos hν sL).ne'
  have hDx := (reducedDenom_pos hν x).ne'
  rw [invProfileQuad_apply, reducedFlux_sub_eq hν sL x]
  field_simp [hDL, hDx]

lemma invProfileQuad_self {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (σ s : ℝ) :
    invProfileQuad (viscRatio μw μo μg Γ) σ s s =
      (reducedDenom (viscRatio μw μo μg Γ) s) ^ 2 * (lambdaB μw μo μg Γ s - σ) := by
  have hD := (reducedDenom_pos (viscRatio_pos hμw hμo hμg Γ) s).ne'
  rw [invProfileQuad_apply, lambdaB_eq_reduced hμw hμo hμg Γ s]
  field_simp [hD]; ring

lemma invProfileQuad_eq_zero_of_rh {ν σ sL sM : ℝ} (hν : 0 < ν) (hne : sL ≠ sM)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν) σ sL sM) :
    invProfileQuad ν σ sL sM = 0 := by
  have hid := (reducedRH_identity_iff hν hne).mp hRH
  rw [invProfileQuad_apply]
  have hmul : σ * reducedDenom ν sL * reducedDenom ν sM = ν * (sM + sL - 2 * sM * sL) := by
    field_simp [hν.ne'] at hid; linarith
  linarith

private lemma invProfileQuad_poly_identity (ν σ sL sM x : ℝ) :
    (sM - sL) * invProfileQuad ν σ sL x =
      (sM - x) * invProfileQuad ν σ sL sL +
        σ * reducedDenom ν sL * (1 + ν) * (sM - sL) * (x - sL) * (sM - x) +
        (x - sL) * invProfileQuad ν σ sL sM := by
  simp only [invProfileQuad_apply, reducedDenom_apply]; ring

private lemma invProfileQuad_endpoint_sum {ν σ sL sM : ℝ}
    (hQ : invProfileQuad ν σ sL sM = 0) :
    reducedDenom ν sM * invProfileQuad ν σ sL sL +
      reducedDenom ν sL * invProfileQuad ν σ sM sM +
      σ * (1 + ν) * reducedDenom ν sL * reducedDenom ν sM * (sM - sL) ^ 2 = 0 := by
  have hsig : σ * reducedDenom ν sL * reducedDenom ν sM = ν * (sM + sL - 2 * sM * sL) := by
    rw [invProfileQuad_apply] at hQ; linarith
  have hL : reducedDenom ν sM * invProfileQuad ν σ sL sL =
      2 * ν * sL * (1 - sL) * reducedDenom ν sM -
        reducedDenom ν sL * (σ * reducedDenom ν sL * reducedDenom ν sM) := by
    simp only [invProfileQuad_apply]; ring
  have hM : reducedDenom ν sL * invProfileQuad ν σ sM sM =
      2 * ν * sM * (1 - sM) * reducedDenom ν sL -
        reducedDenom ν sM * (σ * reducedDenom ν sL * reducedDenom ν sM) := by
    simp only [invProfileQuad_apply]; ring
  have hS : σ * (1 + ν) * reducedDenom ν sL * reducedDenom ν sM * (sM - sL) ^ 2 =
      (1 + ν) * (sM - sL) ^ 2 * (σ * reducedDenom ν sL * reducedDenom ν sM) := by ring
  rw [hL, hM, hS, hsig]
  simp only [reducedDenom_apply]; ring

lemma contDiff_reducedFlux {ν : ℝ} (hν : 0 < ν) : ContDiff ℝ 1 (reducedFlux ν) := by
  have hden : ContDiff ℝ 1 (reducedDenom ν) := by
    have heq : reducedDenom ν = fun s : ℝ ↦ s ^ 2 + ν * (1 - s) ^ 2 :=
      funext fun s ↦ reducedDenom_apply ν s
    rw [heq]
    exact (contDiff_id.pow 2).add (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))
  rw [reducedFlux_def]
  exact (contDiff_id.pow 2).div hden fun s ↦ (reducedDenom_pos hν s).ne'

/-- Whenever `0 ≤ sL < sM ≤ 1` satisfy Rankine–Hugoniot at `0 < σ ≤ λ_b(sL)`, the right speed
satisfies `λ_b(sM) < σ` and there exists a strictly monotone 2D viscous profile on `[Γ, B]`. -/
theorem isRescaledViscousProfile_id_of_rh_le_lambdaB {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {sL sM σ : ℝ} (hsL0 : 0 ≤ sL) (hlt : sL < sM) (hsM1 : sM ≤ 1) (hσ : 0 < σ)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot
      (reducedFlux (viscRatio μw μo μg Γ)) σ sL sM)
    (hσ_le : σ ≤ lambdaB μw μo μg Γ sL) :
    lambdaB μw μo μg Γ sM < σ ∧
      ∃ γ : ℝ → Fin 2 → ℝ, StrictMono (effSat Γ ∘ γ) ∧
        (∀ ξ : ℝ, effSat Γ (γ ξ) ∈ Ioo sL sM) ∧
        IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1) σ
          (invState μw μo μg Γ sL) (invState μw μo μg Γ sM) γ := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hDL := reducedDenom_pos hν sL
  have hDM := reducedDenom_pos hν sM
  have hQM : invProfileQuad ν σ sL sM = 0 := invProfileQuad_eq_zero_of_rh hν hlt.ne hRH
  have hQL_nn : 0 ≤ invProfileQuad ν σ sL sL := by
    rw [invProfileQuad_self hμw hμo hμg Γ σ sL]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hσ_le)
  have hsum := invProfileQuad_endpoint_sum hQM
  have hQM_neg : invProfileQuad ν σ sM sM < 0 := by
    have hT1 : 0 ≤ reducedDenom ν sM * invProfileQuad ν σ sL sL := mul_nonneg hDM.le hQL_nn
    have hT3 : 0 < σ * (1 + ν) * reducedDenom ν sL * reducedDenom ν sM * (sM - sL) ^ 2 :=
      mul_pos (mul_pos (mul_pos (mul_pos hσ (by linarith)) hDL) hDM)
        (sq_pos_of_pos (sub_pos.mpr hlt))
    have hneg : reducedDenom ν sL * invProfileQuad ν σ sM sM < 0 := by linarith
    exact neg_of_mul_neg_right hneg hDL.le
  have hlamM : lambdaB μw μo μg Γ sM < σ := by
    rw [invProfileQuad_self hμw hμo hμg Γ σ sM] at hQM_neg
    linarith [neg_of_mul_neg_right hQM_neg (sq_nonneg _)]
  let g : ℝ → ℝ := fun x ↦ reducedFlux ν x - reducedFlux ν sL - σ * (x - sL)
  have hg_c1 : ContDiffOn ℝ 1 g univ :=
    ((contDiff_reducedFlux hν).sub contDiff_const |>.sub
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  have hga : g sL = 0 := by simp [g]
  have hgb : g sM = 0 := by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff, smul_eq_mul] at hRH
    simp only [g]; linarith
  have hg_pos : ∀ x ∈ Ioo sL sM, 0 < g x := fun x hx ↦ by
    have hQx_pos : 0 < invProfileQuad ν σ sL x := by
      have hid := invProfileQuad_poly_identity ν σ sL sM x
      rw [hQM, mul_zero, add_zero] at hid
      have h1 : 0 ≤ (sM - x) * invProfileQuad ν σ sL sL :=
        mul_nonneg (sub_pos.mpr hx.2).le hQL_nn
      have h2 : 0 < σ * reducedDenom ν sL * (1 + ν) * (sM - sL) * (x - sL) * (sM - x) :=
        mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hσ hDL) (by linarith)) (sub_pos.mpr hlt))
          (sub_pos.mpr hx.1)) (sub_pos.mpr hx.2)
      have hmul : 0 < (sM - sL) * invProfileQuad ν σ sL x := by linarith
      exact pos_of_mul_pos_right hmul (sub_pos.mpr hlt).le
    rw [show g x = (x - sL) * invProfileQuad ν σ sL x / (reducedDenom ν sL * reducedDenom ν x)
      from reducedFlux_sub_sub_eq hν σ sL x]
    exact div_pos (mul_pos (sub_pos.mpr hx.1) hQx_pos) (mul_pos hDL (reducedDenom_pos hν x))
  obtain ⟨γ₀, hmono, hmem, hhet⟩ := ODE.exists_strictMono_heteroclinic_of_pos_on_Ioo
    hlt isOpen_univ (subset_univ _) hg_c1 hga hgb hg_pos
  have hγ_icc : ∀ ξ : ℝ, γ₀ ξ ∈ Icc (0 : ℝ) 1 := fun ξ ↦
    ⟨hsL0.trans (hmem ξ).1.le, (hmem ξ).2.le.trans hsM1⟩
  have hprof := (isViscousProfile_id_invState_iff hμw hμo hμg Γ σ sL sM hγ_icc).mpr hhet
  refine ⟨hlamM, fun ξ ↦ invState μw μo μg Γ (γ₀ ξ), ?_, ?_, hprof⟩
  · intro ξ₁ ξ₂ hltξ
    simpa only [Function.comp_apply, effSat_invState heff] using hmono hltξ
  · intro ξ
    simpa only [effSat_invState heff] using hmem ξ

end ReducedShockAndProfile

/-! ### 2. Characteristic Endpoints and Polynomial Factorizations -/

section EndpointAlgebra

/-- Slow-characteristic left endpoint `s_S(ν, s_M) = ν s_M / (2 (1 + ν) s_M^2 + ν (1 - 2 s_M))`
from `\eqref{eq:x1x20}`. -/
def sSState (ν sM : ℝ) : ℝ :=
  ν * sM / (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM))

lemma sSState_def :
    sSState = fun ν sM ↦ ν * sM / (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) := (rfl)

@[simp] lemma sSState_apply (ν sM : ℝ) :
    sSState ν sM = ν * sM / (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) := (rfl)

/-- Quadratic discriminant factor `Q(ν, s_M) = (4 ν + 8) s_M^2 - 4 ν s_M - ν` from
`\eqref{eq:x1x23}`. -/
def polyQ (ν sM : ℝ) : ℝ := (4 * ν + 8) * sM ^ 2 - 4 * ν * sM - ν

@[simp] lemma polyQ_apply (ν sM : ℝ) : polyQ ν sM = (4 * ν + 8) * sM ^ 2 - 4 * ν * sM - ν := (rfl)

/-- Quadratic `P_A(s) = 2 s_M (1 + ν) s^2 - (2 s_M + 1) ν s + ν s_M` (`\eqref{eq:x1x22A}`). -/
def polyA (ν sM s : ℝ) : ℝ := 2 * sM * (1 + ν) * s ^ 2 - (2 * sM + 1) * ν * s + ν * sM

@[simp] lemma polyA_apply (ν sM s : ℝ) :
    polyA ν sM s = 2 * sM * (1 + ν) * s ^ 2 - (2 * sM + 1) * ν * s + ν * sM := (rfl)

/-- Quadratic `P_B(s) = (2 s_M - 1)(ν + 1) s^2 - 2 s_M (ν + 1) s + ν` (`\eqref{eq:x1x25A}`). -/
def polyB (ν sM s : ℝ) : ℝ := (2 * sM - 1) * (ν + 1) * s ^ 2 - 2 * sM * (ν + 1) * s + ν

@[simp] lemma polyB_apply (ν sM s : ℝ) :
    polyB ν sM s = (2 * sM - 1) * (ν + 1) * s ^ 2 - 2 * sM * (ν + 1) * s + ν := (rfl)

/-- Larger root of `polyA ν sM s = 0` (`\eqref{eq:x1x22A}`, case (a) of `thm:x1x2`). -/
def sFAState (ν sM : ℝ) : ℝ :=
  ((2 * sM + 1) * ν + Real.sqrt (-ν * polyQ ν sM)) / (4 * sM * (1 + ν))

@[simp] lemma sFAState_apply (ν sM : ℝ) :
    sFAState ν sM =
      ((2 * sM + 1) * ν + Real.sqrt (-ν * polyQ ν sM)) / (4 * sM * (1 + ν)) := (rfl)

/-- Smaller root of `polyA ν sM s = 0` (`\eqref{eq:x1x22A}`). -/
def sFAStateMinus (ν sM : ℝ) : ℝ :=
  ((2 * sM + 1) * ν - Real.sqrt (-ν * polyQ ν sM)) / (4 * sM * (1 + ν))

@[simp] lemma sFAStateMinus_apply (ν sM : ℝ) :
    sFAStateMinus ν sM =
      ((2 * sM + 1) * ν - Real.sqrt (-ν * polyQ ν sM)) / (4 * sM * (1 + ν)) := (rfl)

/-- Rationalized smaller root of `polyB ν sM s = 0` (`\eqref{eq:x1x25A}`, case (b) of `thm:x1x2`).
-/
def sFBState (ν sM : ℝ) : ℝ :=
  2 * ν /
    (2 * sM * (ν + 1) + Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν)))

@[simp] lemma sFBState_apply (ν sM : ℝ) :
    sFBState ν sM =
      2 * ν /
        (2 * sM * (ν + 1) + Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν))) :=
  (rfl)

/-- Opposite-edge extension `s_{\mathbb{B}_2^*} = (3 ν + √(ν (ν - 8))) / (4 (ν + 1))` for
`ν > 8` (`cor:x1x2r8`). -/
def sB2Star (ν : ℝ) : ℝ := (3 * ν + Real.sqrt (ν * (ν - 8))) / (4 * (ν + 1))

@[simp] lemma sB2Star_apply (ν : ℝ) :
    sB2Star ν = (3 * ν + Real.sqrt (ν * (ν - 8))) / (4 * (ν + 1)) := (rfl)

/-- Strict positivity of the `sSState` denominator `2 (1 + ν) s_M^2 + ν (1 - 2 s_M)` for `ν > 0`.
-/
lemma sSState_den_pos {ν : ℝ} (hν : 0 < ν) (sM : ℝ) :
    0 < 2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM) := by
  nlinarith [sq_nonneg (2 * (1 + ν) * sM - ν), mul_pos hν (by linarith : 0 < ν + 2)]

lemma sFBState_radicand_pos {ν : ℝ} (hν : 0 < ν) (sM : ℝ) :
    0 < 4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν) := by
  have heq : 4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν) =
      4 * ((ν + 1) * sM - ν) ^ 2 + 4 * ν := by ring
  rw [heq]; linarith [sq_nonneg ((ν + 1) * sM - ν)]

private lemma invShockSpeed_sub_lambdaA_raw {ν : ℝ} (hν : 0 < ν) (s sM : ℝ) :
    (invShockSpeed ν s sM - 2 * s / reducedDenom ν s) * reducedDenom ν s * reducedDenom ν sM =
      (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * (sSState ν sM - s) := by
  have hDs := (reducedDenom_pos hν s).ne'
  have hDM := (reducedDenom_pos hν sM).ne'
  have hdenS := (sSState_den_pos hν sM).ne'
  rw [invShockSpeed_apply, sSState_apply, mul_sub, mul_div_cancel₀ _ hdenS]
  have hlhs : (s + sM - 2 * s * sM) * ν / (reducedDenom ν s * reducedDenom ν sM) -
      2 * s / reducedDenom ν s =
      ((s + sM - 2 * s * sM) * ν - 2 * s * reducedDenom ν sM) /
        (reducedDenom ν s * reducedDenom ν sM) := by
    field_simp [hDs, hDM]
  rw [hlhs, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hDs hDM)]
  simp only [reducedDenom_apply]; ring

lemma invShockSpeed_sub_lambdaA_eq {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s sM : ℝ) :
    let ν := viscRatio μw μo μg Γ
    (invShockSpeed ν s sM - lambdaA μw μo μg Γ s) * reducedDenom ν s * reducedDenom ν sM =
      (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * (sSState ν sM - s) := by
  rw [lambdaA_eq_reduced hμw hμo hμg Γ s]
  exact invShockSpeed_sub_lambdaA_raw (viscRatio_pos hμw hμo hμg Γ) s sM

private lemma lambdaA_right_sub_invShockSpeed_raw {ν : ℝ} (hν : 0 < ν) (s sM : ℝ) :
    (2 * sM / reducedDenom ν sM - invShockSpeed ν s sM) * reducedDenom ν s * reducedDenom ν sM =
      polyA ν sM s := by
  have hDs := (reducedDenom_pos hν s).ne'
  have hDM := (reducedDenom_pos hν sM).ne'
  rw [invShockSpeed_apply, polyA_apply]
  have hlhs : 2 * sM / reducedDenom ν sM -
      (s + sM - 2 * s * sM) * ν / (reducedDenom ν s * reducedDenom ν sM) =
      (2 * sM * reducedDenom ν s - (s + sM - 2 * s * sM) * ν) /
        (reducedDenom ν s * reducedDenom ν sM) := by
    field_simp [hDs, hDM]
  rw [hlhs, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hDs hDM)]
  simp only [reducedDenom_apply]; ring

lemma lambdaA_right_sub_invShockSpeed_eq {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s sM : ℝ) :
    let ν := viscRatio μw μo μg Γ
    (lambdaA μw μo μg Γ sM - invShockSpeed ν s sM) * reducedDenom ν s * reducedDenom ν sM =
      polyA ν sM s := by
  rw [lambdaA_eq_reduced hμw hμo hμg Γ sM]
  exact lambdaA_right_sub_invShockSpeed_raw (viscRatio_pos hμw hμo hμg Γ) s sM

private lemma invShockSpeed_sub_lambdaB_raw {ν : ℝ} (hν : 0 < ν) (s sM : ℝ) :
    (invShockSpeed ν s sM - 2 * ν * s * (1 - s) / (reducedDenom ν s) ^ 2) *
        (reducedDenom ν s) ^ 2 * reducedDenom ν sM =
      ν * (sM - s) * polyB ν sM s := by
  have hDs := (reducedDenom_pos hν s).ne'
  have hDM := (reducedDenom_pos hν sM).ne'
  rw [invShockSpeed_apply, polyB_apply]
  have hlhs : (s + sM - 2 * s * sM) * ν / (reducedDenom ν s * reducedDenom ν sM) -
      2 * ν * s * (1 - s) / (reducedDenom ν s) ^ 2 =
      ((s + sM - 2 * s * sM) * ν * reducedDenom ν s -
        2 * ν * s * (1 - s) * reducedDenom ν sM) /
        ((reducedDenom ν s) ^ 2 * reducedDenom ν sM) := by
    field_simp [hDs, hDM]
  rw [hlhs, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hDs) hDM)]
  simp only [reducedDenom_apply]; ring

lemma invShockSpeed_sub_lambdaB_eq {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s sM : ℝ) :
    let ν := viscRatio μw μo μg Γ
    (invShockSpeed ν s sM - lambdaB μw μo μg Γ s) * (reducedDenom ν s) ^ 2 * reducedDenom ν sM =
      ν * (sM - s) * polyB ν sM s := by
  rw [lambdaB_eq_reduced hμw hμo hμg Γ s]
  exact invShockSpeed_sub_lambdaB_raw (viscRatio_pos hμw hμo hμg Γ) s sM

lemma sSState_one (ν : ℝ) : sSState ν 1 = sB1 ν := by
  rw [sSState_apply, sB1_apply]; ring_nf

lemma sSState_half {ν : ℝ} (hν : ν ≠ 0) : sSState ν (1 / 2) = sUmbilic ν := by
  rw [sSState_apply, sUmbilic_apply]; field_simp [hν]; ring

lemma sB1_le_sSState {ν sM : ℝ} (hν : 0 < ν) (hsM : sUmbilic ν ≤ sM) (hsM1 : sM ≤ 1) :
    sB1 ν ≤ sSState ν sM := by
  have hden := sSState_den_pos hν sM
  have h2ν : 0 < 2 + ν := by linarith
  have hlin : 0 ≤ 2 * (1 + ν) * sM - ν := by
    rw [sUmbilic_apply, div_le_iff₀ (by linarith)] at hsM; linarith
  rw [sB1_apply, sSState_apply, div_le_div_iff₀ h2ν hden]
  have hid : ν * sM * (2 + ν) - ν * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) =
      ν * (1 - sM) * (2 * (1 + ν) * sM - ν) := by ring
  have hnn : 0 ≤ ν * (1 - sM) * (2 * (1 + ν) * sM - ν) :=
    mul_nonneg (mul_nonneg hν.le (sub_nonneg.mpr hsM1)) hlin
  linarith

lemma sSState_lt_sUmbilic {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM : 1 / 2 < sM) : sSState ν sM < sUmbilic ν := by
  have hden := sSState_den_pos hν sM
  have h1 : 0 < 1 + ν := by linarith
  have hlin : 0 < (1 + ν) * sM - ν := by
    rw [sUmbilic_apply, div_lt_iff₀ h1] at hsU; linarith
  rw [sSState_apply, sUmbilic_apply, div_lt_div_iff₀ hden h1]
  have hid : ν * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) - ν * sM * (1 + ν) =
      ν * ((1 + ν) * sM - ν) * (2 * sM - 1) := by ring
  have hp : 0 < ν * ((1 + ν) * sM - ν) * (2 * sM - 1) :=
    mul_pos (mul_pos hν hlin) (by linarith)
  linarith

lemma sUmbilic_lt_sSState {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM : sM < 1 / 2) : sUmbilic ν < sSState ν sM := by
  have hden := sSState_den_pos hν sM
  have h1 : 0 < 1 + ν := by linarith
  have hlin : 0 < (1 + ν) * sM - ν := by
    rw [sUmbilic_apply, div_lt_iff₀ h1] at hsU; linarith
  rw [sSState_apply, sUmbilic_apply, div_lt_div_iff₀ h1 hden]
  have hid : ν * sM * (1 + ν) - ν * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) =
      ν * ((1 + ν) * sM - ν) * (1 - 2 * sM) := by ring
  have hp : 0 < ν * ((1 + ν) * sM - ν) * (1 - 2 * sM) :=
    mul_pos (mul_pos hν hlin) (by linarith)
  linarith

lemma sSState_pos {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 < sM) : 0 < sSState ν sM :=
  div_pos (mul_pos hν hsM) (sSState_den_pos hν sM)

lemma sFBState_pos {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 ≤ sM) : 0 < sFBState ν sM := by
  have hr := Real.sqrt_pos.mpr (sFBState_radicand_pos hν sM)
  rw [sFBState_apply]
  exact div_pos (by positivity) (by nlinarith)

lemma sFBState_half {ν : ℝ} (hν : 0 < ν) : sFBState ν (1 / 2) = sUmbilic ν := by
  rw [sFBState_apply, sUmbilic_apply]
  have hr : 4 * (ν + 1) * ((ν + 1) * (1 / 2 : ℝ) ^ 2 - 2 * ν * (1 / 2) + ν) = (ν + 1) ^ 2 := by
    ring
  rw [hr, Real.sqrt_sq (by linarith)]
  field_simp [(by linarith : 1 + ν ≠ 0)]; ring

lemma sFBState_one {ν : ℝ} (hν : 0 < ν) : sFBState ν 1 = sB2 ν := by
  rw [sFBState_apply, sB2_apply]
  have h1 : 0 < ν + 1 := by linarith
  have hr : 4 * (ν + 1) * ((ν + 1) * (1 : ℝ) ^ 2 - 2 * ν * 1 + ν) =
      (2 * Real.sqrt (ν + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1.le]; ring
  rw [hr, Real.sqrt_sq (by positivity)]
  have hsr_pos : 0 < Real.sqrt (ν + 1) := Real.sqrt_pos.mpr h1
  have hsq : Real.sqrt (ν + 1) ^ 2 = ν + 1 := Real.sq_sqrt h1.le
  rw [div_eq_div_iff (by positivity) hsr_pos.ne']
  nlinarith [hsq]

lemma sFBState_lt_sUmbilic {ν sM : ℝ} (hν : 0 < ν) (hsM : 1 / 2 < sM) :
    sFBState ν sM < sUmbilic ν := by
  set R := Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (sFBState_radicand_pos hν sM)
  have hR_sq : R ^ 2 = 4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν) :=
    Real.sq_sqrt (sFBState_radicand_pos hν sM).le
  have hlt_sq : (2 * (1 - sM) * (ν + 1)) ^ 2 < R ^ 2 := by
    rw [hR_sq]; nlinarith
  have hlt_lin : 2 * (1 - sM) * (ν + 1) < R :=
    lt_of_pow_lt_pow_left₀ 2 hR_pos.le hlt_sq
  rw [sFBState_apply, sUmbilic_apply, div_lt_div_iff₀ (by nlinarith) (by linarith)]
  change 2 * ν * (1 + ν) < ν * (2 * sM * (ν + 1) + R)
  nlinarith

lemma sFBState_antiOn {ν s₁ s₂ : ℝ} (hν : 0 < ν) (hs₁ : sUmbilic ν ≤ s₁) (hlt : s₁ ≤ s₂) :
    sFBState ν s₂ ≤ sFBState ν s₁ := by
  have hs₁_pos : 0 < s₁ := (sUmbilic_mem_Ioo hν).1.trans_le hs₁
  have h1 : 0 < ν + 1 := by linarith
  have hU1 : 0 ≤ s₁ - sUmbilic ν := sub_nonneg.mpr hs₁
  have hU2 : s₁ - sUmbilic ν ≤ s₂ - sUmbilic ν := by linarith
  have hrad_le : (ν + 1) * s₁ ^ 2 - 2 * ν * s₁ + ν ≤
      (ν + 1) * s₂ ^ 2 - 2 * ν * s₂ + ν := by
    have hfac1 : (ν + 1) * s₁ ^ 2 - 2 * ν * s₁ + ν =
        (ν + 1) * (s₁ - sUmbilic ν) ^ 2 + ν / (ν + 1) := by
      rw [sUmbilic_apply]; field_simp [h1.ne']; ring
    have hfac2 : (ν + 1) * s₂ ^ 2 - 2 * ν * s₂ + ν =
        (ν + 1) * (s₂ - sUmbilic ν) ^ 2 + ν / (ν + 1) := by
      rw [sUmbilic_apply]; field_simp [h1.ne']; ring
    rw [hfac1, hfac2]
    have hsq : (s₁ - sUmbilic ν) ^ 2 ≤ (s₂ - sUmbilic ν) ^ 2 :=
      pow_le_pow_left₀ hU1 hU2 2
    linarith [mul_le_mul_of_nonneg_left hsq h1.le]
  have hsqrt : Real.sqrt (4 * (ν + 1) * ((ν + 1) * s₁ ^ 2 - 2 * ν * s₁ + ν)) ≤
      Real.sqrt (4 * (ν + 1) * ((ν + 1) * s₂ ^ 2 - 2 * ν * s₂ + ν)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrad_le (by positivity))
  have hden₁ : 0 < 2 * s₁ * (ν + 1) +
      Real.sqrt (4 * (ν + 1) * ((ν + 1) * s₁ ^ 2 - 2 * ν * s₁ + ν)) := by
    have hR := Real.sqrt_pos.mpr (sFBState_radicand_pos hν s₁)
    positivity
  have hden_le : 2 * s₁ * (ν + 1) +
      Real.sqrt (4 * (ν + 1) * ((ν + 1) * s₁ ^ 2 - 2 * ν * s₁ + ν)) ≤
      2 * s₂ * (ν + 1) +
      Real.sqrt (4 * (ν + 1) * ((ν + 1) * s₂ ^ 2 - 2 * ν * s₂ + ν)) := by
    nlinarith
  rw [sFBState_apply, sFBState_apply]
  exact div_le_div_of_nonneg_left (by positivity) hden₁ hden_le

lemma polyB_sFBState {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 ≤ sM) :
    polyB ν sM (sFBState ν sM) = 0 := by
  set R := Real.sqrt (4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (sFBState_radicand_pos hν sM)
  have hR_sq : R ^ 2 = 4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν) :=
    Real.sq_sqrt (sFBState_radicand_pos hν sM).le
  have hden : 2 * sM * (ν + 1) + R ≠ 0 := by nlinarith
  rw [polyB_apply, sFBState_apply]
  change (2 * sM - 1) * (ν + 1) * (2 * ν / (2 * sM * (ν + 1) + R)) ^ 2 -
      2 * sM * (ν + 1) * (2 * ν / (2 * sM * (ν + 1) + R)) + ν = 0
  have hmul : ((2 * sM - 1) * (ν + 1) * (2 * ν / (2 * sM * (ν + 1) + R)) ^ 2 -
      2 * sM * (ν + 1) * (2 * ν / (2 * sM * (ν + 1) + R)) + ν) *
      (2 * sM * (ν + 1) + R) ^ 2 =
      ν * (R ^ 2 - 4 * (ν + 1) * ((ν + 1) * sM ^ 2 - 2 * ν * sM + ν)) := by
    field_simp [hden]; ring
  rw [hR_sq, sub_self, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hden)

private lemma polyB_factor_slope_neg {ν sM s : ℝ} (hν : 0 < ν) (hsM : 1 / 2 < sM) (hs1 : s ≤ 1) :
    (2 * sM - 1) * (ν + 1) * (s + sFBState ν sM) - 2 * sM * (ν + 1) < 0 := by
  have hF1 : sFBState ν sM < 1 :=
    (sFBState_lt_sUmbilic hν hsM).trans (sUmbilic_mem_Ioo hν).2
  have h1 : 0 < (2 * sM - 1) * (ν + 1) := mul_pos (by linarith) (by linarith)
  have hB1 : polyB ν sM 1 = -1 := by rw [polyB_apply]; ring
  have hfac1 : polyB ν sM 1 = (1 - sFBState ν sM) *
      ((2 * sM - 1) * (ν + 1) * (1 + sFBState ν sM) - 2 * sM * (ν + 1)) := by
    have h0 := polyB_sFBState (sM := sM) hν (by linarith)
    rw [polyB_apply] at h0 ⊢; linear_combination h0
  have hslope1 : (2 * sM - 1) * (ν + 1) * (1 + sFBState ν sM) - 2 * sM * (ν + 1) < 0 := by
    have hneg : (1 - sFBState ν sM) *
        ((2 * sM - 1) * (ν + 1) * (1 + sFBState ν sM) - 2 * sM * (ν + 1)) < 0 := by
      linarith
    exact neg_of_mul_neg_right hneg (sub_pos.mpr hF1).le
  nlinarith

lemma polyB_neg_iff {ν sM s : ℝ} (hν : 0 < ν) (hsM : 1 / 2 < sM) (hs1 : s ≤ 1) :
    polyB ν sM s < 0 ↔ sFBState ν sM < s := by
  have hfac : polyB ν sM s = (s - sFBState ν sM) *
      ((2 * sM - 1) * (ν + 1) * (s + sFBState ν sM) - 2 * sM * (ν + 1)) := by
    have h0 := polyB_sFBState (sM := sM) hν (by linarith)
    rw [polyB_apply] at h0 ⊢; linear_combination h0
  have hslope := polyB_factor_slope_neg hν hsM hs1
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨hp, _⟩ | ⟨_, hp⟩)
    · exact sub_pos.mp hp
    · linarith
  · intro hlt
    exact Or.inl ⟨sub_pos.mpr hlt, hslope⟩

lemma polyB_nonpos_iff {ν sM s : ℝ} (hν : 0 < ν) (hsM : 1 / 2 < sM) (hs1 : s ≤ 1) :
    polyB ν sM s ≤ 0 ↔ sFBState ν sM ≤ s := by
  have hfac : polyB ν sM s = (s - sFBState ν sM) *
      ((2 * sM - 1) * (ν + 1) * (s + sFBState ν sM) - 2 * sM * (ν + 1)) := by
    have h0 := polyB_sFBState (sM := sM) hν (by linarith)
    rw [polyB_apply] at h0 ⊢; linear_combination h0
  have hslope := polyB_factor_slope_neg hν hsM hs1
  rw [hfac, mul_nonpos_iff]
  constructor
  · rintro (⟨hp, _⟩ | ⟨_, hp⟩)
    · exact sub_nonneg.mp hp
    · linarith
  · intro hle
    exact Or.inl ⟨sub_nonneg.mpr hle, hslope.le⟩

lemma polyA_sFAState {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 < sM) (hQ : polyQ ν sM ≤ 0) :
    polyA ν sM (sFAState ν sM) = 0 := by
  have hsq : Real.sqrt (-ν * polyQ ν sM) ^ 2 = -ν * polyQ ν sM :=
    Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos (by linarith) hQ)
  have hden : 4 * sM * (1 + ν) ≠ 0 := by positivity
  rw [polyA_apply, sFAState_apply]
  have hid : 2 * sM * (1 + ν) *
      (((2 * sM + 1) * ν + Real.sqrt (-ν * polyQ ν sM)) / (4 * sM * (1 + ν))) ^ 2 -
      (2 * sM + 1) * ν *
        (((2 * sM + 1) * ν + Real.sqrt (-ν * polyQ ν sM)) / (4 * sM * (1 + ν))) + ν * sM =
      (Real.sqrt (-ν * polyQ ν sM) ^ 2 - (-ν * polyQ ν sM)) / (8 * sM * (1 + ν)) := by
    rw [polyQ_apply]; field_simp [hden]; ring
  rw [hid, hsq, sub_self, zero_div]

lemma polyA_eq_factor {ν sM s : ℝ} (hν : 0 < ν) (hsM : 0 < sM) (hQ : polyQ ν sM ≤ 0) :
    polyA ν sM s = 2 * sM * (1 + ν) * (s - sFAStateMinus ν sM) * (s - sFAState ν sM) := by
  set r := Real.sqrt (-ν * polyQ ν sM)
  have hsq : r ^ 2 = -ν * polyQ ν sM :=
    Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos (by linarith) hQ)
  have hden : 4 * sM * (1 + ν) ≠ 0 := by positivity
  rw [polyA_apply, sFAStateMinus_apply, sFAState_apply]
  change 2 * sM * (1 + ν) * s ^ 2 - (2 * sM + 1) * ν * s + ν * sM =
    2 * sM * (1 + ν) * (s - ((2 * sM + 1) * ν - r) / (4 * sM * (1 + ν))) *
      (s - ((2 * sM + 1) * ν + r) / (4 * sM * (1 + ν)))
  have hmul : 8 * sM * (1 + ν) *
      (2 * sM * (1 + ν) * s ^ 2 - (2 * sM + 1) * ν * s + ν * sM -
        2 * sM * (1 + ν) * (s - ((2 * sM + 1) * ν - r) / (4 * sM * (1 + ν))) *
          (s - ((2 * sM + 1) * ν + r) / (4 * sM * (1 + ν)))) = 0 := by
    have hid : 8 * sM * (1 + ν) *
        (2 * sM * (1 + ν) * s ^ 2 - (2 * sM + 1) * ν * s + ν * sM -
          2 * sM * (1 + ν) * (s - ((2 * sM + 1) * ν - r) / (4 * sM * (1 + ν))) *
            (s - ((2 * sM + 1) * ν + r) / (4 * sM * (1 + ν)))) =
        r ^ 2 - (-ν * ((4 * ν + 8) * sM ^ 2 - 4 * ν * sM - ν)) := by
      field_simp [hden]; ring
    rw [hid, hsq, polyQ_apply, sub_self]
  have hdiff0 : 2 * sM * (1 + ν) * s ^ 2 - (2 * sM + 1) * ν * s + ν * sM -
      2 * sM * (1 + ν) * (s - ((2 * sM + 1) * ν - r) / (4 * sM * (1 + ν))) *
        (s - ((2 * sM + 1) * ν + r) / (4 * sM * (1 + ν))) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (by positivity)
  linarith

lemma sFAState_pos {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 < sM) : 0 < sFAState ν sM := by
  rw [sFAState_apply]
  have hrt : 0 ≤ Real.sqrt (-ν * polyQ ν sM) := Real.sqrt_nonneg _
  positivity

lemma sFAStateMinus_pos {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 < sM) (hQ : polyQ ν sM ≤ 0) :
    0 < sFAStateMinus ν sM := by
  have hr_sq : Real.sqrt (-ν * polyQ ν sM) ^ 2 = -ν * polyQ ν sM :=
    Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos (by linarith) hQ)
  have hlt_sq : Real.sqrt (-ν * polyQ ν sM) ^ 2 < ((2 * sM + 1) * ν) ^ 2 := by
    rw [hr_sq, polyQ_apply]
    nlinarith [mul_pos hν (mul_pos (sq_pos_of_pos hsM) (by linarith : 0 < 1 + ν))]
  have hlt : Real.sqrt (-ν * polyQ ν sM) < (2 * sM + 1) * ν :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
  rw [sFAStateMinus_apply]
  exact div_pos (sub_pos.mpr hlt) (by positivity)

lemma sFAStateMinus_le_sFAState {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 < sM) :
    sFAStateMinus ν sM ≤ sFAState ν sM := by
  rw [sFAStateMinus_apply, sFAState_apply]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.sqrt_nonneg (-ν * polyQ ν sM)]) (by positivity)

lemma polyQ_neg_of_lt_sFastDoubleRight {ν sM : ℝ} (h1 : 1 < ν) (h0 : 0 ≤ sM)
    (hlt : sM < sFastDoubleRight ν) : polyQ ν sM < 0 := by
  have hν : 0 < ν := by linarith
  set r := Real.sqrt (2 * ν * (ν + 1))
  have hr_sq : r ^ 2 = 2 * ν * (ν + 1) := Real.sq_sqrt (by positivity)
  have h0R : polyQ ν (sFastDoubleRight ν) = 0 := by
    rw [polyQ_apply, sFastDoubleRight_apply]
    change (4 * ν + 8) * ((ν + r) / (2 * (ν + 2))) ^ 2 -
      4 * ν * ((ν + r) / (2 * (ν + 2))) - ν = 0
    have hmul : ((4 * ν + 8) * ((ν + r) / (2 * (ν + 2))) ^ 2 -
        4 * ν * ((ν + r) / (2 * (ν + 2))) - ν) * (ν + 2) =
        r ^ 2 - 2 * ν * (ν + 1) := by
      field_simp [(by linarith : ν + 2 ≠ 0)]; ring
    rw [hr_sq, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith)
  have hm : (ν - r) / (2 * (ν + 2)) < 0 := by
    have hlt_sq : ν ^ 2 < r ^ 2 := by rw [hr_sq]; nlinarith
    have hlt_r : ν < r := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hlt_sq
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt_r) (by linarith)
  have hfac : polyQ ν sM = (4 * ν + 8) * (sM - sFastDoubleRight ν) *
      (sM - (ν - r) / (2 * (ν + 2))) := by
    rw [← sub_zero (polyQ ν sM), ← h0R, polyQ_apply, polyQ_apply, sFastDoubleRight_apply]
    change (4 * ν + 8) * sM ^ 2 - 4 * ν * sM - ν -
        ((4 * ν + 8) * ((ν + r) / (2 * (ν + 2))) ^ 2 -
          4 * ν * ((ν + r) / (2 * (ν + 2))) - ν) =
      (4 * ν + 8) * (sM - (ν + r) / (2 * (ν + 2))) * (sM - (ν - r) / (2 * (ν + 2)))
    field_simp [(by linarith : ν + 2 ≠ 0)]; ring
  rw [hfac]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)

lemma polyQ_le_zero_iff_le_sFastDoubleRight {ν sM : ℝ} (h1 : 1 < ν) (h0 : 0 ≤ sM) :
    polyQ ν sM ≤ 0 ↔ sM ≤ sFastDoubleRight ν := by
  have hν : 0 < ν := by linarith
  set r := Real.sqrt (2 * ν * (ν + 1))
  have hr_sq : r ^ 2 = 2 * ν * (ν + 1) := Real.sq_sqrt (by positivity)
  have h0R : polyQ ν (sFastDoubleRight ν) = 0 := by
    rw [polyQ_apply, sFastDoubleRight_apply]
    change (4 * ν + 8) * ((ν + r) / (2 * (ν + 2))) ^ 2 -
      4 * ν * ((ν + r) / (2 * (ν + 2))) - ν = 0
    have hmul : ((4 * ν + 8) * ((ν + r) / (2 * (ν + 2))) ^ 2 -
        4 * ν * ((ν + r) / (2 * (ν + 2))) - ν) * (ν + 2) =
        r ^ 2 - 2 * ν * (ν + 1) := by
      field_simp [(by linarith : ν + 2 ≠ 0)]; ring
    rw [hr_sq, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith)
  have hm : (ν - r) / (2 * (ν + 2)) < 0 := by
    have hlt_sq : ν ^ 2 < r ^ 2 := by rw [hr_sq]; nlinarith
    have hlt_r : ν < r := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hlt_sq
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt_r) (by linarith)
  have hfac : polyQ ν sM = (4 * ν + 8) * (sM - sFastDoubleRight ν) *
      (sM - (ν - r) / (2 * (ν + 2))) := by
    rw [← sub_zero (polyQ ν sM), ← h0R, polyQ_apply, polyQ_apply, sFastDoubleRight_apply]
    change (4 * ν + 8) * sM ^ 2 - 4 * ν * sM - ν -
        ((4 * ν + 8) * ((ν + r) / (2 * (ν + 2))) ^ 2 -
          4 * ν * ((ν + r) / (2 * (ν + 2))) - ν) =
      (4 * ν + 8) * (sM - (ν + r) / (2 * (ν + 2))) * (sM - (ν - r) / (2 * (ν + 2)))
    field_simp [(by linarith : ν + 2 ≠ 0)]; ring
  have hf1 : 0 < 4 * ν + 8 := by linarith
  have hf2 : 0 < sM - (ν - r) / (2 * (ν + 2)) := by linarith
  rw [hfac, mul_assoc, mul_nonpos_iff]
  constructor
  · rintro (⟨_, hn⟩ | ⟨hn, _⟩)
    · have : sM - sFastDoubleRight ν ≤ 0 := nonpos_of_mul_nonpos_left hn hf2
      linarith
    · linarith
  · intro hle
    exact Or.inl ⟨hf1.le, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hf2.le⟩

lemma polyQ_pos_of_nu_le_one {ν sM : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hsM : 1 / 2 < sM) :
    0 < polyQ ν sM := by
  have hhalf : 0 ≤ polyQ ν (1 / 2) := by rw [polyQ_apply]; linarith
  have hdiff : polyQ ν sM - polyQ ν (1 / 2) =
      (sM - 1 / 2) * ((4 * ν + 8) * (sM + 1 / 2) - 4 * ν) := by
    simp only [polyQ_apply]; ring
  have hpos : 0 < (sM - 1 / 2) * ((4 * ν + 8) * (sM + 1 / 2) - 4 * ν) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

lemma sFAState_sFastDoubleRight {ν : ℝ} (hν : 0 < ν) :
    sFAState ν (sFastDoubleRight ν) = sFastDoubleLeft ν := by
  set r2 := Real.sqrt (2 * ν * (ν + 1))
  set r1 := Real.sqrt (2 * ν / (ν + 1))
  have hr_sq : r2 ^ 2 = 2 * ν * (ν + 1) := Real.sq_sqrt (by positivity)
  have h0R : polyQ ν (sFastDoubleRight ν) = 0 := by
    rw [polyQ_apply, sFastDoubleRight_apply]
    change (4 * ν + 8) * ((ν + r2) / (2 * (ν + 2))) ^ 2 -
      4 * ν * ((ν + r2) / (2 * (ν + 2))) - ν = 0
    have hmul : ((4 * ν + 8) * ((ν + r2) / (2 * (ν + 2))) ^ 2 -
        4 * ν * ((ν + r2) / (2 * (ν + 2))) - ν) * (ν + 2) =
        r2 ^ 2 - 2 * ν * (ν + 1) := by
      field_simp [(by linarith : ν + 2 ≠ 0)]; ring
    rw [hr_sq, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith)
  have hR_pos : 0 < sFastDoubleRight ν := by
    rw [sFastDoubleRight_apply]; exact div_pos (by positivity) (by positivity)
  have hsqL : r1 * (ν + 1) = r2 := by
    have hm := Real.sqrt_mul (show 0 ≤ 2 * ν / (ν + 1) by positivity) ((ν + 1) ^ 2)
    rw [Real.sqrt_sq (by linarith)] at hm
    rw [← hm]; congr 1; field_simp [(by linarith : ν + 1 ≠ 0)]
  rw [sFAState_apply, h0R, mul_zero, Real.sqrt_zero, add_zero, sFastDoubleRight_apply,
    sFastDoubleLeft_apply]
  change (2 * ((ν + r2) / (2 * (ν + 2))) + 1) * ν /
      (4 * ((ν + r2) / (2 * (ν + 2))) * (1 + ν)) = 1 / 2 * r1
  have hnum_eq : 2 * ((2 * ((ν + r2) / (2 * (ν + 2))) + 1) * ν) * (ν + 2) =
      2 * ν * (2 * (ν + 1) + r2) := by
    field_simp [(by linarith : ν + 2 ≠ 0)]; ring
  have hden_eq : (4 * ((ν + r2) / (2 * (ν + 2))) * (1 + ν)) * r1 * (ν + 2) =
      2 * ν * (2 * (ν + 1) + r2) := by
    have hcalc : (4 * ((ν + r2) / (2 * (ν + 2))) * (1 + ν)) * r1 * (ν + 2) =
        2 * (ν + r2) * (r1 * (ν + 1)) := by
      field_simp [(by linarith : ν + 2 ≠ 0)]; ring
    rw [hcalc, hsqL]
    linear_combination 2 * hr_sq
  rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) (by norm_num)]
  apply mul_right_cancel₀ (by linarith : ν + 2 ≠ 0)
  linarith

lemma sFAState_one {ν : ℝ} : sFAState ν 1 = sB2Star ν := by
  rw [sFAState_apply, sB2Star_apply, polyQ_apply]
  have h1 : -ν * ((4 * ν + 8) * 1 ^ 2 - 4 * ν * 1 - ν) = ν * (ν - 8) := by ring
  rw [h1]; ring_nf

lemma sFAState_antiOn_Ioc {ν s₁ s₂ : ℝ} (hν : 0 < ν) (h1 : 0 < s₁) (hle : s₁ ≤ s₂) :
    sFAState ν s₂ ≤ sFAState ν s₁ := by
  have h2 : 0 < s₂ := h1.trans_le hle
  have hinv : 1 / s₂ ≤ 1 / s₁ := one_div_le_one_div_of_le h1 hle
  have hinv_pos₂ : 0 < 1 / s₂ := one_div_pos.mpr h2
  have hFA_eq : ∀ s : ℝ, 0 < s →
      sFAState ν s =
        (ν * (2 + 1 / s) +
          Real.sqrt (ν * (ν * (1 / s) ^ 2 + 4 * ν * (1 / s) - (4 * ν + 8)))) /
          (4 * (1 + ν)) := fun s hs ↦ by
    have hrt : Real.sqrt (-ν * polyQ ν s) =
        s * Real.sqrt (ν * (ν * (1 / s) ^ 2 + 4 * ν * (1 / s) - (4 * ν + 8))) := by
      have heq : -ν * polyQ ν s =
          s ^ 2 * (ν * (ν * (1 / s) ^ 2 + 4 * ν * (1 / s) - (4 * ν + 8))) := by
        rw [polyQ_apply]; field_simp [hs.ne']; ring
      rw [heq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    rw [sFAState_apply, hrt]
    field_simp [hs.ne', (by linarith : 1 + ν ≠ 0)]
  rw [hFA_eq s₂ h2, hFA_eq s₁ h1]
  have hsq : (1 / s₂) ^ 2 ≤ (1 / s₁) ^ 2 := pow_le_pow_left₀ hinv_pos₂.le hinv 2
  have hmono : ν * (1 / s₂) ^ 2 + 4 * ν * (1 / s₂) - (4 * ν + 8) ≤
      ν * (1 / s₁) ^ 2 + 4 * ν * (1 / s₁) - (4 * ν + 8) := by nlinarith
  exact div_le_div_of_nonneg_right
    (add_le_add (by nlinarith) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmono hν.le)))
    (by positivity)

lemma sB2Star_lt_sB1_lt_sUmbilic {ν : ℝ} (h8 : 8 < ν) :
    0 < sB2Star ν ∧ sB2Star ν < sUmbilic ν := by
  have hν : 0 < ν := by linarith
  have hr_sq : Real.sqrt (ν * (ν - 8)) ^ 2 = ν * (ν - 8) := Real.sq_sqrt (by nlinarith)
  refine ⟨div_pos (by positivity) (by positivity), ?_⟩
  rw [sB2Star_apply, sUmbilic_apply, div_lt_div_iff₀ (by positivity) (by linarith)]
  have hlt : Real.sqrt (ν * (ν - 8)) ^ 2 < ν ^ 2 := by rw [hr_sq]; nlinarith
  have hrt : Real.sqrt (ν * (ν - 8)) < ν := lt_of_pow_lt_pow_left₀ 2 hν.le hlt
  nlinarith

lemma sFAState_lt_sUmbilic {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM_half : 1 / 2 < sM) (hQ : polyQ ν sM ≤ 0) :
    sFAState ν sM < sUmbilic ν := by
  have hsM : 0 < sM := (sUmbilic_mem_Ioo hν).1.trans hsU
  have h1 : 0 < 1 + ν := by linarith
  have hlin : 0 < (1 + ν) * sM - ν := by
    rw [sUmbilic_apply, div_lt_iff₀ h1] at hsU; linarith
  have hr_sq : Real.sqrt (-ν * polyQ ν sM) ^ 2 = -ν * polyQ ν sM :=
    Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos (by linarith) hQ)
  have hsq : Real.sqrt (-ν * polyQ ν sM) ^ 2 < (ν * (2 * sM - 1)) ^ 2 := by
    rw [hr_sq, polyQ_apply]
    have hid : (ν * (2 * sM - 1)) ^ 2 - (-ν * ((4 * ν + 8) * sM ^ 2 - 4 * ν * sM - ν)) =
        8 * ν * sM * ((1 + ν) * sM - ν) := by ring
    nlinarith [mul_pos (mul_pos hν hsM) hlin]
  have hrt : Real.sqrt (-ν * polyQ ν sM) < ν * (2 * sM - 1) :=
    lt_of_pow_lt_pow_left₀ 2 (by nlinarith) hsq
  rw [sFAState_apply, sUmbilic_apply, div_lt_div_iff₀ (by positivity) h1]
  nlinarith

end EndpointAlgebra

/-! ### 3. Exact Ordering of Characteristic Endpoints -/

section EndpointOrdering

private def sLinPoint (ν sM : ℝ) : ℝ := ν * sM * (3 - 2 * sM) / (4 * sM ^ 2 + ν)

private lemma sLinPoint_mem_Ioo {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1) :
    0 < sLinPoint ν sM ∧ sLinPoint ν sM < sUmbilic ν := by
  have hsM : 0 < sM := by linarith
  have hden : 0 < 4 * sM ^ 2 + ν := by positivity
  have h1 : 0 < 1 + ν := by linarith
  have hU_lt : 0 < (1 + ν) * sM - ν := by
    rw [sUmbilic_apply, div_lt_iff₀ h1] at hsU; linarith
  refine ⟨div_pos (mul_pos (mul_pos hν hsM) (by linarith)) hden, ?_⟩
  rw [sLinPoint, sUmbilic_apply, div_lt_div_iff₀ hden h1]
  have hid : ν * (4 * sM ^ 2 + ν) - ν * sM * (3 - 2 * sM) * (1 + ν) =
      ν * (2 * sM - 1) * ((ν + 3) * sM - ν) := by ring
  have hp : 0 < ν * (2 * sM - 1) * ((ν + 3) * sM - ν) :=
    mul_pos (mul_pos hν (by linarith)) (by linarith)
  linarith

private lemma polyA_sLinPoint {ν : ℝ} (hν : 0 < ν) (sM : ℝ) :
    polyA ν sM (sLinPoint ν sM) * (4 * sM ^ 2 + ν) ^ 2 =
      2 * sM * ν * reducedDenom ν sM * polyQ ν sM := by
  have hden : 4 * sM ^ 2 + ν ≠ 0 := by positivity
  have hlin : (4 * sM ^ 2 + ν) * sLinPoint ν sM = ν * sM * (3 - 2 * sM) := by
    rw [sLinPoint, mul_div_cancel₀ _ hden]
  have hsq : (4 * sM ^ 2 + ν) ^ 2 * sLinPoint ν sM ^ 2 = (ν * sM * (3 - 2 * sM)) ^ 2 := by
    linear_combination ((4 * sM ^ 2 + ν) * sLinPoint ν sM + ν * sM * (3 - 2 * sM)) * hlin
  rw [polyA_apply, reducedDenom_apply, polyQ_apply]
  linear_combination 2 * sM * (1 + ν) * hsq - (2 * sM + 1) * ν * (4 * sM ^ 2 + ν) * hlin

private lemma polyB_sLinPoint {ν : ℝ} (hν : 0 < ν) (sM : ℝ) :
    polyB ν sM (sLinPoint ν sM) * (4 * sM ^ 2 + ν) ^ 2 =
      ν * (2 * sM - 1) * reducedDenom ν sM * polyQ ν sM := by
  have hden : 4 * sM ^ 2 + ν ≠ 0 := by positivity
  have hlin : (4 * sM ^ 2 + ν) * sLinPoint ν sM = ν * sM * (3 - 2 * sM) := by
    rw [sLinPoint, mul_div_cancel₀ _ hden]
  have hsq : (4 * sM ^ 2 + ν) ^ 2 * sLinPoint ν sM ^ 2 = (ν * sM * (3 - 2 * sM)) ^ 2 := by
    linear_combination ((4 * sM ^ 2 + ν) * sLinPoint ν sM + ν * sM * (3 - 2 * sM)) * hlin
  rw [polyB_apply, reducedDenom_apply, polyQ_apply]
  linear_combination (2 * sM - 1) * (ν + 1) * hsq -
    2 * sM * (ν + 1) * (4 * sM ^ 2 + ν) * hlin

private lemma polyA_polyB_lin {ν sM s : ℝ} (hν : 0 < ν) :
    (2 * sM - 1) * polyA ν sM s - 2 * sM * polyB ν sM s =
      (4 * sM ^ 2 + ν) * (s - sLinPoint ν sM) := by
  have hden : 4 * sM ^ 2 + ν ≠ 0 := by positivity
  have hlin : (4 * sM ^ 2 + ν) * sLinPoint ν sM = ν * sM * (3 - 2 * sM) := by
    rw [sLinPoint, mul_div_cancel₀ _ hden]
  rw [polyA_apply, polyB_apply]
  linear_combination hlin

private lemma polyA_sSState {ν sM : ℝ} (hν : 0 < ν) :
    polyA ν sM (sSState ν sM) * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) ^ 2 =
      4 * ν * sM ^ 2 * ((ν + 1) * sM - ν) * reducedDenom ν sM := by
  have hden := (sSState_den_pos hν sM).ne'
  have hlin : (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * sSState ν sM = ν * sM := by
    rw [sSState_apply, mul_div_cancel₀ _ hden]
  have hsq : (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) ^ 2 * sSState ν sM ^ 2 = (ν * sM) ^ 2 := by
    linear_combination
      ((2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * sSState ν sM + ν * sM) * hlin
  rw [polyA_apply, reducedDenom_apply]
  linear_combination 2 * sM * (1 + ν) * hsq -
    (2 * sM + 1) * ν * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * hlin

private lemma polyB_sSState {ν sM : ℝ} (hν : 0 < ν) :
    polyB ν sM (sSState ν sM) * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) ^ 2 =
      -(ν ^ 2 * (2 * sM - 1) * reducedDenom ν sM) := by
  have hden := (sSState_den_pos hν sM).ne'
  have hlin : (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * sSState ν sM = ν * sM := by
    rw [sSState_apply, mul_div_cancel₀ _ hden]
  have hsq : (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) ^ 2 * sSState ν sM ^ 2 = (ν * sM) ^ 2 := by
    linear_combination
      ((2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * sSState ν sM + ν * sM) * hlin
  rw [polyB_apply, reducedDenom_apply]
  linear_combination (2 * sM - 1) * (ν + 1) * hsq -
    2 * sM * (ν + 1) * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * hlin

lemma sFBState_lt_sSState {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM_half : 1 / 2 < sM) : sFBState ν sM < sSState ν sM := by
  have hS1 : sSState ν sM ≤ 1 :=
    (sSState_lt_sUmbilic hν hsU hsM_half).le.trans (sUmbilic_mem_Ioo hν).2.le
  rw [← polyB_neg_iff hν hsM_half hS1]
  have hden2 : 0 < (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) ^ 2 :=
    sq_pos_of_pos (sSState_den_pos hν sM)
  have hrhs : -(ν ^ 2 * (2 * sM - 1) * reducedDenom ν sM) < 0 :=
    neg_neg_of_pos (mul_pos (mul_pos (sq_pos_of_pos hν) (by linarith)) (reducedDenom_pos hν sM))
  exact neg_of_mul_neg_left (by rw [polyB_sSState hν]; exact hrhs) hden2.le

lemma sFAState_lt_sSState {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM_half : 1 / 2 < sM) (hQ : polyQ ν sM ≤ 0) :
    sFAState ν sM < sSState ν sM := by
  have hsM : 0 < sM := by linarith
  have h1 : 0 < 1 + ν := by linarith
  have hlin : 0 < (ν + 1) * sM - ν := by
    rw [sUmbilic_apply, div_lt_iff₀ h1] at hsU; linarith
  have hdenS := sSState_den_pos hν sM
  have hA_pos : 0 < polyA ν sM (sSState ν sM) := by
    have hrhs : 0 < 4 * ν * sM ^ 2 * ((ν + 1) * sM - ν) * reducedDenom ν sM :=
      mul_pos (mul_pos (mul_pos (mul_pos (by positivity) hν) (sq_pos_of_pos hsM)) hlin)
        (reducedDenom_pos hν sM)
    exact pos_of_mul_pos_left (by rw [polyA_sSState hν]; exact hrhs) (sq_nonneg _)
  let mA : ℝ := (2 * sM + 1) * ν / (4 * sM * (1 + ν))
  have hmA_lt_S : mA < sSState ν sM := by
    have hS_mul : (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * sSState ν sM = ν * sM := by
      rw [sSState_apply, mul_div_cancel₀ _ hdenS.ne']
    have hmA_mul : 4 * sM * (1 + ν) * mA = (2 * sM + 1) * ν := by
      dsimp only [mA]; rw [mul_div_cancel₀ _ (by positivity)]
    have hdiff : 4 * sM * (1 + ν) * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) *
        (sSState ν sM - mA) =
        (ν / 2) * (1 - 2 * sM) * (polyQ ν sM - (4 * sM ^ 2 + ν)) := by
      rw [polyQ_apply]
      linear_combination 4 * sM * (1 + ν) * hS_mul -
        (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * hmA_mul
    have hpos4 : 0 < 4 * sM ^ 2 + ν := by positivity
    have hnegQ : polyQ ν sM - (4 * sM ^ 2 + ν) < 0 := by linarith
    have hp : 0 < (ν / 2) * (1 - 2 * sM) * (polyQ ν sM - (4 * sM ^ 2 + ν)) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hnegQ
    rw [← hdiff] at hp
    have hmul : 0 < 4 * sM * (1 + ν) * (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) := by positivity
    linarith [pos_of_mul_pos_right hp hmul.le]
  have hM_le_mA : sFAStateMinus ν sM ≤ mA := by
    rw [sFAStateMinus_apply]
    dsimp only [mA]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.sqrt_nonneg (-ν * polyQ ν sM)]) (by positivity)
  have hS_sub_M : 0 < sSState ν sM - sFAStateMinus ν sM := by linarith
  rw [polyA_eq_factor hν hsM hQ] at hA_pos
  have h2 : 0 < 2 * sM * (1 + ν) * (sSState ν sM - sFAStateMinus ν sM) := by positivity
  have h3 : 0 < sSState ν sM - sFAState ν sM := pos_of_mul_pos_right hA_pos h2.le
  linarith

lemma polyA_roots_bracket {ν sM s : ℝ} (hν : 0 < ν) (hsM : 0 < sM)
    (hQ : polyQ ν sM ≤ 0) (hA : polyA ν sM s ≤ 0) :
    sFAStateMinus ν sM ≤ s ∧ s ≤ sFAState ν sM := by
  have hle := sFAStateMinus_le_sFAState hν hsM
  rw [polyA_eq_factor hν hsM hQ] at hA
  constructor <;> by_contra hlt
  · push Not at hlt
    have : 0 < 2 * sM * (1 + ν) * (s - sFAStateMinus ν sM) * (s - sFAState ν sM) :=
      mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 2 * sM * (1 + ν)) (by linarith))
        (by linarith)
    linarith
  · push Not at hlt
    have : 0 < 2 * sM * (1 + ν) * (s - sFAStateMinus ν sM) * (s - sFAState ν sM) :=
      mul_pos (mul_pos (by positivity : (0 : ℝ) < 2 * sM * (1 + ν)) (by linarith)) (by linarith)
    linarith

lemma polyA_roots_bracket_strict {ν sM s : ℝ} (hν : 0 < ν) (hsM : 0 < sM)
    (hQ : polyQ ν sM < 0) (hA : polyA ν sM s < 0) :
    sFAStateMinus ν sM < s ∧ s < sFAState ν sM := by
  have hbr := polyA_roots_bracket hν hsM hQ.le hA.le
  constructor
  · refine lt_of_le_of_ne hbr.1 fun heq ↦ ?_
    rw [polyA_eq_factor hν hsM hQ.le, ← heq, sub_self, mul_zero, zero_mul] at hA
    exact lt_irrefl 0 hA
  · refine lt_of_le_of_ne hbr.2 fun heq ↦ ?_
    rw [polyA_eq_factor hν hsM hQ.le, heq, sub_self, mul_zero] at hA
    exact lt_irrefl 0 hA

lemma sFBState_le_sFAState {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1) (hQ : polyQ ν sM ≤ 0) :
    sFBState ν sM ≤ sFAState ν sM ∧ sFAStateMinus ν sM ≤ sFBState ν sM := by
  have hsM : 0 < sM := by linarith
  obtain ⟨_, hLU⟩ := sLinPoint_mem_Ioo hν hsU hsM_half hsM1
  have hL1 : sLinPoint ν sM ≤ 1 := hLU.le.trans (sUmbilic_mem_Ioo hν).2.le
  have hden2 : 0 < (4 * sM ^ 2 + ν) ^ 2 := by positivity
  have hD := reducedDenom_pos hν sM
  have hBL : polyB ν sM (sLinPoint ν sM) ≤ 0 :=
    nonpos_of_mul_nonpos_left
      (by rw [polyB_sLinPoint hν]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg hν.le (by linarith)) hD.le) hQ) hden2
  have hAL : polyA ν sM (sLinPoint ν sM) ≤ 0 :=
    nonpos_of_mul_nonpos_left
      (by rw [polyA_sLinPoint hν]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg (by positivity) hν.le) hD.le) hQ) hden2
  have hFB_le_L : sFBState ν sM ≤ sLinPoint ν sM :=
    (polyB_nonpos_iff hν hsM_half hL1).mp hBL
  have hL_le_FA : sLinPoint ν sM ≤ sFAState ν sM :=
    (polyA_roots_bracket hν hsM hQ hAL).2
  have hAFB : polyA ν sM (sFBState ν sM) ≤ 0 := by
    have hlin := polyA_polyB_lin (sM := sM) (s := sFBState ν sM) hν
    rw [polyB_sFBState hν hsM.le, mul_zero, sub_zero] at hlin
    have hprod : (2 * sM - 1) * polyA ν sM (sFBState ν sM) ≤ 0 := by
      rw [hlin]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact nonpos_of_mul_nonpos_right hprod (by linarith)
  exact ⟨hFB_le_L.trans hL_le_FA, (polyA_roots_bracket hν hsM hQ hAFB).1⟩

lemma sFBState_lt_sFAState {ν sM : ℝ} (hν : 0 < ν) (hsU : sUmbilic ν < sM)
    (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1) (hQ : polyQ ν sM < 0) :
    sFBState ν sM < sFAState ν sM ∧ sFAStateMinus ν sM < sFBState ν sM := by
  have hsM : 0 < sM := by linarith
  obtain ⟨_, hLU⟩ := sLinPoint_mem_Ioo hν hsU hsM_half hsM1
  have hL1 : sLinPoint ν sM ≤ 1 := hLU.le.trans (sUmbilic_mem_Ioo hν).2.le
  have hden2 : 0 < (4 * sM ^ 2 + ν) ^ 2 := by positivity
  have hD := reducedDenom_pos hν sM
  have hBL : polyB ν sM (sLinPoint ν sM) < 0 :=
    neg_of_mul_neg_left
      (by rw [polyB_sLinPoint hν]
          exact mul_neg_of_pos_of_neg
            (mul_pos (mul_pos hν (by linarith)) hD) hQ) hden2.le
  have hAL : polyA ν sM (sLinPoint ν sM) < 0 :=
    neg_of_mul_neg_left
      (by rw [polyA_sLinPoint hν]
          exact mul_neg_of_pos_of_neg
            (mul_pos (mul_pos (by positivity) hν) hD) hQ) hden2.le
  have hFB_lt_L : sFBState ν sM < sLinPoint ν sM :=
    (polyB_neg_iff hν hsM_half hL1).mp hBL
  have hL_lt_FA : sLinPoint ν sM < sFAState ν sM :=
    (polyA_roots_bracket_strict hν hsM hQ hAL).2
  have hAFB : polyA ν sM (sFBState ν sM) < 0 := by
    have hlin := polyA_polyB_lin (sM := sM) (s := sFBState ν sM) hν
    rw [polyB_sFBState hν hsM.le, mul_zero, sub_zero] at hlin
    have hprod : (2 * sM - 1) * polyA ν sM (sFBState ν sM) < 0 := by
      rw [hlin]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    exact neg_of_mul_neg_right hprod (by linarith)
  exact ⟨hFB_lt_L.trans hL_lt_FA, (polyA_roots_bracket_strict hν hsM hQ hAFB).1⟩

lemma polyA_pos_of_polyQ_pos {ν sM : ℝ} (hν : 0 < ν) (hsM : 0 < sM) (hQ : 0 < polyQ ν sM)
    (s : ℝ) : 0 < polyA ν sM s := by
  have hid : 8 * sM * (1 + ν) * polyA ν sM s =
      (4 * sM * (1 + ν) * s - (2 * sM + 1) * ν) ^ 2 + ν * polyQ ν sM := by
    rw [polyA_apply, polyQ_apply]; ring
  have hrhs : 0 < (4 * sM * (1 + ν) * s - (2 * sM + 1) * ν) ^ 2 + ν * polyQ ν sM :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hν hQ)
  rw [← hid] at hrhs
  exact pos_of_mul_pos_right hrhs (by positivity)

lemma polyA_pos_of_sFAState_lt {ν sM s : ℝ} (hν : 0 < ν) (hsM : 0 < sM) (hQ : polyQ ν sM ≤ 0)
    (hlt : sFAState ν sM < s) : 0 < polyA ν sM s := by
  have hle := sFAStateMinus_le_sFAState hν hsM
  rw [polyA_eq_factor hν hsM hQ]
  exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)

lemma polyA_nonpos_of_between_roots {ν sM s : ℝ} (hν : 0 < ν) (hsM : 0 < sM)
    (hQ : polyQ ν sM ≤ 0) (h1 : sFAStateMinus ν sM ≤ s) (h2 : s ≤ sFAState ν sM) :
    polyA ν sM s ≤ 0 := by
  rw [polyA_eq_factor hν hsM hQ]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (sub_nonneg.mpr h1))
    (sub_nonpos.mpr h2)

end EndpointOrdering

/-! ### 4. Undercompressive Shocks along Invariant Lines (`thm:x1x2`, `cor:x1x2r8`) -/

section NonClassicalShocks

lemma invState_admissible_of_signs {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s sM : ℝ}
    (hs0 : 0 ≤ s) (hsU : s < sUmbilic (viscRatio μw μo μg Γ))
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM1 : sM ≤ 1)
    (hs_lt_S : s < sSState (viscRatio μw μo μg Γ) sM)
    (hpolyA : 0 < polyA (viscRatio μw μo μg Γ) sM s)
    (hpolyB : polyB (viscRatio μw μo μg Γ) sM s < 0) :
    IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1)
      (invShockSpeed (viscRatio μw μo μg Γ) s sM)
      (invState μw μo μg Γ s) (invState μw μo μg Γ sM) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  have hs_lt_M : s < sM := hsU.trans hsMU
  have hDs := reducedDenom_pos hν s
  have hDM := reducedDenom_pos hν sM
  have hσ_pos : 0 < invShockSpeed ν s sM := invShockSpeed_pos hν hs0 hs_lt_M hsM1
  have hlamA_s : lambdaA μw μo μg Γ s < invShockSpeed ν s sM := by
    have heq := invShockSpeed_sub_lambdaA_eq hμw hμo hμg Γ s sM
    dsimp only at heq
    have hp : 0 < (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * (sSState ν sM - s) :=
      mul_pos (sSState_den_pos hν sM) (sub_pos.mpr hs_lt_S)
    have hmul : 0 < (invShockSpeed ν s sM - lambdaA μw μo μg Γ s) *
        reducedDenom ν s * reducedDenom ν sM := by linarith
    have hsub : 0 < invShockSpeed ν s sM - lambdaA μw μo μg Γ s :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hmul hDM.le) hDs.le
    linarith
  have hlamA_M : invShockSpeed ν s sM < lambdaA μw μo μg Γ sM := by
    have heq := lambdaA_right_sub_invShockSpeed_eq hμw hμo hμg Γ s sM
    dsimp only at heq
    have hmul : 0 < (lambdaA μw μo μg Γ sM - invShockSpeed ν s sM) *
        reducedDenom ν s * reducedDenom ν sM := by linarith
    have hsub : 0 < lambdaA μw μo μg Γ sM - invShockSpeed ν s sM :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hmul hDM.le) hDs.le
    linarith
  have hlamB_s : invShockSpeed ν s sM < lambdaB μw μo μg Γ s := by
    have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ s sM
    dsimp only at heq
    have hn : ν * (sM - s) * polyB ν sM s < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hν (sub_pos.mpr hs_lt_M)) hpolyB
    have hmul : (invShockSpeed ν s sM - lambdaB μw μo μg Γ s) *
        (reducedDenom ν s) ^ 2 * reducedDenom ν sM < 0 := by linarith
    have hsub : invShockSpeed ν s sM - lambdaB μw μo μg Γ s < 0 :=
      neg_of_mul_neg_left (neg_of_mul_neg_left hmul hDM.le) (sq_nonneg _)
    linarith
  obtain ⟨hlamB_M, γ, _, _, hprof⟩ := isRescaledViscousProfile_id_of_rh_le_lambdaB hμw hμo hμg Γ
    hs0 hs_lt_M hsM1 hσ_pos (satisfiesRankineHugoniot_reducedFlux_invShockSpeed hν s sM)
    hlamB_s.le
  have hsp_s := speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsU.le
  have hsp_M := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsMU.le
  have hne : invState μw μo μg Γ s ≠ invState μw μo μg Γ sM := by
    intro heq
    have heff := (effVisc_pos hμw hμo hμg Γ).ne'
    have hsat := congrArg (effSat Γ) heq
    simp only [effSat_invState heff] at hsat
    exact hs_lt_M.ne hsat
  rw [isAdmissibleUndercompressiveShock_iff]
  refine ⟨invState_mem_satTriangle hμw hμo hμg Γ ⟨hs0, hsU.le.trans hU.2.le⟩,
    invState_mem_satTriangle hμw hμo hμg Γ ⟨hU.1.le.trans hsMU.le, hsM1⟩, ?_, γ, hprof⟩
  rw [isCrossingDiscontinuity_iff]
  exact ⟨hne, satisfiesRankineHugoniot_invState_invShockSpeed hμw hμo hμg Γ s sM,
    by rw [hsp_s.1]; exact hlamA_s, by rw [hsp_s.2]; exact hlamB_s,
    by rw [hsp_M.1]; exact hlamB_M, by rw [hsp_M.2]; exact hlamA_M⟩

lemma leftCharSShock_sSState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {sM : ℝ}
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1) :
    let ν := viscRatio μw μo μg Γ
    let sS := sSState ν sM
    IsLeftCharSShock μw μo μg (invShockSpeed ν sS sM)
        (invState μw μo μg Γ sS) (invState μw μo μg Γ sM) ∧
      ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
        (invShockSpeed ν sS sM) (invState μw μo μg Γ sS) (invState μw μo μg Γ sM) γ := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hsM_pos : 0 < sM := by linarith
  set sS := sSState ν sM
  have hsS_pos : 0 < sS := sSState_pos hν hsM_pos
  have hsS_U : sS < sUmbilic ν := sSState_lt_sUmbilic hν hsMU hsM_half
  have hlt : sS < sM := hsS_U.trans hsMU
  have hσ_pos : 0 < invShockSpeed ν sS sM := invShockSpeed_pos hν hsS_pos.le hlt hsM1
  have hDs := reducedDenom_pos hν sS
  have hDM := reducedDenom_pos hν sM
  have hsig_eq : invShockSpeed ν sS sM = lambdaA μw μo μg Γ sS := by
    have heq := invShockSpeed_sub_lambdaA_eq hμw hμo hμg Γ sS sM
    dsimp only at heq
    rw [sub_self, mul_zero] at heq
    have h0 := (mul_eq_zero.mp heq).resolve_right hDM.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hDs.ne')
  have hlamB_sS : invShockSpeed ν sS sM < lambdaB μw μo μg Γ sS := by
    rw [hsig_eq]
    exact lambdaA_lt_lambdaB_of_lt_sUmbilic hμw hμo hμg Γ hsS_pos hsS_U
  have h1 : 0 < 1 + ν := by linarith
  have hlin : 0 < (ν + 1) * sM - ν := by
    rw [sUmbilic_apply, div_lt_iff₀ h1] at hsMU; linarith
  have hpolyA_pos : 0 < polyA ν sM sS := by
    have hrhs : 0 < 4 * ν * sM ^ 2 * ((ν + 1) * sM - ν) * reducedDenom ν sM :=
      mul_pos (mul_pos (mul_pos (mul_pos (by positivity) hν) (sq_pos_of_pos hsM_pos)) hlin) hDM
    exact pos_of_mul_pos_left (by rw [polyA_sSState hν]; exact hrhs) (sq_nonneg _)
  have hlamA_M : invShockSpeed ν sS sM < lambdaA μw μo μg Γ sM := by
    have heq := lambdaA_right_sub_invShockSpeed_eq hμw hμo hμg Γ sS sM
    dsimp only at heq
    have hmul : 0 < (lambdaA μw μo μg Γ sM - invShockSpeed ν sS sM) *
        reducedDenom ν sS * reducedDenom ν sM := by linarith
    have hsub : 0 < lambdaA μw μo μg Γ sM - invShockSpeed ν sS sM :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hmul hDM.le) hDs.le
    linarith
  obtain ⟨hlamB_M, γ, _, _, hprof⟩ := isRescaledViscousProfile_id_of_rh_le_lambdaB hμw hμo hμg Γ
    hsS_pos.le hlt hsM1 hσ_pos (satisfiesRankineHugoniot_reducedFlux_invShockSpeed hν sS sM)
    hlamB_sS.le
  have hsp_S := speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsS_U.le
  have hsp_M := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsMU.le
  refine ⟨?_, γ, hprof⟩
  rw [isLeftCharSShock_iff]
  exact ⟨satisfiesRankineHugoniot_invState_invShockSpeed hμw hμo hμg Γ sS sM,
    by rw [hsp_M.1]; exact hlamB_M, by rw [hsp_S.1, hsig_eq], by rw [hsp_M.2]; exact hlamA_M⟩

lemma rightCharFShock_sFAState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {sM : ℝ}
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1)
    (hQ : polyQ (viscRatio μw μo μg Γ) sM ≤ 0) :
    let ν := viscRatio μw μo μg Γ
    let sFA := sFAState ν sM
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) (invShockSpeed ν sFA sM)
        (invState μw μo μg Γ sFA) (invState μw μo μg Γ sM) ∧
      invShockSpeed ν sFA sM = fastSpeed μw μo μg (invState μw μo μg Γ sM) ∧
      slowSpeed μw μo μg (invState μw μo μg Γ sFA) < invShockSpeed ν sFA sM ∧
      (polyQ ν sM < 0 →
        IsRightCharFShock μw μo μg (invShockSpeed ν sFA sM)
          (invState μw μo μg Γ sFA) (invState μw μo μg Γ sM)) ∧
      ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
        (invShockSpeed ν sFA sM) (invState μw μo μg Γ sFA) (invState μw μo μg Γ sM) γ := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hsM_pos : 0 < sM := by linarith
  set sFA := sFAState ν sM
  have hsFA_pos : 0 < sFA := sFAState_pos hν hsM_pos
  have hsFA_U : sFA < sUmbilic ν := sFAState_lt_sUmbilic hν hsMU hsM_half hQ
  have hsFA_S : sFA < sSState ν sM := sFAState_lt_sSState hν hsMU hsM_half hQ
  have hlt : sFA < sM := hsFA_U.trans hsMU
  have hσ_pos : 0 < invShockSpeed ν sFA sM := invShockSpeed_pos hν hsFA_pos.le hlt hsM1
  have hDs := reducedDenom_pos hν sFA
  have hDM := reducedDenom_pos hν sM
  have hsig_eq : invShockSpeed ν sFA sM = lambdaA μw μo μg Γ sM := by
    have heq := lambdaA_right_sub_invShockSpeed_eq hμw hμo hμg Γ sFA sM
    dsimp only at heq
    rw [polyA_sFAState hν hsM_pos hQ] at heq
    have h0 := (mul_eq_zero.mp heq).resolve_right hDM.ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hDs.ne')).symm
  have hlamA_FA : lambdaA μw μo μg Γ sFA < invShockSpeed ν sFA sM := by
    have heq := invShockSpeed_sub_lambdaA_eq hμw hμo hμg Γ sFA sM
    dsimp only at heq
    have hp : 0 < (2 * (1 + ν) * sM ^ 2 + ν * (1 - 2 * sM)) * (sSState ν sM - sFA) :=
      mul_pos (sSState_den_pos hν sM) (sub_pos.mpr hsFA_S)
    have hmul : 0 < (invShockSpeed ν sFA sM - lambdaA μw μo μg Γ sFA) *
        reducedDenom ν sFA * reducedDenom ν sM := by linarith
    have hsub : 0 < invShockSpeed ν sFA sM - lambdaA μw μo μg Γ sFA :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hmul hDM.le) hDs.le
    linarith
  have hFA_le1 : sFA ≤ 1 := hsFA_U.le.trans (sUmbilic_mem_Ioo hν).2.le
  have hFB_le_FA : sFBState ν sM ≤ sFA := (sFBState_le_sFAState hν hsMU hsM_half hsM1 hQ).1
  have hpolyB_np : polyB ν sM sFA ≤ 0 := (polyB_nonpos_iff hν hsM_half hFA_le1).mpr hFB_le_FA
  have hlamB_FA_ge : invShockSpeed ν sFA sM ≤ lambdaB μw μo μg Γ sFA := by
    have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ sFA sM
    dsimp only at heq
    have hn : ν * (sM - sFA) * polyB ν sM sFA ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hν.le (sub_nonneg.mpr hlt.le)) hpolyB_np
    have hmul : (invShockSpeed ν sFA sM - lambdaB μw μo μg Γ sFA) *
        (reducedDenom ν sFA) ^ 2 * reducedDenom ν sM ≤ 0 := by linarith
    have hsub : invShockSpeed ν sFA sM - lambdaB μw μo μg Γ sFA ≤ 0 :=
      nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left hmul hDM) (sq_pos_of_pos hDs)
    linarith
  obtain ⟨_, γ, _, _, hprof⟩ := isRescaledViscousProfile_id_of_rh_le_lambdaB hμw hμo hμg Γ
    hsFA_pos.le hlt hsM1 hσ_pos (satisfiesRankineHugoniot_reducedFlux_invShockSpeed hν sFA sM)
    hlamB_FA_ge
  have hsp_FA := speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsFA_U.le
  have hsp_M := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsMU.le
  refine ⟨satisfiesRankineHugoniot_invState_invShockSpeed hμw hμo hμg Γ sFA sM,
    by rw [hsp_M.2, hsig_eq], by rw [hsp_FA.1]; exact hlamA_FA, ?_, γ, hprof⟩
  intro hQ_lt
  have hFB_lt_FA : sFBState ν sM < sFA := (sFBState_lt_sFAState hν hsMU hsM_half hsM1 hQ_lt).1
  have hpolyB_neg : polyB ν sM sFA < 0 := (polyB_neg_iff hν hsM_half hFA_le1).mpr hFB_lt_FA
  have hlamB_FA : invShockSpeed ν sFA sM < lambdaB μw μo μg Γ sFA := by
    have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ sFA sM
    dsimp only at heq
    have hn : ν * (sM - sFA) * polyB ν sM sFA < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hν (sub_pos.mpr hlt)) hpolyB_neg
    have hmul : (invShockSpeed ν sFA sM - lambdaB μw μo μg Γ sFA) *
        (reducedDenom ν sFA) ^ 2 * reducedDenom ν sM < 0 := by linarith
    have hsub : invShockSpeed ν sFA sM - lambdaB μw μo μg Γ sFA < 0 :=
      neg_of_mul_neg_left (neg_of_mul_neg_left hmul hDM.le) (sq_nonneg _)
    linarith
  rw [isRightCharFShock_iff]
  exact ⟨satisfiesRankineHugoniot_invState_invShockSpeed hμw hμo hμg Γ sFA sM,
    by rw [hsp_M.2, hsig_eq], by rw [hsp_FA.2]; exact hlamB_FA, by rw [hsp_FA.1]; exact hlamA_FA⟩

lemma leftCharUShock_sFBState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {sM : ℝ}
    (hsMU : sUmbilic (viscRatio μw μo μg Γ) < sM) (hsM_half : 1 / 2 < sM) (hsM1 : sM ≤ 1)
    (hQ : 0 < polyQ (viscRatio μw μo μg Γ) sM) :
    let ν := viscRatio μw μo μg Γ
    let sFB := sFBState ν sM
    IsLeftCharUShock μw μo μg (invShockSpeed ν sFB sM)
        (invState μw μo μg Γ sFB) (invState μw μo μg Γ sM) ∧
      ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
        (invShockSpeed ν sFB sM) (invState μw μo μg Γ sFB) (invState μw μo μg Γ sM) γ := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hsM_pos : 0 < sM := by linarith
  set sFB := sFBState ν sM
  have hsFB_pos : 0 < sFB := sFBState_pos hν hsM_pos.le
  have hsFB_U : sFB < sUmbilic ν := sFBState_lt_sUmbilic hν hsM_half
  have hlt : sFB < sM := hsFB_U.trans hsMU
  have hσ_pos : 0 < invShockSpeed ν sFB sM := invShockSpeed_pos hν hsFB_pos.le hlt hsM1
  have hDs := reducedDenom_pos hν sFB
  have hDM := reducedDenom_pos hν sM
  have hsig_eq : invShockSpeed ν sFB sM = lambdaB μw μo μg Γ sFB := by
    have heq := invShockSpeed_sub_lambdaB_eq hμw hμo hμg Γ sFB sM
    dsimp only at heq
    rw [polyB_sFBState hν hsM_pos.le, mul_zero] at heq
    have h0 := (mul_eq_zero.mp heq).resolve_right hDM.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hDs.ne'))
  have hlamA_FB : lambdaA μw μo μg Γ sFB < invShockSpeed ν sFB sM := by
    rw [hsig_eq]
    exact lambdaA_lt_lambdaB_of_lt_sUmbilic hμw hμo hμg Γ hsFB_pos hsFB_U
  have hpolyA_pos : 0 < polyA ν sM sFB := polyA_pos_of_polyQ_pos hν hsM_pos hQ sFB
  have hlamA_M : invShockSpeed ν sFB sM < lambdaA μw μo μg Γ sM := by
    have heq := lambdaA_right_sub_invShockSpeed_eq hμw hμo hμg Γ sFB sM
    dsimp only at heq
    have hmul : 0 < (lambdaA μw μo μg Γ sM - invShockSpeed ν sFB sM) *
        reducedDenom ν sFB * reducedDenom ν sM := by linarith
    have hsub : 0 < lambdaA μw μo μg Γ sM - invShockSpeed ν sFB sM :=
      pos_of_mul_pos_left (pos_of_mul_pos_left hmul hDM.le) hDs.le
    linarith
  obtain ⟨hlamB_M, γ, _, _, hprof⟩ := isRescaledViscousProfile_id_of_rh_le_lambdaB hμw hμo hμg Γ
    hsFB_pos.le hlt hsM1 hσ_pos (satisfiesRankineHugoniot_reducedFlux_invShockSpeed hν sFB sM)
    hsig_eq.le
  have hsp_FB := speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hsFB_U.le
  have hsp_M := speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hsMU.le
  refine ⟨?_, γ, hprof⟩
  rw [isLeftCharUShock_iff]
  exact ⟨satisfiesRankineHugoniot_invState_invShockSpeed hμw hμo hμg Γ sFB sM,
    by rw [hsp_FB.1]; exact hlamA_FB, by rw [hsp_FB.2, hsig_eq],
    by rw [hsp_M.1]; exact hlamB_M, by rw [hsp_M.2]; exact hlamA_M⟩

private lemma polyB_sFastDoubleLeft {ν : ℝ} (hν : 0 < ν) :
    polyB ν (sFastDoubleRight ν) (sFastDoubleLeft ν) = 0 := by
  have h1 : 0 < ν + 1 := by linarith
  have hsq : 2 * sFastDoubleLeft ν ^ 2 * (ν + 1) = ν := by
    rw [sFastDoubleLeft_apply, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1.le)]
    field_simp [h1.ne']
  have hL1 : sFastDoubleLeft ν < 1 := by
    have hL0 : 0 ≤ sFastDoubleLeft ν := by rw [sFastDoubleLeft_apply]; positivity
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by nlinarith)
  have h1L : 1 - sFastDoubleLeft ν ≠ 0 := by linarith
  have hR_eq : sFastDoubleRight ν = sFastDoubleLeft ν / (2 * (1 - sFastDoubleLeft ν)) := by
    rw [← doubleContactMap_sFastDoubleLeft hν, doubleContactMap_apply]
    have hden : 2 * sFastDoubleLeft ν ^ 2 * (ν + 1) - 2 * ν * sFastDoubleLeft ν + ν =
        2 * ν * (1 - sFastDoubleLeft ν) := by linarith
    rw [hden]; field_simp [hν.ne', h1L]
  have hmul : (1 - sFastDoubleLeft ν) * polyB ν (sFastDoubleRight ν) (sFastDoubleLeft ν) = 0 := by
    rw [polyB_apply, hR_eq]
    have hid : (1 - sFastDoubleLeft ν) *
        ((2 * (sFastDoubleLeft ν / (2 * (1 - sFastDoubleLeft ν))) - 1) * (ν + 1) *
          sFastDoubleLeft ν ^ 2 -
          2 * (sFastDoubleLeft ν / (2 * (1 - sFastDoubleLeft ν))) * (ν + 1) *
          sFastDoubleLeft ν + ν) =
        (sFastDoubleLeft ν - 1) * (2 * sFastDoubleLeft ν ^ 2 * (ν + 1) - ν) := by
      field_simp [h1L]; ring
    rw [hid, hsq, sub_self, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left h1L

private lemma sFBState_lt_sFastDoubleLeft {ν sM : ℝ} (hν : 0 < ν) (hsM_half : 1 / 2 < sM)
    (hRm : sFastDoubleRight ν < sM) : sFBState ν sM < sFastDoubleLeft ν := by
  have h1 : 0 < ν + 1 := by linarith
  have hL0 : 0 < sFastDoubleLeft ν := by
    rw [sFastDoubleLeft_apply]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) h1))
  have hL1 : sFastDoubleLeft ν < 1 := by
    have hsq : 2 * sFastDoubleLeft ν ^ 2 * (ν + 1) = ν := by
      rw [sFastDoubleLeft_apply, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1.le)]
      field_simp [h1.ne']
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by nlinarith)
  rw [← polyB_neg_iff hν hsM_half hL1.le]
  have hdiff : polyB ν sM (sFastDoubleLeft ν) - polyB ν (sFastDoubleRight ν) (sFastDoubleLeft ν) =
      -2 * (ν + 1) * sFastDoubleLeft ν * (1 - sFastDoubleLeft ν) * (sM - sFastDoubleRight ν) := by
    simp only [polyB_apply]; ring
  rw [polyB_sFastDoubleLeft hν, sub_zero] at hdiff
  have hneg : -2 * (ν + 1) * sFastDoubleLeft ν * (1 - sFastDoubleLeft ν) *
      (sM - sFastDoubleRight ν) < 0 := by
    have hp : 0 < (ν + 1) * sFastDoubleLeft ν * (1 - sFastDoubleLeft ν) *
        (sM - sFastDoubleRight ν) :=
      mul_pos (mul_pos (mul_pos h1 hL0) (sub_pos.mpr hL1)) (sub_pos.mpr hRm)
    linarith
  linarith

/-- **Theorem (`thm:x1x2`)**: along any invariant line `[Γ, B]` with `1 < ν_Γ ≤ 8` and
`s_M ∈ (s_U, 1]`, there exist endpoints `s_F < s_S` in `[0, s_U)` such that every intermediate
state `invState Γ s` (`s ∈ (s_F, s_S)`) forms an admissible undercompressive shock to `M`,
`S` satisfies `\eqref{eq:x1x2}` (`IsLeftCharSShock` with `s_{B_1} ≤ s_S`), and `F` splits at
`s_{Y^Γ}` between case (a) (`s_FA` satisfying `\eqref{eq:x1x2A}`) and case (b) (`s_FB`
satisfying `\eqref{eq:x1x2B}`). -/
theorem thm_x1x2 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (h1 : 1 < viscRatio μw μo μg Γ) (h8 : viscRatio μw μo μg Γ ≤ 8)
    {sM : ℝ} (hsM : sM ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1) :
    let ν := viscRatio μw μo μg Γ
    let M := invState μw μo μg Γ sM
    ∃ sS ∈ Ico (0 : ℝ) (sUmbilic ν), ∃ sF ∈ Ico (0 : ℝ) (sUmbilic ν),
      sF < sS ∧ sB1 ν ≤ sS ∧
      (∀ s ∈ Ioo sF sS, IsAdmissibleUndercompressiveShock μw μo μg (fun _ ↦ 1)
        (invShockSpeed ν s sM) (invState μw μo μg Γ s) M) ∧
      (IsLeftCharSShock μw μo μg (invShockSpeed ν sS sM) (invState μw μo μg Γ sS) M ∧
        ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
          (invShockSpeed ν sS sM) (invState μw μo μg Γ sS) M γ) ∧
      (sM ≤ sFastDoubleRight ν →
        sF = sFAState ν sM ∧ sFastDoubleLeft ν ≤ sF ∧
        invShockSpeed ν sF sM = fastSpeed μw μo μg M ∧
        (sM < sFastDoubleRight ν →
          IsRightCharFShock μw μo μg (invShockSpeed ν sF sM) (invState μw μo μg Γ sF) M) ∧
        ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
          (invShockSpeed ν sF sM) (invState μw μo μg Γ sF) M γ) ∧
      (sFastDoubleRight ν < sM →
        sF = sFBState ν sM ∧ sB2 ν ≤ sF ∧ sF < sFastDoubleLeft ν ∧
        IsLeftCharUShock μw μo μg (invShockSpeed ν sF sM) (invState μw μo μg Γ sF) M ∧
        ∃ γ : ℝ → Fin 2 → ℝ, IsRescaledViscousProfile (coreyFlux μw μo μg) (fun _ ↦ 1)
          (invShockSpeed ν sF sM) (invState μw μo μg Γ sF) M γ) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU12 : 1 / 2 < sUmbilic ν := (half_lt_sInflection_iff hν).mp h1 |>.1
  have hsM_half : 1 / 2 < sM := hU12.trans hsM.1
  have hS_pos : 0 < sSState ν sM := sSState_pos hν (by linarith)
  have hS_U : sSState ν sM < sUmbilic ν := sSState_lt_sUmbilic hν hsM.1 hsM_half
  have hB1_le_S : sB1 ν ≤ sSState ν sM := sB1_le_sSState hν hsM.1.le hsM.2
  have hS_char := leftCharSShock_sSState hμw hμo hμg Γ hsM.1 hsM_half hsM.2
  obtain ⟨hL0, hLU, hUR, hR1⟩ := sFastDouble_bounds h1 h8
  by_cases hYR : sM ≤ sFastDoubleRight ν
  · have hQ : polyQ ν sM ≤ 0 :=
      (polyQ_le_zero_iff_le_sFastDoubleRight h1 (by linarith)).mpr hYR
    have hFA_pos : 0 < sFAState ν sM := sFAState_pos hν (by linarith)
    have hFA_U : sFAState ν sM < sUmbilic ν := sFAState_lt_sUmbilic hν hsM.1 hsM_half hQ
    have hFA_S : sFAState ν sM < sSState ν sM := sFAState_lt_sSState hν hsM.1 hsM_half hQ
    have hL_le_FA : sFastDoubleLeft ν ≤ sFAState ν sM := by
      rw [← sFAState_sFastDoubleRight hν]
      exact sFAState_antiOn_Ioc hν (by linarith [hU12.trans hUR]) hYR
    have hF_char := rightCharFShock_sFAState hμw hμo hμg Γ hsM.1 hsM_half hsM.2 hQ
    refine ⟨sSState ν sM, ⟨hS_pos.le, hS_U⟩, sFAState ν sM, ⟨hFA_pos.le, hFA_U⟩,
      hFA_S, hB1_le_S, fun s hs ↦ ?_, hS_char, fun _ ↦ ?_, fun hgt ↦ absurd hYR (not_le.mpr hgt)⟩
    · have hs0 : 0 ≤ s := hFA_pos.le.trans hs.1.le
      have hsU : s < sUmbilic ν := hs.2.trans hS_U
      have hs1 : s ≤ 1 := hsU.le.trans (sUmbilic_mem_Ioo hν).2.le
      have hFB_lt_s : sFBState ν sM < s :=
        (sFBState_le_sFAState hν hsM.1 hsM_half hsM.2 hQ).1.trans_lt hs.1
      exact invState_admissible_of_signs hμw hμo hμg Γ hs0 hsU hsM.1 hsM.2 hs.2
        (polyA_pos_of_sFAState_lt hν (by linarith) hQ hs.1)
        ((polyB_neg_iff hν hsM_half hs1).mpr hFB_lt_s)
    · refine ⟨rfl, hL_le_FA, hF_char.2.1, fun hlt ↦ hF_char.2.2.2.1
        (polyQ_neg_of_lt_sFastDoubleRight h1 (by linarith) hlt), hF_char.2.2.2.2⟩
  · have hYR_lt : sFastDoubleRight ν < sM := lt_of_not_ge hYR
    have hQ_pos : 0 < polyQ ν sM :=
      lt_of_not_ge fun hle ↦ hYR ((polyQ_le_zero_iff_le_sFastDoubleRight h1 (by linarith)).mp hle)
    have hFB_pos : 0 < sFBState ν sM := sFBState_pos hν (by linarith)
    have hFB_U : sFBState ν sM < sUmbilic ν := sFBState_lt_sUmbilic hν hsM_half
    have hFB_S : sFBState ν sM < sSState ν sM := sFBState_lt_sSState hν hsM.1 hsM_half
    have hB2_le_FB : sB2 ν ≤ sFBState ν sM := by
      rw [← sFBState_one hν]; exact sFBState_antiOn hν hsM.1.le hsM.2
    have hFB_lt_L : sFBState ν sM < sFastDoubleLeft ν :=
      sFBState_lt_sFastDoubleLeft hν hsM_half hYR_lt
    have hF_char := leftCharUShock_sFBState hμw hμo hμg Γ hsM.1 hsM_half hsM.2 hQ_pos
    refine ⟨sSState ν sM, ⟨hS_pos.le, hS_U⟩, sFBState ν sM, ⟨hFB_pos.le, hFB_U⟩,
      hFB_S, hB1_le_S, fun s hs ↦ ?_, hS_char, fun hle ↦ absurd hYR_lt (not_lt.mpr hle),
      fun _ ↦ ⟨rfl, hB2_le_FB, hFB_lt_L, hF_char⟩⟩
    have hs0 : 0 ≤ s := hFB_pos.le.trans hs.1.le
    have hsU : s < sUmbilic ν := hs.2.trans hS_U
    have hs1 : s ≤ 1 := hsU.le.trans (sUmbilic_mem_Ioo hν).2.le
    exact invState_admissible_of_signs hμw hμo hμg Γ hs0 hsU hsM.1 hsM.2 hs.2
      (polyA_pos_of_polyQ_pos hν (by linarith) hQ_pos s)
      ((polyB_neg_iff hν hsM_half hs1).mpr hs.1)

end NonClassicalShocks

end Papers.arxiv_2412_04439
