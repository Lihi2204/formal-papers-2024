module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menahem Krief, "Piston driven shock waves
   in non-homogeneous planar media", arXiv:2401.05150 (v1), https://arxiv.org/abs/2401.05150,
   DOI: https://doi.org/10.1063/5.0145896. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05150.SelfSimilarODE

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong-Shock Rankine–Hugoniot Jump Conditions

Formalizes the Rankine–Hugoniot jump relations in Lagrangian mass coordinates, the strong-shock
specialization into a cold resting medium, the shocked mass trajectory $m_s(t)$ and mass flux
$\dot{m}(t)$, the forward-shock propagation constraint $\tau > -2$, the dimensionless jump
conditions at $\xi = \xi_s$, and the closed-form strong-shock jump solution $(V_s, U_s, P_s)$
from Section 4 of Menahem Krief, *Piston driven shock waves in non-homogeneous planar media*
(`arXiv:2401.05150v1`).

## Main declarations

- `SatisfiesGeneralRH`, `SatisfiesStrongShockRH`, `satisfiesGeneralRH_zero_ref_iff`
- `shockedMass`, `shockMassFlux`, `simVar_shockedMass`, `hasDerivAt_shockedMass`,
  `shockMassFlux_pos_iff`
- `unshockedShockVol`, `initLagrangianVol_shockedMass`, `SatisfiesDimlessRH`,
  `satisfiesStrongShockRH_selfSimilar_iff`
- `shockSimVol`, `shockSimVel`, `shockSimPress`, `shockSimVol_pos`, `shockSimVel_pos`,
  `shockSimPress_pos`, `satisfiesDimlessRH_iff_closedForm`, `shockSimVol_zero_omega`,
  `shockSimVel_zero_omega`, `shockSimPress_zero_omega`

## Source correspondence

- `manuscript_tex.tex` (`arXiv:2401.05150v1`, Section 4):
  - Eqs. (28)–(33):
    `SatisfiesGeneralRH`, `SatisfiesStrongShockRH`, `satisfiesGeneralRH_zero_ref_iff`.
  - Eqs. (34)–(36):
    `shockedMass`, `shockMassFlux`, `simVar_shockedMass`, `hasDerivAt_shockedMass`,
    `shockMassFlux_pos_iff`.
  - Eqs. (37)–(43): `unshockedShockVol`, `initLagrangianVol_shockedMass`,
    `SatisfiesDimlessRH`, `satisfiesStrongShockRH_selfSimilar_iff`.
  - Eqs. (44)–(46):
    `shockSimVol`, `shockSimVel`, `shockSimPress`, `satisfiesDimlessRH_iff_closedForm`,
    `shockSimVol_zero_omega`, `shockSimVel_zero_omega`, `shockSimPress_zero_omega`.

## Formalization Notes

None in Section 4; see `README.md#formalization-notes` for discrepancies in Sections 5, 6,
and 8.
-/

@[expose] public section

namespace Papers.arxiv_2401_05150

section DimensionalJumpConditions

/-- General Rankine–Hugoniot jump conditions across a discontinuity propagating with Lagrangian
mass flux $\dot{m}$ between unshocked state $(v_{\mathrm{ref}}, u_{\mathrm{ref}},
p_{\mathrm{ref}})$ and shocked state $(v_s, u_s, p_s)$ (Eqs. 28–30). -/
noncomputable def SatisfiesGeneralRH (r mDot vRef uRef pRef vS uS pS : ℝ) : Prop :=
  mDot * (vS - vRef) = uRef - uS ∧
    mDot * (uS - uRef) = pS - pRef ∧
    mDot * ((pS * vS / r + uS ^ 2 / 2) - (pRef * vRef / r + uRef ^ 2 / 2)) =
      uS * pS - uRef * pRef

/-- Definitional unfolding of `SatisfiesGeneralRH`. -/
theorem satisfiesGeneralRH_def (r mDot vRef uRef pRef vS uS pS : ℝ) :
    SatisfiesGeneralRH r mDot vRef uRef pRef vS uS pS =
      (mDot * (vS - vRef) = uRef - uS ∧
        mDot * (uS - uRef) = pS - pRef ∧
        mDot * ((pS * vS / r + uS ^ 2 / 2) - (pRef * vRef / r + uRef ^ 2 / 2)) =
          uS * pS - uRef * pRef) := rfl

/-- Strong-shock Rankine–Hugoniot jump conditions into a cold resting medium
($u_{\mathrm{ref}} = p_{\mathrm{ref}} = 0$, Eqs. 31–33). -/
noncomputable def SatisfiesStrongShockRH (r mDot vRef vS uS pS : ℝ) : Prop :=
  mDot * (vS - vRef) = -uS ∧
    mDot * uS = pS ∧
    mDot * (pS * vS / r + uS ^ 2 / 2) = uS * pS

/-- Definitional unfolding of `SatisfiesStrongShockRH`. -/
theorem satisfiesStrongShockRH_def (r mDot vRef vS uS pS : ℝ) :
    SatisfiesStrongShockRH r mDot vRef vS uS pS =
      (mDot * (vS - vRef) = -uS ∧
        mDot * uS = pS ∧
        mDot * (pS * vS / r + uS ^ 2 / 2) = uS * pS) := rfl

/-- Specialization of `SatisfiesGeneralRH` at $u_{\mathrm{ref}} = p_{\mathrm{ref}} = 0$ to
`SatisfiesStrongShockRH`. -/
theorem satisfiesGeneralRH_zero_ref_iff (r mDot vRef vS uS pS : ℝ) :
    SatisfiesGeneralRH r mDot vRef 0 0 vS uS pS ↔
      SatisfiesStrongShockRH r mDot vRef vS uS pS := by
  rw [satisfiesGeneralRH_def, satisfiesStrongShockRH_def]
  ring_nf

end DimensionalJumpConditions

section ShockTrajectoryAndDimensionlessJump

/-- Shocked Lagrangian mass trajectory
$m_s(t) = v_0^{-\frac{1}{2-\omega}} p_0^{\frac{1-\omega}{2-\omega}}
t^{\frac{(2+\tau)(1-\omega)}{2-\omega}} \xi_s$ (Eq. 34). -/
noncomputable def shockedMass (ω τ v₀ p₀ ξs t : ℝ) : ℝ :=
  v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) * t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * ξs

/-- Definitional unfolding of `shockedMass`. -/
theorem shockedMass_def (ω τ v₀ p₀ ξs t : ℝ) :
    shockedMass ω τ v₀ p₀ ξs t =
      v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) * t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * ξs :=
  rfl

/-- Pointwise evaluation of `shockedMass`. -/
@[simp, grind =]
theorem shockedMass_apply (ω τ v₀ p₀ ξs t : ℝ) :
    shockedMass ω τ v₀ p₀ ξs t =
      v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) * t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * ξs :=
  rfl

/-- Shock mass flux
$\dot{m}(t) = v_0^{-\frac{1}{2-\omega}} p_0^{\frac{1-\omega}{2-\omega}}
t^{\frac{(2+\tau)(1-\omega)}{2-\omega} - 1} (2+\tau)\left(\frac{1-\omega}{2-\omega}\right)
\xi_s$ (Eq. 35). -/
noncomputable def shockMassFlux (ω τ v₀ p₀ ξs t : ℝ) : ℝ :=
  v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) *
    t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * ((2 + τ) * ((1 - ω) / (2 - ω))) * ξs

/-- Definitional unfolding of `shockMassFlux`. -/
theorem shockMassFlux_def (ω τ v₀ p₀ ξs t : ℝ) :
    shockMassFlux ω τ v₀ p₀ ξs t =
      v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) *
        t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * ((2 + τ) * ((1 - ω) / (2 - ω))) * ξs :=
  rfl

/-- Pointwise evaluation of `shockMassFlux`. -/
@[simp, grind =]
theorem shockMassFlux_apply (ω τ v₀ p₀ ξs t : ℝ) :
    shockMassFlux ω τ v₀ p₀ ξs t =
      v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) *
        t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * ((2 + τ) * ((1 - ω) / (2 - ω))) * ξs :=
  rfl

/-- Evaluating the similarity variable along $m = m_s(t)$ recovers the shock similarity coordinate
$\xi(m_s(t), t) = \xi_s$ for $v_0, p_0, t > 0$. -/
theorem simVar_shockedMass (ω τ ξs : ℝ) {v₀ p₀ t : ℝ} (hv₀ : 0 < v₀) (hp₀ : 0 < p₀)
    (ht : 0 < t) :
    simVar ω τ v₀ p₀ (shockedMass ω τ v₀ p₀ ξs t) t = ξs := by
  rw [simVar_apply, shockedMass_apply]
  have hv : v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 - ω)⁻¹ = 1 := by
    rw [← Real.rpow_add hv₀, neg_add_cancel, Real.rpow_zero]
  have hp : p₀ ^ ((1 - ω) / (2 - ω)) * p₀ ^ ((ω - 1) / (2 - ω)) = 1 := by
    rw [← Real.rpow_add hp₀]
    have hs : (1 - ω) / (2 - ω) + (ω - 1) / (2 - ω) = 0 := by ring
    rw [hs, Real.rpow_zero]
  have htt : t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω)) = 1 := by
    rw [← Real.rpow_add ht]
    have hs : (2 + τ) * (1 - ω) / (2 - ω) + (2 + τ) * (ω - 1) / (2 - ω) = 0 := by ring
    rw [hs, Real.rpow_zero]
  calc v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) * t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * ξs *
        v₀ ^ (2 - ω)⁻¹ * p₀ ^ ((ω - 1) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω))
      = (v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 - ω)⁻¹) *
          (p₀ ^ ((1 - ω) / (2 - ω)) * p₀ ^ ((ω - 1) / (2 - ω))) *
          (t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * t ^ ((2 + τ) * (ω - 1) / (2 - ω))) * ξs := by ring
    _ = 1 * 1 * 1 * ξs := by rw [hv, hp, htt]
    _ = ξs := by ring

/-- Time derivative identity $\frac{d}{dt} m_s(t) = \dot{m}(t)$ for $t > 0$. -/
theorem hasDerivAt_shockedMass (ω τ v₀ p₀ ξs : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ shockedMass ω τ v₀ p₀ ξs s) (shockMassFlux ω τ v₀ p₀ ξs t) t := by
  set α := (2 + τ) * (1 - ω) / (2 - ω)
  set C := v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω))
  have hrp : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h1 : HasDerivAt (fun s ↦ C * s ^ α * ξs) (C * (α * t ^ (α - 1)) * ξs) t :=
    (hrp.const_mul C).mul_const ξs
  have hfn : (fun s ↦ shockedMass ω τ v₀ p₀ ξs s) = fun s ↦ C * s ^ α * ξs := by
    ext s; simp [shockedMass_apply, C, α]
  rw [hfn]
  convert h1 using 1
  simp only [shockMassFlux_apply, C, α]
  ring

/-- Forward shock propagation criterion: for $\omega < 1$ and $v_0, p_0, \xi_s, t > 0$, positive
shock mass flux $\dot{m}(t) > 0$ holds if and only if $\tau > -2$ (Eq. 36). -/
theorem shockMassFlux_pos_iff {ω τ v₀ p₀ ξs t : ℝ} (hω : ω < 1) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀)
    (hξs : 0 < ξs) (ht : 0 < t) :
    0 < shockMassFlux ω τ v₀ p₀ ξs t ↔ -2 < τ := by
  rw [shockMassFlux_apply]
  have hpos1 : 0 < v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) *
      t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hv₀ _) (Real.rpow_pos_of_pos hp₀ _))
      (Real.rpow_pos_of_pos ht _)
  have hfrac : 0 < (1 - ω) / (2 - ω) := div_pos (by linarith) (by linarith)
  rw [mul_assoc _ ((2 + τ) * ((1 - ω) / (2 - ω))) ξs, mul_pos_iff_of_pos_left hpos1,
    mul_pos_iff_of_pos_right hξs, mul_pos_iff_of_pos_right hfrac]
  constructor <;> intro h <;> linarith

/-- Unshocked specific volume immediately ahead of the shock front $m = m_s(t)$ (Eq. 37):
$v_{\mathrm{ref}}(t) = (1-\omega)^{\frac{\omega}{1-\omega}} v_0^{\frac{2}{2-\omega}}
p_0^{\frac{\omega}{2-\omega}} t^{\frac{(2+\tau)\omega}{2-\omega}}
\xi_s^{\frac{\omega}{1-\omega}}$. -/
noncomputable def unshockedShockVol (ω τ v₀ p₀ ξs t : ℝ) : ℝ :=
  (1 - ω) ^ (ω / (1 - ω)) * v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) *
    t ^ ((2 + τ) * ω / (2 - ω)) * ξs ^ (ω / (1 - ω))

/-- Definitional unfolding of `unshockedShockVol`. -/
theorem unshockedShockVol_def (ω τ v₀ p₀ ξs t : ℝ) :
    unshockedShockVol ω τ v₀ p₀ ξs t =
      (1 - ω) ^ (ω / (1 - ω)) * v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) *
        t ^ ((2 + τ) * ω / (2 - ω)) * ξs ^ (ω / (1 - ω)) := rfl

/-- Pointwise evaluation of `unshockedShockVol`. -/
@[simp, grind =]
theorem unshockedShockVol_apply (ω τ v₀ p₀ ξs t : ℝ) :
    unshockedShockVol ω τ v₀ p₀ ξs t =
      (1 - ω) ^ (ω / (1 - ω)) * v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) *
        t ^ ((2 + τ) * ω / (2 - ω)) * ξs ^ (ω / (1 - ω)) := rfl

/-- Evaluation of the initial Lagrangian specific volume profile $v(m, 0)$ at $m = m_s(t)$
yields `unshockedShockVol` (Eq. 37) for $\omega < 1$ and $v_0, p_0, \xi_s, t > 0$. -/
theorem initLagrangianVol_shockedMass {ω τ v₀ p₀ ξs t : ℝ} (hω : ω < 1) (hv₀ : 0 < v₀)
    (hp₀ : 0 < p₀) (hξs : 0 < ξs) (ht : 0 < t) :
    initLagrangianVol v₀ ω (shockedMass ω τ v₀ p₀ ξs t) = unshockedShockVol ω τ v₀ p₀ ξs t := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have h2ω : 0 < 2 - ω := by linarith
  have hv1 : 0 ≤ v₀ ^ (-(2 - ω)⁻¹) := Real.rpow_nonneg hv₀.le _
  have hp1 : 0 ≤ p₀ ^ ((1 - ω) / (2 - ω)) := Real.rpow_nonneg hp₀.le _
  have ht1 : 0 ≤ t ^ ((2 + τ) * (1 - ω) / (2 - ω)) := Real.rpow_nonneg ht.le _
  rw [initLagrangianVol_apply, shockedMass_apply, unshockedShockVol_apply]
  have hgrp : (1 - ω) * (v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) *
      t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * ξs) =
      (((1 - ω) * v₀ ^ (-(2 - ω)⁻¹)) * p₀ ^ ((1 - ω) / (2 - ω))) *
        t ^ ((2 + τ) * (1 - ω) / (2 - ω)) * ξs := by ring
  rw [hgrp, Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg h1ω.le hv1) hp1) ht1) hξs.le,
    Real.mul_rpow (mul_nonneg (mul_nonneg h1ω.le hv1) hp1) ht1,
    Real.mul_rpow (mul_nonneg h1ω.le hv1) hp1, Real.mul_rpow h1ω.le hv1,
    ← Real.rpow_mul hv₀.le, ← Real.rpow_mul hp₀.le, ← Real.rpow_mul ht.le]
  have hp_exp : ((1 - ω) / (2 - ω)) * (ω / (1 - ω)) = ω / (2 - ω) := by
    field_simp [h1ω.ne', h2ω.ne']
  have ht_exp : ((2 + τ) * (1 - ω) / (2 - ω)) * (ω / (1 - ω)) = (2 + τ) * ω / (2 - ω) := by
    field_simp [h1ω.ne', h2ω.ne']
  rw [hp_exp, ht_exp]
  have hv_comb : v₀ ^ (1 - ω)⁻¹ * v₀ ^ (-(2 - ω)⁻¹ * (ω / (1 - ω))) = v₀ ^ (2 / (2 - ω)) := by
    rw [← Real.rpow_add hv₀]
    congr 1
    field_simp [h1ω.ne', h2ω.ne']
    ring
  calc v₀ ^ (1 - ω)⁻¹ * ((1 - ω) ^ (ω / (1 - ω)) * v₀ ^ (-(2 - ω)⁻¹ * (ω / (1 - ω))) *
        p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)) * ξs ^ (ω / (1 - ω)))
      = (1 - ω) ^ (ω / (1 - ω)) *
          (v₀ ^ (1 - ω)⁻¹ * v₀ ^ (-(2 - ω)⁻¹ * (ω / (1 - ω)))) *
          p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)) * ξs ^ (ω / (1 - ω)) := by ring
    _ = (1 - ω) ^ (ω / (1 - ω)) * v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) *
          t ^ ((2 + τ) * ω / (2 - ω)) * ξs ^ (ω / (1 - ω)) := by rw [hv_comb]

/-- Dimensionless strong-shock Rankine–Hugoniot jump equations at $\xi = \xi_s$ (Eqs. 41–43). -/
noncomputable def SatisfiesDimlessRH (r ω τ ξs Vs Us Ps : ℝ) : Prop :=
  Vs = ((1 - ω) * ξs) ^ (ω / (1 - ω)) - Us / ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) ∧
    Ps = (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * Us ∧
    (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * (Ps * Vs / r + Us ^ 2 / 2) = Us * Ps

/-- Definitional unfolding of `SatisfiesDimlessRH`. -/
theorem satisfiesDimlessRH_def (r ω τ ξs Vs Us Ps : ℝ) :
    SatisfiesDimlessRH r ω τ ξs Vs Us Ps =
      (Vs = ((1 - ω) * ξs) ^ (ω / (1 - ω)) - Us / ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) ∧
        Ps = (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * Us ∧
        (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * (Ps * Vs / r + Us ^ 2 / 2) = Us * Ps) := rfl

/-- Reduction of the dimensional strong-shock Rankine–Hugoniot conditions at $m = m_s(t)$ to the
dimensionless jump system `SatisfiesDimlessRH` for $\omega < 1$, $\tau > -2$, and
$v_0, p_0, \xi_s, t > 0$. -/
theorem satisfiesStrongShockRH_selfSimilar_iff (r : ℝ) {ω τ v₀ p₀ ξs t Vs Us Ps : ℝ}
    (hω : ω < 1) (hτ : -2 < τ) (hv₀ : 0 < v₀) (hp₀ : 0 < p₀) (hξs : 0 < ξs)
    (ht : 0 < t) :
    SatisfiesStrongShockRH r (shockMassFlux ω τ v₀ p₀ ξs t)
      (unshockedShockVol ω τ v₀ p₀ ξs t)
      (Vs * simVolScale ω τ v₀ p₀ t) (Us * simVelScale ω τ v₀ p₀ t)
      (Ps * simPressScale p₀ τ t) ↔
      SatisfiesDimlessRH r ω τ ξs Vs Us Ps := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have h2ω : 0 < 2 - ω := by linarith
  have h2τ : 0 < 2 + τ := by linarith
  have ha_pos : 0 < (2 + τ) * ((1 - ω) / (2 - ω)) * ξs :=
    mul_pos (mul_pos h2τ (div_pos h1ω h2ω)) hξs
  have hvs_pos : 0 < simVolScale ω τ v₀ p₀ t := simVolScale_pos ω τ hv₀ hp₀ ht
  have hus_pos : 0 < simVelScale ω τ v₀ p₀ t := simVelScale_pos ω τ hv₀ hp₀ ht
  have hps_pos : 0 < simPressScale p₀ τ t := simPressScale_pos τ hp₀ ht
  have hmDot_pos : 0 < shockMassFlux ω τ v₀ p₀ ξs t :=
    (shockMassFlux_pos_iff hω hv₀ hp₀ hξs ht).mpr hτ
  have h_mv : shockMassFlux ω τ v₀ p₀ ξs t * simVolScale ω τ v₀ p₀ t =
      ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) * simVelScale ω τ v₀ p₀ t := by
    simp only [shockMassFlux_apply, simVolScale_apply, simVelScale_apply]
    have hv : v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 / (2 - ω)) = v₀ ^ (2 - ω)⁻¹ := by
      rw [← Real.rpow_add hv₀]; congr 1; field_simp [h2ω.ne']; ring
    have hp : p₀ ^ ((1 - ω) / (2 - ω)) * p₀ ^ (ω / (2 - ω)) = p₀ ^ (2 - ω)⁻¹ := by
      rw [← Real.rpow_add hp₀]; congr 1; field_simp [h2ω.ne']; ring
    have htt : t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * t ^ ((2 + τ) * ω / (2 - ω)) =
        t ^ ((ω + τ) / (2 - ω)) := by
      rw [← Real.rpow_add ht]; congr 1; field_simp [h2ω.ne']; ring
    calc v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) *
          t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * ((2 + τ) * ((1 - ω) / (2 - ω))) * ξs *
          (v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)))
        = ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) *
            ((v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 / (2 - ω))) *
              (p₀ ^ ((1 - ω) / (2 - ω)) * p₀ ^ (ω / (2 - ω))) *
              (t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * t ^ ((2 + τ) * ω / (2 - ω)))) := by ring
      _ = ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) * simVelScale ω τ v₀ p₀ t := by
          rw [hv, hp, htt]; simp [simVelScale_apply]
  have h_mu : shockMassFlux ω τ v₀ p₀ ξs t * simVelScale ω τ v₀ p₀ t =
      ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) * simPressScale p₀ τ t := by
    simp only [shockMassFlux_apply, simVelScale_apply, simPressScale_apply]
    have hv : v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 - ω)⁻¹ = 1 := by
      rw [← Real.rpow_add hv₀, neg_add_cancel, Real.rpow_zero]
    have hp : p₀ ^ ((1 - ω) / (2 - ω)) * p₀ ^ (2 - ω)⁻¹ = p₀ := by
      rw [← Real.rpow_add hp₀]
      have hs : (1 - ω) / (2 - ω) + (2 - ω)⁻¹ = 1 := by field_simp [h2ω.ne']; ring
      rw [hs, Real.rpow_one]
    have htt : t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * t ^ ((ω + τ) / (2 - ω)) = t ^ τ := by
      rw [← Real.rpow_add ht]
      have hs : (2 + τ) * (1 - ω) / (2 - ω) - 1 + (ω + τ) / (2 - ω) = τ := by
        field_simp [h2ω.ne']; ring
      rw [hs]
    calc v₀ ^ (-(2 - ω)⁻¹) * p₀ ^ ((1 - ω) / (2 - ω)) *
          t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * ((2 + τ) * ((1 - ω) / (2 - ω))) * ξs *
          (v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω)))
        = ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) *
            ((v₀ ^ (-(2 - ω)⁻¹) * v₀ ^ (2 - ω)⁻¹) *
              (p₀ ^ ((1 - ω) / (2 - ω)) * p₀ ^ (2 - ω)⁻¹) *
              (t ^ ((2 + τ) * (1 - ω) / (2 - ω) - 1) * t ^ ((ω + τ) / (2 - ω)))) := by ring
      _ = ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) * (p₀ * t ^ τ) := by rw [hv, hp, htt]; ring
  have h_vref : unshockedShockVol ω τ v₀ p₀ ξs t =
      ((1 - ω) * ξs) ^ (ω / (1 - ω)) * simVolScale ω τ v₀ p₀ t := by
    rw [unshockedShockVol_apply, simVolScale_apply, Real.mul_rpow h1ω.le hξs.le]
    ring
  have h_pv_u2 : simPressScale p₀ τ t * simVolScale ω τ v₀ p₀ t = simVelScale ω τ v₀ p₀ t ^ 2 := by
    simp only [simPressScale_apply, simVolScale_apply, simVelScale_apply, sq]
    have hv : v₀ ^ (2 / (2 - ω)) = v₀ ^ (2 - ω)⁻¹ * v₀ ^ (2 - ω)⁻¹ := by
      rw [← Real.rpow_add hv₀]; congr 1; ring
    have hp : p₀ * p₀ ^ (ω / (2 - ω)) = p₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ := by
      rw [mul_comm, ← Real.rpow_add_one hp₀.ne' (ω / (2 - ω)), ← Real.rpow_add hp₀]
      congr 1; field_simp [h2ω.ne']; ring
    have htt : t ^ τ * t ^ ((2 + τ) * ω / (2 - ω)) =
        t ^ ((ω + τ) / (2 - ω)) * t ^ ((ω + τ) / (2 - ω)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; field_simp [h2ω.ne']; ring
    calc p₀ * t ^ τ * (v₀ ^ (2 / (2 - ω)) * p₀ ^ (ω / (2 - ω)) * t ^ ((2 + τ) * ω / (2 - ω)))
        = v₀ ^ (2 / (2 - ω)) * (p₀ * p₀ ^ (ω / (2 - ω))) *
            (t ^ τ * t ^ ((2 + τ) * ω / (2 - ω))) := by ring
      _ = (v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω))) *
            (v₀ ^ (2 - ω)⁻¹ * p₀ ^ (2 - ω)⁻¹ * t ^ ((ω + τ) / (2 - ω))) := by
          rw [hv, hp, htt]; ring
  rw [satisfiesStrongShockRH_def, satisfiesDimlessRH_def]
  refine and_congr ?_ (and_congr ?_ ?_)
  · have h_lhs : shockMassFlux ω τ v₀ p₀ ξs t *
        (Vs * simVolScale ω τ v₀ p₀ t - unshockedShockVol ω τ v₀ p₀ ξs t) =
        ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs * (Vs - ((1 - ω) * ξs) ^ (ω / (1 - ω)))) *
          simVelScale ω τ v₀ p₀ t := by
      rw [h_vref, ← sub_mul]
      calc shockMassFlux ω τ v₀ p₀ ξs t *
            ((Vs - ((1 - ω) * ξs) ^ (ω / (1 - ω))) * simVolScale ω τ v₀ p₀ t)
          = (shockMassFlux ω τ v₀ p₀ ξs t * simVolScale ω τ v₀ p₀ t) *
              (Vs - ((1 - ω) * ξs) ^ (ω / (1 - ω))) := by ring
        _ = ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs * (Vs - ((1 - ω) * ξs) ^ (ω / (1 - ω)))) *
              simVelScale ω τ v₀ p₀ t := by rw [h_mv]; ring
    have h_rhs : -(Us * simVelScale ω τ v₀ p₀ t) = (-Us) * simVelScale ω τ v₀ p₀ t := by ring
    rw [h_lhs, h_rhs, mul_left_inj' hus_pos.ne']
    constructor
    · intro h
      have hdiv : Vs - ((1 - ω) * ξs) ^ (ω / (1 - ω)) =
          -(Us / ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs)) := by
        rw [← neg_div]
        exact (eq_div_iff ha_pos.ne').mpr (by linarith)
      linarith
    · intro h
      have hsub : Vs - ((1 - ω) * ξs) ^ (ω / (1 - ω)) =
          -(Us / ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs)) := by linarith
      rw [hsub]
      field_simp [ha_pos.ne']
  · have hre : shockMassFlux ω τ v₀ p₀ ξs t * (Us * simVelScale ω τ v₀ p₀ t) =
        (((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) * Us) * simPressScale p₀ τ t := by
      calc shockMassFlux ω τ v₀ p₀ ξs t * (Us * simVelScale ω τ v₀ p₀ t)
          = (shockMassFlux ω τ v₀ p₀ ξs t * simVelScale ω τ v₀ p₀ t) * Us := by ring
        _ = (((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) * Us) * simPressScale p₀ τ t := by
            rw [h_mu]; ring
    rw [hre, mul_left_inj' hps_pos.ne']
    exact eq_comm
  · have hlhs : shockMassFlux ω τ v₀ p₀ ξs t *
        (Ps * simPressScale p₀ τ t * (Vs * simVolScale ω τ v₀ p₀ t) / r +
          (Us * simVelScale ω τ v₀ p₀ t) ^ 2 / 2) =
        ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs * (Ps * Vs / r + Us ^ 2 / 2)) *
          (simVelScale ω τ v₀ p₀ t * simPressScale p₀ τ t) := by
      have hfactor : Ps * simPressScale p₀ τ t * (Vs * simVolScale ω τ v₀ p₀ t) / r +
          (Us * simVelScale ω τ v₀ p₀ t) ^ 2 / 2 =
          (Ps * Vs / r + Us ^ 2 / 2) * simVelScale ω τ v₀ p₀ t ^ 2 := by
        calc Ps * simPressScale p₀ τ t * (Vs * simVolScale ω τ v₀ p₀ t) / r +
              (Us * simVelScale ω τ v₀ p₀ t) ^ 2 / 2
            = (Ps * Vs / r) * (simPressScale p₀ τ t * simVolScale ω τ v₀ p₀ t) +
                (Us ^ 2 / 2) * simVelScale ω τ v₀ p₀ t ^ 2 := by ring
          _ = (Ps * Vs / r + Us ^ 2 / 2) * simVelScale ω τ v₀ p₀ t ^ 2 := by
              rw [h_pv_u2]; ring
      rw [hfactor]
      calc shockMassFlux ω τ v₀ p₀ ξs t *
            ((Ps * Vs / r + Us ^ 2 / 2) * simVelScale ω τ v₀ p₀ t ^ 2)
          = (Ps * Vs / r + Us ^ 2 / 2) *
              (shockMassFlux ω τ v₀ p₀ ξs t * simVelScale ω τ v₀ p₀ t) *
              simVelScale ω τ v₀ p₀ t := by ring
        _ = (Ps * Vs / r + Us ^ 2 / 2) *
              (((2 + τ) * ((1 - ω) / (2 - ω)) * ξs) * simPressScale p₀ τ t) *
              simVelScale ω τ v₀ p₀ t := by rw [h_mu]
        _ = ((2 + τ) * ((1 - ω) / (2 - ω)) * ξs * (Ps * Vs / r + Us ^ 2 / 2)) *
              (simVelScale ω τ v₀ p₀ t * simPressScale p₀ τ t) := by ring
    have hrhs : Us * simVelScale ω τ v₀ p₀ t * (Ps * simPressScale p₀ τ t) =
        (Us * Ps) * (simVelScale ω τ v₀ p₀ t * simPressScale p₀ τ t) := by ring
    rw [hlhs, hrhs]
    exact mul_left_inj' (mul_pos hus_pos hps_pos).ne'

end ShockTrajectoryAndDimensionlessJump

section ClosedFormShockState

/-- Closed-form post-shock dimensionless specific volume
$V_s = \frac{r}{r+2} ((1 - \omega)\xi_s)^{\frac{\omega}{1-\omega}}$ (Eq. 44). -/
noncomputable def shockSimVol (r ω ξs : ℝ) : ℝ :=
  (r / (r + 2)) * ((1 - ω) * ξs) ^ (ω / (1 - ω))

/-- Definitional unfolding of `shockSimVol`. -/
theorem shockSimVol_def (r ω ξs : ℝ) :
    shockSimVol r ω ξs = (r / (r + 2)) * ((1 - ω) * ξs) ^ (ω / (1 - ω)) := rfl

/-- Pointwise evaluation of `shockSimVol`. -/
@[simp, grind =]
theorem shockSimVol_apply (r ω ξs : ℝ) :
    shockSimVol r ω ξs = (r / (r + 2)) * ((1 - ω) * ξs) ^ (ω / (1 - ω)) := rfl

/-- Closed-form post-shock dimensionless velocity
$U_s = \frac{2}{r} (2 + \tau)\left(\frac{1-\omega}{2-\omega}\right) \xi_s V_s$ (Eq. 45). -/
noncomputable def shockSimVel (r ω τ ξs : ℝ) : ℝ :=
  (2 / r) * (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * shockSimVol r ω ξs

/-- Definitional unfolding of `shockSimVel`. -/
theorem shockSimVel_def (r ω τ ξs : ℝ) :
    shockSimVel r ω τ ξs =
      (2 / r) * (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * shockSimVol r ω ξs := rfl

/-- Pointwise evaluation of `shockSimVel`. -/
@[simp, grind =]
theorem shockSimVel_apply (r ω τ ξs : ℝ) :
    shockSimVel r ω τ ξs =
      (2 / r) * (2 + τ) * ((1 - ω) / (2 - ω)) * ξs * shockSimVol r ω ξs := rfl

/-- Closed-form post-shock dimensionless pressure
$P_s = \frac{U_s^2}{2} \frac{r}{V_s}$ (Eq. 46). -/
noncomputable def shockSimPress (r ω τ ξs : ℝ) : ℝ :=
  (shockSimVel r ω τ ξs ^ 2 / 2) * (r / shockSimVol r ω ξs)

/-- Definitional unfolding of `shockSimPress`. -/
theorem shockSimPress_def (r ω τ ξs : ℝ) :
    shockSimPress r ω τ ξs = (shockSimVel r ω τ ξs ^ 2 / 2) * (r / shockSimVol r ω ξs) := rfl

/-- Pointwise evaluation of `shockSimPress`. -/
@[simp, grind =]
theorem shockSimPress_apply (r ω τ ξs : ℝ) :
    shockSimPress r ω τ ξs = (shockSimVel r ω τ ξs ^ 2 / 2) * (r / shockSimVol r ω ξs) := rfl

/-- Strict positivity $V_s > 0$ for $r > 0$, $\omega < 1$, and $\xi_s > 0$. -/
theorem shockSimVol_pos {r ω ξs : ℝ} (hr : 0 < r) (hω : ω < 1) (hξs : 0 < ξs) :
    0 < shockSimVol r ω ξs := by
  rw [shockSimVol_apply]
  exact mul_pos (div_pos hr (by linarith))
    (Real.rpow_pos_of_pos (mul_pos (by linarith) hξs) _)

/-- Strict positivity $U_s > 0$ for $r > 0$, $\omega < 1$, $\tau > -2$, and $\xi_s > 0$. -/
theorem shockSimVel_pos {r ω τ ξs : ℝ} (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) (hξs : 0 < ξs) :
    0 < shockSimVel r ω τ ξs := by
  rw [shockSimVel_apply]
  exact mul_pos (mul_pos (mul_pos (mul_pos (div_pos two_pos hr) (by linarith))
    (div_pos (by linarith) (by linarith))) hξs) (shockSimVol_pos hr hω hξs)

/-- Strict positivity $P_s > 0$ for $r > 0$, $\omega < 1$, $\tau > -2$, and $\xi_s > 0$. -/
theorem shockSimPress_pos {r ω τ ξs : ℝ} (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) (hξs : 0 < ξs) :
    0 < shockSimPress r ω τ ξs := by
  rw [shockSimPress_apply]
  exact mul_pos (div_pos (sq_pos_of_pos (shockSimVel_pos hr hω hτ hξs)) two_pos)
    (div_pos hr (shockSimVol_pos hr hω hξs))

/-- Unique non-trivial solution of the dimensionless Rankine–Hugoniot jump system (Eqs. 41–46):
for $r > 0$, $\omega < 1$, $\tau > -2$, and $\xi_s > 0$, $(V_s, U_s, P_s)$ with $U_s \ne 0$
satisfies `SatisfiesDimlessRH` if and only if $(V_s, U_s, P_s)$ equals
$(\mathrm{shockSimVol}, \mathrm{shockSimVel}, \mathrm{shockSimPress})$. -/
theorem satisfiesDimlessRH_iff_closedForm {r ω τ ξs Vs Us Ps : ℝ}
    (hr : 0 < r) (hω : ω < 1) (hτ : -2 < τ) (hξs : 0 < ξs) :
    (SatisfiesDimlessRH r ω τ ξs Vs Us Ps ∧ Us ≠ 0) ↔
      (Vs = shockSimVol r ω ξs ∧ Us = shockSimVel r ω τ ξs ∧ Ps = shockSimPress r ω τ ξs) := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω
  have h2ω : 0 < 2 - ω := by linarith
  have h2τ : 0 < 2 + τ := by linarith
  have hr2 : 0 < r + 2 := by linarith
  set A := (2 + τ) * ((1 - ω) / (2 - ω)) * ξs
  have hA : 0 < A := mul_pos (mul_pos h2τ (div_pos h1ω h2ω)) hξs
  set B := ((1 - ω) * ξs) ^ (ω / (1 - ω))
  have hB : 0 < B := Real.rpow_pos_of_pos (mul_pos h1ω hξs) _
  rw [satisfiesDimlessRH_def]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hUs⟩
    change Vs = B - Us / A at h1
    change Ps = A * Us at h2
    change A * (Ps * Vs / r + Us ^ 2 / 2) = Us * Ps at h3
    have hPs_ne : Ps ≠ 0 := by rw [h2]; exact mul_ne_zero hA.ne' hUs
    have h3' : Ps * Vs / r + Us ^ 2 / 2 = Us ^ 2 := by
      apply mul_left_cancel₀ hPs_ne
      calc Ps * (Ps * Vs / r + Us ^ 2 / 2)
          = A * (Ps * Vs / r + Us ^ 2 / 2) * Us := by rw [h2]; ring
        _ = Us * Ps * Us := by rw [h3]
        _ = Ps * Us ^ 2 := by ring
    have hPs_rel : Ps * Vs = r * (Us ^ 2 / 2) := by
      field_simp [hr.ne'] at h3' ⊢
      linarith
    have hVs_rel : A * Vs = r * (Us / 2) := by
      apply mul_left_cancel₀ hUs
      calc Us * (A * Vs) = Ps * Vs := by rw [h2]; ring
        _ = r * (Us ^ 2 / 2) := hPs_rel
        _ = Us * (r * (Us / 2)) := by ring
    have hUs_Vs : Us = (2 / r) * A * Vs := by
      field_simp [hr.ne'] at hVs_rel ⊢
      linarith
    have hVs_eq : Vs = (r / (r + 2)) * B := by
      rw [hUs_Vs] at h1
      field_simp [hr.ne', hr2.ne', hA.ne'] at h1 ⊢
      linarith
    have hVs_val : Vs = shockSimVol r ω ξs := by
      rw [shockSimVol_apply]; exact hVs_eq
    have hUs_val : Us = shockSimVel r ω τ ξs := by
      rw [shockSimVel_apply, ← hVs_val, hUs_Vs]
      simp only [A]; ring
    have hPs_val : Ps = shockSimPress r ω τ ξs := by
      rw [shockSimPress_apply, ← hUs_val, ← hVs_val]
      have hVs_ne : Vs ≠ 0 := by rw [hVs_val]; exact (shockSimVol_pos hr hω hξs).ne'
      field_simp [hr.ne', hVs_ne]
      linarith
    exact ⟨hVs_val, hUs_val, hPs_val⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, (shockSimVel_pos hr hω hτ hξs).ne'⟩
    · simp only [shockSimVol_apply, shockSimVel_apply]
      field_simp [hr.ne', hr2.ne', h1ω.ne', h2ω.ne', h2τ.ne', hξs.ne']
      ring
    · simp only [shockSimPress_apply, shockSimVel_apply, shockSimVol_apply]
      field_simp [hr.ne', hr2.ne', h1ω.ne', h2ω.ne', h2τ.ne', hξs.ne', hB.ne']
    · simp only [shockSimPress_apply, shockSimVel_apply, shockSimVol_apply]
      field_simp [hr.ne', hr2.ne', h1ω.ne', h2ω.ne', h2τ.ne', hξs.ne', hB.ne']
      ring

/-- Homogeneous medium specialization ($\omega = 0$) of `shockSimVol`: $V_s = \frac{r}{r+2}$. -/
theorem shockSimVol_zero_omega (r ξs : ℝ) :
    shockSimVol r 0 ξs = r / (r + 2) := by
  simp [shockSimVol_apply]

/-- Homogeneous medium specialization ($\omega = 0$) of `shockSimVel`:
$U_s = \frac{2+\tau}{r+2} \xi_s$. -/
theorem shockSimVel_zero_omega {r : ℝ} (hr : r ≠ 0) (τ ξs : ℝ) :
    shockSimVel r 0 τ ξs = ((2 + τ) / (r + 2)) * ξs := by
  rw [shockSimVel_apply, shockSimVol_zero_omega]
  field_simp [hr]
  ring

/-- Homogeneous medium specialization ($\omega = 0$) of `shockSimPress`:
$P_s = \frac{(2+\tau)^2}{2(r+2)} \xi_s^2$. -/
theorem shockSimPress_zero_omega {r : ℝ} (hr : r ≠ 0) (hr2 : r + 2 ≠ 0) (τ ξs : ℝ) :
    shockSimPress r 0 τ ξs = ((2 + τ) ^ 2 / (2 * (r + 2))) * ξs ^ 2 := by
  rw [shockSimPress_apply, shockSimVel_zero_omega hr, shockSimVol_zero_omega]
  field_simp [hr, hr2]

end ClosedFormShockState

end Papers.arxiv_2401_05150
