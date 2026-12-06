/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliya Alsaleh, David J. Smith, Sara
   Jabbari, "Mathematical modelling of the vitamin C clock reaction: a study of two kinetic
   regimes", arXiv:2408.04108, https://arxiv.org/abs/2408.04108. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2408_04108.HighHPInduction
public import Papers.arxiv_2408_04108.ModerateHPInitial
public import Papers.arxiv_2408_04108.ModerateHPLate
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Vitamin C Clock Reaction: High-H₂O₂ Late Regions (III, IV) and Very High H₂O₂ Regime

Formalizes Sections 4.3, 4.4, and Appendix B of Alsaleh, Smith, and Jabbari,
*"Mathematical modelling of the vitamin C clock reaction: a study of two kinetic regimes"*
(`arXiv:2408.04108`, `Author_tex.tex`), covering:
- **Section 4.3 (Region III: corner)**: crossover rescaling
  $\epsilon^{1/2}\bar{\tau} = \epsilon t - \tau_{sw}$, $C = \epsilon^{1/2}\bar{C}$,
  $I = \epsilon^{1/2}\bar{I}$ (`eq:H-HP-III`), steady-state hypoiodous acid $Q_0^{ss}$
  (`eq:H-HP-III-Q0ss`), rate parameter $\mu = \sigma\sqrt{\gamma(1 - Q_0^{ss})Q_0^{ss}}$, and
  closed-form error-function corner solutions.
- **Section 4.4 (Region IV: equilibration)**: slow-time rescaling $\tilde{\tau} = \epsilon t$,
  $C = \epsilon\tilde{C}$, inductive vanishing $\tilde{C}_n(\tilde{\tau}) = 0$ to all orders,
  planar autonomous system (`eq:H-HP-IV-2d-Q0`--`eq:H-HP-IV-2d-I0`), unique equilibrium
  $(Q_0, I_0) = (0, 1/2)$, Jacobian derivative (`HasFDerivAt`), characteristic polynomial and
  eigenvalues $0$ and $-\hat{\rho}(1 + \beta)$ with slow and stable manifold tangent directions,
  and terminal quasi-steady approximation (`eq:H-HP-IV-QSr`).
- **Appendix B (Very high hydrogen peroxide regime $\rho = \epsilon^{-2}\hat{\rho}$)**:
  Region I equilibration $Q_0(t) \to (1 + \beta)^{-1}$ as $t \to \infty$, Region II linear
  vitamin C depletion, and the peroxide-independent switchover time formula $t_{sw}$ (`sec:AppVHP`).

## Main declarations

- `hhpOfHHPIII`, `IsHHPIIIRescaledSol`, `hhpRescaled_iff_hhpIIIRescaled`: Region III crossover
  rescaling and exact equivalence with `IsHHPRescaledSol`.
- `IsHHPIIIOrder0`, `hhpQ0ss`, `hhpMu`, `hhpQ0ss_pos`, `hhpQ0ss_lt_one`, `hhpQ0ss_steady_state`,
  `hhpMu_pos`, `hhpIIIP0`, `hhpIIIQ0`, `hhpIIICbar0`, `hhpIIIIbar0`,
  `hhpIII_solves_leading_ode`: Region III leading-order corner solutions.
- `hhpOfHHPIV`, `IsHHPIVRescaledSol`, `hhpRescaled_iff_hhpIVRescaled`, `hhpIV_Ctilde_n_eq_zero`,
  `hhpIV_Ctilde_n_eq_zero_all`: Region IV rescaling and all-orders vanishing of $\tilde{C}_n$.
- `hhpIVField`, `hhpIV_unique_equilibrium`, `hhpIVJacobian`, `hhpIVJacobianCLM`,
  `hhpIVJacobianCLM_apply`, `hhpIVJacobianCLM_basis`, `hhpIVField_hasFDerivAt_equilibrium`,
  `hhpIVField_fin2_hasFDerivAt_equilibrium`, `hhpIVJacobian_charpoly`,
  `hhpIVJacobian_zero_eigenvector`, `hhpIVJacobian_neg_eigenvector`: Region IV planar dynamics
  and linearization at $(0, 1/2)$.
- `hhpIVQSP0`, `hhpIVQSQ0`, `hhpIVQSC0`, `hhpIVQSI0`, `hhpIV_QS_relation`,
  `hhpIV_QS_at_tausw`, `hhpIV_QS_ode`, `hhpIV_QS_tendsto_atTop`: terminal quasi-steady
  approximation.
- `VeryHighHPParams`, `IsVHPIOrder0`, `vhpI_Q0_tendsto`, `vhpIIP0`, `vhpIIQ0`, `vhpIIC0`,
  `vhpIIItilde0`, `vhpII_solves_leading_ode`, `vhpTausw`, `vhpII_C0_eq_zero_iff`,
  `vhpDimensionalTsw`, `vhpDimensionalTsw_eq`: Appendix B very high peroxide regime.

## Source correspondence

- `Author_tex.tex`, Sections 4.3--4.4 and Appendix B.

## Formalization Notes

- Appendix B (`sec:AppVHP`, line 871): the dimensional switchover time formula writes
  $k_3 / k_1$ instead of $k_3$ in the denominator when converting from $\tau_{sw}$ via
  $t = (\epsilon k_1 c_0)^{-1} \tau$ (`vhpDimensionalTswPaperFormula_eq`,
  `vhpDimensionalTsw_counterexample`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_04108

open Filter Topology

private lemma hasDerivAt_affine_scale {g : ℝ → ℝ} (c : ℝ) {a b d u d' t : ℝ}
    (hu : u = a * t + b) (hg : HasDerivAt g d u) (hd : d' = c * (d * a)) :
    HasDerivAt (fun s ↦ c * g (a * s + b)) d' t := by
  have hlin : HasDerivAt (fun s ↦ a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  rw [hd]
  exact ((hu ▸ hg).comp t hlin).const_mul c

/-! ### Section 4.3: Region III — Corner (`sec:H-HP-III`, lines 644–690) -/

/-- Reconstruct a high-HP dimensionless trajectory $(P(t), Q(t), C(t), I(t))$ from a Region III
corner trajectory $(\bar{P}(\bar{\tau}), \bar{Q}(\bar{\tau}), \bar{C}(\bar{\tau}),
\bar{I}(\bar{\tau}))$ via $\epsilon^{1/2}\bar{\tau} = \epsilon t - \tau_{sw}$,
$C = \epsilon^{1/2}\bar{C}$, and $I = \epsilon^{1/2}\bar{I}$ (line 645). -/
@[expose] noncomputable def hhpOfHHPIII (h : HighHPParams) (tausw : ℝ)
    (bar : ReducedTrajectory) : ReducedTrajectory where
  P := fun t ↦ bar.P ((h.q.ε * t - tausw) / Real.sqrt h.q.ε)
  Q := fun t ↦ bar.Q ((h.q.ε * t - tausw) / Real.sqrt h.q.ε)
  C := fun t ↦ Real.sqrt h.q.ε * bar.C ((h.q.ε * t - tausw) / Real.sqrt h.q.ε)
  I := fun t ↦ Real.sqrt h.q.ε * bar.I ((h.q.ε * t - tausw) / Real.sqrt h.q.ε)

/-- Predicate stating that `bar` solves the Region III crossover-rescaled ODE system on
$[-\tau_{sw}/\epsilon^{1/2}, \infty)$ (lines 648–651) with matching initial conditions at
$\bar{\tau}_0 = -\tau_{sw}/\epsilon^{1/2}$. -/
def IsHHPIIIRescaledSol (h : HighHPParams) (tausw : ℝ) (bar : ReducedTrajectory) : Prop :=
  (∀ tbar, -tausw / Real.sqrt h.q.ε ≤ tbar → HasDerivAt (fun s ↦ Real.sqrt h.q.ε * bar.P s)
      (-h.q.ε ^ 2 * h.q.σ * (1 - bar.Q tbar - 2 * Real.sqrt h.q.ε * bar.I tbar) * bar.P tbar -
        h.q.ε ^ 2 * h.q.β * h.q.σ * bar.Q tbar * bar.P tbar) tbar) ∧
  (∀ tbar, -tausw / Real.sqrt h.q.ε ≤ tbar → HasDerivAt (fun s ↦ Real.sqrt h.q.ε * bar.Q s)
      (h.q.ε * h.ρhat * (1 - bar.Q tbar - 2 * Real.sqrt h.q.ε * bar.I tbar) * bar.P tbar -
        h.q.ε * h.q.γ * h.q.σ * (1 - bar.Q tbar - 2 * Real.sqrt h.q.ε * bar.I tbar) * bar.Q tbar -
        h.q.ε * h.q.β * h.ρhat * bar.Q tbar * bar.P tbar) tbar) ∧
  (∀ tbar, -tausw / Real.sqrt h.q.ε ≤ tbar →
    HasDerivAt bar.C (-h.q.σ * bar.I tbar * bar.C tbar) tbar) ∧
  (∀ tbar, -tausw / Real.sqrt h.q.ε ≤ tbar → HasDerivAt bar.I
      (h.q.γ * h.q.σ * (1 - bar.Q tbar - 2 * Real.sqrt h.q.ε * bar.I tbar) * bar.Q tbar -
        bar.I tbar * bar.C tbar) tbar) ∧
  bar.P (-tausw / Real.sqrt h.q.ε) = 1 ∧
  bar.Q (-tausw / Real.sqrt h.q.ε) = 0 ∧
  bar.C (-tausw / Real.sqrt h.q.ε) = (Real.sqrt h.q.ε)⁻¹ ∧
  bar.I (-tausw / Real.sqrt h.q.ε) = h.q.φ / Real.sqrt h.q.ε

/-- Exact equivalence between `IsHHPRescaledSol` and `IsHHPIIIRescaledSol` under the Region III
crossover rescaling $\epsilon^{1/2}\bar{\tau} = \epsilon t - \tau_{sw}$,
$C = \epsilon^{1/2}\bar{C}$, $I = \epsilon^{1/2}\bar{I}$. -/
theorem hhpRescaled_iff_hhpIIIRescaled (h : HighHPParams) (tausw : ℝ)
    (bar : ReducedTrajectory) :
    IsHHPRescaledSol h (hhpOfHHPIII h tausw bar) ↔ IsHHPIIIRescaledSol h tausw bar := by
  have hε : h.q.ε ≠ 0 := h.q.hε.ne'
  have hs_pos : 0 < Real.sqrt h.q.ε := Real.sqrt_pos.mpr h.q.hε
  have hs : Real.sqrt h.q.ε ≠ 0 := hs_pos.ne'
  have hsq : Real.sqrt h.q.ε ^ 2 = h.q.ε := Real.sq_sqrt h.q.hε.le
  have hfwd : ∀ t, (h.q.ε * t - tausw) / Real.sqrt h.q.ε =
      Real.sqrt h.q.ε * t + (-tausw / Real.sqrt h.q.ε) := fun t ↦ by
    calc (h.q.ε * t - tausw) / Real.sqrt h.q.ε
        = (Real.sqrt h.q.ε ^ 2 * t - tausw) / Real.sqrt h.q.ε := by rw [hsq]
      _ = Real.sqrt h.q.ε * t + (-tausw / Real.sqrt h.q.ε) := by field_simp; ring
  have hinv : ∀ tbar, (tausw + Real.sqrt h.q.ε * tbar) / h.q.ε =
      (Real.sqrt h.q.ε)⁻¹ * tbar + tausw / h.q.ε := fun tbar ↦ by
    calc (tausw + Real.sqrt h.q.ε * tbar) / h.q.ε
        = (tausw + Real.sqrt h.q.ε * tbar) / Real.sqrt h.q.ε ^ 2 := by rw [hsq]
      _ = (Real.sqrt h.q.ε)⁻¹ * tbar + tausw / Real.sqrt h.q.ε ^ 2 := by field_simp; ring
      _ = (Real.sqrt h.q.ε)⁻¹ * tbar + tausw / h.q.ε := by rw [hsq]
  have hrt : ∀ tbar,
      (h.q.ε * ((tausw + Real.sqrt h.q.ε * tbar) / h.q.ε) - tausw) / Real.sqrt h.q.ε =
        tbar := fun tbar ↦ by
    calc (h.q.ε * ((tausw + Real.sqrt h.q.ε * tbar) / h.q.ε) - tausw) / Real.sqrt h.q.ε
        = Real.sqrt h.q.ε * tbar / Real.sqrt h.q.ε := by field_simp; ring
      _ = tbar := mul_div_cancel_left₀ tbar hs
  have ht_nonneg : ∀ {tbar : ℝ}, -tausw / Real.sqrt h.q.ε ≤ tbar →
      0 ≤ (tausw + Real.sqrt h.q.ε * tbar) / h.q.ε := fun {tbar} htbar ↦ by
    have hmul := mul_le_mul_of_nonneg_left htbar hs_pos.le
    rw [mul_div_cancel₀ _ hs] at hmul
    exact div_nonneg (by linarith) h.q.hε.le
  have htbar_ge : ∀ {t : ℝ}, 0 ≤ t →
      -tausw / Real.sqrt h.q.ε ≤ (h.q.ε * t - tausw) / Real.sqrt h.q.ε := fun {t} ht ↦ by
    rw [div_le_div_iff_of_pos_right hs_pos]
    linarith [mul_nonneg h.q.hε.le ht]
  rw [isHHPRescaledSol_iff]
  constructor
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨fun tbar htbar ↦ ?_, fun tbar htbar ↦ ?_, fun tbar htbar ↦ ?_,
      fun tbar htbar ↦ ?_, ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_affine_scale (c := Real.sqrt h.q.ε) (hinv tbar)
        (hP ((tausw + Real.sqrt h.q.ε * tbar) / h.q.ε) (ht_nonneg htbar)) rfl using 1
      · ext s; simp only [hhpOfHHPIII]; rw [← hinv, hrt]
      · simp only [hhpOfHHPIII, hrt]; field_simp [hs, hε]
    · convert hasDerivAt_affine_scale (c := Real.sqrt h.q.ε) (hinv tbar)
        (hQ ((tausw + Real.sqrt h.q.ε * tbar) / h.q.ε) (ht_nonneg htbar)) rfl using 1
      · ext s; simp only [hhpOfHHPIII]; rw [← hinv, hrt]
      · simp only [hhpOfHHPIII, hrt]; field_simp [hs, hε]
    · convert hasDerivAt_affine_scale (c := (Real.sqrt h.q.ε)⁻¹) (hinv tbar)
        (hC ((tausw + Real.sqrt h.q.ε * tbar) / h.q.ε) (ht_nonneg htbar)) rfl using 1
      · ext s; simp only [hhpOfHHPIII, inv_mul_cancel_left₀ hs]; rw [← hinv, hrt]
      · simp only [hhpOfHHPIII, hrt]; field_simp [hs]
    · convert hasDerivAt_affine_scale (c := (Real.sqrt h.q.ε)⁻¹) (hinv tbar)
        (hI ((tausw + Real.sqrt h.q.ε * tbar) / h.q.ε) (ht_nonneg htbar)) rfl using 1
      · ext s; simp only [hhpOfHHPIII, inv_mul_cancel_left₀ hs]; rw [← hinv, hrt]
      · simp only [hhpOfHHPIII, hrt]; field_simp [hs]; rw [hsq]; ring
    · simpa [hhpOfHHPIII] using hP0
    · simpa [hhpOfHHPIII] using hQ0
    · simp only [hhpOfHHPIII, mul_zero, zero_sub] at hC0
      rwa [mul_comm, mul_eq_one_iff_eq_inv₀ hs] at hC0
    · simp only [hhpOfHHPIII, mul_zero, zero_sub] at hI0
      rw [eq_div_iff hs, mul_comm]
      exact hI0
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
      ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_affine_scale (c := (Real.sqrt h.q.ε)⁻¹) (hfwd t)
        (hP ((h.q.ε * t - tausw) / Real.sqrt h.q.ε) (htbar_ge ht)) rfl using 1
      · ext s; simp only [hhpOfHHPIII, inv_mul_cancel_left₀ hs]; rw [hfwd]
      · simp only [hhpOfHHPIII]; field_simp [hs, hε]
    · convert hasDerivAt_affine_scale (c := (Real.sqrt h.q.ε)⁻¹) (hfwd t)
        (hQ ((h.q.ε * t - tausw) / Real.sqrt h.q.ε) (htbar_ge ht)) rfl using 1
      · ext s; simp only [hhpOfHHPIII, inv_mul_cancel_left₀ hs]; rw [hfwd]
      · simp only [hhpOfHHPIII]; field_simp [hs, hε]
    · convert hasDerivAt_affine_scale (c := Real.sqrt h.q.ε) (hfwd t)
        (hC ((h.q.ε * t - tausw) / Real.sqrt h.q.ε) (htbar_ge ht)) rfl using 1
      · ext s; simp only [hhpOfHHPIII]; rw [hfwd]
      · simp only [hhpOfHHPIII]; field_simp [hs]
    · convert hasDerivAt_affine_scale (c := Real.sqrt h.q.ε) (hfwd t)
        (hI ((h.q.ε * t - tausw) / Real.sqrt h.q.ε) (htbar_ge ht)) rfl using 1
      · ext s; simp only [hhpOfHHPIII]; rw [hfwd]
      · simp only [hhpOfHHPIII]; field_simp [hs]; rw [hsq]; ring
    · simpa [hhpOfHHPIII] using hP0
    · simpa [hhpOfHHPIII] using hQ0
    · simp only [hhpOfHHPIII, mul_zero, zero_sub, hC0, mul_inv_cancel₀ hs]
    · simp only [hhpOfHHPIII, mul_zero, zero_sub, hI0, mul_div_cancel₀ _ hs]

/-- Predicate stating that `lead` solves the Region III leading-order ODE system
(lines 657–661). -/
def IsHHPIIIOrder0 (h : HighHPParams) (lead : ReducedTrajectory) : Prop :=
  (∀ tbar, HasDerivAt lead.P 0 tbar) ∧
  (∀ tbar, HasDerivAt lead.Q 0 tbar) ∧
  (∀ tbar, HasDerivAt lead.C (-h.q.σ * lead.I tbar * lead.C tbar) tbar) ∧
  (∀ tbar, HasDerivAt lead.I
    (h.q.γ * h.q.σ * (1 - lead.Q tbar) * lead.Q tbar - lead.I tbar * lead.C tbar) tbar)

/-- Steady-state hypoiodous acid concentration
$Q_0^{ss} = \frac{a - 2b}{2\gamma\sigma}$ (`eq:H-HP-III-Q0ss`, line 666). -/
@[expose] noncomputable def hhpQ0ss (h : HighHPParams) : ℝ :=
  (hhpA h - 2 * hhpB h) / (2 * h.q.γ * h.q.σ)

private lemma hhpA_eq (h : HighHPParams) :
    hhpA h = h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat := by
  have hid := (hhpII_discriminant_pos h).1
  have ha1 : 0 < hhpA h := hhpA_pos h
  have ha2 : 0 < h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat := by
    nlinarith [h.hρhat, h.q.hγ, h.q.hσ, h.q.hβ]
  have hsq : (hhpA h) ^ 2 = (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) ^ 2 := by linarith
  nlinarith

/-- Positivity of $Q_0^{ss}$ (`eq:H-HP-III-Q0ss`). -/
theorem hhpQ0ss_pos (h : HighHPParams) : 0 < hhpQ0ss h := by
  have h2b : 2 * hhpB h < hhpA h := (hhpII_discriminant_pos h).2.2.2
  rw [hhpQ0ss]
  exact div_pos (sub_pos.mpr h2b) (mul_pos (mul_pos two_pos h.q.hγ) h.q.hσ)

/-- Upper bound $Q_0^{ss} < 1$ (`eq:H-HP-III-Q0ss`). -/
theorem hhpQ0ss_lt_one (h : HighHPParams) : hhpQ0ss h < 1 := by
  rw [hhpQ0ss, div_lt_one (mul_pos (mul_pos two_pos h.q.hγ) h.q.hσ)]
  have hb_pos : 0 < hhpB h := hhpB_pos h
  have hb2 : 4 * (hhpB h) ^ 2 = (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := hhpB_sq_rel h
  have ha_eq : hhpA h = h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat := hhpA_eq h
  by_cases hle : hhpA h - 2 * h.q.γ * h.q.σ ≤ 0
  · linarith
  · push Not at hle
    have h4 : 0 < 4 * h.q.β * h.q.γ * h.q.σ * h.ρhat := by
      have := mul_pos (mul_pos (mul_pos h.q.hβ h.q.hγ) h.q.hσ) h.hρhat
      linarith
    have hsq : (hhpA h - 2 * h.q.γ * h.q.σ) ^ 2 < (2 * hhpB h) ^ 2 := by
      calc (hhpA h - 2 * h.q.γ * h.q.σ) ^ 2
          = (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * hhpA h + 4 * h.q.γ ^ 2 * h.q.σ ^ 2 := by ring
        _ = (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) +
              4 * h.q.γ ^ 2 * h.q.σ ^ 2 := by rw [ha_eq]
        _ = ((hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat) - 4 * h.q.β * h.q.γ * h.q.σ * h.ρhat := by
              ring
        _ < (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := by linarith
        _ = (2 * hhpB h) ^ 2 := by rw [← hb2]; ring
    nlinarith

/-- Steady-state equation $\hat{\rho}(1 - Q_0^{ss}) - \gamma\sigma(1 - Q_0^{ss})Q_0^{ss} -
\beta\hat{\rho}Q_0^{ss} = 0$ satisfied by $Q_0^{ss}$. -/
theorem hhpQ0ss_steady_state (h : HighHPParams) :
    h.ρhat * (1 - hhpQ0ss h) - h.q.γ * h.q.σ * (1 - hhpQ0ss h) * hhpQ0ss h -
      h.q.β * h.ρhat * hhpQ0ss h = 0 := by
  have hγ : h.q.γ ≠ 0 := h.q.hγ.ne'
  have hσ : h.q.σ ≠ 0 := h.q.hσ.ne'
  have hb2 : 4 * (hhpB h) ^ 2 = (hhpA h) ^ 2 - 4 * h.q.γ * h.q.σ * h.ρhat := hhpB_sq_rel h
  have ha_eq : hhpA h = h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat := hhpA_eq h
  have hquad : (hhpA h - 2 * hhpB h) ^ 2 =
      2 * hhpA h * (hhpA h - 2 * hhpB h) - 4 * h.q.γ * h.q.σ * h.ρhat := by
    linarith [hb2]
  rw [hhpQ0ss]
  field_simp
  calc (2 * h.q.γ * h.q.σ - (hhpA h - 2 * hhpB h)) *
          (h.ρhat * 2 - (hhpA h - 2 * hhpB h)) -
        h.ρhat * 2 * (hhpA h - 2 * hhpB h) * h.q.β
      = (hhpA h - 2 * hhpB h) ^ 2 -
          2 * (h.ρhat + h.q.γ * h.q.σ + h.q.β * h.ρhat) * (hhpA h - 2 * hhpB h) +
          4 * h.q.γ * h.q.σ * h.ρhat := by ring
    _ = (2 * hhpA h * (hhpA h - 2 * hhpB h) - 4 * h.q.γ * h.q.σ * h.ρhat) -
          2 * hhpA h * (hhpA h - 2 * hhpB h) + 4 * h.q.γ * h.q.σ * h.ρhat := by
          rw [hquad, ← ha_eq]
    _ = 2 ^ 2 * h.q.γ * h.q.σ * 0 := by ring

/-- Region III corner parameter $\mu = \sigma\sqrt{\gamma(1 - Q_0^{ss})Q_0^{ss}}$ (line 668). -/
@[expose] noncomputable def hhpMu (h : HighHPParams) : ℝ :=
  h.q.σ * Real.sqrt (h.q.γ * (1 - hhpQ0ss h) * hhpQ0ss h)

/-- Positivity of $\mu = \sigma\sqrt{\gamma(1 - Q_0^{ss})Q_0^{ss}}$. -/
theorem hhpMu_pos (h : HighHPParams) : 0 < hhpMu h := by
  have h1 : 0 < 1 - hhpQ0ss h := sub_pos.mpr (hhpQ0ss_lt_one h)
  exact mul_pos h.q.hσ (Real.sqrt_pos.mpr (mul_pos (mul_pos h.q.hγ h1) (hhpQ0ss_pos h)))

private lemma hhpMu_sq_div_σ (h : HighHPParams) :
    (hhpMu h) ^ 2 / h.q.σ = h.q.γ * h.q.σ * (1 - hhpQ0ss h) * hhpQ0ss h := by
  have hσ : h.q.σ ≠ 0 := h.q.hσ.ne'
  have hnonneg : 0 ≤ h.q.γ * (1 - hhpQ0ss h) * hhpQ0ss h :=
    mul_nonneg (mul_nonneg h.q.hγ.le (sub_nonneg.mpr (hhpQ0ss_lt_one h).le)) (hhpQ0ss_pos h).le
  rw [hhpMu, mul_pow, Real.sq_sqrt hnonneg]
  field_simp

/-- Leading-order Region III hydrogen peroxide profile $P_0(\bar{\tau}) = 1$ (line 684). -/
@[expose] def hhpIIIP0 (_h : HighHPParams) (_tbar : ℝ) : ℝ := 1

/-- Leading-order Region III hypoiodous acid profile $Q_0(\bar{\tau}) = Q_0^{ss}$ (line 685). -/
@[expose] noncomputable def hhpIIIQ0 (h : HighHPParams) (_tbar : ℝ) : ℝ := hhpQ0ss h

/-- Leading-order Region III rescaled vitamin C profile
$\bar{C}_0(\bar{\tau}) =
\frac{\mu\sqrt{2}\exp(-\mu^2\bar{\tau}^2/2)}{\sqrt{\pi}(\mathrm{erf}(\mu\bar{\tau}/\sqrt{2})+1)}$
(line 686). -/
@[expose] noncomputable def hhpIIICbar0 (h : HighHPParams) (tbar : ℝ) : ℝ :=
  hhpMu h * Real.sqrt 2 * Real.exp (-(hhpMu h) ^ 2 * tbar ^ 2 / 2) /
    (Real.sqrt Real.pi * (TauCeti.Real.erf (hhpMu h * tbar / Real.sqrt 2) + 1))

/-- Leading-order Region III rescaled molecular iodine profile
$\bar{I}_0(\bar{\tau}) = \bar{C}_0(\bar{\tau})/\sigma + (\mu^2/\sigma)\bar{\tau}$ (line 687). -/
@[expose] noncomputable def hhpIIIIbar0 (h : HighHPParams) (tbar : ℝ) : ℝ :=
  hhpIIICbar0 h tbar / h.q.σ + (hhpMu h) ^ 2 / h.q.σ * tbar

private lemma hhpIII_denom_pos (r tbar : ℝ) :
    0 < Real.sqrt Real.pi * (TauCeti.Real.erf (r * tbar / Real.sqrt 2) + 1) :=
  mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
    (by linarith [TauCeti.Real.neg_one_lt_erf (r * tbar / Real.sqrt 2)])

/-- Positivity of the leading-order corner vitamin C profile $\bar{C}_0(\bar{\tau}) > 0$. -/
theorem hhpIII_Cbar0_pos (h : HighHPParams) (tbar : ℝ) : 0 < hhpIIICbar0 h tbar := by
  rw [hhpIIICbar0]
  exact div_pos
    (mul_pos (mul_pos (hhpMu_pos h) (Real.sqrt_pos.mpr (by norm_num))) (Real.exp_pos _))
    (hhpIII_denom_pos (hhpMu h) tbar)

/-- Riccati differential equation $\frac{d\bar{C}_0}{d\bar{\tau}} =
-(\mu^2\bar{\tau} + \bar{C}_0)\bar{C}_0$ satisfied in Region III (line 677). -/
theorem hhpIII_riccati (h : HighHPParams) (tbar : ℝ) :
    HasDerivAt (hhpIIICbar0 h)
      (-((hhpMu h) ^ 2 * tbar + hhpIIICbar0 h tbar) * hhpIIICbar0 h tbar) tbar := by
  set r := hhpMu h
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let num : ℝ → ℝ := fun s ↦ r * Real.sqrt 2 * Real.exp (-r ^ 2 * s ^ 2 / 2)
  let den : ℝ → ℝ := fun s ↦
    Real.sqrt Real.pi * (TauCeti.Real.erf (r * s / Real.sqrt 2) + 1)
  have hnum : HasDerivAt num (-r ^ 2 * tbar * num tbar) tbar := by
    have harg : HasDerivAt (fun s ↦ -r ^ 2 * s ^ 2 / 2) (-r ^ 2 * tbar) tbar := by
      have h1 : HasDerivAt (fun s ↦ -r ^ 2 * s ^ 2 / 2)
          ((-r ^ 2 * (2 * tbar ^ (2 - 1))) / 2) tbar :=
        (((hasDerivAt_pow 2 tbar).const_mul (-r ^ 2)).div_const 2)
      convert h1 using 1; ring
    have hexp := (Real.hasDerivAt_exp (-r ^ 2 * tbar ^ 2 / 2)).comp tbar harg
    convert hexp.const_mul (r * Real.sqrt 2) using 1
    · ext s; simp [num]
    · dsimp [num]; ring
  have hden : HasDerivAt den (num tbar) tbar := by
    have hu : HasDerivAt (fun s ↦ r * s / Real.sqrt 2) (r / Real.sqrt 2) tbar := by
      simpa using ((hasDerivAt_id tbar).const_mul r).div_const (Real.sqrt 2)
    have herf := (TauCeti.Real.hasDerivAt_erf (r * tbar / Real.sqrt 2)).comp tbar hu
    convert (herf.add_const 1).const_mul (Real.sqrt Real.pi) using 1
    · ext s; simp [den]
    · have hexp_eq : -(r * tbar / Real.sqrt 2) ^ 2 = -r ^ 2 * tbar ^ 2 / 2 := by
        rw [div_pow, mul_pow, hsq2]; ring
      dsimp [num]; rw [hexp_eq]; field_simp; rw [hsq2]
  have hr : r ≠ 0 := (hhpMu_pos h).ne'
  have hden_ne : den tbar ≠ 0 := (hhpIII_denom_pos r tbar).ne'
  have hdiv := hnum.div hden hden_ne
  have heq : hhpIIICbar0 h = fun s ↦ num s / den s := rfl
  rw [heq]
  convert hdiv using 1
  simp only [r]; field_simp [hden_ne, hr]; ring

/-- The closed-form profiles `(hhpIIIP0 h, hhpIIIQ0 h, hhpIIICbar0 h, hhpIIIIbar0 h)` satisfy
the Region III leading-order ODE system (lines 657–661) and match $P_0 = 1$, $Q_0 = Q_0^{ss}$. -/
theorem hhpIII_solves_leading_ode (h : HighHPParams) :
    IsHHPIIIOrder0 h
      { P := hhpIIIP0 h
        Q := hhpIIIQ0 h
        C := hhpIIICbar0 h
        I := hhpIIIIbar0 h } ∧
    hhpIIIP0 h 0 = 1 ∧ hhpIIIQ0 h 0 = hhpQ0ss h := by
  have hσ : h.q.σ ≠ 0 := h.q.hσ.ne'
  have hmu2 := hhpMu_sq_div_σ h
  refine ⟨⟨fun tbar ↦ hasDerivAt_const tbar _, fun tbar ↦ hasDerivAt_const tbar _,
    fun tbar ↦ ?_, fun tbar ↦ ?_⟩, rfl, rfl⟩
  · convert hhpIII_riccati h tbar using 1
    simp only [hhpIIIIbar0]; field_simp; ring
  · have hlin : HasDerivAt (fun s ↦ (hhpMu h) ^ 2 / h.q.σ * s)
        ((hhpMu h) ^ 2 / h.q.σ) tbar := by
      simpa using (hasDerivAt_id tbar).const_mul ((hhpMu h) ^ 2 / h.q.σ)
    have heqI : hhpIIIIbar0 h = fun s ↦
        hhpIIICbar0 h s / h.q.σ + (hhpMu h) ^ 2 / h.q.σ * s := rfl
    rw [heqI]
    convert ((hhpIII_riccati h tbar).div_const h.q.σ).add hlin using 1
    simp only [hhpIIIQ0]
    rw [← hmu2]
    field_simp; ring

/-! ### Section 4.4: Region IV — Equilibration (lines 692–754) -/

/-- Reconstruct a high-HP dimensionless trajectory $(P(t), Q(t), C(t), I(t))$ from a Region IV
slow-time trajectory via $\tilde{\tau} = \epsilon t$ and $C(t) = \epsilon\tilde{C}(\tilde{\tau})$
(line 693). -/
@[expose] def hhpOfHHPIV (h : HighHPParams) (iv : ReducedTrajectory) : ReducedTrajectory where
  P := fun t ↦ iv.P (h.q.ε * t)
  Q := fun t ↦ iv.Q (h.q.ε * t)
  C := fun t ↦ h.q.ε * iv.C (h.q.ε * t)
  I := fun t ↦ iv.I (h.q.ε * t)

/-- Predicate stating that `iv` solves the Region IV slow-timescale rescaled ODE system on
$[0, \infty)$ (lines 696–700) with initial conditions $P(0) = 1$, $Q(0) = 0$,
$\tilde{C}(0) = \epsilon^{-1}$, and $I(0) = \phi$. -/
def IsHHPIVRescaledSol (h : HighHPParams) (iv : ReducedTrajectory) : Prop :=
  (∀ ttilde, 0 ≤ ttilde → HasDerivAt iv.P
      (-h.q.ε * h.q.σ * (1 - iv.Q ttilde - 2 * iv.I ttilde) * iv.P ttilde -
        h.q.ε * h.q.β * h.q.σ * iv.Q ttilde * iv.P ttilde) ttilde) ∧
  (∀ ttilde, 0 ≤ ttilde → HasDerivAt iv.Q
      (h.ρhat * (1 - iv.Q ttilde - 2 * iv.I ttilde) * iv.P ttilde -
        h.q.γ * h.q.σ * (1 - iv.Q ttilde - 2 * iv.I ttilde) * iv.Q ttilde -
        h.q.β * h.ρhat * iv.Q ttilde * iv.P ttilde) ttilde) ∧
  (∀ ttilde, 0 ≤ ttilde → HasDerivAt (fun s ↦ h.q.ε * iv.C s)
      (-h.q.σ * iv.I ttilde * iv.C ttilde) ttilde) ∧
  (∀ ttilde, 0 ≤ ttilde → HasDerivAt iv.I
      (h.q.γ * h.q.σ * (1 - iv.Q ttilde - 2 * iv.I ttilde) * iv.Q ttilde -
        iv.I ttilde * iv.C ttilde) ttilde) ∧
  iv.P 0 = 1 ∧ iv.Q 0 = 0 ∧ iv.C 0 = h.q.ε⁻¹ ∧ iv.I 0 = h.q.φ

/-- Exact equivalence between `IsHHPRescaledSol` and `IsHHPIVRescaledSol` under
$\tilde{\tau} = \epsilon t$ and $C = \epsilon\tilde{C}$ (lines 693–700). -/
theorem hhpRescaled_iff_hhpIVRescaled (h : HighHPParams) (iv : ReducedTrajectory) :
    IsHHPRescaledSol h (hhpOfHHPIV h iv) ↔ IsHHPIVRescaledSol h iv := by
  have hε_pos : 0 < h.q.ε := h.q.hε
  have hε : h.q.ε ≠ 0 := hε_pos.ne'
  have hinv : ∀ s, s / h.q.ε = h.q.ε⁻¹ * s + 0 := fun s ↦ by ring
  have hfwd : ∀ s, h.q.ε * s = h.q.ε * s + 0 := fun s ↦ (add_zero (h.q.ε * s)).symm
  rw [isHHPRescaledSol_iff]
  constructor
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨fun ttilde htt ↦ ?_, fun ttilde htt ↦ ?_, fun ttilde htt ↦ ?_,
      fun ttilde htt ↦ ?_, ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_affine_scale (c := 1) (hinv ttilde)
        (hP (ttilde / h.q.ε) (div_nonneg htt hε_pos.le)) rfl using 1
      · ext s; simp only [hhpOfHHPIV, one_mul]; rw [← hinv, mul_div_cancel₀ s hε]
      · simp only [hhpOfHHPIV, mul_div_cancel₀ ttilde hε]; field_simp [hε]
    · convert hasDerivAt_affine_scale (c := 1) (hinv ttilde)
        (hQ (ttilde / h.q.ε) (div_nonneg htt hε_pos.le)) rfl using 1
      · ext s; simp only [hhpOfHHPIV, one_mul]; rw [← hinv, mul_div_cancel₀ s hε]
      · simp only [hhpOfHHPIV, mul_div_cancel₀ ttilde hε]; field_simp [hε]
    · convert hasDerivAt_affine_scale (c := 1) (hinv ttilde)
        (hC (ttilde / h.q.ε) (div_nonneg htt hε_pos.le)) rfl using 1
      · ext s; simp only [hhpOfHHPIV, one_mul]; rw [← hinv, mul_div_cancel₀ s hε]
      · simp only [hhpOfHHPIV, mul_div_cancel₀ ttilde hε]; field_simp [hε]
    · convert hasDerivAt_affine_scale (c := 1) (hinv ttilde)
        (hI (ttilde / h.q.ε) (div_nonneg htt hε_pos.le)) rfl using 1
      · ext s; simp only [hhpOfHHPIV, one_mul]; rw [← hinv, mul_div_cancel₀ s hε]
      · simp only [hhpOfHHPIV, mul_div_cancel₀ ttilde hε]; field_simp [hε]
    · simpa [hhpOfHHPIV] using hP0
    · simpa [hhpOfHHPIV] using hQ0
    · simp only [hhpOfHHPIV, mul_zero] at hC0
      rwa [mul_comm, mul_eq_one_iff_eq_inv₀ hε] at hC0
    · simpa [hhpOfHHPIV] using hI0
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
      ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_affine_scale (c := 1) (hfwd t)
        (hP (h.q.ε * t) (mul_nonneg hε_pos.le ht)) rfl using 1
      · ext s; simp only [hhpOfHHPIV, one_mul, add_zero]
      · simp only [hhpOfHHPIV]; field_simp [hε]
    · convert hasDerivAt_affine_scale (c := 1) (hfwd t)
        (hQ (h.q.ε * t) (mul_nonneg hε_pos.le ht)) rfl using 1
      · ext s; simp only [hhpOfHHPIV, one_mul, add_zero]
      · simp only [hhpOfHHPIV]; field_simp [hε]
    · convert hasDerivAt_affine_scale (c := 1) (hfwd t)
        (hC (h.q.ε * t) (mul_nonneg hε_pos.le ht)) rfl using 1
      · ext s; simp only [hhpOfHHPIV, one_mul, add_zero]
      · simp only [hhpOfHHPIV]; field_simp [hε]
    · convert hasDerivAt_affine_scale (c := 1) (hfwd t)
        (hI (h.q.ε * t) (mul_nonneg hε_pos.le ht)) rfl using 1
      · ext s; simp only [hhpOfHHPIV, one_mul, add_zero]
      · simp only [hhpOfHHPIV]; field_simp [hε]
    · simpa [hhpOfHHPIV] using hP0
    · simpa [hhpOfHHPIV] using hQ0
    · simp only [hhpOfHHPIV, mul_zero, hC0, mul_inv_cancel₀ hε]
    · simpa [hhpOfHHPIV] using hI0

/-- Single-step inductive vanishing of the Region IV vitamin C asymptotic coefficient
$\tilde{C}_n(\tilde{\tau})$ from the $O(\epsilon^n)$ balance of line 698: if
$\tilde{C}_k(\tilde{\tau}) = 0$ for all $k < n$, $\tilde{C}'_{n-1}(\tilde{\tau}) = 0$ for
$n \ge 1$, and $I_0(\tilde{\tau}) > 0$, then $\tilde{C}_n(\tilde{\tau}) = 0$ (line 712). -/
theorem hhpIV_Ctilde_n_eq_zero (h : HighHPParams) (Ctilde I : ℕ → ℝ) (dC_prev : ℝ) (n : ℕ)
    (h_bal : (if 1 ≤ n then dC_prev else 0) =
      -h.q.σ * ∑ j ∈ Finset.range (n + 1), I j * Ctilde (n - j))
    (h_prev : ∀ k < n, Ctilde k = 0) (h_dC : 1 ≤ n → dC_prev = 0) (hI0 : 0 < I 0) :
    Ctilde n = 0 := by
  have hlhs : (if 1 ≤ n then dC_prev else 0) = 0 := by
    split_ifs with hn
    · exact h_dC hn
    · rfl
  have hsum : ∑ j ∈ Finset.range (n + 1), I j * Ctilde (n - j) = I 0 * Ctilde n := by
    rw [Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range n, I (j + 1) * Ctilde (n - (j + 1)) = 0 := by
      refine Finset.sum_eq_zero (fun j hj ↦ ?_)
      have hlt : n - (j + 1) < n := Nat.sub_lt_of_pos_le (Nat.succ_pos j)
        (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      rw [h_prev _ hlt, mul_zero]
    rw [htail, zero_add, Nat.sub_zero]
  rw [hlhs, hsum] at h_bal
  have hprod : h.q.σ * I 0 * Ctilde n = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (mul_pos h.q.hσ hI0).ne'

/-- Inductive vanishing of $\tilde{C}_n(\tilde{\tau}) = 0$ for all orders $n \in \mathbb{N}$ and
all times $\tilde{\tau}$ in Region IV when $I_0(\tilde{\tau}) > 0$ (line 712). -/
theorem hhpIV_Ctilde_n_eq_zero_all (h : HighHPParams) (Ctilde I : ℕ → ℝ → ℝ)
    (h_bal : ∀ n ttilde, (if 1 ≤ n then deriv (Ctilde (n - 1)) ttilde else 0) =
      -h.q.σ * ∑ j ∈ Finset.range (n + 1), I j ttilde * Ctilde (n - j) ttilde)
    (hI0 : ∀ ttilde, 0 < I 0 ttilde) (n : ℕ) (ttilde : ℝ) :
    Ctilde n ttilde = 0 := by
  induction n using Nat.strong_induction_on generalizing ttilde with
  | ind n ih =>
    refine hhpIV_Ctilde_n_eq_zero h (fun k ↦ Ctilde k ttilde) (fun k ↦ I k ttilde)
      (deriv (Ctilde (n - 1)) ttilde) n (h_bal n ttilde) (fun k hk ↦ ih k hk ttilde) ?_
      (hI0 ttilde)
    intro hn
    have hlt : n - 1 < n := Nat.sub_lt (by omega) (by norm_num)
    have hfun : Ctilde (n - 1) = fun _ ↦ 0 := funext (fun s ↦ ih (n - 1) hlt s)
    rw [hfun]
    simp

/-- Planar autonomous vector field for $(Q_0, I_0)$ in Region IV
(`eq:H-HP-IV-2d-Q0`--`eq:H-HP-IV-2d-I0`, lines 715–716). -/
@[expose] def hhpIVField (h : HighHPParams) (x : ℝ × ℝ) : ℝ × ℝ :=
  (h.ρhat * (1 - x.1 - 2 * x.2) - h.q.γ * h.q.σ * (1 - x.1 - 2 * x.2) * x.1 -
      h.q.β * h.ρhat * x.1,
    h.q.γ * h.q.σ * (1 - x.1 - 2 * x.2) * x.1)

/-- Unique equilibrium $(Q_0, I_0) = (0, 1/2)$ of the Region IV planar autonomous system
(line 720). -/
theorem hhpIV_unique_equilibrium (h : HighHPParams) (Q₀ I₀ : ℝ) :
    hhpIVField h (Q₀, I₀) = (0, 0) ↔ Q₀ = 0 ∧ I₀ = 1 / 2 := by
  simp only [hhpIVField, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hγσ : h.q.γ * h.q.σ ≠ 0 := (mul_pos h.q.hγ h.q.hσ).ne'
    have hfac : (1 - Q₀ - 2 * I₀) * Q₀ = 0 := by
      have : h.q.γ * h.q.σ * ((1 - Q₀ - 2 * I₀) * Q₀) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hγσ
    rcases mul_eq_zero.mp hfac with hlin | hQ0
    · rw [hlin] at h1
      have hQ0 : Q₀ = 0 := by
        have hβρ : h.q.β * h.ρhat ≠ 0 := (mul_pos h.q.hβ h.hρhat).ne'
        have : h.q.β * h.ρhat * Q₀ = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hβρ
      refine ⟨hQ0, by linarith⟩
    · rw [hQ0] at h1
      have hlin : 1 - 0 - 2 * I₀ = 0 := by
        have : h.ρhat * (1 - 0 - 2 * I₀) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h.hρhat.ne'
      refine ⟨hQ0, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- Jacobian matrix of `hhpIVField` at the equilibrium $(0, 1/2)$ (line 720). -/
@[expose] def hhpIVJacobian (h : HighHPParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-h.ρhat * (1 + h.q.β), -2 * h.ρhat], ![0, 0]]

/-- Continuous linear map on `ℝ × ℝ` induced by `hhpIVJacobian` (line 720). -/
@[expose] def hhpIVJacobianCLM (h : HighHPParams) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-h.ρhat * (1 + h.q.β)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-2 * h.ρhat) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

/-- Action of `hhpIVJacobianCLM` agrees with matrix-vector multiplication by `hhpIVJacobian`. -/
theorem hhpIVJacobianCLM_apply (h : HighHPParams) (v : ℝ × ℝ) :
    hhpIVJacobianCLM h v =
      ((hhpIVJacobian h).mulVec ![v.1, v.2] 0,
        (hhpIVJacobian h).mulVec ![v.1, v.2] 1) := by
  simp only [hhpIVJacobianCLM, hhpIVJacobian, ContinuousLinearMap.prod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ext <;> ring

/-- Action of `hhpIVJacobianCLM` on the standard basis vectors `(1, 0)` and `(0, 1)` recovers
the columns of `hhpIVJacobian`. -/
theorem hhpIVJacobianCLM_basis (h : HighHPParams) :
    hhpIVJacobianCLM h (1, 0) = (hhpIVJacobian h 0 0, hhpIVJacobian h 1 0) ∧
    hhpIVJacobianCLM h (0, 1) = (hhpIVJacobian h 0 1, hhpIVJacobian h 1 1) := by
  constructor <;> simp [hhpIVJacobianCLM, hhpIVJacobian]

/-- The Fréchet derivative of `hhpIVField h` at the equilibrium `(0, 1/2)` is
`hhpIVJacobianCLM h`, whose matrix representation is `hhpIVJacobian h` (line 720). -/
theorem hhpIVField_hasFDerivAt_equilibrium (h : HighHPParams) :
    HasFDerivAt (hhpIVField h) (hhpIVJacobianCLM h) (0, 1 / 2) := by
  set x₀ : ℝ × ℝ := (0, 1 / 2)
  set fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  set snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) fst x₀ := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) snd x₀ := hasFDerivAt_snd
  have hlin : HasFDerivAt (fun x : ℝ × ℝ ↦ 1 - x.1 - 2 * x.2) (-fst - (2 : ℝ) • snd) x₀ := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) x₀).sub hfst).sub (hsnd.const_mul 2)
    rw [zero_sub] at h1
    exact h1
  have hprod0 : HasFDerivAt (fun x : ℝ × ℝ ↦ (1 - x.1 - 2 * x.2) * x.1)
      ((1 - x₀.1 - 2 * x₀.2) • fst + x₀.1 • (-fst - (2 : ℝ) • snd)) x₀ :=
    hlin.mul hfst
  have hzero_lin : (1 - x₀.1 - 2 * x₀.2) • fst + x₀.1 • (-fst - (2 : ℝ) • snd) = 0 := by
    simp [x₀]
  have hprod :
      HasFDerivAt (fun x : ℝ × ℝ ↦ (1 - x.1 - 2 * x.2) * x.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ) x₀ := by
    rwa [hzero_lin] at hprod0
  have hf2 : HasFDerivAt (fun x : ℝ × ℝ ↦ h.q.γ * h.q.σ * (1 - x.1 - 2 * x.2) * x.1)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) x₀ := by
    have := hprod.const_mul (h.q.γ * h.q.σ)
    convert this using 1
    · ext x; ring
    · simp
  have hf1 : HasFDerivAt
      (fun x : ℝ × ℝ ↦ h.ρhat * (1 - x.1 - 2 * x.2) -
        h.q.γ * h.q.σ * (1 - x.1 - 2 * x.2) * x.1 - h.q.β * h.ρhat * x.1)
      ((-h.ρhat * (1 + h.q.β)) • fst + (-2 * h.ρhat) • snd) x₀ := by
    have h1 := ((hlin.const_mul h.ρhat).sub hf2).sub (hfst.const_mul (h.q.β * h.ρhat))
    have hder_eq :
        h.ρhat • (-fst - (2 : ℝ) • snd) - (0 : (ℝ × ℝ) →L[ℝ] ℝ) - (h.q.β * h.ρhat) • fst =
          (-h.ρhat * (1 + h.q.β)) • fst + (-2 * h.ρhat) • snd := by
      apply ContinuousLinearMap.ext
      intro v
      simp [fst, snd]
      ring
    rw [hder_eq] at h1
    exact h1
  exact hf1.prodMk hf2

/-- In `Fin 2 → ℝ` coordinates, the Fréchet derivative of `hhpIVField h` at `![0, 1/2]` equals the
continuous linear map `Matrix.toLin' (hhpIVJacobian h)` (line 720). -/
theorem hhpIVField_fin2_hasFDerivAt_equilibrium (h : HighHPParams) :
    HasFDerivAt
      (fun x : Fin 2 → ℝ ↦ ![(hhpIVField h (x 0, x 1)).1, (hhpIVField h (x 0, x 1)).2])
      (Matrix.toLin' (hhpIVJacobian h)).toContinuousLinearMap ![0, 1 / 2] := by
  let toPair : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2))
  let ofPairLin : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> rfl }
  let ofPair : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) := ofPairLin.toContinuousLinearMap
  have h1 : HasFDerivAt (ofPair ∘ hhpIVField h) (ofPair.comp (hhpIVJacobianCLM h)) (0, 1 / 2) :=
    ofPair.hasFDerivAt.comp (0, 1 / 2) (hhpIVField_hasFDerivAt_equilibrium h)
  have hcomp := h1.comp ![0, 1 / 2] toPair.hasFDerivAt
  have heq : (Matrix.toLin' (hhpIVJacobian h)).toContinuousLinearMap =
      (ofPair.comp (hhpIVJacobianCLM h)).comp toPair := by
    ext v i
    change ((hhpIVJacobian h).mulVec v) i = ((ofPair.comp (hhpIVJacobianCLM h)).comp toPair) v i
    fin_cases i <;>
      simp [ofPair, ofPairLin, toPair, hhpIVJacobianCLM, hhpIVJacobian, Matrix.mulVec, dotProduct]
  rw [heq]
  convert hcomp using 1
  ext x i
  fin_cases i <;> rfl

/-- Characteristic polynomial of `hhpIVJacobian`, exhibiting eigenvalues $0$ and
$-\hat{\rho}(1 + \beta)$ (line 720). -/
theorem hhpIVJacobian_charpoly (h : HighHPParams) :
    (hhpIVJacobian h).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C (h.ρhat * (1 + h.q.β))) := by
  rw [Matrix.charpoly, Matrix.det_fin_two,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne (hhpIVJacobian h) 0 1 (by decide),
    Matrix.charmatrix_apply_ne (hhpIVJacobian h) 1 0 (by decide)]
  simp [hhpIVJacobian]
  ring

/-- Zero-eigenvalue right eigenvector $[2, -(1 + \beta)]^T$ spanning the slow manifold tangent
direction $\{(2s, 1/2 - (1 + \beta)s) : s \ge 0\}$ (line 720). -/
theorem hhpIVJacobian_zero_eigenvector (h : HighHPParams) :
    (hhpIVJacobian h).mulVec ![2, -(1 + h.q.β)] = 0 := by
  ext i
  fin_cases i <;> simp [hhpIVJacobian, Matrix.mulVec, dotProduct]; ring

/-- Negative-eigenvalue right eigenvector $[1, 0]^T$ with eigenvalue $-\hat{\rho}(1 + \beta)$,
spanning the stable manifold tangent direction $\{(s, 0) : s \in \mathbb{R}\}$ (line 720). -/
theorem hhpIVJacobian_neg_eigenvector (h : HighHPParams) :
    (hhpIVJacobian h).mulVec ![1, 0] = (-h.ρhat * (1 + h.q.β)) • ![1, 0] := by
  ext i
  fin_cases i <;> simp [hhpIVJacobian, Matrix.mulVec, dotProduct]

/-- Terminal quasi-steady Region IV hydrogen peroxide profile $P_0(\tilde{\tau}) = 1$
(line 749). -/
@[expose] def hhpIVQSP0 (_h : HighHPParams) (_tausw _ttilde : ℝ) : ℝ := 1

/-- Terminal quasi-steady Region IV hypoiodous acid profile
$Q_0(\tilde{\tau}) = \frac{1 + \beta}{2\beta\gamma\sigma(\tilde{\tau} - \tau_{sw}) +
(1 + \beta)^2}$ (line 750). -/
@[expose] noncomputable def hhpIVQSQ0 (h : HighHPParams) (tausw ttilde : ℝ) : ℝ :=
  (1 + h.q.β) / (2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) + (1 + h.q.β) ^ 2)

/-- Terminal quasi-steady Region IV vitamin C profile $C_0(\tilde{\tau}) = 0$ (line 751). -/
@[expose] def hhpIVQSC0 (_h : HighHPParams) (_tausw _ttilde : ℝ) : ℝ := 0

/-- Terminal quasi-steady Region IV molecular iodine profile
$I_0(\tilde{\tau}) = \frac{1}{2}\frac{2\beta\gamma\sigma(\tilde{\tau} - \tau_{sw})}
{2\beta\gamma\sigma(\tilde{\tau} - \tau_{sw}) + (1 + \beta)^2}$ (line 752). -/
@[expose] noncomputable def hhpIVQSI0 (h : HighHPParams) (tausw ttilde : ℝ) : ℝ :=
  (1 / 2) * (2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) /
    (2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) + (1 + h.q.β) ^ 2))

private lemma hhpIV_QS_denom_pos (h : HighHPParams) {tausw ttilde : ℝ} (ht : tausw ≤ ttilde) :
    0 < 2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) + (1 + h.q.β) ^ 2 := by
  have h1 : 0 ≤ 2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.q.hβ.le) h.q.hγ.le) h.q.hσ.le)
      (sub_nonneg.mpr ht)
  have h2 : 0 < (1 + h.q.β) ^ 2 := sq_pos_of_pos (by linarith [h.q.hβ])
  linarith

/-- Quasi-steady linear conservation relation $I_0(\tilde{\tau}) =
\frac{1 - (1 + \beta) Q_0(\tilde{\tau})}{2}$ (`eq:H-HP-IV-QSr`, line 728). -/
theorem hhpIV_QS_relation (h : HighHPParams) {tausw ttilde : ℝ} (ht : tausw ≤ ttilde) :
    hhpIVQSI0 h tausw ttilde = (1 - (1 + h.q.β) * hhpIVQSQ0 h tausw ttilde) / 2 := by
  have hd : 2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) + (1 + h.q.β) ^ 2 ≠ 0 :=
    (hhpIV_QS_denom_pos h ht).ne'
  rw [hhpIVQSI0, hhpIVQSQ0]
  field_simp
  ring

/-- Initial values of the terminal quasi-steady profiles at $\tilde{\tau} = \tau_{sw}$:
$Q_0(\tau_{sw}) = (1 + \beta)^{-1}$ and $I_0(\tau_{sw}) = 0$ (line 746). -/
theorem hhpIV_QS_at_tausw (h : HighHPParams) (tausw : ℝ) :
    hhpIVQSQ0 h tausw tausw = (1 + h.q.β)⁻¹ ∧ hhpIVQSI0 h tausw tausw = 0 := by
  have h1β : 1 + h.q.β ≠ 0 := (by linarith [h.q.hβ] : 0 < 1 + h.q.β).ne'
  rw [hhpIVQSQ0, hhpIVQSI0]
  simp only [sub_self, mul_zero, zero_add, zero_div]
  refine ⟨?_, trivial⟩
  field_simp

/-- Terminal quasi-steady differential equation
$\frac{dQ_0}{d\tilde{\tau}} = -\frac{2\beta\gamma\sigma}{1 + \beta} Q_0^2$ (line 736). -/
theorem hhpIV_QS_ode (h : HighHPParams) {tausw ttilde : ℝ} (ht : tausw ≤ ttilde) :
    HasDerivAt (hhpIVQSQ0 h tausw)
      (-(2 * h.q.β * h.q.γ * h.q.σ / (1 + h.q.β)) * (hhpIVQSQ0 h tausw ttilde) ^ 2) ttilde := by
  have h1β : 1 + h.q.β ≠ 0 := (by linarith [h.q.hβ] : 0 < 1 + h.q.β).ne'
  have hd : 2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) + (1 + h.q.β) ^ 2 ≠ 0 :=
    (hhpIV_QS_denom_pos h ht).ne'
  have hden : HasDerivAt
      (fun s ↦ 2 * h.q.β * h.q.γ * h.q.σ * (s - tausw) + (1 + h.q.β) ^ 2)
      (2 * h.q.β * h.q.γ * h.q.σ) ttilde := by
    have hlin : HasDerivAt (fun s ↦ s - tausw) 1 ttilde := (hasDerivAt_id ttilde).sub_const tausw
    simpa using (hlin.const_mul (2 * h.q.β * h.q.γ * h.q.σ)).add_const ((1 + h.q.β) ^ 2)
  have hquot := (hasDerivAt_const ttilde (1 + h.q.β)).div hden hd
  have heq : hhpIVQSQ0 h tausw = fun s ↦
      (1 + h.q.β) / (2 * h.q.β * h.q.γ * h.q.σ * (s - tausw) + (1 + h.q.β) ^ 2) := rfl
  rw [heq]
  convert hquot using 1
  field_simp
  ring

/-- Long-time convergence of the terminal quasi-steady approximation to the equilibrium
$(Q_0, I_0) = (0, 1/2)$ as $\tilde{\tau} \to +\infty$ (lines 720, 750–752). -/
theorem hhpIV_QS_tendsto_atTop (h : HighHPParams) (tausw : ℝ) :
    Tendsto (hhpIVQSQ0 h tausw) atTop (nhds 0) ∧
    Tendsto (hhpIVQSI0 h tausw) atTop (nhds (1 / 2)) := by
  have hc : 0 < 2 * h.q.β * h.q.γ * h.q.σ :=
    mul_pos (mul_pos (mul_pos two_pos h.q.hβ) h.q.hγ) h.q.hσ
  have hden : Tendsto
      (fun ttilde : ℝ ↦ 2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) + (1 + h.q.β) ^ 2)
      atTop atTop :=
    tendsto_atTop_add_const_right atTop ((1 + h.q.β) ^ 2)
      ((tendsto_atTop_add_const_right atTop (-tausw) tendsto_id).const_mul_atTop hc)
  have hQ : Tendsto (hhpIVQSQ0 h tausw) atTop (nhds 0) := by
    have hlim : Tendsto
        (fun ttilde : ℝ ↦
          (1 + h.q.β) / (2 * h.q.β * h.q.γ * h.q.σ * (ttilde - tausw) + (1 + h.q.β) ^ 2))
        atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (1 + h.q.β)
    exact hlim
  refine ⟨hQ, ?_⟩
  have hI_lim : Tendsto (fun ttilde : ℝ ↦ (1 - (1 + h.q.β) * hhpIVQSQ0 h tausw ttilde) / 2)
      atTop (nhds ((1 - (1 + h.q.β) * 0) / 2)) :=
    (tendsto_const_nhds.sub (hQ.const_mul (1 + h.q.β))).div_const 2
  have hev : ∀ᶠ ttilde in atTop,
      (1 - (1 + h.q.β) * hhpIVQSQ0 h tausw ttilde) / 2 = hhpIVQSI0 h tausw ttilde := by
    filter_upwards [eventually_ge_atTop tausw] with ttilde ht
    exact (hhpIV_QS_relation h ht).symm
  convert hI_lim.congr' hev using 1
  norm_num

/-! ### Appendix B: Very High Hydrogen Peroxide Regime (`sec:AppVHP`, lines 846–876) -/

/-- Dimensionless parameter grouping in the very high hydrogen peroxide regime
$\rho = \epsilon^{-2}\hat{\rho}$ (`sec:AppVHP`, line 847). -/
@[ext]
structure VeryHighHPParams where
  /-- Underlying dimensionless parameters $(\sigma, \rho, \epsilon, \beta, \gamma, \phi)$. -/
  q : DimensionlessParams
  /-- Rescaled peroxide ratio $\hat{\rho} = \epsilon^2 \rho > 0$. -/
  ρhat : ℝ
  /-- Positivity of $\hat{\rho}$. -/
  hρhat : 0 < ρhat
  /-- Very-high-peroxide scaling relation $\rho = \epsilon^{-2}\hat{\rho}$. -/
  hρ_eq : q.ρ = (q.ε ^ 2)⁻¹ * ρhat

/-- Leading-order Region I hypoiodous acid ODE on $[0, \infty)$,
$\frac{dQ_0}{dt} = \hat{\rho}(1 - (1 + \beta)Q_0 - 2I_0)P_0$ in the very high peroxide regime
(line 853). -/
def IsVHPIOrder0 (v : VeryHighHPParams) (P₀ I₀ Q₀ : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt Q₀ (v.ρhat * (1 - (1 + v.q.β) * Q₀ t - 2 * I₀ t) * P₀ t) t

/-- Asymptotic equilibration $Q_0(t) \to (1 + \beta)^{-1}$ as $t \to +\infty$ in Region I of
the very high hydrogen peroxide regime (`sec:AppVHP`, line 855). -/
theorem vhpI_Q0_tendsto (v : VeryHighHPParams) (hσφ : v.q.σ * v.q.φ < 1) {Q₀ : ℝ → ℝ}
    (hQ : IsVHPIOrder0 v (fun _ ↦ 1) (mhpII0 v.q) Q₀) :
    Tendsto Q₀ atTop (nhds ((1 + v.q.β)⁻¹)) := by
  set k := v.ρhat * (1 + v.q.β)
  set a := 1 - v.q.σ * v.q.φ
  set Qs := (1 + v.q.β)⁻¹
  have h1β : 0 < 1 + v.q.β := by linarith [v.q.hβ]
  have hk : 0 < k := mul_pos v.hρhat h1β
  have ha : 0 < a := sub_pos.mpr hσφ
  let F : ℝ → ℝ := fun t ↦ Real.exp (k * t) * (Q₀ t - Qs)
  have hF_deriv : ∀ t, 0 ≤ t →
      HasDerivAt F (-2 * v.ρhat * Real.exp (k * t) * mhpII0 v.q t) t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (k * s)) (Real.exp (k * t) * k) t := by
      have hlin : HasDerivAt (fun s ↦ k * s) k t := by
        simpa using (hasDerivAt_id t).const_mul k
      exact (Real.hasDerivAt_exp (k * t)).comp t hlin
    have hmul := hexp.mul ((hQ t ht).sub_const Qs)
    convert hmul using 1
    have h1β' : 1 + v.q.β ≠ 0 := h1β.ne'
    dsimp only [k, Qs]
    field_simp
    ring
  have hF_upper : ∀ t, 0 ≤ t → F t ≤ F 0 := by
    have hanti : AntitoneOn F (Set.Ici (0 : ℝ)) :=
      antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
        (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht0 : 0 ≤ t := by
            rw [interior_Ici] at ht
            exact ht.le
          rw [(hF_deriv t ht0).deriv]
          have hI0 := (mhpI_I0_bounds hσφ ht0).1
          have hpos : 0 ≤ 2 * v.ρhat * Real.exp (k * t) * mhpII0 v.q t :=
            mul_nonneg (mul_nonneg (mul_nonneg two_pos.le v.hρhat.le) (Real.exp_pos _).le) hI0
          linarith)
    intro t ht
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hQ_upper : ∀ᶠ t in atTop, Q₀ t - Qs ≤ Real.exp (-k * t) * F 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := mul_le_mul_of_nonneg_left (hF_upper t ht) (Real.exp_pos (-k * t)).le
    have hexp_cancel : Real.exp (-k * t) * F t = Q₀ t - Qs := by
      dsimp only [F]
      rw [← mul_assoc, ← Real.exp_add]
      have : -k * t + k * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  have hupper_lim : Tendsto (fun t : ℝ ↦ Real.exp (-k * t) * F 0) atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -k * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk)
    simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const (F 0)
  have hdiff_lim : Tendsto (fun t ↦ Q₀ t - Qs) atTop (nhds 0) := by
    by_cases hka : k = a
    · let G : ℝ → ℝ := fun t ↦ F t + 2 * v.ρhat * v.q.φ * t
      have hG_deriv : ∀ t, 0 ≤ t → HasDerivAt G
          (-2 * v.ρhat * Real.exp (k * t) * mhpII0 v.q t + 2 * v.ρhat * v.q.φ) t :=
        fun t ht ↦
          (hF_deriv t ht).add (by simpa using (hasDerivAt_id t).const_mul (2 * v.ρhat * v.q.φ))
      have hG_mono : MonotoneOn G (Set.Ici (0 : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
          (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hG_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht0 : 0 ≤ t := by
              rw [interior_Ici] at ht
              exact ht.le
            rw [(hG_deriv t ht0).deriv]
            have hI_hi := (mhpI_I0_bounds hσφ ht0).2
            have hexp_prod : Real.exp (k * t) * Real.exp (-a * t) = 1 := by
              rw [← Real.exp_add, hka]
              have : a * t + -a * t = 0 := by ring
              rw [this, Real.exp_zero]
            have hbound : Real.exp (k * t) * mhpII0 v.q t ≤ v.q.φ := by
              calc Real.exp (k * t) * mhpII0 v.q t
                  ≤ Real.exp (k * t) * (v.q.φ * Real.exp (-a * t)) :=
                    mul_le_mul_of_nonneg_left hI_hi (Real.exp_pos _).le
                _ = v.q.φ * (Real.exp (k * t) * Real.exp (-a * t)) := by ring
                _ = v.q.φ := by rw [hexp_prod, mul_one]
            nlinarith [v.hρhat])
      have hQ_lower : ∀ᶠ t in atTop,
          Real.exp (-k * t) * F 0 - 2 * v.ρhat * v.q.φ * (t ^ 1 * Real.exp (-k * t)) ≤
            Q₀ t - Qs := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hG0 := hG_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
        dsimp only [G] at hG0
        simp only [mul_zero, add_zero] at hG0
        have hF_lo : F 0 - 2 * v.ρhat * v.q.φ * t ≤ F t := by linarith
        have hmul := mul_le_mul_of_nonneg_left hF_lo (Real.exp_pos (-k * t)).le
        have hexp_cancel : Real.exp (-k * t) * F t = Q₀ t - Qs := by
          dsimp only [F]
          rw [← mul_assoc, ← Real.exp_add]
          have : -k * t + k * t = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
        rw [hexp_cancel] at hmul
        calc Real.exp (-k * t) * F 0 - 2 * v.ρhat * v.q.φ * (t ^ 1 * Real.exp (-k * t))
            = Real.exp (-k * t) * (F 0 - 2 * v.ρhat * v.q.φ * t) := by ring
          _ ≤ Q₀ t - Qs := hmul
      have hlower_lim : Tendsto
          (fun t : ℝ ↦ Real.exp (-k * t) * F 0 - 2 * v.ρhat * v.q.φ * (t ^ 1 * Real.exp (-k * t)))
          atTop (nhds 0) := by
        have hte := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hte_k : Tendsto (fun t : ℝ ↦ t ^ 1 * Real.exp (-k * t)) atTop (nhds 0) := by
          have h1 : Tendsto (fun t : ℝ ↦ (k * t) ^ 1 * Real.exp (-(k * t))) atTop (nhds 0) :=
            hte.comp (tendsto_id.const_mul_atTop hk)
          have h2 : Tendsto (fun t : ℝ ↦ k⁻¹ * ((k * t) ^ 1 * Real.exp (-(k * t))))
              atTop (nhds 0) := by
            simpa using h1.const_mul k⁻¹
          refine h2.congr fun t ↦ ?_
          have hk' : k ≠ 0 := hk.ne'
          field_simp
        simpa using hupper_lim.sub (hte_k.const_mul (2 * v.ρhat * v.q.φ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim hQ_lower hQ_upper
    · have hka' : k - a ≠ 0 := sub_ne_zero.mpr hka
      let c := 2 * v.ρhat * v.q.φ / (k - a)
      let G : ℝ → ℝ := fun t ↦ F t + c * Real.exp ((k - a) * t)
      have hG_deriv : ∀ t, 0 ≤ t → HasDerivAt G
          (-2 * v.ρhat * Real.exp (k * t) * mhpII0 v.q t +
            2 * v.ρhat * v.q.φ * Real.exp ((k - a) * t)) t := fun t ht ↦ by
        have hexp : HasDerivAt (fun s ↦ Real.exp ((k - a) * s))
            (Real.exp ((k - a) * t) * (k - a)) t := by
          have hlin : HasDerivAt (fun s ↦ (k - a) * s) (k - a) t := by
            simpa using (hasDerivAt_id t).const_mul (k - a)
          exact (Real.hasDerivAt_exp ((k - a) * t)).comp t hlin
        convert (hF_deriv t ht).add (hexp.const_mul c) using 1
        dsimp only [c]
        field_simp
      have hG_mono : MonotoneOn G (Set.Ici (0 : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
          (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hG_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht0 : 0 ≤ t := by
              rw [interior_Ici] at ht
              exact ht.le
            rw [(hG_deriv t ht0).deriv]
            have hI_hi := (mhpI_I0_bounds hσφ ht0).2
            have hexp_split : Real.exp (k * t) * Real.exp (-a * t) = Real.exp ((k - a) * t) := by
              rw [← Real.exp_add]
              ring_nf
            have hbound : Real.exp (k * t) * mhpII0 v.q t ≤ v.q.φ * Real.exp ((k - a) * t) := by
              calc Real.exp (k * t) * mhpII0 v.q t
                  ≤ Real.exp (k * t) * (v.q.φ * Real.exp (-a * t)) :=
                    mul_le_mul_of_nonneg_left hI_hi (Real.exp_pos _).le
                _ = v.q.φ * (Real.exp (k * t) * Real.exp (-a * t)) := by ring
                _ = v.q.φ * Real.exp ((k - a) * t) := by rw [hexp_split]
            nlinarith [v.hρhat])
      have hQ_lower : ∀ᶠ t in atTop,
          Real.exp (-k * t) * (F 0 + c) - c * Real.exp (-a * t) ≤ Q₀ t - Qs := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hG0 := hG_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
        dsimp only [G] at hG0
        simp only [mul_zero, Real.exp_zero, mul_one] at hG0
        have hF_lo : F 0 + c - c * Real.exp ((k - a) * t) ≤ F t := by linarith
        have hmul := mul_le_mul_of_nonneg_left hF_lo (Real.exp_pos (-k * t)).le
        have hexp_cancel : Real.exp (-k * t) * F t = Q₀ t - Qs := by
          dsimp only [F]
          rw [← mul_assoc, ← Real.exp_add]
          have : -k * t + k * t = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
        have hexp_a : Real.exp (-k * t) * Real.exp ((k - a) * t) = Real.exp (-a * t) := by
          rw [← Real.exp_add]
          ring_nf
        rw [hexp_cancel] at hmul
        calc Real.exp (-k * t) * (F 0 + c) - c * Real.exp (-a * t)
            = Real.exp (-k * t) * (F 0 + c) - c * (Real.exp (-k * t) * Real.exp ((k - a) * t)) := by
              rw [hexp_a]
          _ = Real.exp (-k * t) * (F 0 + c - c * Real.exp ((k - a) * t)) := by ring
          _ ≤ Q₀ t - Qs := hmul
      have hlower_lim : Tendsto
          (fun t : ℝ ↦ Real.exp (-k * t) * (F 0 + c) - c * Real.exp (-a * t))
          atTop (nhds 0) := by
        have hk_lim : Tendsto (fun t : ℝ ↦ Real.exp (-k * t) * (F 0 + c)) atTop (nhds 0) := by
          have hneg : Tendsto (fun t : ℝ ↦ -k * t) atTop atBot :=
            tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk)
          simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const (F 0 + c)
        have ha_lim : Tendsto (fun t : ℝ ↦ c * Real.exp (-a * t)) atTop (nhds 0) := by
          have hneg : Tendsto (fun t : ℝ ↦ -a * t) atTop atBot :=
            tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
          simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul c
        simpa using hk_lim.sub ha_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim hQ_lower hQ_upper
  simpa [Qs] using hdiff_lim.add_const Qs

/-- Leading-order Region II hydrogen peroxide concentration $P_0(\tau) = 1$ in the very high
peroxide regime (line 861). -/
@[expose] def vhpIIP0 (_v : VeryHighHPParams) (_τ : ℝ) : ℝ := 1

/-- Leading-order Region II hypoiodous acid concentration $Q_0(\tau) = (1 + \beta)^{-1}$ in the
very high peroxide regime (line 861). -/
@[expose] noncomputable def vhpIIQ0 (v : VeryHighHPParams) (_τ : ℝ) : ℝ :=
  (1 + v.q.β)⁻¹

/-- Leading-order Region II vitamin C concentration
$C_0(\tau) = 1 - \sigma\phi - \frac{\beta\gamma\sigma^2}{(1 + \beta)^2}\tau$ in the very high
peroxide regime (line 863). -/
@[expose] noncomputable def vhpIIC0 (v : VeryHighHPParams) (τ : ℝ) : ℝ :=
  1 - v.q.σ * v.q.φ - (v.q.β * v.q.γ * v.q.σ ^ 2 / (1 + v.q.β) ^ 2) * τ

/-- Leading-order Region II rescaled molecular iodine concentration
$\tilde{I}_0(\tau) = \frac{\gamma\sigma(1 - Q_0(\tau))Q_0(\tau)}{C_0(\tau)}$ in the very high
peroxide regime (line 861). -/
@[expose] noncomputable def vhpIIItilde0 (v : VeryHighHPParams) (τ : ℝ) : ℝ :=
  v.q.γ * v.q.σ * (1 - vhpIIQ0 v τ) * vhpIIQ0 v τ / vhpIIC0 v τ

/-- Verification of the Region II leading-order vitamin C ODE and matching condition
$C_0(0) = 1 - \sigma\phi$ in the very high peroxide regime (lines 861–864). -/
theorem vhpII_solves_leading_ode (v : VeryHighHPParams) :
    (∀ τ, HasDerivAt (vhpIIC0 v)
      (-v.q.σ * (v.q.γ * v.q.σ * (1 - vhpIIQ0 v τ) * vhpIIQ0 v τ)) τ) ∧
    vhpIIC0 v 0 = 1 - v.q.σ * v.q.φ := by
  have h1β : 1 + v.q.β ≠ 0 := (by linarith [v.q.hβ] : 0 < 1 + v.q.β).ne'
  refine ⟨fun τ ↦ ?_, ?_⟩
  · have hlin : HasDerivAt (fun s ↦ (v.q.β * v.q.γ * v.q.σ ^ 2 / (1 + v.q.β) ^ 2) * s)
        (v.q.β * v.q.γ * v.q.σ ^ 2 / (1 + v.q.β) ^ 2) τ := by
      simpa using (hasDerivAt_id τ).const_mul (v.q.β * v.q.γ * v.q.σ ^ 2 / (1 + v.q.β) ^ 2)
    have hC := (hasDerivAt_const τ (1 - v.q.σ * v.q.φ)).sub hlin
    convert hC using 1
    · ext s; simp [vhpIIC0]
    · simp only [vhpIIQ0]; field_simp; ring
  · simp only [vhpIIC0, mul_zero, sub_zero]

/-- Dimensionless switchover time $\tau_{sw} = \frac{(1 - \sigma\phi)(1 + \beta)^2}
{\beta\gamma\sigma^2}$ in the very high peroxide regime (`sec:AppVHP`, line 867). -/
@[expose] noncomputable def vhpTausw (v : VeryHighHPParams) : ℝ :=
  (1 - v.q.σ * v.q.φ) * (1 + v.q.β) ^ 2 / (v.q.β * v.q.γ * v.q.σ ^ 2)

/-- Vanishing of the Region II leading-order vitamin C concentration uniquely at
$\tau = \tau_{sw}$ in the very high peroxide regime (line 867). -/
theorem vhpII_C0_eq_zero_iff (v : VeryHighHPParams) (τ : ℝ) :
    vhpIIC0 v τ = 0 ↔ τ = vhpTausw v := by
  have hβ : v.q.β ≠ 0 := v.q.hβ.ne'
  have hγ : v.q.γ ≠ 0 := v.q.hγ.ne'
  have hσ : v.q.σ ≠ 0 := v.q.hσ.ne'
  have h1β : 1 + v.q.β ≠ 0 := (by linarith [v.q.hβ] : 0 < 1 + v.q.β).ne'
  have hβγσ : v.q.β * v.q.γ * v.q.σ ^ 2 ≠ 0 :=
    (mul_pos (mul_pos v.q.hβ v.q.hγ) (sq_pos_of_pos v.q.hσ)).ne'
  rw [vhpIIC0, vhpTausw]
  constructor
  · intro h0
    have hmul : (v.q.β * v.q.γ * v.q.σ ^ 2 / (1 + v.q.β) ^ 2) * τ = 1 - v.q.σ * v.q.φ := by
      linarith
    have hmul' : v.q.β * v.q.γ * v.q.σ ^ 2 * τ = (1 - v.q.σ * v.q.φ) * (1 + v.q.β) ^ 2 := by
      calc v.q.β * v.q.γ * v.q.σ ^ 2 * τ
          = ((v.q.β * v.q.γ * v.q.σ ^ 2 / (1 + v.q.β) ^ 2) * τ) * (1 + v.q.β) ^ 2 := by
            field_simp
        _ = (1 - v.q.σ * v.q.φ) * (1 + v.q.β) ^ 2 := by rw [hmul]
    rw [eq_div_iff hβγσ, mul_comm]
    exact hmul'
  · rintro rfl
    field_simp
    ring

/-- Dimensional switchover time $t_{sw} = \frac{c_0 - \phi n_0}
{k_3 (k_4 / k_2) (1 + k_4 / k_2)^{-2} n_0^2}$ in the very high hydrogen peroxide regime
obtained from $t = (\epsilon k_1 c_0)^{-1} \tau_{sw}$ (`sec:AppVHP`, lines 857–871). -/
@[expose] noncomputable def vhpDimensionalTsw (p : DimensionalParams) : ℝ :=
  (p.c₀ - (p.ι₀ / totalIodine p) * totalIodine p) /
    (p.k₃ * (p.k₄ / p.k₂) * (1 + p.k₄ / p.k₂)⁻¹ ^ 2 * totalIodine p ^ 2)

/-- Literal dimensional expression printed in line 871 of `Author_tex.tex` (which carries an
extra factor of $k_1^{-1}$ in the denominator). -/
@[expose] noncomputable def vhpDimensionalTswPaperFormula (p : DimensionalParams) : ℝ :=
  (p.c₀ - (p.ι₀ / totalIodine p) * totalIodine p) /
    ((p.k₃ / p.k₁) * (p.k₄ / p.k₂) * (1 + p.k₄ / p.k₂)⁻¹ ^ 2 * totalIodine p ^ 2)

/-- Exact dimensional correspondence between `vhpTausw` (line 867) and `vhpDimensionalTsw`
under $t = (\epsilon k_1 c_0)^{-1}\tau$ and $q = \mathrm{nondimOfDimensional}(p)$,
confirming that the switchover time is independent of $p_0$ in the very high peroxide regime. -/
theorem vhpDimensionalTsw_eq (p : DimensionalParams) (v : VeryHighHPParams)
    (hq : v.q = nondimOfDimensional p) :
    vhpDimensionalTsw p = vhpTausw v / (v.q.ε * p.k₁ * p.c₀) := by
  have hk₁ : p.k₁ ≠ 0 := p.hk₁.ne'
  have hk₂ : p.k₂ ≠ 0 := p.hk₂.ne'
  have hk₃ : p.k₃ ≠ 0 := p.hk₃.ne'
  have hk₄ : p.k₄ ≠ 0 := p.hk₄.ne'
  have hc₀ : p.c₀ ≠ 0 := p.hc₀.ne'
  have hn₀ : totalIodine p ≠ 0 := (totalIodine_pos p).ne'
  have hε : v.q.ε ≠ 0 := v.q.hε.ne'
  have h1β : 1 + p.k₄ / p.k₂ ≠ 0 := (by linarith [div_pos p.hk₄ p.hk₂] : 0 < 1 + p.k₄ / p.k₂).ne'
  have hσ : v.q.σ = totalIodine p / p.c₀ := by rw [hq, nondimOfDimensional_σ]
  have hβ : v.q.β = p.k₄ / p.k₂ := by rw [hq, nondimOfDimensional_β]
  have hφ : v.q.φ = p.ι₀ / totalIodine p := by rw [hq, nondimOfDimensional_φ]
  have hεγ : v.q.ε * v.q.γ = p.k₃ / p.k₁ := by rw [hq, nondimOfDimensional_ε_mul_γ]
  have hγ : v.q.γ = p.k₃ / (v.q.ε * p.k₁) := by
    calc v.q.γ = (v.q.ε * v.q.γ) / v.q.ε := by field_simp
      _ = (p.k₃ / p.k₁) / v.q.ε := by rw [hεγ]
      _ = p.k₃ / (v.q.ε * p.k₁) := by ring
  rw [vhpDimensionalTsw, vhpTausw, hσ, hβ, hφ, hγ]
  field_simp

/-- Relationship between the literal line-871 expression `vhpDimensionalTswPaperFormula` and the
exact dimensional switchover time `vhpDimensionalTsw`: they differ by a factor of $k_1$. -/
theorem vhpDimensionalTswPaperFormula_eq (p : DimensionalParams) :
    vhpDimensionalTswPaperFormula p = p.k₁ * vhpDimensionalTsw p := by
  have hk₁ : p.k₁ ≠ 0 := p.hk₁.ne'
  have hk₂ : p.k₂ ≠ 0 := p.hk₂.ne'
  have hk₃ : p.k₃ ≠ 0 := p.hk₃.ne'
  have hk₄ : p.k₄ ≠ 0 := p.hk₄.ne'
  have hn₀ : totalIodine p ≠ 0 := (totalIodine_pos p).ne'
  have h1β : 1 + p.k₄ / p.k₂ ≠ 0 := (by linarith [div_pos p.hk₄ p.hk₂] : 0 < 1 + p.k₄ / p.k₂).ne'
  rw [vhpDimensionalTswPaperFormula, vhpDimensionalTsw]
  field_simp

/-- Concrete counterexample under all standing regime hypotheses ($k_2, k_4 \ll k_3 \ll k_1$,
$\iota_0 < c_0$, and $\rho = \epsilon^{-2}\hat{\rho}$ with $\hat{\rho} = 1$) showing that the
literal formula printed in `Author_tex.tex` line 871 (`vhpDimensionalTswPaperFormula`) does not
equal $(\epsilon k_1 c_0)^{-1}\tau_{sw}$ whenever $k_1 \ne 1$. -/
theorem vhpDimensionalTsw_counterexample :
    ∃ (p : DimensionalParams) (v : VeryHighHPParams),
      v.q = nondimOfDimensional p ∧
      p.k₂ < p.k₃ ∧ p.k₄ < p.k₃ ∧ p.k₃ < p.k₁ ∧
      p.ι₀ < p.c₀ ∧
      vhpDimensionalTswPaperFormula p ≠ vhpTausw v / (v.q.ε * p.k₁ * p.c₀) := by
  let p : DimensionalParams :=
    { k₁ := 100
      k₂ := 1 / 10000
      k₃ := 1
      k₄ := 1 / 10000
      d₀ := 4 / 5
      p₀ := 1000000
      c₀ := 1
      ι₀ := 1 / 10
      hk₁ := by norm_num
      hk₂ := by norm_num
      hk₃ := by norm_num
      hk₄ := by norm_num
      hd₀ := by norm_num
      hp₀ := by norm_num
      hc₀ := by norm_num
      hι₀ := by norm_num }
  let v : VeryHighHPParams :=
    { q := nondimOfDimensional p
      ρhat := 1
      hρhat := by norm_num
      hρ_eq := by
        rw [nondimOfDimensional_ρ, nondimOfDimensional_ε_sq]
        dsimp [p]
        norm_num }
  refine ⟨p, v, rfl, by dsimp [p]; norm_num, by dsimp [p]; norm_num,
    by dsimp [p]; norm_num, by dsimp [p]; norm_num, ?_⟩
  rw [vhpDimensionalTswPaperFormula_eq, ← vhpDimensionalTsw_eq p v rfl]
  rw [vhpDimensionalTsw, totalIodine_def]
  dsimp [p]
  norm_num

end Papers.arxiv_2408_04108
