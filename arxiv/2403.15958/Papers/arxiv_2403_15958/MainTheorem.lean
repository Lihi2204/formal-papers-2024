module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Emmanuel Witrant, "Convection-Enabled Boundary Control of a 2D Channel Flow",
   arXiv:2403.15958 (v2), https://arxiv.org/abs/2403.15958. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15958.CardanoFormula
public import Papers.arxiv_2403_15958.EnergyEstimates

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Main Stabilization Theorem, Equilibrium Consistency, and Proved Energy Differentiation

This module completes the proof of Theorem 1 (`\label{thm1}`, Sections II.B and III.B–III.C) of
Mohamed Camil Belhadjoudja, Miroslav Krstic, and Emmanuel Witrant, *"Convection-Enabled Boundary
Control of a 2D Channel Flow"* (`arXiv:2403.15958v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_15958.gammaState2D`, `betaState2D`, `qState2D`, `cardanoPsiState2D`,
  `feedbackPsiState2D`, `feedbackPsiPrintedState2D`:
  state-level Cardano-Lyapunov boundary feedback functionals (`\eqref{pPsi}`–`\eqref{g_thm}`).
- `Papers.arxiv_2403_15958.energyRateRHS2D_eq`, `energyRateRHS2D_le`,
  `energyRateRHS2D_le_neg_alpha_mul_energy`:
  combined energy-rate identity and inequality (`\eqref{foo}`, `\eqref{edot_ineq2}`) and closed-loop
  decay bound `\dot{E} \le -\alpha E`.
- `Papers.arxiv_2403_15958.partialX_p_eq_zero_and_partialY_p_eq_zero_of_uv_eq_zero`,
  `partialX_p_eq_zero_and_partialY_p_eq_zero_of_uv_eq_zero_nhds`,
  `eq_const_on_channel_of_partialX_partialY_eq_zero`, `pressureBoundaryIntegral2D_of_const_x`,
  `pressureBoundaryIntegral2D_eq_zero_of_const_x`, `betaState2D_eq_zero_of_const_x`,
  `cardanoPsiState2D_zero`, `feedbackPsiState2D_zero`, `feedbackPsiPrintedState2D_zero`,
  `equilibrium_consistency_of_error_navierStokes`:
  Section III.C equilibrium consistency (`\eqref{beta_zero}`, lines 453–462).
- `Papers.arxiv_2403_15958.isErrorSpatialState_of_isStrongChannelSolution`,
  `isErrorNavierStokesAt_of_isStrongChannelSolution`,
  `continuousOn_energyE_of_isStrongChannelSolution`,
  `hasDerivAt_energyE_of_isStrongChannelSolution`,
  `hasDerivAt_energyE_eq_energyRateRHS2D`:
  strong-solution regularity bridge, continuity of $E(t)$ on $[0, \infty)$, and proved Leibniz
  differentiation under the 2D integral sign.
- `Papers.arxiv_2403_15958.thm1_exponential_stabilization`,
  `Papers.arxiv_2403_15958.thm1_energy_decay_bound`:
  global exponential $L^2$ stabilization of the 2D Poiseuille channel flow (Theorem 1).
-/

public section

namespace Papers.arxiv_2403_15958

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

/-! ### State-Level Cardano-Lyapunov Feedback Functionals (`\eqref{pPsi}`–`\eqref{g_thm}`) -/

/-- State-level nonnegative energy-shear quantity
$\Gamma(u, v) = \alpha E(u, v) + \left|\int_0^{L_x}\int_0^{L_y} u \bar{U}' v\,dy\,dx\right|$
(`\eqref{g_thm}`). -/
noncomputable def gammaState2D (Lx Ly R a α : ℝ) (u v : ℝ → ℝ → ℝ) : ℝ :=
  gammaVal α (energyE2D Lx Ly u v) (shearIntegral2D Lx Ly R a u v)

/-- State-level normalized pressure-boundary coefficient
$\beta(p) = \frac{\int_0^{L_x} F(x)[p(x, 0) + p(x, L_y)]\,dx}{\sqrt[3]{\int_0^{L_x} F(x)^3\,dx}}$
(`\eqref{beta_thm}`). -/
noncomputable def betaState2D (Lx Ly : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ) : ℝ :=
  betaVal (pressureBoundaryIntegral2D Lx Ly F p) (cubicMeanProfile Lx F)

/-- State-level cubic constant term
$q(u, v, p) = \Gamma(u, v) + \frac{2\sqrt{3}}{9}|\beta(p)|^{3/2}$ (`\eqref{q_thm}`). -/
noncomputable def qState2D (Lx Ly R a α : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) : ℝ :=
  qVal (gammaState2D Lx Ly R a α u v) (betaState2D Lx Ly F p)

/-- State-level auxiliary Cardano root $\Psi(u, v, p)$ (`\eqref{cardano_thm}`). -/
noncomputable def cardanoPsiState2D (Lx Ly R a α : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) : ℝ :=
  cardanoPsiVal α (energyE2D Lx Ly u v) (shearIntegral2D Lx Ly R a u v)
    (pressureBoundaryIntegral2D Lx Ly F p) (cubicMeanProfile Lx F)

/-- Sign-consistent state-level boundary feedback law
$\psi(u, v, p) = \Psi(u, v, p) / \sqrt[3]{\int_0^{L_x} F(x)^3\,dx}$. -/
noncomputable def feedbackPsiState2D (Lx Ly R a α : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) : ℝ :=
  feedbackPsiVal (cardanoPsiState2D Lx Ly R a α F u v p) (cubicMeanProfile Lx F)

/-- Printed state-level boundary feedback law `\eqref{pPsi}`
$\psi_{\mathrm{printed}}(u, v, p) = -\Psi(u, v, p) / \sqrt[3]{\int_0^{L_x} F(x)^3\,dx}$. -/
noncomputable def feedbackPsiPrintedState2D
    (Lx Ly R a α : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) : ℝ :=
  feedbackPsiPrintedVal (cardanoPsiState2D Lx Ly R a α F u v p) (cubicMeanProfile Lx F)

theorem gammaState2D_eq_gammaVal (Lx Ly R a α : ℝ) (u v : ℝ → ℝ → ℝ) :
    gammaState2D Lx Ly R a α u v =
      gammaVal α (energyE2D Lx Ly u v) (shearIntegral2D Lx Ly R a u v) := by
  rfl

theorem betaState2D_eq_betaVal (Lx Ly : ℝ) (F : ℝ → ℝ) (p : ℝ → ℝ → ℝ) :
    betaState2D Lx Ly F p =
      betaVal (pressureBoundaryIntegral2D Lx Ly F p) (cubicMeanProfile Lx F) := by
  rfl

theorem qState2D_eq_qVal (Lx Ly R a α : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) :
    qState2D Lx Ly R a α F u v p =
      qVal (gammaState2D Lx Ly R a α u v) (betaState2D Lx Ly F p) := by
  rfl

theorem cardanoPsiState2D_eq_cardanoPsiVal
    (Lx Ly R a α : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) :
    cardanoPsiState2D Lx Ly R a α F u v p =
      cardanoPsiVal α (energyE2D Lx Ly u v) (shearIntegral2D Lx Ly R a u v)
        (pressureBoundaryIntegral2D Lx Ly F p) (cubicMeanProfile Lx F) := by
  rfl

theorem feedbackPsiState2D_eq_feedbackPsiVal
    (Lx Ly R a α : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) :
    feedbackPsiState2D Lx Ly R a α F u v p =
      feedbackPsiVal (cardanoPsiState2D Lx Ly R a α F u v p) (cubicMeanProfile Lx F) := by
  rfl

theorem feedbackPsiPrintedState2D_eq_feedbackPsiPrintedVal
    (Lx Ly R a α : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) :
    feedbackPsiPrintedState2D Lx Ly R a α F u v p =
      feedbackPsiPrintedVal (cardanoPsiState2D Lx Ly R a α F u v p) (cubicMeanProfile Lx F) := by
  rfl

/-! ### Combined Energy Derivative Identity and Inequality (`\eqref{foo}`, `\eqref{edot_ineq2}`) -/

private lemma doubleIntegral_add_uncurry {Lx Ly : ℝ} {f g : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, (f x y + g x y)) =
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f x y) +
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, g x y) := by
  have h : EqOn (fun x ↦ ∫ y in (0 : ℝ)..Ly, (f x y + g x y))
      (fun x ↦ (∫ y in (0 : ℝ)..Ly, f x y) + (∫ y in (0 : ℝ)..Ly, g x y)) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    exact intervalIntegral.integral_add
      (intervalIntegrable_y_of_uncurry hLy hf hx)
      (intervalIntegrable_y_of_uncurry hLy hg hx)
  rw [intervalIntegral.integral_congr h]
  exact intervalIntegral.integral_add
    (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hf)
    (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hg)

private lemma doubleIntegral_sub_uncurry {Lx Ly : ℝ} {f g : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, (f x y - g x y)) =
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f x y) -
        (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, g x y) := by
  have h : EqOn (fun x ↦ ∫ y in (0 : ℝ)..Ly, (f x y - g x y))
      (fun x ↦ (∫ y in (0 : ℝ)..Ly, f x y) - (∫ y in (0 : ℝ)..Ly, g x y)) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    exact intervalIntegral.integral_sub
      (intervalIntegrable_y_of_uncurry hLy hf hx)
      (intervalIntegrable_y_of_uncurry hLy hg hx)
  rw [intervalIntegral.integral_congr h]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hf)
    (intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy hg)

private lemma doubleIntegral_const_mul (Lx Ly c : ℝ) (f : ℝ → ℝ → ℝ) :
    (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, c * f x y) =
      c * ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f x y := by
  simp_rw [intervalIntegral.integral_const_mul]

/-- Exact combined spatial energy-rate identity obtained by substituting the diffusion, pressure,
and convection integration-by-parts identities of Section III.B into `\eqref{foo}`. -/
theorem energyRateRHS2D_eq {Lx Ly R a : ℝ} {F : ℝ → ℝ} {psiVal : ℝ} {u v p : ℝ → ℝ → ℝ}
    (h : IsErrorSpatialState Lx Ly F psiVal u v p) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    energyRateRHS2D Lx Ly R a u v p =
      (1 / R) * (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, u x y * laplacian2D u x y) +
        (1 / R) * (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, v x y * laplacian2D v x y) -
        shearIntegral2D Lx Ly R a u v +
        pressureBoundaryIntegral2D Lx Ly F p * psiVal +
        cubicMeanProfile Lx F * psiVal ^ 3 := by
  have hLx0 : 0 ≤ Lx := hLx.le
  have hLy0 : 0 ≤ Ly := hLy.le
  have hc_uLap : ContinuousOn (Function.uncurry fun x y ↦ (1 / R) * (u x y * laplacian2D u x y))
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
    have hlap : ContinuousOn (Function.uncurry (laplacian2D u)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
      have hEq : Function.uncurry (laplacian2D u) =
          fun q : ℝ × ℝ ↦ partialXX2D u q.1 q.2 + partialYY2D u q.1 q.2 := by
        ext ⟨x, y⟩; exact laplacian2D_def u x y
      rw [hEq]
      exact h.contOn_uxx.add h.contOn_uyy
    exact continuousOn_const.mul (h.contOn_u.mul hlap)
  have hc_vLap : ContinuousOn (Function.uncurry fun x y ↦ (1 / R) * (v x y * laplacian2D v x y))
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
    have hlap : ContinuousOn (Function.uncurry (laplacian2D v)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
      have hEq : Function.uncurry (laplacian2D v) =
          fun q : ℝ × ℝ ↦ partialXX2D v q.1 q.2 + partialYY2D v q.1 q.2 := by
        ext ⟨x, y⟩; exact laplacian2D_def v x y
      rw [hEq]
      exact h.contOn_vxx.add h.contOn_vyy
    exact continuousOn_const.mul (h.contOn_v.mul hlap)
  have hc_uConv : ContinuousOn (Function.uncurry fun x y ↦ u x y * convectionX2D u v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
    have hcx : ContinuousOn (Function.uncurry (convectionX2D u v))
        (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
      have hEq : Function.uncurry (convectionX2D u v) =
          fun q : ℝ × ℝ ↦ u q.1 q.2 * partialX2D u q.1 q.2 + v q.1 q.2 * partialY2D u q.1 q.2 := by
        ext ⟨x, y⟩; exact convectionX2D_def u v x y
      rw [hEq]
      exact (h.contOn_u.mul h.contOn_ux).add (h.contOn_v.mul h.contOn_uy)
    exact h.contOn_u.mul hcx
  have hc_vConv : ContinuousOn (Function.uncurry fun x y ↦ v x y * convectionY2D u v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
    have hcy : ContinuousOn (Function.uncurry (convectionY2D u v))
        (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
      have hEq : Function.uncurry (convectionY2D u v) =
          fun q : ℝ × ℝ ↦ u q.1 q.2 * partialX2D v q.1 q.2 + v q.1 q.2 * partialY2D v q.1 q.2 := by
        ext ⟨x, y⟩; exact convectionY2D_def u v x y
      rw [hEq]
      exact (h.contOn_u.mul h.contOn_vx).add (h.contOn_v.mul h.contOn_vy)
    exact h.contOn_v.mul hcy
  have hc_Ubar : ContinuousOn (fun q : ℝ × ℝ ↦ poiseuilleU R a Ly q.2)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    ((continuous_poiseuilleU R a Ly).comp continuous_snd).continuousOn
  have hc_Ubar' : ContinuousOn (fun q : ℝ × ℝ ↦ poiseuilleUDeriv R a Ly q.2)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    ((continuous_poiseuilleUDeriv R a Ly).comp continuous_snd).continuousOn
  have hc_uUux : ContinuousOn
      (Function.uncurry fun x y ↦ u x y * poiseuilleU R a Ly y * partialX2D u x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_u.mul hc_Ubar).mul h.contOn_ux
  have hc_vUvx : ContinuousOn
      (Function.uncurry fun x y ↦ v x y * poiseuilleU R a Ly y * partialX2D v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_v.mul hc_Ubar).mul h.contOn_vx
  have hc_shear : ContinuousOn
      (Function.uncurry fun x y ↦ u x y * poiseuilleUDeriv R a Ly y * v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := (h.contOn_u.mul hc_Ubar').mul h.contOn_v
  have hc_press : ContinuousOn
      (Function.uncurry fun x y ↦ u x y * partialX2D p x y + v x y * partialY2D p x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    (h.contOn_u.mul h.contOn_px).add (h.contOn_v.mul h.contOn_py)
  have hpt : ∀ x y,
      energyRateIntegrand2D R a Ly u v p x y =
        ((1 / R) * (u x y * laplacian2D u x y) + (1 / R) * (v x y * laplacian2D v x y)) -
          u x y * convectionX2D u v x y -
          v x y * convectionY2D u v x y -
          u x y * poiseuilleU R a Ly y * partialX2D u x y -
          v x y * poiseuilleU R a Ly y * partialX2D v x y -
          u x y * poiseuilleUDeriv R a Ly y * v x y -
          (u x y * partialX2D p x y + v x y * partialY2D p x y) := by
    intro x y
    rw [energyRateIntegrand2D_def]
    ring
  rw [energyRateRHS2D_def]
  simp_rw [hpt]
  have hc1 : ContinuousOn (Function.uncurry fun x y ↦
      (1 / R) * (u x y * laplacian2D u x y) + (1 / R) * (v x y * laplacian2D v x y))
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hc_uLap.add hc_vLap
  have hc2 : ContinuousOn (Function.uncurry fun x y ↦
      ((1 / R) * (u x y * laplacian2D u x y) + (1 / R) * (v x y * laplacian2D v x y)) -
        u x y * convectionX2D u v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hc1.sub hc_uConv
  have hc3 : ContinuousOn (Function.uncurry fun x y ↦
      ((1 / R) * (u x y * laplacian2D u x y) + (1 / R) * (v x y * laplacian2D v x y)) -
        u x y * convectionX2D u v x y - v x y * convectionY2D u v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hc2.sub hc_vConv
  have hc4 : ContinuousOn (Function.uncurry fun x y ↦
      ((1 / R) * (u x y * laplacian2D u x y) + (1 / R) * (v x y * laplacian2D v x y)) -
        u x y * convectionX2D u v x y - v x y * convectionY2D u v x y -
        u x y * poiseuilleU R a Ly y * partialX2D u x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hc3.sub hc_uUux
  have hc5 : ContinuousOn (Function.uncurry fun x y ↦
      ((1 / R) * (u x y * laplacian2D u x y) + (1 / R) * (v x y * laplacian2D v x y)) -
        u x y * convectionX2D u v x y - v x y * convectionY2D u v x y -
        u x y * poiseuilleU R a Ly y * partialX2D u x y -
        v x y * poiseuilleU R a Ly y * partialX2D v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hc4.sub hc_vUvx
  have hc6 : ContinuousOn (Function.uncurry fun x y ↦
      ((1 / R) * (u x y * laplacian2D u x y) + (1 / R) * (v x y * laplacian2D v x y)) -
        u x y * convectionX2D u v x y - v x y * convectionY2D u v x y -
        u x y * poiseuilleU R a Ly y * partialX2D u x y -
        v x y * poiseuilleU R a Ly y * partialX2D v x y -
        u x y * poiseuilleUDeriv R a Ly y * v x y)
      (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := hc5.sub hc_shear
  rw [doubleIntegral_sub_uncurry hLx0 hLy0 hc6 hc_press,
    doubleIntegral_sub_uncurry hLx0 hLy0 hc5 hc_shear,
    doubleIntegral_sub_uncurry hLx0 hLy0 hc4 hc_vUvx,
    doubleIntegral_sub_uncurry hLx0 hLy0 hc3 hc_uUux,
    doubleIntegral_sub_uncurry hLx0 hLy0 hc2 hc_vConv,
    doubleIntegral_sub_uncurry hLx0 hLy0 hc1 hc_uConv,
    doubleIntegral_add_uncurry hLx0 hLy0 hc_uLap hc_vLap,
    doubleIntegral_const_mul, doubleIntegral_const_mul,
    integral_u_convectionX_eq_zero h hLx0 hLy0,
    integral_v_convectionY h hLx0 hLy0,
    integral_u_poiseuilleU_partialX_u_eq_zero h hLx0 hLy0 R a,
    integral_v_poiseuilleU_partialX_v_eq_zero h hLx0 hLy0 R a,
    integral_pressure_contribution h hLx0 hLy0,
    shearIntegral2D_def, pressureBoundaryIntegral2D_def, cubicMeanProfile_def]
  have hpcomm :
      (∫ x in (0 : ℝ)..Lx, F x * (p x Ly + p x 0)) =
        ∫ x in (0 : ℝ)..Lx, F x * (p x 0 + p x Ly) := by
    congr 1; ext x; ring
  rw [hpcomm]
  ring

/-- Dropping the non-positive viscous diffusion contribution in `energyRateRHS2D_eq` yields the
exact sign-consistent counterpart of `\eqref{edot_ineq2}`. -/
theorem energyRateRHS2D_le {Lx Ly R a : ℝ} {F : ℝ → ℝ} {psiVal : ℝ} {u v p : ℝ → ℝ → ℝ}
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hR : 0 < R) :
    energyRateRHS2D Lx Ly R a u v p ≤
      -shearIntegral2D Lx Ly R a u v +
        pressureBoundaryIntegral2D Lx Ly F p * psiVal +
        cubicMeanProfile Lx F * psiVal ^ 3 := by
  rw [energyRateRHS2D_eq h hLx hLy]
  have hdiff := diffusion_contribution_nonpos h hLx hLy hR
  linarith

/-- Closed-loop spatial energy-rate decay bound under the sign-consistent Cardano-Lyapunov
feedback law `psiVal = feedbackPsiState2D Lx Ly R a α F u v p`. -/
theorem energyRateRHS2D_le_neg_alpha_mul_energy
    {Lx Ly R a α : ℝ} {F : ℝ → ℝ} {psiVal : ℝ} {u v p : ℝ → ℝ → ℝ}
    (h : IsErrorSpatialState Lx Ly F psiVal u v p)
    (hF : IsAdmissibleSpatialProfile Lx F)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hR : 0 < R) (hα : 0 ≤ α)
    (hpsi : psiVal = feedbackPsiState2D Lx Ly R a α F u v p) :
    energyRateRHS2D Lx Ly R a u v p ≤ -α * energyE2D Lx Ly u v := by
  have hle := energyRateRHS2D_le (a := a) h hLx hLy hR
  rw [hpsi, feedbackPsiState2D_eq_feedbackPsiVal, cardanoPsiState2D_eq_cardanoPsiVal] at hle
  have hE : 0 ≤ energyE2D Lx Ly u v := energyE2D_nonneg hLx.le hLy.le u v
  have hF3 : cubicMeanProfile Lx F ≠ 0 := by
    rw [cubicMeanProfile_def]
    exact hF.cubic_mean_ne_zero
  exact hle.trans (energy_rate_bound_feedbackPsiVal hα hE hF3)

/-! ### Section III.C Equilibrium Consistency (`\eqref{beta_zero}`, Lines 453–462) -/

/-- Local open-neighborhood version of Section III.C line 453: if $(u, v, p)$ solves the error
Navier-Stokes equations at $(x, y, t)$ and $(u, v)$ vanishes on an open neighborhood $W$ of
$(x, y, t)$, then $p_x(x, y, t) = 0$ and $p_y(x, y, t) = 0$. -/
theorem partialX_p_eq_zero_and_partialY_p_eq_zero_of_uv_eq_zero_nhds
    {R a Ly x y t : ℝ} {u v p : ℝ → ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ × ℝ)}
    (hW : IsOpen W) (hmem : (x, y, t) ∈ W)
    (huv : ∀ q ∈ W, u q.1 q.2.1 q.2.2 = 0 ∧ v q.1 q.2.1 q.2.2 = 0)
    (hns : IsErrorNavierStokesAt R a Ly u v p x y t) :
    partialX p x y t = 0 ∧ partialY p x y t = 0 := by
  have h_ut : partialT u x y t = 0 := by
    rw [partialT_def]
    have hcont : Continuous fun t' : ℝ ↦ (x, y, t') :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hEv : (fun t' ↦ u x y t') =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with t' ht'
      exact (huv (x, y, t') ht').1
    rw [hEv.deriv_eq, deriv_const]
  have h_vt : partialT v x y t = 0 := by
    rw [partialT_def]
    have hcont : Continuous fun t' : ℝ ↦ (x, y, t') :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hEv : (fun t' ↦ v x y t') =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with t' ht'
      exact (huv (x, y, t') ht').2
    rw [hEv.deriv_eq, deriv_const]
  have hcont_x : Continuous fun x' : ℝ ↦ (x', y, t) :=
    continuous_id.prodMk (continuous_const.prodMk continuous_const)
  have hcont_y : Continuous fun y' : ℝ ↦ (x, y', t) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hOpen_x : IsOpen ((fun x' : ℝ ↦ (x', y, t)) ⁻¹' W) := hW.preimage hcont_x
  have hOpen_y : IsOpen ((fun y' : ℝ ↦ (x, y', t)) ⁻¹' W) := hW.preimage hcont_y
  have h_ux_ev : ∀ᶠ x' in 𝓝 x, partialX2D (sliceAt u t) x' y = 0 := by
    filter_upwards [hOpen_x.mem_nhds hmem] with x' hx'
    rw [partialX2D_def]
    have hEv : (fun x'' ↦ sliceAt u t x'' y) =ᶠ[𝓝 x'] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hOpen_x.mem_nhds hx'] with x'' hx''
      rw [sliceAt_def]
      exact (huv (x'', y, t) hx'').1
    rw [hEv.deriv_eq, deriv_const]
  have h_uy_ev : ∀ᶠ y' in 𝓝 y, partialY2D (sliceAt u t) x y' = 0 := by
    filter_upwards [hOpen_y.mem_nhds hmem] with y' hy'
    rw [partialY2D_def]
    have hEv : (fun y'' ↦ sliceAt u t x y'') =ᶠ[𝓝 y'] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hOpen_y.mem_nhds hy'] with y'' hy''
      rw [sliceAt_def]
      exact (huv (x, y'', t) hy'').1
    rw [hEv.deriv_eq, deriv_const]
  have h_vx_ev : ∀ᶠ x' in 𝓝 x, partialX2D (sliceAt v t) x' y = 0 := by
    filter_upwards [hOpen_x.mem_nhds hmem] with x' hx'
    rw [partialX2D_def]
    have hEv : (fun x'' ↦ sliceAt v t x'' y) =ᶠ[𝓝 x'] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hOpen_x.mem_nhds hx'] with x'' hx''
      rw [sliceAt_def]
      exact (huv (x'', y, t) hx'').2
    rw [hEv.deriv_eq, deriv_const]
  have h_vy_ev : ∀ᶠ y' in 𝓝 y, partialY2D (sliceAt v t) x y' = 0 := by
    filter_upwards [hOpen_y.mem_nhds hmem] with y' hy'
    rw [partialY2D_def]
    have hEv : (fun y'' ↦ sliceAt v t x y'') =ᶠ[𝓝 y'] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hOpen_y.mem_nhds hy'] with y'' hy''
      rw [sliceAt_def]
      exact (huv (x, y'', t) hy'').2
    rw [hEv.deriv_eq, deriv_const]
  have h_ux : partialX u x y t = 0 := by rw [partialX_def]; exact h_ux_ev.self_of_nhds
  have h_vx : partialX v x y t = 0 := by rw [partialX_def]; exact h_vx_ev.self_of_nhds
  have h_lapu : laplacian u x y t = 0 := by
    rw [laplacian_def, laplacian2D_def, partialXX2D_def, partialYY2D_def,
      Filter.EventuallyEq.deriv_eq h_ux_ev, Filter.EventuallyEq.deriv_eq h_uy_ev,
      deriv_const, deriv_const, add_zero]
  have h_lapv : laplacian v x y t = 0 := by
    rw [laplacian_def, laplacian2D_def, partialXX2D_def, partialYY2D_def,
      Filter.EventuallyEq.deriv_eq h_vx_ev, Filter.EventuallyEq.deriv_eq h_vy_ev,
      deriv_const, deriv_const, add_zero]
  have h_convx : convectionX u v x y t = 0 := by
    rw [convectionX_def, convectionX2D_def, sliceAt_def, sliceAt_def,
      (huv (x, y, t) hmem).1, (huv (x, y, t) hmem).2]
    ring
  have h_convy : convectionY u v x y t = 0 := by
    rw [convectionY_def, convectionY2D_def, sliceAt_def, sliceAt_def,
      (huv (x, y, t) hmem).1, (huv (x, y, t) hmem).2]
    ring
  have hv0 : v x y t = 0 := (huv (x, y, t) hmem).2
  constructor
  · have hm := hns.mom_x
    rw [h_ut, h_lapu, h_convx, h_ux, hv0] at hm
    linarith
  · have hm := hns.mom_y
    rw [h_vt, h_lapv, h_convy, h_vx] at hm
    linarith

/-- Global version of Section III.C line 453: if $(0, 0, p)$ solves the error Navier-Stokes
equations at $(x, y, t)$, then $p_x(x, y, t) = 0$ and $p_y(x, y, t) = 0$. -/
theorem partialX_p_eq_zero_and_partialY_p_eq_zero_of_uv_eq_zero
    {R a Ly x y t : ℝ} {p : ℝ → ℝ → ℝ → ℝ}
    (hns : IsErrorNavierStokesAt R a Ly (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) p x y t) :
    partialX p x y t = 0 ∧ partialY p x y t = 0 :=
  partialX_p_eq_zero_and_partialY_p_eq_zero_of_uv_eq_zero_nhds
    isOpen_univ (Set.mem_univ _) (fun _ _ ↦ ⟨rfl, rfl⟩) hns

/-- A $C^1$ scalar field $p(x, y)$ on an open neighborhood of $[0, L_x] \times [0, L_y]$ with
vanishing partial derivatives $p_x = 0$ and $p_y = 0$ on $[0, L_x] \times [0, L_y]$ is constant on
$[0, L_x] \times [0, L_y]$. -/
theorem eq_const_on_channel_of_partialX_partialY_eq_zero
    {Lx Ly : ℝ} {p : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hU : IsOpen U) (hsub : Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly ⊆ U)
    (hp : ContDiffOn ℝ 1 (Function.uncurry p) U)
    (hgrad : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, partialX2D p x y = 0 ∧ partialY2D p x y = 0) :
    ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, p x y = p 0 0 := by
  intro x hx y hy
  have h1 : p x 0 = p 0 0 := by
    have hlip : LipschitzOnWith 0 (fun x' ↦ p x' 0) (Set.Icc 0 Lx) :=
      (convex_Icc 0 Lx).lipschitzOnWith_of_nnNorm_deriv_le
        (fun s hs ↦ differentiableAt_x_of_contDiffOn hU hp (hsub ⟨hs, ⟨le_rfl, hLy⟩⟩))
        (fun s hs ↦ by
          have h0 : deriv (fun x' ↦ p x' 0) s = 0 := by
            rw [← partialX2D_def]
            exact (hgrad s hs 0 ⟨le_rfl, hLy⟩).1
          simp [h0])
    have hdist := hlip.dist_le_mul x hx 0 ⟨le_rfl, hLx⟩
    simp only [NNReal.coe_zero, zero_mul] at hdist
    exact dist_le_zero.mp hdist
  have h2 : p x y = p x 0 := by
    have hlip : LipschitzOnWith 0 (fun y' ↦ p x y') (Set.Icc 0 Ly) :=
      (convex_Icc 0 Ly).lipschitzOnWith_of_nnNorm_deriv_le
        (fun s hs ↦ differentiableAt_y_of_contDiffOn hU hp (hsub ⟨hx, hs⟩))
        (fun s hs ↦ by
          have h0 : deriv (fun y' ↦ p x y') s = 0 := by
            rw [← partialY2D_def]
            exact (hgrad x hx s hs).2
          simp [h0])
    have hdist := hlip.dist_le_mul y hy 0 ⟨le_rfl, hLy⟩
    simp only [NNReal.coe_zero, zero_mul] at hdist
    exact dist_le_zero.mp hdist
  exact h2.trans h1

/-- Factorization `\eqref{beta_zero}` of `pressureBoundaryIntegral2D` when the wall pressure sum
$p(x, 0) + p(x, L_y)$ equals a constant $c$ along $x \in [0, L_x]$. -/
theorem pressureBoundaryIntegral2D_of_const_x {Lx Ly c : ℝ} {F : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hconst : ∀ x ∈ Set.Icc 0 Lx, p x 0 + p x Ly = c) :
    pressureBoundaryIntegral2D Lx Ly F p = c * ∫ x in (0 : ℝ)..Lx, F x := by
  rw [pressureBoundaryIntegral2D_def]
  have hpt : EqOn (fun x ↦ F x * (p x 0 + p x Ly)) (fun x ↦ c * F x) (uIcc 0 Lx) := by
    intro x hx
    rw [uIcc_of_le hLx] at hx
    dsimp only
    rw [hconst x hx, mul_comm]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]

/-- Vanishing of `pressureBoundaryIntegral2D` when $p(x, 0) + p(x, L_y)$ is constant in $x$ and
$F$ is admissible (hence has zero spatial mean). -/
theorem pressureBoundaryIntegral2D_eq_zero_of_const_x {Lx Ly c : ℝ} {F : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hF : IsAdmissibleSpatialProfile Lx F)
    (hconst : ∀ x ∈ Set.Icc 0 Lx, p x 0 + p x Ly = c) :
    pressureBoundaryIntegral2D Lx Ly F p = 0 := by
  rw [pressureBoundaryIntegral2D_of_const_x hLx hconst, hF.mean_zero, mul_zero]

/-- Vanishing of `betaState2D` when $p(x, 0) + p(x, L_y)$ is constant in $x$ and $F$ is
admissible. -/
theorem betaState2D_eq_zero_of_const_x {Lx Ly c : ℝ} {F : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hF : IsAdmissibleSpatialProfile Lx F)
    (hconst : ∀ x ∈ Set.Icc 0 Lx, p x 0 + p x Ly = c) :
    betaState2D Lx Ly F p = 0 := by
  rw [betaState2D_eq_betaVal, betaVal_def,
    pressureBoundaryIntegral2D_eq_zero_of_const_x hLx hF hconst, zero_div]

private lemma shearIntegral2D_zero (Lx Ly R a : ℝ) :
    shearIntegral2D Lx Ly R a (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 0 := by
  rw [shearIntegral2D_def]
  simp

/-- At $(u, v) = (0, 0)$ with constant wall pressure sum $p(x, 0) + p(x, L_y) = c$ and admissible
$F$, the auxiliary Cardano root `cardanoPsiState2D` vanishes. -/
theorem cardanoPsiState2D_zero {Lx Ly R a α c : ℝ} {F : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hF : IsAdmissibleSpatialProfile Lx F)
    (hconst : ∀ x ∈ Set.Icc 0 Lx, p x 0 + p x Ly = c) :
    cardanoPsiState2D Lx Ly R a α F (fun _ _ ↦ 0) (fun _ _ ↦ 0) p = 0 := by
  rw [cardanoPsiState2D_eq_cardanoPsiVal, cardanoPsiVal_def, energyE2D_zero, shearIntegral2D_zero,
    ← betaState2D_eq_betaVal, betaState2D_eq_zero_of_const_x hLx hF hconst, gammaVal_def]
  simp only [mul_zero, abs_zero, add_zero, qVal_zero_zero]
  exact Real.cardanoRoot_eq_zero_of_q_eq_zero le_rfl

/-- At $(u, v) = (0, 0)$ with constant wall pressure sum $p(x, 0) + p(x, L_y) = c$ and admissible
$F$, the sign-consistent feedback law `feedbackPsiState2D` vanishes. -/
theorem feedbackPsiState2D_zero {Lx Ly R a α c : ℝ} {F : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hF : IsAdmissibleSpatialProfile Lx F)
    (hconst : ∀ x ∈ Set.Icc 0 Lx, p x 0 + p x Ly = c) :
    feedbackPsiState2D Lx Ly R a α F (fun _ _ ↦ 0) (fun _ _ ↦ 0) p = 0 := by
  rw [feedbackPsiState2D_eq_feedbackPsiVal, feedbackPsiVal_def,
    cardanoPsiState2D_zero hLx hF hconst, zero_div]

/-- At $(u, v) = (0, 0)$ with constant wall pressure sum $p(x, 0) + p(x, L_y) = c$ and admissible
$F$, the printed feedback law `feedbackPsiPrintedState2D` vanishes. -/
theorem feedbackPsiPrintedState2D_zero {Lx Ly R a α c : ℝ} {F : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hLx : 0 ≤ Lx) (hF : IsAdmissibleSpatialProfile Lx F)
    (hconst : ∀ x ∈ Set.Icc 0 Lx, p x 0 + p x Ly = c) :
    feedbackPsiPrintedState2D Lx Ly R a α F (fun _ _ ↦ 0) (fun _ _ ↦ 0) p = 0 := by
  rw [feedbackPsiPrintedState2D_eq_feedbackPsiPrintedVal, feedbackPsiPrintedVal_def,
    cardanoPsiState2D_zero hLx hF hconst, neg_zero, zero_div]

/-- Complete equilibrium consistency of Section III.C (lines 453–462): if $(0, 0, p)$ solves the
error Navier-Stokes system on $[0, L_x] \times [0, L_y]$ at time $t$ with $C^1$ spatial pressure
slice `sliceAt p t` on an open neighborhood $U \supseteq [0, L_x] \times [0, L_y]$ and admissible
profile $F$, then $p(\cdot, \cdot, t)$ is spatially constant on $[0, L_x] \times [0, L_y]$ and all
controller quantities $\beta, q, \Psi, \psi, \psi_{\mathrm{printed}}$ vanish. -/
theorem equilibrium_consistency_of_error_navierStokes
    {Lx Ly R a α t : ℝ} {F : ℝ → ℝ} {p : ℝ → ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hF : IsAdmissibleSpatialProfile Lx F)
    (hU : IsOpen U) (hsub : Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly ⊆ U)
    (hp : ContDiffOn ℝ 1 (Function.uncurry (sliceAt p t)) U)
    (hns : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      IsErrorNavierStokesAt R a Ly (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) p x y t) :
    (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, p x y t = p 0 0 t) ∧
      betaState2D Lx Ly F (sliceAt p t) = 0 ∧
      qState2D Lx Ly R a α F (fun _ _ ↦ 0) (fun _ _ ↦ 0) (sliceAt p t) = 0 ∧
      cardanoPsiState2D Lx Ly R a α F (fun _ _ ↦ 0) (fun _ _ ↦ 0) (sliceAt p t) = 0 ∧
      feedbackPsiState2D Lx Ly R a α F (fun _ _ ↦ 0) (fun _ _ ↦ 0) (sliceAt p t) = 0 ∧
      feedbackPsiPrintedState2D Lx Ly R a α F (fun _ _ ↦ 0) (fun _ _ ↦ 0) (sliceAt p t) = 0 := by
  have hgrad : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      partialX2D (sliceAt p t) x y = 0 ∧ partialY2D (sliceAt p t) x y = 0 := by
    intro x hx y hy
    have h0 := partialX_p_eq_zero_and_partialY_p_eq_zero_of_uv_eq_zero (hns x hx y hy)
    rwa [partialX_def, partialY_def] at h0
  have hconst_pt : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, p x y t = p 0 0 t := by
    intro x hx y hy
    simpa only [sliceAt_def] using
      eq_const_on_channel_of_partialX_partialY_eq_zero hLx hLy hU hsub hp hgrad x hx y hy
  have hwall : ∀ x ∈ Set.Icc 0 Lx, sliceAt p t x 0 + sliceAt p t x Ly = 2 * p 0 0 t := by
    intro x hx
    rw [sliceAt_def, sliceAt_def, hconst_pt x hx 0 ⟨le_rfl, hLy⟩,
      hconst_pt x hx Ly ⟨hLy, le_rfl⟩]
    ring
  have hbeta : betaState2D Lx Ly F (sliceAt p t) = 0 :=
    betaState2D_eq_zero_of_const_x hLx hF hwall
  have hq : qState2D Lx Ly R a α F (fun _ _ ↦ 0) (fun _ _ ↦ 0) (sliceAt p t) = 0 := by
    rw [qState2D_eq_qVal, gammaState2D_eq_gammaVal, energyE2D_zero, shearIntegral2D_zero,
      hbeta, gammaVal_def]
    simp only [mul_zero, abs_zero, add_zero, qVal_zero_zero]
  exact ⟨hconst_pt, hbeta, hq,
    cardanoPsiState2D_zero hLx hF hwall,
    feedbackPsiState2D_zero hLx hF hwall,
    feedbackPsiPrintedState2D_zero hLx hF hwall⟩

/-! ### Strong Solution Bridge, Energy Continuity, and Proved Leibniz Differentiation -/

private lemma contDiffOn_slice_components_of_isStrongChannelSolution
    {Lx Ly R a : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P) {t : ℝ} (ht : 0 < t) :
    ∃ U_open : Set (ℝ × ℝ), IsOpen U_open ∧ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) ⊆ U_open ∧
      ContDiffOn ℝ 2 (Function.uncurry (sliceAt U t)) U_open ∧
      ContDiffOn ℝ 2 (Function.uncurry (sliceAt V t)) U_open ∧
      ContDiffOn ℝ 1 (Function.uncurry (sliceAt P t)) U_open := by
  obtain ⟨Ω, hΩ, hsub, hNS, hPc1⟩ := hsol.exists_open_ns
  obtain ⟨hW_c2, _, _, _⟩ := hNS t ht
  refine ⟨mkVec2CLM ⁻¹' Ω, hΩ.preimage mkVec2CLM.continuous, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, y⟩ ⟨hx, hy⟩
    change mkVec2CLM (x, y) ∈ Ω
    rw [mkVec2CLM_apply]
    exact hsub (mem_channelDomain_iff.mpr ⟨by simpa using hx, by simpa using hy⟩)
  · have hEq : Function.uncurry (sliceAt U t) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘
          (fun r ↦ toVecField U V (t, r)) ∘ mkVec2CLM := by
      ext ⟨x, y⟩
      simp [Function.comp, sliceAt_def]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hW_c2).comp
      mkVec2CLM.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  · have hEq : Function.uncurry (sliceAt V t) =
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘
          (fun r ↦ toVecField U V (t, r)) ∘ mkVec2CLM := by
      ext ⟨x, y⟩
      simp [Function.comp, sliceAt_def]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hW_c2).comp
      mkVec2CLM.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  · have hEq : Function.uncurry (sliceAt P t) =
        (fun r ↦ toScalarField P (t, r)) ∘ mkVec2CLM := by
      ext ⟨x, y⟩
      simp [Function.comp, sliceAt_def]
    rw [hEq]
    exact (hPc1 t ht).comp mkVec2CLM.contDiff.contDiffOn (Set.mapsTo_preimage _ _)

/-- Every time slice $t > 0$ of a strong channel solution satisfies the spatial error state
predicate `IsErrorSpatialState`. -/
theorem isErrorSpatialState_of_isStrongChannelSolution
    {Lx Ly R a b t : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P)
    (hF : IntervalIntegrable F volume 0 Lx) (ht : 0 < t) :
    IsErrorSpatialState Lx Ly F (ψ t)
      (sliceAt (errorU R a Ly U) t) (sliceAt (errorV V) t) (sliceAt (errorP a b P) t) := by
  have hbc0 :=
    (isChannelBoundaryState_iff_isErrorBoundaryState Lx Ly R a b F (ψ t)
      (sliceAt U t) (sliceAt V t) (sliceAt P t)).mp (hsol.boundary t ht)
  have hsu : sliceAt (errorU R a Ly U) t = fun x y ↦ sliceAt U t x y - poiseuilleU R a Ly y := by
    ext x y; rw [sliceAt_def, sliceAt_def, errorU_def]
  have hsv : sliceAt (errorV V) t = fun x y ↦ sliceAt V t x y - poiseuilleV := by
    ext x y; rw [sliceAt_def, sliceAt_def, errorV_def]
  have hsp : sliceAt (errorP a b P) t = fun x y ↦ sliceAt P t x y - poiseuilleP a b x := by
    ext x y; rw [sliceAt_def, sliceAt_def, errorP_def]
  have hbc : IsErrorBoundaryState Lx Ly F (ψ t)
      (sliceAt (errorU R a Ly U) t) (sliceAt (errorV V) t) (sliceAt (errorP a b P) t) := by
    rwa [hsu, hsv, hsp]
  obtain ⟨Ω, hΩ, hsubΩ, hNS, _⟩ := hsol.exists_open_ns
  obtain ⟨U_open, hUopen, hsubU, hUc2, hVc2, hPc1⟩ :=
    contDiffOn_slice_components_of_isStrongChannelSolution hsol ht
  refine
    { toIsErrorBoundaryState := hbc
      incompressible := fun x hx y hy ↦ ?_
      exists_open_reg := ⟨U_open, hUopen, hsubU, ?_, ?_, ?_⟩
      integrable_F := hF }
  · have hmem : mkVec2 x y ∈ Ω :=
      hsubΩ (mem_channelDomain_iff.mpr ⟨by simpa using hx, by simpa using hy⟩)
    have hns := isNavierStokesAt_of_isClassicalNavierStokesOn hΩ hNS ht hmem
    have hdiv := hns.incomp
    rw [divergence_def, divergence2D_def] at hdiv
    have hux : partialX2D (sliceAt (errorU R a Ly U) t) x y = partialX2D (sliceAt U t) x y := by
      rw [partialX2D_def, partialX2D_def]
      have hEq : (fun x' ↦ sliceAt (errorU R a Ly U) t x' y) =
          fun x' ↦ sliceAt U t x' y - poiseuilleU R a Ly y := by
        ext x'; rw [sliceAt_def, sliceAt_def, errorU_def]
      rw [hEq, deriv_sub_const]
    have hvy : partialY2D (sliceAt (errorV V) t) x y = partialY2D (sliceAt V t) x y := by
      rw [errorV_eq]
    rw [hux, hvy]
    exact hdiv
  · have hEq : Function.uncurry (sliceAt (errorU R a Ly U) t) =
        fun q : ℝ × ℝ ↦ Function.uncurry (sliceAt U t) q - poiseuilleU R a Ly q.2 := by
      ext ⟨x, y⟩; rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        sliceAt_def, sliceAt_def, errorU_def]
    rw [hEq]
    exact hUc2.sub (((contDiff_poiseuilleU R a Ly).of_le (by simp)).comp contDiff_snd).contDiffOn
  · rw [errorV_eq]
    exact hVc2
  · have hEq : Function.uncurry (sliceAt (errorP a b P) t) =
        fun q : ℝ × ℝ ↦ Function.uncurry (sliceAt P t) q - poiseuilleP a b q.1 := by
      ext ⟨x, y⟩; rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        sliceAt_def, sliceAt_def, errorP_def]
    rw [hEq]
    exact hPc1.sub (((contDiff_poiseuilleP a b).of_le (by simp)).comp contDiff_fst).contDiffOn

/-- Every point $(x, y, t) \in [0, L_x] \times [0, L_y] \times (0, \infty)$ of a strong channel
solution satisfies the pointwise regulation error Navier-Stokes system `\eqref{Error_NS}` whenever
$R \neq 0$. -/
theorem isErrorNavierStokesAt_of_isStrongChannelSolution
    {Lx Ly R a b x y t : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P)
    (hR : R ≠ 0) (ht : 0 < t) (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) :
    IsErrorNavierStokesAt R a Ly (errorU R a Ly U) (errorV V) (errorP a b P) x y t := by
  obtain ⟨Ω, hΩ, hsubΩ, hNS, _⟩ := hsol.exists_open_ns
  obtain ⟨U_open, hUopen, hsubU, hUc2, _, hPc1⟩ :=
    contDiffOn_slice_components_of_isStrongChannelSolution hsol ht
  have hmem : mkVec2 x y ∈ Ω :=
    hsubΩ (mem_channelDomain_iff.mpr ⟨by simpa using hx, by simpa using hy⟩)
  have hns := isNavierStokesAt_of_isClassicalNavierStokesOn hΩ hNS ht hmem
  have hUy : ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ (fun y'' ↦ U x y'' t) y' := by
    have hcont : Continuous fun y' : ℝ ↦ (x, y') := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hUopen.mem_nhds (hsubU ⟨hx, hy⟩))] with
      y' hy'
    have hd := differentiableAt_y_of_contDiffOn hUopen (hUc2.of_le (by norm_num)) hy'
    simpa only [sliceAt_def] using hd
  have hUyy : DifferentiableAt ℝ (fun y' ↦ partialY U x y' t) y := by
    have hd := differentiableAt_uy_y_of_contDiffOn hUopen hUc2 (hsubU ⟨hx, hy⟩)
    simpa only [partialY_def] using hd
  have hPx : DifferentiableAt ℝ (fun x' ↦ P x' y t) x := by
    have hd := differentiableAt_x_of_contDiffOn hUopen hPc1 (hsubU ⟨hx, hy⟩)
    simpa only [sliceAt_def] using hd
  exact (isNavierStokesAt_iff_isErrorNavierStokesAt hR a b Ly U V P x y t hUy hUyy hPx).mp hns

private lemma continuousOn_error_energy_density
    {Lx Ly R a : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        (1 / 2 : ℝ) * (errorU R a Ly U q.2.1 q.2.2 q.1 ^ 2 + errorV V q.2.1 q.2.2 q.1 ^ 2))
      (Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
  have hUbar : Continuous fun q : ℝ × ℝ × ℝ ↦ poiseuilleU R a Ly q.2.2 :=
    (continuous_poiseuilleU R a Ly).comp (continuous_snd.comp continuous_snd)
  have hu : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ errorU R a Ly U q.2.1 q.2.2 q.1)
      (Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
    have hEq : (fun q : ℝ × ℝ × ℝ ↦ errorU R a Ly U q.2.1 q.2.2 q.1) =
        fun q ↦ U q.2.1 q.2.2 q.1 - poiseuilleU R a Ly q.2.2 := by
      ext q; exact errorU_def R a Ly U q.2.1 q.2.2 q.1
    rw [hEq]
    exact hsol.cont_U.sub hUbar.continuousOn
  have hv : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ errorV V q.2.1 q.2.2 q.1)
      (Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
    simpa only [errorV_apply] using hsol.cont_V
  exact continuousOn_const.mul ((hu.pow 2).add (hv.pow 2))

private lemma continuousOn_error_energy_deriv_density
    {Lx Ly R a : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦
        errorU R a Ly U q.2.1 q.2.2 q.1 * partialT (errorU R a Ly U) q.2.1 q.2.2 q.1 +
          errorV V q.2.1 q.2.2 q.1 * partialT (errorV V) q.2.1 q.2.2 q.1)
      (Set.Ioi 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
  have hsub : Set.Ioi (0 : ℝ) ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) ⊆
      Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    Set.prod_mono Set.Ioi_subset_Ici_self Subset.rfl
  have hUbar : Continuous fun q : ℝ × ℝ × ℝ ↦ poiseuilleU R a Ly q.2.2 :=
    (continuous_poiseuilleU R a Ly).comp (continuous_snd.comp continuous_snd)
  have hu : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ errorU R a Ly U q.2.1 q.2.2 q.1)
      (Set.Ioi 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
    have hEq : (fun q : ℝ × ℝ × ℝ ↦ errorU R a Ly U q.2.1 q.2.2 q.1) =
        fun q ↦ U q.2.1 q.2.2 q.1 - poiseuilleU R a Ly q.2.2 := by
      ext q; exact errorU_def R a Ly U q.2.1 q.2.2 q.1
    rw [hEq]
    exact (hsol.cont_U.mono hsub).sub hUbar.continuousOn
  have hv : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ errorV V q.2.1 q.2.2 q.1)
      (Set.Ioi 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
    simpa only [errorV_apply] using hsol.cont_V.mono hsub
  have hut : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialT (errorU R a Ly U) q.2.1 q.2.2 q.1)
      (Set.Ioi 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
    have hEq : (fun q : ℝ × ℝ × ℝ ↦ partialT (errorU R a Ly U) q.2.1 q.2.2 q.1) =
        fun q ↦ partialT U q.2.1 q.2.2 q.1 := by
      ext ⟨s, x, y⟩
      rw [partialT_def, partialT_def]
      have h1 : (fun s' ↦ errorU R a Ly U x y s') = fun s' ↦ U x y s' - poiseuilleU R a Ly y := by
        ext s'; exact errorU_def R a Ly U x y s'
      rw [h1, deriv_sub_const]
    rw [hEq]
    exact hsol.cont_Ut
  have hvt : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialT (errorV V) q.2.1 q.2.2 q.1)
      (Set.Ioi 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) := by
    rw [errorV_eq]
    exact hsol.cont_Vt
  exact (hu.mul hut).add (hv.mul hvt)

private lemma continuousOn_intervalIntegral_y_param {T Lx Ly : ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hLy : 0 ≤ Ly)
    (hf : ContinuousOn f (Set.Icc 0 T ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly))) :
    ContinuousOn (Function.uncurry fun s x ↦ ∫ y in (0 : ℝ)..Ly, f (s, x, y))
      (Set.Icc 0 T ×ˢ Set.Icc 0 Lx) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ (Set.Icc (0 : ℝ) Lx ×ˢ Set.Icc (0 : ℝ) Ly)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf
  intro p₀ hp₀
  have h_tendsto : Tendsto
      (fun p : (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) Lx) ↦
        ∫ y in (0 : ℝ)..Ly, f (p.1.1, p.1.2, y))
      (𝓝 ⟨p₀, hp₀⟩) (𝓝 (∫ y in (0 : ℝ)..Ly, f (p₀.1, p₀.2, y))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun p ↦ ?_
      have hcy : ContinuousOn (fun y ↦ f (p.1.1, p.1.2, y)) (Set.Icc 0 Ly) :=
        hf.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
          fun _ hy ↦ ⟨p.2.1, p.2.2, hy⟩
      exact (hcy.aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [Set.uIoc_of_le hLy]; exact Set.Ioc_subset_Icc_self)
    · exact Eventually.of_forall fun p ↦ ae_of_all _ fun y hy ↦ by
        rw [Set.uIoc_of_le hLy] at hy
        exact hC (p.1.1, p.1.2, y) ⟨p.2.1, p.2.2, Set.Ioc_subset_Icc_self hy⟩
    · refine ae_of_all _ fun y hy ↦ ?_
      rw [Set.uIoc_of_le hLy] at hy
      have hy' : y ∈ Set.Icc (0 : ℝ) Ly := Set.Ioc_subset_Icc_self hy
      have hcp : ContinuousOn (fun p : ℝ × ℝ ↦ f (p.1, p.2, y))
          (Set.Icc 0 T ×ˢ Set.Icc 0 Lx) :=
        hf.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
          fun _ hp ↦ ⟨hp.1, hp.2, hy'⟩
      exact hcp.domRestrict.continuousAt
  exact (continuousWithinAt_iff_continuousAt_domRestrict _ hp₀).mpr h_tendsto

/-- Continuity of the $L^2$ error energy $t \mapsto E(t)$ on $[0, \infty)$ for every strong
channel solution on $[0, L_x] \times [0, L_y]$. -/
theorem continuousOn_energyE_of_isStrongChannelSolution
    {Lx Ly R a : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) :
    ContinuousOn (energyE Lx Ly (errorU R a Ly U) (errorV V)) (Set.Ici 0) := by
  let f : ℝ × ℝ × ℝ → ℝ := fun q ↦
    (1 / 2 : ℝ) * (errorU R a Ly U q.2.1 q.2.2 q.1 ^ 2 + errorV V q.2.1 q.2.2 q.1 ^ 2)
  have hf : ContinuousOn f (Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :=
    continuousOn_error_energy_density hsol
  have hE_eq : energyE Lx Ly (errorU R a Ly U) (errorV V) =
      fun s ↦ ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f (s, x, y) := by
    ext s
    rw [energyE_def, energyE2D_def, ← doubleIntegral_const_mul]
    simp only [f, sliceAt_def]
  rw [hE_eq]
  intro t₀ ht₀
  have hsub : Set.Icc 0 (t₀ + 1) ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) ⊆
      Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    Set.prod_mono (fun _ hs ↦ hs.1) Subset.rfl
  have hinner : ContinuousOn (Function.uncurry fun s x ↦ ∫ y in (0 : ℝ)..Ly, f (s, x, y))
      (Set.Icc 0 (t₀ + 1) ×ˢ Set.Icc 0 Lx) :=
    continuousOn_intervalIntegral_y_param hLy (hf.mono hsub)
  have houter : ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f (s, x, y))
      (Set.Icc 0 (t₀ + 1)) :=
    continuousOn_intervalIntegral_y_of_uncurry hLx hinner
  have hmem : Set.Icc (0 : ℝ) (t₀ + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] t₀ := by
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (by linarith : t₀ < t₀ + 1))) ?_
    intro s hs
    exact ⟨hs.1, hs.2.le⟩
  exact (houter t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma hasDerivAt_energy_density_t
    {Lx Ly R a : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P)
    {x y s : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly) (hs : 0 < s) :
    HasDerivAt
      (fun s' ↦ (1 / 2 : ℝ) * (errorU R a Ly U x y s' ^ 2 + errorV V x y s' ^ 2))
      (errorU R a Ly U x y s * partialT (errorU R a Ly U) x y s +
        errorV V x y s * partialT (errorV V) x y s) s := by
  obtain ⟨Ω, _, hsubΩ, hNS, _⟩ := hsol.exists_open_ns
  have hmem : mkVec2 x y ∈ Ω :=
    hsubΩ (mem_channelDomain_iff.mpr ⟨by simpa using hx, by simpa using hy⟩)
  obtain ⟨hWt_diff, _⟩ := (hNS s hs).2.2.2 (mkVec2 x y) hmem
  have hUt_diff : DifferentiableAt ℝ (fun s' ↦ U x y s') s := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
      hWt_diff.hasDerivAt
    have hEq : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘
        fun s' ↦ toVecField U V (s', mkVec2 x y)) = fun s' ↦ U x y s' := by
      ext s'
      change toVecField U V (s', mkVec2 x y) 0 = U x y s'
      simp
    rw [hEq] at h0
    exact h0.differentiableAt
  have hVt_diff : DifferentiableAt ℝ (fun s' ↦ V x y s') s := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
      hWt_diff.hasDerivAt
    have hEq : ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘
        fun s' ↦ toVecField U V (s', mkVec2 x y)) = fun s' ↦ V x y s' := by
      ext s'
      change toVecField U V (s', mkVec2 x y) 1 = V x y s'
      simp
    rw [hEq] at h1
    exact h1.differentiableAt
  have hut_diff : DifferentiableAt ℝ (fun s' ↦ errorU R a Ly U x y s') s := by
    have hEq : (fun s' ↦ errorU R a Ly U x y s') = fun s' ↦ U x y s' - poiseuilleU R a Ly y := by
      ext s'; exact errorU_def R a Ly U x y s'
    rw [hEq]
    exact hUt_diff.sub_const _
  have hvt_diff : DifferentiableAt ℝ (fun s' ↦ errorV V x y s') s := by
    simpa only [errorV_apply] using hVt_diff
  have hu2 : HasDerivAt (fun s' ↦ errorU R a Ly U x y s' ^ 2)
      (2 * errorU R a Ly U x y s * partialT (errorU R a Ly U) x y s) s := by
    have hsq : (fun s' ↦ errorU R a Ly U x y s' ^ 2) =
        fun s' ↦ errorU R a Ly U x y s' * errorU R a Ly U x y s' := by ext s'; ring
    rw [hsq, partialT_def]
    convert (hut_diff.hasDerivAt.mul hut_diff.hasDerivAt) using 1
    ring
  have hv2 : HasDerivAt (fun s' ↦ errorV V x y s' ^ 2)
      (2 * errorV V x y s * partialT (errorV V) x y s) s := by
    have hsq : (fun s' ↦ errorV V x y s' ^ 2) =
        fun s' ↦ errorV V x y s' * errorV V x y s' := by ext s'; ring
    rw [hsq, partialT_def]
    convert (hvt_diff.hasDerivAt.mul hvt_diff.hasDerivAt) using 1
    ring
  convert (hu2.add hv2).const_mul (1 / 2 : ℝ) using 1
  ring

/-- Proved Leibniz differentiation under the 2D integral sign for the $L^2$ regulation error
energy $E(t)$ at any $t > 0$ along a strong channel solution. -/
theorem hasDerivAt_energyE_of_isStrongChannelSolution
    {Lx Ly R a t : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P)
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (ht : 0 < t) :
    HasDerivAt (energyE Lx Ly (errorU R a Ly U) (errorV V))
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        (errorU R a Ly U x y t * partialT (errorU R a Ly U) x y t +
          errorV V x y t * partialT (errorV V) x y t)) t := by
  let f : ℝ → ℝ → ℝ → ℝ := fun s x y ↦
    (1 / 2 : ℝ) * (errorU R a Ly U x y s ^ 2 + errorV V x y s ^ 2)
  let f' : ℝ → ℝ → ℝ → ℝ := fun s x y ↦
    errorU R a Ly U x y s * partialT (errorU R a Ly U) x y s +
      errorV V x y s * partialT (errorV V) x y s
  have hE_eq : energyE Lx Ly (errorU R a Ly U) (errorV V) =
      fun s ↦ ∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly, f s x y := by
    ext s
    rw [energyE_def, energyE2D_def, ← doubleIntegral_const_mul]
    simp only [f, sliceAt_def]
  rw [hE_eq]
  have hIcc_pos : ∀ s ∈ Set.Icc (t / 2) (t + t / 2), 0 < s := fun _ hs ↦ by linarith [hs.1]
  have hsub_ci : Set.Icc (t / 2) (t + t / 2) ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) ⊆
      Set.Ici 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    Set.prod_mono (fun s hs ↦ (hIcc_pos s hs).le) Subset.rfl
  have hsub_oi : Set.Icc (t / 2) (t + t / 2) ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) ⊆
      Set.Ioi 0 ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) :=
    Set.prod_mono (fun s hs ↦ hIcc_pos s hs) Subset.rfl
  have hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc (t / 2) (t + t / 2) ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :=
    (continuousOn_error_energy_density hsol).mono hsub_ci
  have hf'_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f' q.1 q.2.1 q.2.2)
      (Set.Icc (t / 2) (t + t / 2) ×ˢ (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly)) :=
    (continuousOn_error_energy_deriv_density hsol).mono hsub_oi
  have hcomp : IsCompact
      (Set.Icc (t / 2) (t + t / 2) ×ˢ (Set.Icc (0 : ℝ) Lx ×ˢ Set.Icc (0 : ℝ) Ly)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn hf'_cont
  let M : ℝ := max M0 0
  have hM : ∀ s ∈ Set.Icc (t / 2) (t + t / 2), ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ‖f' s x y‖ ≤ M := fun s hs x hx y hy ↦ (hM0 (s, x, y) ⟨hs, hx, hy⟩).trans (le_max_left M0 0)
  have hf_slice : ∀ s ∈ Set.Icc (t / 2) (t + t / 2),
      ContinuousOn (Function.uncurry (f s)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
    intro s hs
    exact hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hs, hp⟩
  have hf'_slice : ∀ s ∈ Set.Icc (t / 2) (t + t / 2),
      ContinuousOn (Function.uncurry (f' s)) (Set.Icc 0 Lx ×ˢ Set.Icc 0 Ly) := by
    intro s hs
    exact hf'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hs, hp⟩
  have hinner_deriv : ∀ s ∈ Set.Ioo (t / 2) (t + t / 2), ∀ x ∈ Set.Icc 0 Lx,
      HasDerivAt (fun s' ↦ ∫ y in (0 : ℝ)..Ly, f s' x y) (∫ y in (0 : ℝ)..Ly, f' s x y) s := by
    intro s hs x hx
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := Ly)
      (F := fun s' y ↦ f s' x y) (F' := fun s' y ↦ f' s' x y) (x₀ := s)
      (s := Set.Icc (t / 2) (t + t / 2)) (bound := fun _ ↦ M)
      (Icc_mem_nhds hs.1 hs.2) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with s' hs'
      have hcy := continuousOn_y_of_uncurry (hf_slice s' hs') hx
      exact (hcy.aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [Set.uIoc_of_le hLy]; exact Set.Ioc_subset_Icc_self)
    · exact intervalIntegrable_y_of_uncurry hLy (hf_slice s (Ioo_subset_Icc_self hs)) hx
    · have hcy := continuousOn_y_of_uncurry (hf'_slice s (Ioo_subset_Icc_self hs)) hx
      exact (hcy.aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [Set.uIoc_of_le hLy]; exact Set.Ioc_subset_Icc_self)
    · refine ae_of_all _ fun y hy s' hs' ↦ ?_
      rw [Set.uIoc_of_le hLy] at hy
      exact hM s' hs' x hx y (Set.Ioc_subset_Icc_self hy)
    · refine ae_of_all _ fun y hy s' hs' ↦ ?_
      rw [Set.uIoc_of_le hLy] at hy
      exact hasDerivAt_energy_density_t hsol hx (Set.Ioc_subset_Icc_self hy) (hIcc_pos s' hs')
  have houter := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := Lx)
    (F := fun s x ↦ ∫ y in (0 : ℝ)..Ly, f s x y)
    (F' := fun s x ↦ ∫ y in (0 : ℝ)..Ly, f' s x y)
    (x₀ := t) (s := Set.Ioo (t / 2) (t + t / 2)) (bound := fun _ ↦ M * Ly)
    (Ioo_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact houter.2
  · filter_upwards [Ioo_mem_nhds (by linarith : t / 2 < t) (by linarith : t < t + t / 2)] with
      s' hs'
    have hcx := continuousOn_intervalIntegral_y_of_uncurry hLy
      (hf_slice s' (Ioo_subset_Icc_self hs'))
    exact (hcx.aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [Set.uIoc_of_le hLx]; exact Set.Ioc_subset_Icc_self)
  · exact intervalIntegrable_intervalIntegral_y_of_uncurry hLx hLy
      (hf_slice t ⟨by linarith, by linarith⟩)
  · have hcx := continuousOn_intervalIntegral_y_of_uncurry hLy
      (hf'_slice t ⟨by linarith, by linarith⟩)
    exact (hcx.aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [Set.uIoc_of_le hLx]; exact Set.Ioc_subset_Icc_self)
  · refine ae_of_all _ fun x hx s' hs' ↦ ?_
    rw [Set.uIoc_of_le hLx] at hx
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := (0 : ℝ)) (b := Ly) (f := fun y ↦ f' s' x y) fun y hy ↦ by
        rw [Set.uIoc_of_le hLy] at hy
        exact hM s' (Ioo_subset_Icc_self hs') x (Set.Ioc_subset_Icc_self hx) y
          (Set.Ioc_subset_Icc_self hy)
    have habs : |Ly - 0| = Ly := by rw [sub_zero, abs_of_nonneg hLy]
    rwa [habs] at hnorm
  · refine ae_of_all _ fun x hx s' hs' ↦ ?_
    rw [Set.uIoc_of_le hLx] at hx
    exact hinner_deriv s' hs' x (Set.Ioc_subset_Icc_self hx)

/-- Exact identification of the time derivative $\dot{E}(t)$ with `energyRateRHS2D` (`\eqref{foo}`)
along any strong channel solution at $t > 0$ when $R \neq 0$. -/
theorem hasDerivAt_energyE_eq_energyRateRHS2D
    {Lx Ly R a b t : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P)
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hR : R ≠ 0) (ht : 0 < t) :
    HasDerivAt (energyE Lx Ly (errorU R a Ly U) (errorV V))
      (energyRateRHS2D Lx Ly R a (sliceAt (errorU R a Ly U) t)
        (sliceAt (errorV V) t) (sliceAt (errorP a b P) t)) t := by
  have hd := hasDerivAt_energyE_of_isStrongChannelSolution hsol hLx hLy ht
  have hEq :
      (∫ x in (0 : ℝ)..Lx, ∫ y in (0 : ℝ)..Ly,
        (errorU R a Ly U x y t * partialT (errorU R a Ly U) x y t +
          errorV V x y t * partialT (errorV V) x y t)) =
        energyRateRHS2D Lx Ly R a (sliceAt (errorU R a Ly U) t)
          (sliceAt (errorV V) t) (sliceAt (errorP a b P) t) := by
    rw [energyRateRHS2D_def]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hLx] at hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hLy] at hy
    dsimp only
    have hns := isErrorNavierStokesAt_of_isStrongChannelSolution (b := b) hsol hR ht hx hy
    have hmx := hns.mom_x
    have hmy := hns.mom_y
    rw [laplacian_def, convectionX_def, partialX_def, partialX_def] at hmx
    rw [laplacian_def, convectionY_def, partialX_def, partialY_def] at hmy
    have hut : partialT (errorU R a Ly U) x y t =
        (1 / R) * laplacian2D (sliceAt (errorU R a Ly U) t) x y -
          convectionX2D (sliceAt (errorU R a Ly U) t) (sliceAt (errorV V) t) x y -
          poiseuilleU R a Ly y * partialX2D (sliceAt (errorU R a Ly U) t) x y -
          poiseuilleUDeriv R a Ly y * sliceAt (errorV V) t x y -
          partialX2D (sliceAt (errorP a b P) t) x y := by
      rw [sliceAt_def]
      linarith
    have hvt : partialT (errorV V) x y t =
        (1 / R) * laplacian2D (sliceAt (errorV V) t) x y -
          convectionY2D (sliceAt (errorU R a Ly U) t) (sliceAt (errorV V) t) x y -
          poiseuilleU R a Ly y * partialX2D (sliceAt (errorV V) t) x y -
          partialY2D (sliceAt (errorP a b P) t) x y := by
      linarith
    rw [hut, hvt, energyRateIntegrand2D_def, sliceAt_def, sliceAt_def]
  rwa [hEq] at hd

/-! ### Theorem 1: Global Exponential $L^2$ Stabilization -/

/-- Theorem 1: under the sign-consistent Cardano-Lyapunov boundary feedback law
with an admissible spatial profile $F$, every strong channel Navier-Stokes solution $(U, V, P)$
is exponentially stabilized to the parabolic Poiseuille equilibrium $(\bar{U}, \bar{V}, \bar{P})$
in the $L^2$ energy norm at decay rate $\alpha > 0$. -/
theorem thm1_exponential_stabilization
    {Lx Ly R a b α : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hR : 0 < R) (hα : 0 < α)
    (hF : IsAdmissibleSpatialProfile Lx F)
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P)
    (hfeedback : ∀ t > 0,
      ψ t = feedbackPsiState2D Lx Ly R a α F
        (sliceAt (errorU R a Ly U) t)
        (sliceAt (errorV V) t)
        (sliceAt (errorP a b P) t)) :
    IsExponentiallyStabilized Lx Ly α (errorU R a Ly U) (errorV V) := by
  rw [isExponentiallyStabilized_iff]
  intro t ht
  exact exponential_decay_of_deriv_le
    (E' := fun s ↦ energyRateRHS2D Lx Ly R a (sliceAt (errorU R a Ly U) s)
      (sliceAt (errorV V) s) (sliceAt (errorP a b P) s))
    (continuousOn_energyE_of_isStrongChannelSolution hsol hLx.le hLy.le)
    (fun s hs ↦ hasDerivAt_energyE_eq_energyRateRHS2D hsol hLx.le hLy.le hR.ne' hs)
    (fun s hs ↦ by
      rw [energyE_def]
      exact energyRateRHS2D_le_neg_alpha_mul_energy
        (isErrorSpatialState_of_isStrongChannelSolution hsol hF.integrable_F hs)
        hF hLx hLy hR hα.le (hfeedback s hs))
    ht

/-- Pointwise form of Theorem 1: for every $t \ge 0$, the regulation error energy
satisfies $E(t) \le E(0) e^{-\alpha t}$. -/
theorem thm1_energy_decay_bound
    {Lx Ly R a b α : ℝ} {F ψ : ℝ → ℝ} {U V P : ℝ → ℝ → ℝ → ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hR : 0 < R) (hα : 0 < α)
    (hF : IsAdmissibleSpatialProfile Lx F)
    (hsol : IsStrongChannelSolution Lx Ly R a F ψ U V P)
    (hfeedback : ∀ t > 0,
      ψ t = feedbackPsiState2D Lx Ly R a α F
        (sliceAt (errorU R a Ly U) t)
        (sliceAt (errorV V) t)
        (sliceAt (errorP a b P) t))
    {t : ℝ} (ht : 0 ≤ t) :
    energyE Lx Ly (errorU R a Ly U) (errorV V) t ≤
      energyE Lx Ly (errorU R a Ly U) (errorV V) 0 * Real.exp (-α * t) :=
  (isExponentiallyStabilized_iff _ _ _ _ _).mp
    (thm1_exponential_stabilization hLx hLy hR hα hF hsol hfeedback) t ht

end Papers.arxiv_2403_15958
