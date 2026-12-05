module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Analytical Thermal Relaxation ODE Integration (`arxiv-2403.01847`)

Lean 4 formalization of the semi-analytical source-term integration scheme and its asymptotic-
preserving stiff Fourier convergence from Section 3.3 of Pascal Mossier, Steven Jöns, Simone
Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, *Numerical Simulation of Phase Transition with
the Hyperbolic Godunov-Peshkov-Romenski Model* (`arXiv:2403.01847v1`).

## Main declarations

- **Relaxation time equivalence and exact modified ODE trajectory**:
  `relaxationTimeH_eq_conductivity_form`, `semiAnalyticalTrajectory`, `semiAnalyticalStep`,
  `semiAnalyticalTrajectory_eq_semiAnalyticalStep`, `hasDerivAt_semiAnalyticalTrajectory`,
  `semiAnalyticalTrajectory_init_eq`, `semiAnalyticalTrajectory_sub`, and
  `literalModifiedODE_init_ne_semiAnalyticalStep`.
- **Asymptotic-preserving stiff Fourier limit vs. naive operator splitting**:
  `naiveSplittingStep`, `tendsto_inv_smul_naiveSplittingStep_zero`,
  `tendsto_semiAnalyticalStep_atTop`, `tendsto_inv_smul_semiAnalyticalStep_stiff`, and
  `tendsto_semiAnalyticalHeatFlux_fourier_stiff`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`),
Section 3.3 (lines 428–479): `\label{subsec:SourceTermTreatment}`, and `\label{eq:HPR_ODE_exac}`.

## Formalization Notes

**Modified ODE initial condition (`\label{eq:HPR_ODE_Mod}`, line 455)**: the modified ODE for
`\mathbf{J}` prints the initial condition `\mathbf{J}(\mathbf{x}, t^n) = \mathbf{J}^*`, whereas
the exact semi-analytical update (`\label{eq:HPR_ODE_exac}`, line 461) solves the same ODE
starting from `\mathbf{J}(\mathbf{x}, t^n) = \mathbf{J}^n`; see `README.md#formalization-notes`
(Item 6).
-/

@[expose] public section

namespace Papers.arxiv_2403_01847

open Filter Topology

/-! ### Section 3.3: Semi-Analytical Source Term Integration & Stiff Fourier Limit -/

/-- Exact equivalence of the two expressions for the thermal-impulse relaxation timescale
$\tau_H = \frac{\Theta(\tau)}{\alpha^2} = \frac{\rho \lambda}{T \alpha^2}$. -/
theorem relaxationTimeH_eq_conductivity_form {τ α ρ ρ₀ T T₀ : ℝ}
    (hα : α ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hT : T ≠ 0) (hT₀ : T₀ ≠ 0) :
    let Θ := τ * α ^ 2 * (ρ / ρ₀) * (T₀ / T)
    let lam := α ^ 2 * τ * (T₀ / ρ₀)
    Θ / α ^ 2 = ρ * lam / (T * α ^ 2) := by
  dsimp only
  field_simp

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact time-continuous trajectory $\mathbf{J}(t) = \exp(-(t - t_0)/\tau_H)
(\mathbf{J}^n - \tau_H \mathbf{P}^*) + \tau_H \mathbf{P}^*$ of the modified relaxation ODE
$\mathbf{J}' = \mathbf{P}^* - \tau_H^{-1} \mathbf{J}$ with $\mathbf{J}(t_0) = \mathbf{J}^n$. -/
noncomputable def semiAnalyticalTrajectory (Jn PStar : E) (τH t0 t : ℝ) : E :=
  Real.exp (-(t - t0) / τH) • (Jn - τH • PStar) + τH • PStar

/-- Definitional equality for `semiAnalyticalTrajectory`. -/
theorem semiAnalyticalTrajectory_def (Jn PStar : E) (τH t0 t : ℝ) :
    semiAnalyticalTrajectory Jn PStar τH t0 t =
      Real.exp (-(t - t0) / τH) • (Jn - τH • PStar) + τH • PStar := rfl

/-- Discrete semi-analytical update $\mathbf{J}^{n+1} = \exp(-\Delta t / \tau_H)
(\mathbf{J}^n - \frac{\tau_H}{\Delta t}(\mathbf{J}^* - \mathbf{J}^n)) +
\frac{\tau_H}{\Delta t}(\mathbf{J}^* - \mathbf{J}^n)$. -/
noncomputable def semiAnalyticalStep (Jn JStar : E) (Δt τH : ℝ) : E :=
  Real.exp (-Δt / τH) • (Jn - (τH / Δt) • (JStar - Jn)) + (τH / Δt) • (JStar - Jn)

/-- Definitional equality for `semiAnalyticalStep`. -/
theorem semiAnalyticalStep_def (Jn JStar : E) (Δt τH : ℝ) :
    semiAnalyticalStep Jn JStar Δt τH =
      Real.exp (-Δt / τH) • (Jn - (τH / Δt) • (JStar - Jn)) + (τH / Δt) • (JStar - Jn) := rfl

/-- Evaluating `semiAnalyticalTrajectory` at $t = t_0 + \Delta t$ with
$\mathbf{P}^* = \Delta t^{-1} (\mathbf{J}^* - \mathbf{J}^n)$ ($\Delta t \ne 0$) yields
`semiAnalyticalStep`. -/
theorem semiAnalyticalTrajectory_eq_semiAnalyticalStep
    (Jn JStar : E) {Δt : ℝ} (hΔt : Δt ≠ 0) (τH t0 : ℝ) :
    semiAnalyticalTrajectory Jn (Δt⁻¹ • (JStar - Jn)) τH t0 (t0 + Δt) =
      semiAnalyticalStep Jn JStar Δt τH := by
  rw [semiAnalyticalTrajectory_def, semiAnalyticalStep_def, add_sub_cancel_left]
  have hP : Δt • (Δt⁻¹ • (JStar - Jn)) = JStar - Jn := smul_inv_smul₀ hΔt (JStar - Jn)
  have hsmul : (τH / Δt) • (JStar - Jn) = τH • (Δt⁻¹ • (JStar - Jn)) := by
    calc (τH / Δt) • (JStar - Jn)
        = (τH / Δt) • (Δt • (Δt⁻¹ • (JStar - Jn))) := congrArg ((τH / Δt) • ·) hP.symm
      _ = ((τH / Δt) * Δt) • (Δt⁻¹ • (JStar - Jn)) := smul_smul _ _ _
      _ = τH • (Δt⁻¹ • (JStar - Jn)) := by rw [div_mul_cancel₀ _ hΔt]
  rw [hsmul]

/-- `semiAnalyticalTrajectory` satisfies the modified linear relaxation ODE
$\mathbf{J}'(t) = \mathbf{P}^* - \tau_H^{-1} \mathbf{J}(t)$ for all $\tau_H \ne 0$. -/
theorem hasDerivAt_semiAnalyticalTrajectory (Jn PStar : E) {τH : ℝ} (hτH : τH ≠ 0)
    (t0 t : ℝ) :
    HasDerivAt (semiAnalyticalTrajectory Jn PStar τH t0)
      (PStar - τH⁻¹ • semiAnalyticalTrajectory Jn PStar τH t0 t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(s - t0) / τH) (-τH⁻¹) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - t0) 1 t := (hasDerivAt_id t).sub_const t0
    have h2 : HasDerivAt (fun s : ℝ ↦ -(s - t0)) (-1) t := h1.neg
    simpa [neg_div, one_div] using h2.div_const τH
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - t0) / τH))
      (Real.exp (-(t - t0) / τH) * (-τH⁻¹)) t := (Real.hasDerivAt_exp _).comp t hlin
  have hsmul : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-(s - t0) / τH) • (Jn - τH • PStar) + τH • PStar)
      ((Real.exp (-(t - t0) / τH) * (-τH⁻¹)) • (Jn - τH • PStar)) t :=
    (hexp.smul_const (Jn - τH • PStar)).add_const (τH • PStar)
  have hrhs : (Real.exp (-(t - t0) / τH) * (-τH⁻¹)) • (Jn - τH • PStar) =
      PStar - τH⁻¹ • semiAnalyticalTrajectory Jn PStar τH t0 t := by
    simp only [semiAnalyticalTrajectory_def, smul_add, smul_smul, inv_mul_cancel₀ hτH, one_smul]
    rw [mul_comm (Real.exp (-(t - t0) / τH)) (-τH⁻¹)]
    module
  rw [← hrhs]
  exact hsmul

/-- At the initial time $t = t_0$, `semiAnalyticalTrajectory` takes the value $\mathbf{J}^n$. -/
theorem semiAnalyticalTrajectory_init_eq (Jn PStar : E) (τH t0 : ℝ) :
    semiAnalyticalTrajectory Jn PStar τH t0 t0 = Jn := by
  simp only [semiAnalyticalTrajectory_def, sub_self, neg_zero, zero_div, Real.exp_zero, one_smul,
    sub_add_cancel]

/-- Difference between trajectories of the modified relaxation ODE started from $\mathbf{J}^*$
versus $\mathbf{J}^n$. -/
theorem semiAnalyticalTrajectory_sub (Jn JStar PStar : E) (τH t0 Δt : ℝ) :
    semiAnalyticalTrajectory JStar PStar τH t0 (t0 + Δt) -
        semiAnalyticalTrajectory Jn PStar τH t0 (t0 + Δt) =
      Real.exp (-Δt / τH) • (JStar - Jn) := by
  simp only [semiAnalyticalTrajectory_def, add_sub_cancel_left]
  module

/-- Counterexample showing that for $\Delta t \ne 0$ and $\tau_H \ne 0$, the trajectory solving
the modified relaxation ODE $\mathbf{J}' = \mathbf{P}^* - \tau_H^{-1}\mathbf{J}$ from the literal
printed initial condition $\mathbf{J}(t_0) = \mathbf{J}^*$ differs from the exact semi-analytical
step `semiAnalyticalStep Jn JStar Δt τH` at $t_0 + \Delta t$ whenever $\mathbf{J}^* \ne
\mathbf{J}^n$. -/
theorem literalModifiedODE_init_ne_semiAnalyticalStep
    {Jn JStar : E} (hdiff : JStar ≠ Jn) {Δt τH : ℝ} (hΔt : Δt ≠ 0) (hτH : τH ≠ 0)
    (t0 : ℝ) :
    semiAnalyticalTrajectory JStar (Δt⁻¹ • (JStar - Jn)) τH t0 t0 = JStar ∧
      (∀ t : ℝ, HasDerivAt (semiAnalyticalTrajectory JStar (Δt⁻¹ • (JStar - Jn)) τH t0)
        (Δt⁻¹ • (JStar - Jn) -
          τH⁻¹ • semiAnalyticalTrajectory JStar (Δt⁻¹ • (JStar - Jn)) τH t0 t) t) ∧
      semiAnalyticalTrajectory JStar (Δt⁻¹ • (JStar - Jn)) τH t0 (t0 + Δt) ≠
        semiAnalyticalStep Jn JStar Δt τH := by
  refine ⟨semiAnalyticalTrajectory_init_eq JStar _ τH t0,
    fun t ↦ hasDerivAt_semiAnalyticalTrajectory JStar _ hτH t0 t, ?_⟩
  rw [← semiAnalyticalTrajectory_eq_semiAnalyticalStep Jn JStar hΔt τH t0]
  intro heq
  have hsub := semiAnalyticalTrajectory_sub Jn JStar (Δt⁻¹ • (JStar - Jn)) τH t0 Δt
  rw [heq, sub_self] at hsub
  have hexp_ne : Real.exp (-Δt / τH) ≠ 0 := Real.exp_ne_zero _
  rcases smul_eq_zero.mp hsub.symm with hz | hzero
  · exact hexp_ne hz
  · exact hdiff (sub_eq_zero.mp hzero)

/-- Naive operator-splitting ODE update $\mathbf{J}^{n+1}_{\mathrm{split}} =
\exp(-\Delta t / \tau_H) \mathbf{J}^*$ solving $\mathbf{J}' = -\tau_H^{-1} \mathbf{J}$ from
$\mathbf{J}^*$. -/
noncomputable def naiveSplittingStep (JStar : E) (Δt τH : ℝ) : E :=
  Real.exp (-Δt / τH) • JStar

/-- Definitional equality for `naiveSplittingStep`. -/
theorem naiveSplittingStep_def (JStar : E) (Δt τH : ℝ) :
    naiveSplittingStep JStar Δt τH = Real.exp (-Δt / τH) • JStar := rfl

private theorem tendsto_inv_mul_exp_neg_div_nhdsGT_zero {Δt : ℝ} (hΔt : 0 < Δt) :
    Tendsto (fun τH : ℝ ↦ τH⁻¹ * Real.exp (-Δt / τH)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hy : Tendsto (fun τH : ℝ ↦ Δt * τH⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_const_mul_atTop_of_pos hΔt).mpr tendsto_inv_nhdsGT_zero
  have hlim : Tendsto (fun y : ℝ ↦ y ^ (1 : ℝ) * Real.exp (-1 * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
  have hcomp : Tendsto (fun τH : ℝ ↦ (Δt * τH⁻¹) ^ (1 : ℝ) * Real.exp (-1 * (Δt * τH⁻¹)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := hlim.comp hy
  have hscaled : Tendsto
      (fun τH : ℝ ↦ Δt⁻¹ * ((Δt * τH⁻¹) ^ (1 : ℝ) * Real.exp (-1 * (Δt * τH⁻¹))))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Δt⁻¹ * 0)) := hcomp.const_mul Δt⁻¹
  rw [mul_zero] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τH hτH
  simp only [Set.mem_Ioi] at hτH
  simp only [Real.rpow_one, div_eq_mul_inv, neg_mul]
  field_simp [hΔt.ne']

/-- Failure of naive operator splitting in the stiff limit: for fixed $\Delta t > 0$, the scaled
impulse $\tau_H^{-1} \mathbf{J}^{n+1}_{\mathrm{split}}$ collapses to $0$ as $\tau_H \to 0^+$,
failing to recover the non-trivial equilibrium $\mathbf{P}^*$. -/
theorem tendsto_inv_smul_naiveSplittingStep_zero (Jn PStar : E) {Δt : ℝ} (hΔt : 0 < Δt) :
    Tendsto (fun τH : ℝ ↦ τH⁻¹ • naiveSplittingStep (Jn + Δt • PStar) Δt τH)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hsmul : Tendsto
      (fun τH : ℝ ↦ (τH⁻¹ * Real.exp (-Δt / τH)) • (Jn + Δt • PStar))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) • (Jn + Δt • PStar))) :=
    (tendsto_inv_mul_exp_neg_div_nhdsGT_zero hΔt).smul_const (Jn + Δt • PStar)
  rw [zero_smul] at hsmul
  refine hsmul.congr ?_
  intro τH
  simp only [naiveSplittingStep_def, smul_smul]

/-- Non-stiff consistency of `semiAnalyticalStep`: for fixed $\Delta t > 0$,
$\mathbf{J}^{n+1} \to \mathbf{J}^*$ as $\tau_H \to +\infty$. -/
theorem tendsto_semiAnalyticalStep_atTop (Jn JStar : E) {Δt : ℝ} (hΔt : 0 < Δt) :
    Tendsto (fun τH : ℝ ↦ semiAnalyticalStep Jn JStar Δt τH) atTop (𝓝 JStar) := by
  have hu : Tendsto (fun τH : ℝ ↦ -Δt / τH) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu_within : Tendsto (fun τH : ℝ ↦ -Δt / τH) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τH hτH
    exact Set.mem_compl_singleton_iff.mpr (div_ne_zero (neg_ne_zero.mpr hΔt.ne') hτH.ne')
  have hslope : Tendsto (slope Real.exp 0) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [Real.exp_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
  have hcoeff : Tendsto (fun τH : ℝ ↦ (τH / Δt) * (1 - Real.exp (-Δt / τH)))
      atTop (𝓝 1) := by
    refine (hslope.comp hu_within).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τH hτH
    simp only [Function.comp_apply, slope_def_field, sub_zero, Real.exp_zero]
    field_simp [hΔt.ne', hτH.ne']
    ring
  have hexp : Tendsto (fun τH : ℝ ↦ Real.exp (-Δt / τH)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hu
  have hsum : Tendsto
      (fun τH : ℝ ↦ Real.exp (-Δt / τH) • Jn +
        ((τH / Δt) * (1 - Real.exp (-Δt / τH))) • (JStar - Jn))
      atTop (𝓝 ((1 : ℝ) • Jn + (1 : ℝ) • (JStar - Jn))) :=
    (hexp.smul_const Jn).add (hcoeff.smul_const (JStar - Jn))
  have htarget : (1 : ℝ) • Jn + (1 : ℝ) • (JStar - Jn) = JStar := by
    simp only [one_smul, add_sub_cancel]
  rw [htarget] at hsum
  refine hsum.congr ?_
  intro τH
  simp only [semiAnalyticalStep_def]
  module

/-- Asymptotic-preserving stiff limit of `semiAnalyticalStep`: for fixed $\Delta t > 0$,
$\tau_H^{-1} \mathbf{J}^{n+1} \to \mathbf{P}^*$ as $\tau_H \to 0^+$. -/
theorem tendsto_inv_smul_semiAnalyticalStep_stiff (Jn PStar : E) {Δt : ℝ} (hΔt : 0 < Δt) :
    Tendsto (fun τH : ℝ ↦ τH⁻¹ • semiAnalyticalStep Jn (Jn + Δt • PStar) Δt τH)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 PStar) := by
  have h1 : Tendsto (fun τH : ℝ ↦ (τH⁻¹ * Real.exp (-Δt / τH)) • Jn)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) • Jn)) :=
    (tendsto_inv_mul_exp_neg_div_nhdsGT_zero hΔt).smul_const Jn
  have hexp_lim : Tendsto (fun τH : ℝ ↦ Real.exp (-Δt / τH))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : Tendsto (fun τH : ℝ ↦ (-Δt) * τH⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hΔt)).mpr tendsto_inv_nhdsGT_zero
    exact hneg.congr (fun τH ↦ by ring)
  have h2 : Tendsto (fun τH : ℝ ↦ Real.exp (-Δt / τH) • PStar)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((0 : ℝ) • PStar)) := hexp_lim.smul_const PStar
  have hcomb : Tendsto
      (fun τH : ℝ ↦ (τH⁻¹ * Real.exp (-Δt / τH)) • Jn -
        Real.exp (-Δt / τH) • PStar + PStar)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((0 : ℝ) • Jn - (0 : ℝ) • PStar + PStar)) :=
    ((h1.sub h2).add tendsto_const_nhds)
  simp only [zero_smul, sub_self, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τH hτH
  simp only [Set.mem_Ioi] at hτH
  simp only [semiAnalyticalStep_def, add_sub_cancel_left]
  have hΔ : (τH / Δt) • (Δt • PStar) = τH • PStar := by
    rw [smul_smul, div_mul_cancel₀ _ hΔt.ne']
  rw [hΔ]
  simp only [smul_add, smul_sub, smul_smul]
  have hcancel : τH⁻¹ * (Real.exp (-Δt / τH) * τH) = Real.exp (-Δt / τH) := by
    field_simp [hτH.ne']
  rw [hcancel, inv_mul_cancel₀ hτH.ne', one_smul]

/-- Discrete recovery of Fourier's law $\mathbf{q}^{n+1} \to -\lambda \nabla T$ in the stiff
hyperbolic-relaxation limit $\alpha \to +\infty$ for $\tau_H(\alpha) =
\frac{\rho \lambda}{T \alpha^2}$. -/
theorem tendsto_semiAnalyticalHeatFlux_fourier_stiff (Jn gradT : E)
    {Δt ρ lam T : ℝ} (hΔt : 0 < Δt) (hρ : 0 < ρ) (hlam : 0 < lam) (hT : 0 < T) :
    Tendsto (fun α : ℝ ↦ ((α ^ 2 * T) / ρ) •
        semiAnalyticalStep Jn (Jn + Δt • (-gradT)) Δt (ρ * lam / (T * α ^ 2)))
      atTop (𝓝 (-lam • gradT)) := by
  have hτ_tendsto : Tendsto (fun α : ℝ ↦ ρ * lam / (T * α ^ 2)) atTop (𝓝 0) := by
    have hden : Tendsto (fun α : ℝ ↦ T * α ^ 2) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hT).mpr (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    exact tendsto_const_nhds.div_atTop hden
  have hτ_within :
      Tendsto (fun α : ℝ ↦ ρ * lam / (T * α ^ 2)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_tendsto ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact Set.mem_Ioi.mpr (by positivity)
  have hbase := (tendsto_inv_smul_semiAnalyticalStep_stiff Jn (-gradT) hΔt).comp hτ_within
  have hscaled := hbase.const_smul lam
  have htarget : lam • (-gradT) = -lam • gradT := by module
  rw [htarget] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  simp only [Function.comp_apply, smul_smul]
  congr 1
  field_simp [hρ.ne', hlam.ne', hT.ne', hα.ne']

end NormedSpace

end Papers.arxiv_2403_01847
