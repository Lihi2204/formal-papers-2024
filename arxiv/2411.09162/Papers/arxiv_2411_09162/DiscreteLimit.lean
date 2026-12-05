module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Redle, Michael Herty, "An
   Asymptotic-Preserving Scheme for Isentropic Flow in Pipe Networks", arXiv:2411.09162,
   https://arxiv.org/abs/2411.09162v1, DOI: https://doi.org/10.3934/nhm.2025013. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2411_09162.AsymptoticHierarchy
public import Papers.arxiv_2411_09162.JunctionLimit

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete Low-Mach / High-Friction Limit and T-Junction Convergence Tests

This module formalizes Sections 3.6 and 4 of Michael Redle and
Michael Herty, *An Asymptotic-Preserving Scheme for Isentropic Flow in Pipe Networks*, *Networks
and Heterogeneous Media* **20**(1) (2025), 254–285 (`arXiv:2411.09162v1`):

1. **Discrete low-Mach / high-friction limit (`\label{sec3.6}`, `\eqref{eq:A_discrete}`)**:
   exact rescaled discrete momentum identity `mul_eps_sq_div_dt_discreteMomentumUpdate` for the
   fully discrete update `discreteMomentumUpdate` with semi-implicit friction factor `imexPsi`
   (retaining the $|u_j^n|$ factor from `\eqref{eq:psi}`), automatic convergence
   `tendsto_discreteMomentumUpdate_limit` as $\varepsilon \to 0^+$ when $u_j^{(0),n} \neq 0$,
   limiting discrete Darcy–Weisbach balance `discrete_limit_momentum_balance_of_tendsto`,
   self-contained second-order central-difference error bound `abs_centralDiff_sub_deriv_le` and
   first-order time-lag bound `abs_sub_le_mul_dt`, sharp $\mathcal{O}(\Delta t + \Delta x^2)$
   asymptotic-state preservation bound `abs_discrete_limit_darcyWeisbach_residual_le`, agreement
   with the printed linear-friction expression when $|u| = 1$, and a smooth strictly subsonic
   steady-flow counterexample `exists_subsonic_discrete_limit_linear_friction_discrepancy`
   demonstrating why omitting $|u|$ in lines 1087 and 1102–1121 leaves a nonzero $\mathcal{O}(1)$
   residual when $0 < |u| \neq 1$.
2. **T-junction specializations, Example 1 initial profile, discrete $L^1$ metric, and Runge
   experimental convergence rate**:
   explicit characterizations of `IsJunctionMassConserved` and `IsEqualJunctionPressure` for
   1-to-2 ($m = 1, K = 3$) and 2-to-1 ($m = 2, K = 3$) T-junctions, the smooth Example 1 ingoing
   initial density profile `example1IngoingRho` with range $[0.9, 1.1]$ and global continuity, the
   uniform-grid discrete $L^1$ pseudometric `l1GridDist`, and the Runge convergence-rate formula
   `rungeConvergenceRate` with exact recovery of power-law order $p$.

## Main declarations

* `ConservationLaw.PipeNetwork.mul_eps_sq_div_dt_discreteMomentumUpdate`,
  `ConservationLaw.PipeNetwork.tendsto_discreteMomentumUpdate_limit`,
  `ConservationLaw.PipeNetwork.discrete_limit_momentum_balance_of_tendsto`: exact rescaled
  fully discrete momentum equation and $\varepsilon \to 0^+$ low-Mach / high-friction limit.
* `ConservationLaw.PipeNetwork.abs_centralDiff_sub_deriv_le`,
  `ConservationLaw.PipeNetwork.abs_discrete_limit_darcyWeisbach_residual_le`: self-contained
  $\mathcal{O}(\Delta x^2)$ central-difference bound and $\mathcal{O}(\Delta t + \Delta x^2)$
  asymptotic-state preservation estimate.
* `ConservationLaw.PipeNetwork.darcyWeisbach_residual_eq_verbatim_of_abs_eq_one`,
  `ConservationLaw.PipeNetwork.exists_subsonic_discrete_limit_linear_friction_discrepancy`:
  unit-speed agreement and smooth subsonic steady-flow counterexample for the omitted $|u|$ factor
  in Section 3.6.
* `ConservationLaw.PipeNetwork.isJunctionMassConserved_oneToTwo_iff`,
  `ConservationLaw.PipeNetwork.isEqualJunctionPressure_oneToTwo_iff`,
  `ConservationLaw.PipeNetwork.isJunctionMassConserved_twoToOne_iff`,
  `ConservationLaw.PipeNetwork.isEqualJunctionPressure_twoToOne_iff`,
  `ConservationLaw.PipeNetwork.example1IngoingRho`,
  `ConservationLaw.PipeNetwork.continuous_example1IngoingRho`,
  `ConservationLaw.PipeNetwork.l1GridDist`,
  `ConservationLaw.PipeNetwork.rungeConvergenceRate`,
  `ConservationLaw.PipeNetwork.rungeConvergenceRate_power_law`: Section 4 T-junctions and
  convergence-test infrastructure.

## Source correspondence

* Section 3.6 (`\label{sec3.6}`, `\eqref{eq:A_discrete}`, lines 1071–1128):
  `mul_eps_sq_div_dt_discreteMomentumUpdate`, `tendsto_discreteMomentumUpdate_limit`,
  `discrete_limit_momentum_balance_of_tendsto`, `abs_discrete_limit_darcyWeisbach_residual_le`,
  `darcyWeisbach_residual_eq_verbatim_of_abs_eq_one`,
  `exists_subsonic_discrete_limit_linear_friction_discrepancy`.
* Section 4 (`\label{sec4}`, lines 1136–1201):
  `isJunctionMassConserved_oneToTwo_iff`, `isEqualJunctionPressure_oneToTwo_iff`,
  `isJunctionMassConserved_twoToOne_iff`, `isEqualJunctionPressure_twoToOne_iff`,
  `example1IngoingRho`, `example1IngoingRho_mem_Icc`, `continuous_example1IngoingRho`,
  `l1GridDist`, `rungeConvergenceRate`, `rungeConvergenceRate_power_law`.
  (Example 3's $\varepsilon \to 0^+$ explicit-to-AP step-count blowup is proved in
  `Papers.arxiv_2411_09162.Discretization.tendsto_explicit_to_ap_step_ratio_atTop`.)

## Formalization Notes

* In Section 3.6 (`\label{sec3.6}`, `main.tex` lines 1087 and 1102–1121), expanding
  $\Psi_j^n = 1 + \Delta t \frac{C_\delta \kappa}{2\varepsilon^2} |u_j^n|$ from `\eqref{eq:psi}`
  into `\eqref{eq:discrete_ru}` omits the $|u|$ factor (and line 1087 also omits the spatial
  derivative subscript on $(\bar{\rho}_j^{(0),n+1})^\gamma$), printing a linear friction term
  $\frac{C_\delta \kappa}{2} \bar{\rho}_j^{(0),n+1} u_j^{(0),n+1}$ rather than the quadratic
  Darcy–Weisbach friction term
  $\frac{C_\delta \kappa}{2} \bar{\rho}_j^{(0),n+1} u_j^{(0),n+1} |u_j^{(0),n+1}|$. Both coincide
  when $|u| = 1$ (`darcyWeisbach_residual_eq_verbatim_of_abs_eq_one`), while for $0 < |u| \neq 1$
  the smooth subsonic steady flow in `exists_subsonic_discrete_limit_linear_friction_discrepancy`
  has nonzero $\mathcal{O}(1)$ residual under the linear expression; see
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter NumericalAnalysis.FiniteVolume Set Topology
open scoped BigOperators

namespace ConservationLaw.PipeNetwork

/-! ### 1. Discrete Low-Mach / High-Friction Limit (`\label{sec3.6}`, `\eqref{eq:A_discrete}`) -/

section DiscreteLowMachLimit

private lemma centralDiff_sub_fn (dx : ℝ) (f g : ℤ → ℝ) (j : ℤ) :
    centralDiff dx (fun k ↦ f k - g k) j = centralDiff dx f j - centralDiff dx g j := by
  rw [centralDiff_def, centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma centralDiff_add_fn (dx : ℝ) (f g : ℤ → ℝ) (j : ℤ) :
    centralDiff dx (fun k ↦ f k + g k) j = centralDiff dx f j + centralDiff dx g j := by
  rw [centralDiff_def, centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma centralDiff_mul_const_fn (dx c : ℝ) (f : ℤ → ℝ) (j : ℤ) :
    centralDiff dx (fun k ↦ c * f k) j = c * centralDiff dx f j := by
  rw [centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul]
  ring

private lemma centralDiff_div_const_fn (dx c : ℝ) (f : ℤ → ℝ) (j : ℤ) :
    centralDiff dx (fun k ↦ f k / c) j = centralDiff dx f j / c := by
  rw [centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul]
  ring

/-- Raw rescaled discrete momentum equation:
$\frac{\varepsilon^2}{\Delta t}\left((\overline{\rho u})_j^n + \Delta t\,\mathcal{R}_j^{\rho u, n}
- \frac{a^n \Delta t}{\varepsilon^2} D_x \bar{\rho}_j^{n+1} -
\Psi_j^n (\overline{\rho u})_j^{n+1}\right) = 0$. -/
theorem mul_eps_sq_div_dt_discreteMomentumUpdate_raw {dt Cδ κ : ℝ} (hdt : 0 ≤ dt) (hC : 0 ≤ Cδ)
    (hκ : 0 ≤ κ) (dx ε a uCurrJ qCurrJ resMomJ : ℝ) (ρNext : ℤ → ℝ) (j : ℤ) :
    (ε ^ 2 / dt) *
      (qCurrJ + dt * resMomJ - (a * dt / ε ^ 2) * centralDiff dx ρNext j -
        imexPsi dt Cδ κ ε uCurrJ *
          discreteMomentumUpdate dt dx ε a (imexPsi dt Cδ κ ε uCurrJ) qCurrJ resMomJ ρNext j) =
      0 := by
  have hpsi : imexPsi dt Cδ κ ε uCurrJ ≠ 0 := imexPsi_ne_zero hdt hC hκ ε uCurrJ
  rw [discreteMomentumUpdate_def]
  field_simp [hpsi]
  ring

/-- **Exact rescaled fully discrete momentum identity**: substituting
$\mathcal{R}_j^{\rho u, n} = -D_x \widetilde{F}^{\rho u}(\bm{U}_j^n) -
C_1 \frac{\Delta x^2}{\varepsilon^2}$ and $\Psi_j^n = 1 + \Delta t \frac{C_\delta \kappa}{2
\varepsilon^2} |u_j^n|$ into `discreteMomentumUpdate` yields
$$\varepsilon^2 \left[\frac{q_j^n - q_j^{n+1}}{\Delta t} - D_x(\rho u^2)_j^n\right]
- D_x(p(\bar{\rho}_j^n) - a^n \bar{\rho}_j^n) - a^n D_x \bar{\rho}_j^{n+1}
- \frac{C_\delta \kappa}{2} |u_j^n|\, q_j^{n+1} = C_1 \Delta x^2,$$
retaining the $|u_j^n|$ factor from `imexPsi`. -/
theorem mul_eps_sq_div_dt_discreteMomentumUpdate {γ dt dx Cδ κ ε a C₁ : ℝ} (hdt : 0 < dt)
    (hC : 0 ≤ Cδ) (hκ : 0 ≤ κ) (hε : ε ≠ 0) (ρCurr uCurr qCurr ρNext : ℤ → ℝ) (j : ℤ) :
    let resMomJ :=
      -centralDiff dx (fun k ↦ slowMomentumFlux γ ε a (ρCurr k) (uCurr k)) j -
        C₁ * dx ^ 2 / ε ^ 2
    let qNextJ :=
      discreteMomentumUpdate dt dx ε a (imexPsi dt Cδ κ ε (uCurr j)) (qCurr j) resMomJ ρNext j
    ε ^ 2 * ((qCurr j - qNextJ) / dt - centralDiff dx (fun k ↦ ρCurr k * uCurr k ^ 2) j) -
      centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr k) - a * ρCurr k) j -
      a * centralDiff dx ρNext j -
      (Cδ * κ / 2) * |uCurr j| * qNextJ = C₁ * dx ^ 2 := by
  intro resMomJ qNextJ
  have hraw := mul_eps_sq_div_dt_discreteMomentumUpdate_raw hdt.le hC hκ dx ε a (uCurr j) (qCurr j)
    resMomJ ρNext j
  have hflux : centralDiff dx (fun k ↦ slowMomentumFlux γ ε a (ρCurr k) (uCurr k)) j =
      centralDiff dx (fun k ↦ ρCurr k * uCurr k ^ 2) j +
        centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr k) - a * ρCurr k) j / ε ^ 2 := by
    simp only [slowMomentumFlux_def]
    rw [centralDiff_add_fn, centralDiff_div_const_fn]
  have halg : ∀ qVal : ℝ,
      (ε ^ 2 / dt) *
        (qCurr j + dt * resMomJ - (a * dt / ε ^ 2) * centralDiff dx ρNext j -
          imexPsi dt Cδ κ ε (uCurr j) * qVal) =
      (ε ^ 2 * ((qCurr j - qVal) / dt - centralDiff dx (fun k ↦ ρCurr k * uCurr k ^ 2) j) -
        centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr k) - a * ρCurr k) j -
        a * centralDiff dx ρNext j -
        (Cδ * κ / 2) * |uCurr j| * qVal) - C₁ * dx ^ 2 := fun qVal ↦ by
    dsimp only [resMomJ]
    rw [hflux, imexPsi_def]
    field_simp [hdt.ne', hε]
    ring
  have hspec := halg qNextJ
  dsimp only [qNextJ] at hraw hspec ⊢
  linarith

/-- **Automatic low-Mach / high-friction convergence of `discreteMomentumUpdate`** as
$\varepsilon \to 0^+$ when $u_j^{(0),n} \neq 0$, $\Delta t > 0$, $C_\delta > 0$, and $\kappa > 0$:
when the discrete variables converge on the local three-cell stencil $\{j - 1, j, j + 1\}$, the
updated discrete momentum converges directly to the limiting Darcy–Weisbach balance value. -/
theorem tendsto_discreteMomentumUpdate_limit {γ dt dx Cδ κ : ℝ} (hdt : 0 < dt) (hC : 0 < Cδ)
    (hκ : 0 < κ) {ρCurr uCurr qCurr ρNext : ℝ → ℤ → ℝ} {a C₁ : ℝ → ℝ}
    {ρ0Curr u0Curr q0Curr ρ0Next : ℤ → ℝ} {a0 C₁0 : ℝ} {j : ℤ}
    (hρ0_m : 0 < ρ0Curr (j - 1)) (hρ0_p : 0 < ρ0Curr (j + 1))
    (hu0_ne : u0Curr j ≠ 0)
    (hρCurr : ∀ k, Tendsto (fun ε ↦ ρCurr ε k) (nhdsWithin 0 (Ioi 0)) (nhds (ρ0Curr k)))
    (huCurr : ∀ k, Tendsto (fun ε ↦ uCurr ε k) (nhdsWithin 0 (Ioi 0)) (nhds (u0Curr k)))
    (hqCurr : Tendsto (fun ε ↦ qCurr ε j) (nhdsWithin 0 (Ioi 0)) (nhds (q0Curr j)))
    (hρNext : ∀ k, Tendsto (fun ε ↦ ρNext ε k) (nhdsWithin 0 (Ioi 0)) (nhds (ρ0Next k)))
    (ha : Tendsto a (nhdsWithin 0 (Ioi 0)) (nhds a0))
    (hC₁ : Tendsto C₁ (nhdsWithin 0 (Ioi 0)) (nhds C₁0)) :
    Tendsto
      (fun ε ↦ discreteMomentumUpdate dt dx ε (a ε) (imexPsi dt Cδ κ ε (uCurr ε j)) (qCurr ε j)
        (-centralDiff dx (fun k ↦ slowMomentumFlux γ ε (a ε) (ρCurr ε k) (uCurr ε k)) j -
          C₁ ε * dx ^ 2 / ε ^ 2) (ρNext ε) j)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((-centralDiff dx (fun k ↦ isentropicPressure γ (ρ0Curr k)) j +
        a0 * centralDiff dx (fun k ↦ ρ0Curr k - ρ0Next k) j - C₁0 * dx ^ 2) /
          ((Cδ * κ / 2) * |u0Curr j|))) := by
  have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hp_m : Tendsto (fun ε ↦ isentropicPressure γ (ρCurr ε (j - 1)))
      (nhdsWithin 0 (Ioi 0)) (nhds (isentropicPressure γ (ρ0Curr (j - 1)))) :=
    (hasDerivAt_isentropicPressure hρ0_m).continuousAt.tendsto.comp (hρCurr (j - 1))
  have hp_p : Tendsto (fun ε ↦ isentropicPressure γ (ρCurr ε (j + 1)))
      (nhdsWithin 0 (Ioi 0)) (nhds (isentropicPressure γ (ρ0Curr (j + 1)))) :=
    (hasDerivAt_isentropicPressure hρ0_p).continuousAt.tendsto.comp (hρCurr (j + 1))
  have hcd_p : Tendsto (fun ε ↦ centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr ε k)) j)
      (nhdsWithin 0 (Ioi 0))
      (nhds (centralDiff dx (fun k ↦ isentropicPressure γ (ρ0Curr k)) j)) := by
    simp only [centralDiff_def, smul_eq_mul]
    exact tendsto_const_nhds.mul (hp_p.sub hp_m)
  have hcd_ρu2 : Tendsto (fun ε ↦ centralDiff dx (fun k ↦ ρCurr ε k * uCurr ε k ^ 2) j)
      (nhdsWithin 0 (Ioi 0)) (nhds (centralDiff dx (fun k ↦ ρ0Curr k * u0Curr k ^ 2) j)) := by
    simp only [centralDiff_def, smul_eq_mul]
    exact tendsto_const_nhds.mul
      (((hρCurr (j + 1)).mul ((huCurr (j + 1)).pow 2)).sub
        ((hρCurr (j - 1)).mul ((huCurr (j - 1)).pow 2)))
  have hcd_ρCurr : Tendsto (fun ε ↦ centralDiff dx (ρCurr ε) j)
      (nhdsWithin 0 (Ioi 0)) (nhds (centralDiff dx ρ0Curr j)) := by
    simp only [centralDiff_def, smul_eq_mul]
    exact tendsto_const_nhds.mul ((hρCurr (j + 1)).sub (hρCurr (j - 1)))
  have hcd_ρNext : Tendsto (fun ε ↦ centralDiff dx (ρNext ε) j)
      (nhdsWithin 0 (Ioi 0)) (nhds (centralDiff dx ρ0Next j)) := by
    simp only [centralDiff_def, smul_eq_mul]
    exact tendsto_const_nhds.mul ((hρNext (j + 1)).sub (hρNext (j - 1)))
  let num : ℝ → ℝ := fun ε ↦
    ε ^ 2 * (qCurr ε j / dt - centralDiff dx (fun k ↦ ρCurr ε k * uCurr ε k ^ 2) j) -
      centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr ε k)) j +
      a ε * (centralDiff dx (ρCurr ε) j - centralDiff dx (ρNext ε) j) - C₁ ε * dx ^ 2
  let den : ℝ → ℝ := fun ε ↦ ε ^ 2 / dt + (Cδ * κ / 2) * |uCurr ε j|
  have hnum : Tendsto num (nhdsWithin 0 (Ioi 0))
      (nhds (-centralDiff dx (fun k ↦ isentropicPressure γ (ρ0Curr k)) j +
        a0 * centralDiff dx (fun k ↦ ρ0Curr k - ρ0Next k) j - C₁0 * dx ^ 2)) := by
    have ht1 : Tendsto
        (fun ε ↦ ε ^ 2 * (qCurr ε j / dt - centralDiff dx (fun k ↦ ρCurr ε k * uCurr ε k ^ 2) j))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hε2.mul ((hqCurr.div_const dt).sub hcd_ρu2)
    have ht := ((ht1.sub hcd_p).add (ha.mul (hcd_ρCurr.sub hcd_ρNext))).sub
      (hC₁.mul_const (dx ^ 2))
    rw [zero_sub, ← centralDiff_sub_fn] at ht
    exact ht
  have hden_lim : (Cδ * κ / 2) * |u0Curr j| ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hC.ne' hκ.ne') two_ne_zero) (abs_ne_zero.mpr hu0_ne)
  have hden : Tendsto den (nhdsWithin 0 (Ioi 0)) (nhds ((Cδ * κ / 2) * |u0Curr j|)) := by
    simpa using (hε2.div_const dt).add
      (tendsto_const_nhds.mul (continuous_abs.continuousAt.tendsto.comp (huCurr j)))
  refine (hnum.div hden hden_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε_pos
  have hε : ε ≠ 0 := (Set.mem_Ioi.mp hε_pos).ne'
  have hpsi : imexPsi dt Cδ κ ε (uCurr ε j) ≠ 0 :=
    imexPsi_ne_zero hdt.le hC.le hκ.le ε (uCurr ε j)
  have hden_pos : 0 < den ε := by
    dsimp [den]
    exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hε) hdt)
      (mul_nonneg (div_nonneg (mul_nonneg hC.le hκ.le) zero_le_two) (abs_nonneg _))
  have hflux : centralDiff dx (fun k ↦ slowMomentumFlux γ ε (a ε) (ρCurr ε k) (uCurr ε k)) j =
      centralDiff dx (fun k ↦ ρCurr ε k * uCurr ε k ^ 2) j +
        (centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr ε k)) j -
          a ε * centralDiff dx (ρCurr ε) j) / ε ^ 2 := by
    simp only [slowMomentumFlux_def]
    rw [centralDiff_add_fn, centralDiff_div_const_fn, centralDiff_sub_fn, centralDiff_mul_const_fn]
  rw [discreteMomentumUpdate_def, hflux, imexPsi_def]
  dsimp [num, den]
  field_simp [hdt.ne', hε, hpsi, hden_pos.ne']
  ring

/-- **Limiting discrete Darcy–Weisbach momentum equation**: for *any* limiting velocity
$u_j^{(0),n}$ (including $u_j^{(0),n} = 0$), if the discrete variables converge as
$\varepsilon \to 0^+$, then
$$D_x(p(\bar{\rho}_j^{(0),n})) + \frac{C_\delta \kappa}{2} |u_j^{(0),n}|\, q_j^{(0),n+1}
= a^{(0)} D_x(\bar{\rho}_j^{(0),n} - \bar{\rho}_j^{(0),n+1}) - C_1 \Delta x^2.$$ -/
theorem discrete_limit_momentum_balance_of_tendsto {γ dt dx Cδ κ : ℝ} (hdt : 0 < dt)
    (hC : 0 ≤ Cδ) (hκ : 0 ≤ κ) {ρCurr uCurr qCurr ρNext : ℝ → ℤ → ℝ} {a C₁ : ℝ → ℝ}
    {ρ0Curr u0Curr q0Curr ρ0Next : ℤ → ℝ} {q0NextJ a0 C₁0 : ℝ} {j : ℤ}
    (hρ0_m : 0 < ρ0Curr (j - 1)) (hρ0_p : 0 < ρ0Curr (j + 1))
    (hρCurr : ∀ k, Tendsto (fun ε ↦ ρCurr ε k) (nhdsWithin 0 (Ioi 0)) (nhds (ρ0Curr k)))
    (huCurr : ∀ k, Tendsto (fun ε ↦ uCurr ε k) (nhdsWithin 0 (Ioi 0)) (nhds (u0Curr k)))
    (hqCurr : Tendsto (fun ε ↦ qCurr ε j) (nhdsWithin 0 (Ioi 0)) (nhds (q0Curr j)))
    (hρNext : ∀ k, Tendsto (fun ε ↦ ρNext ε k) (nhdsWithin 0 (Ioi 0)) (nhds (ρ0Next k)))
    (ha : Tendsto a (nhdsWithin 0 (Ioi 0)) (nhds a0))
    (hC₁ : Tendsto C₁ (nhdsWithin 0 (Ioi 0)) (nhds C₁0))
    (hqNext : Tendsto
      (fun ε ↦ discreteMomentumUpdate dt dx ε (a ε) (imexPsi dt Cδ κ ε (uCurr ε j)) (qCurr ε j)
        (-centralDiff dx (fun k ↦ slowMomentumFlux γ ε (a ε) (ρCurr ε k) (uCurr ε k)) j -
          C₁ ε * dx ^ 2 / ε ^ 2) (ρNext ε) j)
      (nhdsWithin 0 (Ioi 0)) (nhds q0NextJ)) :
    centralDiff dx (fun k ↦ isentropicPressure γ (ρ0Curr k)) j +
      (Cδ * κ / 2) * |u0Curr j| * q0NextJ =
      a0 * centralDiff dx (fun k ↦ ρ0Curr k - ρ0Next k) j - C₁0 * dx ^ 2 := by
  let qNext : ℝ → ℝ := fun ε ↦
    discreteMomentumUpdate dt dx ε (a ε) (imexPsi dt Cδ κ ε (uCurr ε j)) (qCurr ε j)
      (-centralDiff dx (fun k ↦ slowMomentumFlux γ ε (a ε) (ρCurr ε k) (uCurr ε k)) j -
        C₁ ε * dx ^ 2 / ε ^ 2) (ρNext ε) j
  have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using
      ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hp_m : Tendsto (fun ε ↦ isentropicPressure γ (ρCurr ε (j - 1)))
      (nhdsWithin 0 (Ioi 0)) (nhds (isentropicPressure γ (ρ0Curr (j - 1)))) :=
    (hasDerivAt_isentropicPressure hρ0_m).continuousAt.tendsto.comp (hρCurr (j - 1))
  have hp_p : Tendsto (fun ε ↦ isentropicPressure γ (ρCurr ε (j + 1)))
      (nhdsWithin 0 (Ioi 0)) (nhds (isentropicPressure γ (ρ0Curr (j + 1)))) :=
    (hasDerivAt_isentropicPressure hρ0_p).continuousAt.tendsto.comp (hρCurr (j + 1))
  have hcd_pa : Tendsto
      (fun ε ↦ centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr ε k) - a ε * ρCurr ε k) j)
      (nhdsWithin 0 (Ioi 0))
      (nhds (centralDiff dx (fun k ↦ isentropicPressure γ (ρ0Curr k) - a0 * ρ0Curr k) j)) := by
    simp only [centralDiff_def, smul_eq_mul]
    exact tendsto_const_nhds.mul
      ((hp_p.sub (ha.mul (hρCurr (j + 1)))).sub (hp_m.sub (ha.mul (hρCurr (j - 1)))))
  have hcd_ρu2 : Tendsto (fun ε ↦ centralDiff dx (fun k ↦ ρCurr ε k * uCurr ε k ^ 2) j)
      (nhdsWithin 0 (Ioi 0)) (nhds (centralDiff dx (fun k ↦ ρ0Curr k * u0Curr k ^ 2) j)) := by
    simp only [centralDiff_def, smul_eq_mul]
    exact tendsto_const_nhds.mul
      (((hρCurr (j + 1)).mul ((huCurr (j + 1)).pow 2)).sub
        ((hρCurr (j - 1)).mul ((huCurr (j - 1)).pow 2)))
  have hcd_ρNext : Tendsto (fun ε ↦ centralDiff dx (ρNext ε) j)
      (nhdsWithin 0 (Ioi 0)) (nhds (centralDiff dx ρ0Next j)) := by
    simp only [centralDiff_def, smul_eq_mul]
    exact tendsto_const_nhds.mul ((hρNext (j + 1)).sub (hρNext (j - 1)))
  have ht1 : Tendsto
      (fun ε ↦ ε ^ 2 * ((qCurr ε j - qNext ε) / dt -
        centralDiff dx (fun k ↦ ρCurr ε k * uCurr ε k ^ 2) j))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hε2.mul (((hqCurr.sub hqNext).div_const dt).sub hcd_ρu2)
  have hlhs : Tendsto
      (fun ε ↦ ε ^ 2 * ((qCurr ε j - qNext ε) / dt -
          centralDiff dx (fun k ↦ ρCurr ε k * uCurr ε k ^ 2) j) -
        centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr ε k) - a ε * ρCurr ε k) j -
        a ε * centralDiff dx (ρNext ε) j -
        (Cδ * κ / 2) * |uCurr ε j| * qNext ε)
      (nhdsWithin 0 (Ioi 0))
      (nhds (0 - centralDiff dx (fun k ↦ isentropicPressure γ (ρ0Curr k) - a0 * ρ0Curr k) j -
        a0 * centralDiff dx ρ0Next j - (Cδ * κ / 2) * |u0Curr j| * q0NextJ)) :=
    ((ht1.sub hcd_pa).sub (ha.mul hcd_ρNext)).sub
      ((tendsto_const_nhds.mul (continuous_abs.continuousAt.tendsto.comp (huCurr j))).mul hqNext)
  have hrhs : Tendsto (fun ε ↦ C₁ ε * dx ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (C₁0 * dx ^ 2)) :=
    hC₁.mul_const (dx ^ 2)
  have hev : (fun ε ↦ ε ^ 2 * ((qCurr ε j - qNext ε) / dt -
          centralDiff dx (fun k ↦ ρCurr ε k * uCurr ε k ^ 2) j) -
        centralDiff dx (fun k ↦ isentropicPressure γ (ρCurr ε k) - a ε * ρCurr ε k) j -
        a ε * centralDiff dx (ρNext ε) j -
        (Cδ * κ / 2) * |uCurr ε j| * qNext ε) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun ε ↦ C₁ ε * dx ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε_pos
    exact mul_eps_sq_div_dt_discreteMomentumUpdate hdt hC hκ (Set.mem_Ioi.mp hε_pos).ne'
      (ρCurr ε) (uCurr ε) (qCurr ε) (ρNext ε) j
  have heq := tendsto_nhds_unique (hlhs.congr' hev) hrhs
  rw [centralDiff_sub_fn, centralDiff_mul_const_fn] at heq
  rw [centralDiff_sub_fn]
  linarith

/-- Self-contained first-order time-lag bound $|\psi(t + \Delta t) - \psi(t)| \le L \Delta t$ on
$[t, t + \Delta t]$ via the Mean Value Theorem. -/
theorem abs_sub_le_mul_dt {ψ ψ' : ℝ → ℝ} {t dt L : ℝ} (hdt : 0 ≤ dt)
    (hderiv : ∀ s ∈ Icc t (t + dt), HasDerivWithinAt ψ (ψ' s) (Icc t (t + dt)) s)
    (hbdd : ∀ s ∈ Icc t (t + dt), |ψ' s| ≤ L) :
    |ψ (t + dt) - ψ t| ≤ L * dt := by
  have hmv := (convex_Icc t (t + dt)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hbdd s hs)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg hdt] using hmv

/-- Self-contained second-order central-difference truncation bound
$|D_x f(x_j) - f'(x_j)| \le M_3 \Delta x^2$ for any three-times differentiable function $f$ on
$[x_j - \Delta x, x_j + \Delta x]$ with $|f'''| \le M_3$. -/
theorem abs_centralDiff_sub_deriv_le {f f' f'' f''' : ℝ → ℝ} {dx M₃ : ℝ} (hdx : 0 < dx)
    (j : ℤ)
    (hf1 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), HasDerivAt f (f' y) y)
    (hf2 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), HasDerivAt f' (f'' y) y)
    (hf3 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), HasDerivAt f'' (f''' y) y)
    (hbdd : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), |f''' y| ≤ M₃) :
    |centralDiff dx (fun k ↦ f (cellCenter dx k)) j - f' (cellCenter dx j)| ≤ M₃ * dx ^ 2 := by
  let x := cellCenter dx j
  have hmem_p : ∀ h ∈ Icc 0 dx, x + h ∈ Icc (x - dx) (x + dx) :=
    fun h hh ↦ ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hmem_m : ∀ h ∈ Icc 0 dx, x - h ∈ Icc (x - dx) (x + dx) :=
    fun h hh ↦ ⟨by linarith [hh.2], by linarith [hh.1]⟩
  let g₂ : ℝ → ℝ := fun h ↦ f'' (x + h) - f'' (x - h)
  let g₁ : ℝ → ℝ := fun h ↦ f' (x + h) + f' (x - h) - 2 * f' x
  let g₀ : ℝ → ℝ := fun h ↦ f (x + h) - f (x - h) - 2 * h * f' x
  have hg₂_deriv : ∀ h ∈ Icc 0 dx,
      HasDerivWithinAt g₂ (f''' (x + h) + f''' (x - h)) (Icc 0 dx) h := fun h hh ↦ by
    have hp := (hf3 (x + h) (hmem_p h hh)).comp h ((hasDerivAt_id h).const_add x)
    have hm := (hf3 (x - h) (hmem_m h hh)).comp h ((hasDerivAt_id h).const_sub x)
    exact (hp.sub hm).congr_deriv (by ring) |>.hasDerivWithinAt
  have hg₂_bdd : ∀ h ∈ Icc 0 dx, |g₂ h| ≤ (2 * M₃) * dx := fun h hh ↦ by
    have hmv := (convex_Icc 0 dx).norm_image_sub_le_of_norm_hasDerivWithin_le hg₂_deriv
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        calc |f''' (x + s) + f''' (x - s)|
            ≤ |f''' (x + s)| + |f''' (x - s)| := abs_add_le _ _
          _ ≤ M₃ + M₃ := add_le_add (hbdd _ (hmem_p s hs)) (hbdd _ (hmem_m s hs))
          _ = 2 * M₃ := by ring)
      ⟨le_rfl, hdx.le⟩ hh
    have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (hbdd x ⟨by linarith, by linarith⟩)
    simp only [g₂, add_zero, sub_zero, sub_self, Real.norm_eq_abs, abs_of_nonneg hh.1] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hh.2 (by linarith))
  have hg₁_deriv : ∀ h ∈ Icc 0 dx, HasDerivWithinAt g₁ (g₂ h) (Icc 0 dx) h := fun h hh ↦ by
    have hp := (hf2 (x + h) (hmem_p h hh)).comp h ((hasDerivAt_id h).const_add x)
    have hm := (hf2 (x - h) (hmem_m h hh)).comp h ((hasDerivAt_id h).const_sub x)
    exact ((hp.add hm).sub (hasDerivAt_const h (2 * f' x))).congr_deriv (by dsimp [g₂]; ring)
      |>.hasDerivWithinAt
  have hg₁_bdd : ∀ h ∈ Icc 0 dx, |g₁ h| ≤ 2 * M₃ * dx ^ 2 := fun h hh ↦ by
    have hmv := (convex_Icc 0 dx).norm_image_sub_le_of_norm_hasDerivWithin_le hg₁_deriv
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hg₂_bdd s hs)
      ⟨le_rfl, hdx.le⟩ hh
    have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (hbdd x ⟨by linarith, by linarith⟩)
    have h0 : g₁ 0 = 0 := by simp only [g₁, add_zero, sub_zero]; ring
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.1] at hmv
    have hle := hmv.trans (mul_le_mul_of_nonneg_left hh.2 (by positivity))
    linarith [show (2 * M₃ * dx) * dx = 2 * M₃ * dx ^ 2 by ring]
  have hg₀_deriv : ∀ h ∈ Icc 0 dx, HasDerivWithinAt g₀ (g₁ h) (Icc 0 dx) h := fun h hh ↦ by
    have hp := (hf1 (x + h) (hmem_p h hh)).comp h ((hasDerivAt_id h).const_add x)
    have hm := (hf1 (x - h) (hmem_m h hh)).comp h ((hasDerivAt_id h).const_sub x)
    have hlin := ((hasDerivAt_id h).const_mul (2 : ℝ)).mul_const (f' x)
    exact ((hp.sub hm).sub hlin).congr_deriv (by dsimp [g₁]; ring) |>.hasDerivWithinAt
  have hg₀_bdd : |g₀ dx| ≤ (2 * M₃ * dx ^ 2) * dx := by
    have hmv := (convex_Icc 0 dx).norm_image_sub_le_of_norm_hasDerivWithin_le hg₀_deriv
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hg₁_bdd s hs)
      ⟨le_rfl, hdx.le⟩ ⟨hdx.le, le_rfl⟩
    have h0 : g₀ 0 = 0 := by simp only [g₀, add_zero, sub_zero]; ring
    simpa [h0, Real.norm_eq_abs, abs_of_pos hdx] using hmv
  have hcell_p : cellCenter dx (j + 1) = x + dx := by
    rw [cellCenter_def, Int.cast_add, Int.cast_one]; dsimp [x]; rw [cellCenter_def]; ring
  have hcell_m : cellCenter dx (j - 1) = x - dx := by
    rw [cellCenter_def, Int.cast_sub, Int.cast_one]; dsimp [x]; rw [cellCenter_def]; ring
  have hcd_eq : centralDiff dx (fun k ↦ f (cellCenter dx k)) j - f' x = g₀ dx / (2 * dx) := by
    rw [centralDiff_def, smul_eq_mul, hcell_p, hcell_m]
    dsimp [g₀]
    field_simp [hdx.ne']
  rw [hcd_eq, abs_div, abs_of_pos (mul_pos two_pos hdx), div_le_iff₀ (mul_pos two_pos hdx)]
  linarith [hg₀_bdd]

/-- **Sharp $\mathcal{O}(\Delta t + \Delta x^2)$ asymptotic-state preservation bound**: if a smooth
leading-order state $(\rho^{(0)}, u^{(0)})$ satisfies the limiting discrete momentum balance
`discrete_limit_momentum_balance_of_tendsto` between $t^n = t$ and $t^{n+1} = t + \Delta t$, then
the continuous Darcy–Weisbach residual
$$\partial_x\bigl((\rho^{(0)})^\gamma\bigr)(t + \Delta t, x_j) +
\frac{C_\delta \kappa}{2} \rho^{(0)}(t + \Delta t, x_j)\, u^{(0)}(t + \Delta t, x_j)\,
|u^{(0)}(t + \Delta t, x_j)|$$
is bounded by $C (\Delta t + \Delta x^2)$ with explicit constants derived from spatial third
derivatives and temporal first derivatives. -/
theorem abs_discrete_limit_darcyWeisbach_residual_le {γ dt dx Cδ κ a0 C₁0 t : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) {ρ0 u0 : ℝ → ℝ → ℝ} {j : ℤ}
    {p' p'' p''' d' d'' d''' px_t ρx_t u_t : ℝ → ℝ}
    {Mp3 Md3 Lpx Lρx Lu : ℝ}
    (hbal :
      centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j +
        (Cδ * κ / 2) * |u0 t (cellCenter dx j)| *
          (ρ0 (t + dt) (cellCenter dx j) * u0 (t + dt) (cellCenter dx j)) =
      a0 * centralDiff dx (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
        C₁0 * dx ^ 2)
    (hρ_pos : ∀ s ∈ Icc t (t + dt), 0 < ρ0 s (cellCenter dx j))
    (hρ_x : ∀ s ∈ Icc t (t + dt), DifferentiableAt ℝ (fun x ↦ ρ0 s x) (cellCenter dx j))
    (hp1 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx),
      HasDerivAt (fun x ↦ isentropicPressure γ (ρ0 t x)) (p' y) y)
    (hp2 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), HasDerivAt p' (p'' y) y)
    (hp3 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), HasDerivAt p'' (p''' y) y)
    (hp_bdd : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), |p''' y| ≤ Mp3)
    (hd1 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx),
      HasDerivAt (fun x ↦ ρ0 t x - ρ0 (t + dt) x) (d' y) y)
    (hd2 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), HasDerivAt d' (d'' y) y)
    (hd3 : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), HasDerivAt d'' (d''' y) y)
    (hd_bdd : ∀ y ∈ Icc (cellCenter dx j - dx) (cellCenter dx j + dx), |d''' y| ≤ Md3)
    (hpx_t : ∀ s ∈ Icc t (t + dt),
      HasDerivWithinAt (fun s ↦ deriv (fun x ↦ isentropicPressure γ (ρ0 s x)) (cellCenter dx j))
        (px_t s) (Icc t (t + dt)) s)
    (hpx_bdd : ∀ s ∈ Icc t (t + dt), |px_t s| ≤ Lpx)
    (hρx_t : ∀ s ∈ Icc t (t + dt),
      HasDerivWithinAt (fun s ↦ deriv (fun x ↦ ρ0 s x) (cellCenter dx j))
        (ρx_t s) (Icc t (t + dt)) s)
    (hρx_bdd : ∀ s ∈ Icc t (t + dt), |ρx_t s| ≤ Lρx)
    (hu_t : ∀ s ∈ Icc t (t + dt),
      HasDerivWithinAt (fun s ↦ u0 s (cellCenter dx j)) (u_t s) (Icc t (t + dt)) s)
    (hu_bdd : ∀ s ∈ Icc t (t + dt), |u_t s| ≤ Lu) :
    let xj := cellCenter dx j
    let qNext0 := ρ0 (t + dt) xj * u0 (t + dt) xj
    let C_dt := Lpx + |a0| * Lρx + (|Cδ * κ| / 2) * |qNext0| * Lu
    let C_dx := Mp3 + |a0| * Md3 + |C₁0|
    (∀ s ∈ Icc t (t + dt),
      DifferentiableAt ℝ (fun x ↦ isentropicPressure γ (ρ0 s x)) xj) ∧
    |deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj +
      (Cδ * κ / 2) * ρ0 (t + dt) xj * u0 (t + dt) xj * (|u0 (t + dt) xj|)| ≤
      max C_dt C_dx * (dt + dx ^ 2) := by
  intro xj qNext0 C_dt C_dx
  have hdiff_p : ∀ s ∈ Icc t (t + dt),
      DifferentiableAt ℝ (fun x ↦ isentropicPressure γ (ρ0 s x)) xj := fun s hs ↦ by
    have hd := ((hasDerivAt_isentropicPressure (γ := γ) (hρ_pos s hs)).comp xj
      (hρ_x s hs).hasDerivAt).differentiableAt
    rwa [Function.comp_def] at hd
  refine ⟨hdiff_p, ?_⟩
  have hx_mem : xj ∈ Icc (xj - dx) (xj + dx) := ⟨by linarith, by linarith⟩
  have hp'_eq : deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj = p' xj :=
    (hp1 xj hx_mem).deriv
  have hd_at_xj : d' xj =
      deriv (fun x ↦ ρ0 t x) xj - deriv (fun x ↦ ρ0 (t + dt) x) xj :=
    (hd1 xj hx_mem).deriv.symm.trans
      (deriv_fun_sub (hρ_x t ⟨le_rfl, by linarith⟩) (hρ_x (t + dt) ⟨by linarith, le_rfl⟩))
  have hcd_p := abs_centralDiff_sub_deriv_le hdx j hp1 hp2 hp3 hp_bdd
  have hcd_d := abs_centralDiff_sub_deriv_le hdx j hd1 hd2 hd3 hd_bdd
  have hlag_p := abs_sub_le_mul_dt hdt.le hpx_t hpx_bdd
  have hlag_ρ := abs_sub_le_mul_dt hdt.le hρx_t hρx_bdd
  have hlag_u := abs_sub_le_mul_dt hdt.le hu_t hu_bdd
  change |centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j - p' xj| ≤
    Mp3 * dx ^ 2 at hcd_p
  change |centralDiff dx (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
    d' xj| ≤ Md3 * dx ^ 2 at hcd_d
  rw [← hp'_eq] at hcd_p
  rw [hd_at_xj] at hcd_d
  have hdecomp :
      deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj +
        (Cδ * κ / 2) * ρ0 (t + dt) xj * u0 (t + dt) xj * |u0 (t + dt) xj| =
      (deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj -
          deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj) +
        (deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj -
          centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j) +
        a0 * (centralDiff dx (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
          (deriv (fun x ↦ ρ0 t x) xj - deriv (fun x ↦ ρ0 (t + dt) x) xj)) -
        a0 * (deriv (fun x ↦ ρ0 (t + dt) x) xj - deriv (fun x ↦ ρ0 t x) xj) -
        C₁0 * dx ^ 2 +
        (Cδ * κ / 2) * qNext0 * (|u0 (t + dt) xj| - |u0 t xj|) := by
    dsimp [qNext0]
    linarith [hbal]
  have habs_u : |(|u0 (t + dt) xj| - |u0 t xj|)| ≤ Lu * dt :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans hlag_u
  have h1 : |deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj -
      centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j| ≤ Mp3 * dx ^ 2 := by
    rwa [abs_sub_comm]
  have h2 : |a0 * (centralDiff dx
        (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
      (deriv (fun x ↦ ρ0 t x) xj - deriv (fun x ↦ ρ0 (t + dt) x) xj))| ≤
      |a0| * Md3 * dx ^ 2 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcd_d (abs_nonneg a0)
  have h3 : |a0 * (deriv (fun x ↦ ρ0 (t + dt) x) xj - deriv (fun x ↦ ρ0 t x) xj)| ≤
      |a0| * Lρx * dt := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlag_ρ (abs_nonneg a0)
  have h4 : |C₁0 * dx ^ 2| ≤ |C₁0| * dx ^ 2 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hdx)]
  have h5 : |(Cδ * κ / 2) * qNext0 * (|u0 (t + dt) xj| - |u0 t xj|)| ≤
      (|Cδ * κ| / 2) * |qNext0| * Lu * dt := by
    rw [abs_mul, abs_mul, abs_div, Nat.abs_ofNat, mul_assoc ((|Cδ * κ| / 2) * |qNext0|)]
    exact mul_le_mul_of_nonneg_left habs_u (by positivity)
  have hsum :
      |deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj +
        (Cδ * κ / 2) * ρ0 (t + dt) xj * u0 (t + dt) xj * (|u0 (t + dt) xj|)| ≤
        C_dt * dt + C_dx * dx ^ 2 := by
    rw [hdecomp]
    calc _ ≤ |deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj -
              deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj| +
            |deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj -
              centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j| +
            |a0 * (centralDiff dx
                (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
              (deriv (fun x ↦ ρ0 t x) xj - deriv (fun x ↦ ρ0 (t + dt) x) xj))| +
            |a0 * (deriv (fun x ↦ ρ0 (t + dt) x) xj - deriv (fun x ↦ ρ0 t x) xj)| +
            |C₁0 * dx ^ 2| +
            |(Cδ * κ / 2) * qNext0 * (|u0 (t + dt) xj| - |u0 t xj|)| := by
              linarith [abs_add_le
                  ((deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj -
                      deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj) +
                    (deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj -
                      centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j) +
                    a0 * (centralDiff dx
                        (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
                      (deriv (fun x ↦ ρ0 t x) xj - deriv (fun x ↦ ρ0 (t + dt) x) xj)) -
                    a0 * (deriv (fun x ↦ ρ0 (t + dt) x) xj - deriv (fun x ↦ ρ0 t x) xj) -
                    C₁0 * dx ^ 2)
                  ((Cδ * κ / 2) * qNext0 * (|u0 (t + dt) xj| - |u0 t xj|)),
                abs_sub
                  ((deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj -
                      deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj) +
                    (deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj -
                      centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j) +
                    a0 * (centralDiff dx
                        (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
                      (deriv (fun x ↦ ρ0 t x) xj - deriv (fun x ↦ ρ0 (t + dt) x) xj)) -
                    a0 * (deriv (fun x ↦ ρ0 (t + dt) x) xj - deriv (fun x ↦ ρ0 t x) xj))
                  (C₁0 * dx ^ 2),
                abs_sub
                  ((deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj -
                      deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj) +
                    (deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj -
                      centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j) +
                    a0 * (centralDiff dx
                        (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
                      (deriv (fun x ↦ ρ0 t x) xj - deriv (fun x ↦ ρ0 (t + dt) x) xj)))
                  (a0 * (deriv (fun x ↦ ρ0 (t + dt) x) xj - deriv (fun x ↦ ρ0 t x) xj)),
                abs_add_le
                  ((deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj -
                      deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj) +
                    (deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj -
                      centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j))
                  (a0 * (centralDiff dx
                      (fun k ↦ ρ0 t (cellCenter dx k) - ρ0 (t + dt) (cellCenter dx k)) j -
                    (deriv (fun x ↦ ρ0 t x) xj - deriv (fun x ↦ ρ0 (t + dt) x) xj))),
                abs_add_le
                  (deriv (fun x ↦ isentropicPressure γ (ρ0 (t + dt) x)) xj -
                    deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj)
                  (deriv (fun x ↦ isentropicPressure γ (ρ0 t x)) xj -
                    centralDiff dx (fun k ↦ isentropicPressure γ (ρ0 t (cellCenter dx k))) j)]
      _ ≤ Lpx * dt + Mp3 * dx ^ 2 + |a0| * Md3 * dx ^ 2 + |a0| * Lρx * dt + |C₁0| * dx ^ 2 +
            (|Cδ * κ| / 2) * |qNext0| * Lu * dt := by
              linarith [hlag_p, h1, h2, h3, h4, h5]
      _ = C_dt * dt + C_dx * dx ^ 2 := by dsimp [C_dt, C_dx]; ring
  calc _ ≤ C_dt * dt + C_dx * dx ^ 2 := hsum
    _ ≤ max C_dt C_dx * dt + max C_dt C_dx * dx ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hdt.le)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg dx))
    _ = max C_dt C_dx * (dt + dx ^ 2) := by ring

/-- When $|u| = 1$, the quadratic Darcy–Weisbach friction expression coincides with the linear
friction expression $\mathrm{px} + \frac{C_\delta \kappa}{2} \rho u$. -/
theorem darcyWeisbach_residual_eq_verbatim_of_abs_eq_one {px Cδ κ ρ u : ℝ} (hu : |u| = 1) :
    px + (Cδ * κ / 2) * ρ * u * |u| = px + (Cδ * κ / 2) * ρ * u := by
  rw [hu, mul_one]

/-- **Smooth subsonic steady-flow counterexample for linear-friction truncation**: for
$\gamma = 5/3 > 1$, $C_\delta = 1 > 0$, $\kappa = 1 > 0$, there exists a smooth positive strictly
subsonic steady pipe state $(\rho^{(0)}, u^{(0)})$ on $[-1, 1]$ with subcharacteristic parameter
$a_0 = \min_{x \in [-1, 1]} p'(\rho^{(0)}(x)) = p'(\rho^{(0)}(1)) = \frac{5}{3}(4/5)^{1/4} > 0$,
satisfying `IsAdmissibleSubsonicState`, `IsStrictlySubsonicState`, `IsLeadingMassConservation`, and
`IsLeadingDarcyWeisbachBalance` across all $x \in [-1, 1]$ and $\varepsilon \in (0, 1]$, such that:
1. on every uniform mesh $\Delta x \in (0, 1]$ and $\Delta t > 0$ (with $C_1 = 0$), the actual
   discrete low-Mach limit $\lim_{\varepsilon \to 0^+} q_0^{n+1}(\varepsilon)$ of
   `discreteMomentumUpdate` at cell $j = 0$ ($x_0 = 0$) converges as $\Delta x \to 0^+$ to the exact
   steady momentum $\rho^{(0)}(0)\,u^{(0)}(0) = 1/2$, and its quadratic Darcy–Weisbach residual
   vanishes identically;
2. the linear-friction expression
   $\partial_x((\rho^{(0)})^\gamma)(0) + \frac{C_\delta \kappa}{2} \rho^{(0)}(0)\,u^{(0)}(0)$
   evaluates to $1/8 \neq 0$, so for every $C \ge 0$ there exist $\Delta t > 0$ and $\Delta x > 0$
   violating a $C(\Delta t + \Delta x^2)$ bound on that linear expression. -/
theorem exists_subsonic_discrete_limit_linear_friction_discrepancy :
    ∃ (a0 : ℝ) (ρ0 u0 : ℝ → ℝ),
      0 < a0 ∧ a0 = isentropicPressureDeriv (5 / 3) (ρ0 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 < ρ0 x ∧ 0 < u0 x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) 1,
        IsAdmissibleSubsonicState (5 / 3) ε (ρ0 x) (u0 x) ∧
          IsStrictlySubsonicState (5 / 3) ε (ρ0 x) (u0 x) ∧
          a0 ≤ isentropicPressureDeriv (5 / 3) (ρ0 x)) ∧
      IsLeadingMassConservation (fun _ x ↦ ρ0 x) (fun _ x ↦ u0 x) (univ ×ˢ Icc (-1 : ℝ) 1) ∧
      IsLeadingDarcyWeisbachBalance (5 / 3) 1 1 (fun _ x ↦ ρ0 x) (fun _ x ↦ u0 x)
        (univ ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ dt > 0, ∀ dx ∈ Ioc (0 : ℝ) 1,
        Tendsto
          (fun ε ↦ discreteMomentumUpdate dt dx ε a0
            (imexPsi dt 1 1 ε (u0 (cellCenter dx 0)))
            (ρ0 (cellCenter dx 0) * u0 (cellCenter dx 0))
            (-centralDiff dx
              (fun k ↦ slowMomentumFlux (5 / 3) ε a0
                (ρ0 (cellCenter dx k)) (u0 (cellCenter dx k))) 0 - 0 * dx ^ 2 / ε ^ 2)
            (fun k ↦ ρ0 (cellCenter dx k)) 0)
          (nhdsWithin 0 (Ioi 0))
          (nhds ((-centralDiff dx
            (fun k ↦ isentropicPressure (5 / 3) (ρ0 (cellCenter dx k))) 0) /
              ((1 * 1 / 2) * |u0 (cellCenter dx 0)|)))) ∧
      Tendsto
        (fun dx ↦ (-centralDiff dx
          (fun k ↦ isentropicPressure (5 / 3) (ρ0 (cellCenter dx k))) 0) /
            ((1 * 1 / 2) * |u0 (cellCenter dx 0)|))
        (nhdsWithin 0 (Ioi 0)) (nhds (ρ0 0 * u0 0)) ∧
      deriv (fun x ↦ isentropicPressure (5 / 3) (ρ0 x)) 0 +
        (1 * 1 / 2) * ρ0 0 * u0 0 * |u0 0| = 0 ∧
      deriv (fun x ↦ isentropicPressure (5 / 3) (ρ0 x)) 0 +
        (1 * 1 / 2) * ρ0 0 * u0 0 = 1 / 8 ∧
      (∀ C ≥ 0, ∃ dt > 0, ∃ dx > 0,
        C * (dt + dx ^ 2) <
          |deriv (fun x ↦ isentropicPressure (5 / 3) (ρ0 x)) (cellCenter dx 0) +
            (1 * 1 / 2) * ρ0 (cellCenter dx 0) * u0 (cellCenter dx 0)|) := by
  let ρ0 : ℝ → ℝ := fun x ↦ (1 - x / 5) ^ (3 / 8 : ℝ)
  let u0 : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (1 - x / 5) ^ (-(3 / 8 : ℝ))
  let a0 : ℝ := isentropicPressureDeriv (5 / 3) (ρ0 1)
  have hbase_pos : ∀ x : ℝ, x < 5 → 0 < 1 - x / 5 := fun x hx ↦ by linarith
  have hρ0_one_pos : 0 < ρ0 1 := Real.rpow_pos_of_pos (hbase_pos 1 (by norm_num)) _
  have ha0_pos : 0 < a0 := isentropicPressureDeriv_pos (by norm_num) hρ0_one_pos
  have hp_eq : ∀ x : ℝ, x < 5 →
      isentropicPressure (5 / 3) (ρ0 x) = (1 - x / 5) ^ (5 / 8 : ℝ) := fun x hx ↦ by
    rw [isentropicPressure_def]
    dsimp [ρ0]
    rw [← Real.rpow_mul (hbase_pos x hx).le]
    norm_num
  have hp_deriv : ∀ x : ℝ, x < 5 →
      HasDerivAt (fun y ↦ isentropicPressure (5 / 3) (ρ0 y))
        (-(1 / 8 : ℝ) * (1 - x / 5) ^ (-(3 / 8 : ℝ))) x := fun x hx ↦ by
    have hd_in : HasDerivAt (fun y : ℝ ↦ 1 - y / 5) (-(1 / 5 : ℝ)) x := by
      simpa using ((hasDerivAt_id x).div_const (5 : ℝ)).const_sub (1 : ℝ)
    have hd_pow : HasDerivAt (fun y : ℝ ↦ (1 - y / 5) ^ (5 / 8 : ℝ))
        (-(1 / 8 : ℝ) * (1 - x / 5) ^ (-(3 / 8 : ℝ))) x := by
      refine ((Real.hasDerivAt_rpow_const (p := (5 / 8 : ℝ))
        (Or.inl (hbase_pos x hx).ne')).comp x hd_in).congr_deriv ?_
      rw [show (5 / 8 : ℝ) - 1 = -(3 / 8 : ℝ) by norm_num]
      ring
    refine hd_pow.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hp_eq y hy
  have hρu_eq : ∀ x : ℝ, x < 5 → ρ0 x * u0 x = 1 / 2 := fun x hx ↦ by
    dsimp [ρ0, u0]
    have hmul : (1 - x / 5) ^ (3 / 8 : ℝ) * (1 - x / 5) ^ (-(3 / 8 : ℝ)) = 1 := by
      rw [← Real.rpow_add (hbase_pos x hx)]; norm_num
    linarith
  have hρ0_zero : ρ0 0 = 1 := by dsimp [ρ0]; norm_num
  have hu0_zero : u0 0 = 1 / 2 := by dsimp [u0]; norm_num
  have hp_deriv0 : deriv (fun x ↦ isentropicPressure (5 / 3) (ρ0 x)) 0 = -(1 / 8 : ℝ) := by
    rw [(hp_deriv 0 (by norm_num)).deriv]; norm_num
  have hlin_at0 : deriv (fun x ↦ isentropicPressure (5 / 3) (ρ0 x)) 0 +
      (1 * 1 / 2) * ρ0 0 * u0 0 = 1 / 8 := by
    rw [hp_deriv0, hρ0_zero, hu0_zero]; norm_num
  refine ⟨a0, ρ0, u0, ha0_pos, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlin_at0, ?_⟩
  · intro x hx
    have hpos : 0 < 1 - x / 5 := hbase_pos x (by linarith [hx.2])
    exact ⟨Real.rpow_pos_of_pos hpos _, mul_pos (by norm_num) (Real.rpow_pos_of_pos hpos _)⟩
  · intro x hx ε hε
    have hpos : 0 < 1 - x / 5 := hbase_pos x (by linarith [hx.2])
    have hρ_pos : 0 < ρ0 x := Real.rpow_pos_of_pos hpos _
    have hu_pos : 0 < u0 x := mul_pos (by norm_num) (Real.rpow_pos_of_pos hpos _)
    have hge45 : (4 / 5 : ℝ) ≤ 1 - x / 5 := by linarith [hx.2]
    have hρ_ge : ρ0 1 ≤ ρ0 x := by
      dsimp [ρ0]
      rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num]
      exact Real.rpow_le_rpow (by norm_num) hge45 (by norm_num)
    have ha0_le : a0 ≤ isentropicPressureDeriv (5 / 3) (ρ0 x) :=
      (strictMonoOn_isentropicPressureDeriv (by norm_num : (1 : ℝ) < 5 / 3)).monotoneOn
        hρ0_one_pos hρ_pos hρ_ge
    have hp'_eq : isentropicPressureDeriv (5 / 3) (ρ0 x) =
        (5 / 3 : ℝ) * (1 - x / 5) ^ (1 / 4 : ℝ) := by
      rw [isentropicPressureDeriv_def]
      dsimp [ρ0]
      rw [← Real.rpow_mul hpos.le]
      norm_num
    have hu_lt_one : u0 x < 1 := by
      dsimp [u0]
      have hinv : (1 - x / 5) ^ (-(3 / 8 : ℝ)) < 2 := by
        have h1 : (1 - x / 5) ^ (-(3 / 8 : ℝ)) = ((1 - x / 5)⁻¹) ^ (3 / 8 : ℝ) := by
          rw [neg_eq_neg_one_mul, Real.rpow_mul hpos.le, Real.rpow_neg_one]
        rw [h1]
        have hinv_le : (1 - x / 5)⁻¹ ≤ 5 / 4 := by
          rw [inv_le_comm₀ hpos (by norm_num)]; linarith
        calc ((1 - x / 5)⁻¹) ^ (3 / 8 : ℝ)
            ≤ (5 / 4 : ℝ) ^ (3 / 8 : ℝ) :=
              Real.rpow_le_rpow (inv_pos.mpr hpos).le hinv_le (by norm_num)
          _ ≤ (5 / 4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ < 2 := by norm_num
      linarith
    have hc_gt_one : 1 < isentropicSoundSpeed (5 / 3) ε (ρ0 x) := by
      rw [isentropicSoundSpeed_eq_sqrt_div, lt_div_iff₀ hε.1]
      have h1 : 1 * ε ≤ 1 := by linarith [hε.2]
      refine h1.trans_lt ?_
      rw [Real.lt_sqrt zero_le_one, one_pow, hp'_eq]
      have hr2 : (4 / 5 : ℝ) ^ (1 / 4 : ℝ) ≤ (1 - x / 5) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hge45 (by norm_num)
      have hr3 : (3 / 5 : ℝ) < (4 / 5 : ℝ) ^ (1 / 4 : ℝ) := by
        have hpow : ((3 / 5 : ℝ) ^ (4 : ℕ)) < ((4 / 5 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((4 / 5 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hle
        push Not at hle
        have := pow_le_pow_left₀ (by positivity) hle 4
        linarith
      linarith
    have hu_lt_c : u0 x < isentropicSoundSpeed (5 / 3) ε (ρ0 x) := hu_lt_one.trans hc_gt_one
    exact ⟨⟨hρ_pos, hu_pos.le, hu_lt_c.le⟩,
      ⟨hρ_pos, by rwa [abs_of_pos hu_pos]⟩, ha0_le⟩
  · intro ⟨_, x⟩ ⟨_, hx⟩
    have hx5 : x < 5 := by linarith [hx.2]
    have hd_ρu : HasDerivAt (fun y ↦ ρ0 y * u0 y) 0 x :=
      (hasDerivAt_const x (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hx5) fun y hy ↦ hρu_eq y hy)
    exact ⟨differentiableAt_const _, hd_ρu.differentiableAt, by
      dsimp only; rw [deriv_const, hd_ρu.deriv, add_zero]⟩
  · intro ⟨_, x⟩ ⟨_, hx⟩
    have hx5 : x < 5 := by linarith [hx.2]
    have hpos : 0 < 1 - x / 5 := hbase_pos x hx5
    have hu_pos : 0 < u0 x := mul_pos (by norm_num) (Real.rpow_pos_of_pos hpos _)
    refine ⟨(hp_deriv x hx5).differentiableAt, ?_⟩
    dsimp only
    rw [(hp_deriv x hx5).deriv, abs_of_pos hu_pos]
    have hmul : ρ0 x * u0 x = 1 / 2 := hρu_eq x hx5
    have : -(1 * 1 / 2 : ℝ) * ρ0 x * u0 x * u0 x = -(1 / 2) * (ρ0 x * u0 x) * u0 x := by ring
    rw [this, hmul]
    dsimp [u0]
    ring
  · intro dt hdt dx hdx
    have hm_pos : 0 < ρ0 (cellCenter dx (0 - 1)) := by
      have hc : cellCenter dx (0 - 1) = -dx := by rw [cellCenter_def]; norm_num
      rw [hc]
      exact Real.rpow_pos_of_pos (hbase_pos (-dx) (by linarith [hdx.1, hdx.2])) _
    have hp_pos : 0 < ρ0 (cellCenter dx (0 + 1)) := by
      have hc : cellCenter dx (0 + 1) = dx := by rw [cellCenter_def]; norm_num
      rw [hc]
      exact Real.rpow_pos_of_pos (hbase_pos dx (by linarith [hdx.2])) _
    have hu_ne : u0 (cellCenter dx 0) ≠ 0 := by
      rw [cellCenter_zero, hu0_zero]; norm_num
    have ht := tendsto_discreteMomentumUpdate_limit (γ := 5 / 3) (dx := dx) hdt one_pos one_pos
      (ρCurr := fun _ k ↦ ρ0 (cellCenter dx k))
      (uCurr := fun _ k ↦ u0 (cellCenter dx k))
      (qCurr := fun _ k ↦ ρ0 (cellCenter dx k) * u0 (cellCenter dx k))
      (ρNext := fun _ k ↦ ρ0 (cellCenter dx k))
      (a := fun _ ↦ a0) (C₁ := fun _ ↦ 0)
      (q0Curr := fun k ↦ ρ0 (cellCenter dx k) * u0 (cellCenter dx k))
      hm_pos hp_pos hu_ne
      (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) tendsto_const_nhds
      (fun _ ↦ tendsto_const_nhds) tendsto_const_nhds tendsto_const_nhds
    have hsimp : (-centralDiff dx
          (fun k ↦ isentropicPressure (5 / 3) (ρ0 (cellCenter dx k))) 0 +
        a0 * centralDiff dx (fun k ↦ ρ0 (cellCenter dx k) - ρ0 (cellCenter dx k)) 0 -
          0 * dx ^ 2) / ((1 * 1 / 2) * |u0 (cellCenter dx 0)|) =
        (-centralDiff dx (fun k ↦ isentropicPressure (5 / 3) (ρ0 (cellCenter dx k))) 0) /
          ((1 * 1 / 2) * |u0 (cellCenter dx 0)|) := by
      simp [sub_self, centralDiff_const]
    rwa [hsimp] at ht
  · let P : ℝ → ℝ := fun x ↦ isentropicPressure (5 / 3) (ρ0 x)
    have hdP_pos : HasDerivAt P (-(1 / 8 : ℝ)) 0 := by
      simpa using hp_deriv 0 (by norm_num)
    have hdP_neg : HasDerivAt (fun t : ℝ ↦ P (-t)) (1 / 8 : ℝ) 0 := by
      have hdP_pos' : HasDerivAt P (-(1 / 8 : ℝ)) (-(0 : ℝ)) := by simpa using hdP_pos
      have hneg0 : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
      exact (hdP_pos'.comp 0 hneg0).congr_deriv (by norm_num)
    have hsl_p := hdP_pos.tendsto_slope_zero_right
    have hsl_m := hdP_neg.tendsto_slope_zero_right
    have hcd_lim : Tendsto (fun dx : ℝ ↦ centralDiff dx (fun k ↦ P (cellCenter dx k)) 0)
        (nhdsWithin 0 (Ioi 0)) (nhds (-(1 / 8 : ℝ))) := by
      have hcomb : Tendsto
          (fun dx : ℝ ↦ (1 / 2 : ℝ) * (dx⁻¹ • (P (0 + dx) - P 0) -
            dx⁻¹ • (P (-(0 + dx)) - P (-0))))
          (nhdsWithin 0 (Ioi 0))
          (nhds ((1 / 2 : ℝ) * (-(1 / 8 : ℝ) - (1 / 8 : ℝ)))) :=
        tendsto_const_nhds.mul (hsl_p.sub hsl_m)
      have hval : (1 / 2 : ℝ) * (-(1 / 8 : ℝ) - (1 / 8 : ℝ)) = -(1 / 8 : ℝ) := by norm_num
      rw [hval] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with dx hdx_pos
      have hdx_ne : dx ≠ 0 := (Set.mem_Ioi.mp hdx_pos).ne'
      rw [centralDiff_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, cellCenter_def, cellCenter_def]
      norm_num
      field_simp [hdx_ne]
      ring
    have hlim : Tendsto
        (fun dx : ℝ ↦ (-centralDiff dx (fun k ↦ P (cellCenter dx k)) 0) / ((1 / 4 : ℝ)))
        (nhdsWithin 0 (Ioi 0)) (nhds ((-(-(1 / 8 : ℝ))) / (1 / 4 : ℝ))) :=
      hcd_lim.neg.div_const (1 / 4 : ℝ)
    have hval2 : (-(-(1 / 8 : ℝ))) / (1 / 4 : ℝ) = ρ0 0 * u0 0 := by
      rw [hρ0_zero, hu0_zero]; norm_num
    rw [hval2] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dx _
    dsimp [P]
    rw [cellCenter_zero, hu0_zero]
    norm_num
  · rw [hp_deriv0, hρ0_zero, hu0_zero]
    norm_num
  · intro C hC
    let δ : ℝ := 1 / (32 * (C + 1))
    have hC1_pos : 0 < C + 1 := by linarith
    have hδ_pos : 0 < δ := div_pos one_pos (by positivity)
    refine ⟨δ, hδ_pos, min 1 δ, lt_min one_pos hδ_pos, ?_⟩
    rw [cellCenter_zero, hlin_at0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hmin1 : min 1 δ ≤ 1 := min_le_left 1 δ
    have hminδ : min 1 δ ≤ δ := min_le_right 1 δ
    have hmin_nn : 0 ≤ min 1 δ := (lt_min one_pos hδ_pos).le
    have hsq : (min 1 δ) ^ 2 ≤ δ := by
      calc (min 1 δ) ^ 2 = min 1 δ * min 1 δ := sq _
        _ ≤ 1 * min 1 δ := mul_le_mul_of_nonneg_right hmin1 hmin_nn
        _ = min 1 δ := one_mul _
        _ ≤ δ := hminδ
    calc C * (δ + (min 1 δ) ^ 2)
        ≤ C * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ ≤ (C + 1) * (2 * δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 16 := by dsimp [δ]; field_simp [hC1_pos.ne']; ring
      _ < 1 / 8 := by norm_num

end DiscreteLowMachLimit

/-! ### 2. Section 4 T-Junctions, Example 1 Initial Profile, and Runge Convergence Rate -/

section NumericalTests

/-- Explicit mass-conservation balance $\rho_0 u_0 = \rho_1 u_1 + \rho_2 u_2$ for a 1-to-2
T-junction ($m = 1, K = 3$). -/
theorem isJunctionMassConserved_oneToTwo_iff (ρ u : Fin 3 → ℝ) :
    IsJunctionMassConserved 1 ρ u ↔ ρ 0 * u 0 = ρ 1 * u 1 + ρ 2 * u 2 := by
  rw [isJunctionMassConserved_iff, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp

/-- Explicit equal-pressure characterization $p(\rho_0) = p(\rho_1) \wedge p(\rho_0) = p(\rho_2)$
for a 1-to-2 T-junction ($m = 1, K = 3$). -/
theorem isEqualJunctionPressure_oneToTwo_iff (γ : ℝ) (ρ : Fin 3 → ℝ) :
    IsEqualJunctionPressure γ 1 ρ ↔
      isentropicPressure γ (ρ 0) = isentropicPressure γ (ρ 1) ∧
        isentropicPressure γ (ρ 0) = isentropicPressure γ (ρ 2) := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide) (by decide), h 0 2 (by decide) (by decide)⟩
  · rintro ⟨h01, h02⟩ k l hk hl
    fin_cases k <;> fin_cases l <;> simp at hk hl <;> assumption

/-- Explicit mass-conservation balance $\rho_0 u_0 + \rho_1 u_1 = \rho_2 u_2$ for a 2-to-1
T-junction ($m = 2, K = 3$). -/
theorem isJunctionMassConserved_twoToOne_iff (ρ u : Fin 3 → ℝ) :
    IsJunctionMassConserved 2 ρ u ↔ ρ 0 * u 0 + ρ 1 * u 1 = ρ 2 * u 2 := by
  rw [isJunctionMassConserved_iff, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp

/-- Explicit equal-pressure characterization $p(\rho_0) = p(\rho_2) \wedge p(\rho_1) = p(\rho_2)$
for a 2-to-1 T-junction ($m = 2, K = 3$). -/
theorem isEqualJunctionPressure_twoToOne_iff (γ : ℝ) (ρ : Fin 3 → ℝ) :
    IsEqualJunctionPressure γ 2 ρ ↔
      isentropicPressure γ (ρ 0) = isentropicPressure γ (ρ 2) ∧
        isentropicPressure γ (ρ 1) = isentropicPressure γ (ρ 2) := by
  constructor
  · intro h
    exact ⟨h 0 2 (by decide) (by decide), h 1 2 (by decide) (by decide)⟩
  · rintro ⟨h02, h12⟩ k l hk hl
    fin_cases k <;> fin_cases l <;> simp at hk hl <;> assumption

/-- Piecewise smooth ingoing initial density profile
$\rho(x, 0) = 1.1$ for $x \le 0.4 / \varepsilon$,
$1 + 0.1 \sin((\pi \varepsilon / 0.8) x)$ for $0.4 / \varepsilon < x < 0.8 / \varepsilon$, and
$1$ for $x \ge 0.8 / \varepsilon$. -/
def example1IngoingRho (ε x : ℝ) : ℝ :=
  if x ≤ (4 / 10) / ε then 11 / 10
  else if x < (8 / 10) / ε then 1 + (1 / 10) * Real.sin ((Real.pi * ε / (8 / 10)) * x)
  else 1

theorem example1IngoingRho_def (ε x : ℝ) :
    example1IngoingRho ε x =
      if x ≤ (4 / 10) / ε then 11 / 10
      else if x < (8 / 10) / ε then 1 + (1 / 10) * Real.sin ((Real.pi * ε / (8 / 10)) * x)
      else 1 := by rfl

/-- Uniform bounds $\rho(x, 0) \in [0.9, 1.1]$ (and hence strict positivity) for
`example1IngoingRho`. -/
theorem example1IngoingRho_mem_Icc (ε x : ℝ) :
    example1IngoingRho ε x ∈ Icc (9 / 10) (11 / 10) := by
  rw [example1IngoingRho_def]
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · have hlo := Real.neg_one_le_sin ((Real.pi * ε / (8 / 10)) * x)
    have hhi := Real.sin_le_one ((Real.pi * ε / (8 / 10)) * x)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by norm_num, by norm_num⟩

/-- Strict positivity $0 < \rho(x, 0)$ of `example1IngoingRho`. -/
theorem example1IngoingRho_pos (ε x : ℝ) : 0 < example1IngoingRho ε x :=
  (by norm_num : (0 : ℝ) < 9 / 10).trans_le (example1IngoingRho_mem_Icc ε x).1

/-- Global continuity of `example1IngoingRho ε` on $\mathbb{R}$ for every $\varepsilon > 0$. -/
theorem continuous_example1IngoingRho {ε : ℝ} (hε : 0 < ε) :
    Continuous (example1IngoingRho ε) := by
  let g : ℝ → ℝ := fun x ↦
    if x ≤ (8 / 10) / ε then 1 + (1 / 10) * Real.sin ((Real.pi * ε / (8 / 10)) * x) else 1
  have hsin_cont : Continuous (fun x : ℝ ↦
      1 + (1 / 10) * Real.sin ((Real.pi * ε / (8 / 10)) * x)) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hg_cont : Continuous g := by
    refine Continuous.if_le hsin_cont continuous_const continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    have harg : (Real.pi * ε / (8 / 10)) * ((8 / 10) / ε) = Real.pi := by
      field_simp [hε.ne']
    rw [harg, Real.sin_pi]
    norm_num
  have hf_eq : example1IngoingRho ε = fun x ↦ if x ≤ (4 / 10) / ε then 11 / 10 else g x := by
    ext x
    rw [example1IngoingRho_def]
    by_cases h1 : x ≤ (4 / 10) / ε
    · simp [h1]
    · simp only [h1, ↓reduceIte, g]
      by_cases h2 : x < (8 / 10) / ε
      · simp [h2, h2.le]
      · by_cases h3 : x = (8 / 10) / ε
        · subst h3
          have harg : (Real.pi * ε / (8 / 10)) * ((8 / 10) / ε) = Real.pi := by
            field_simp [hε.ne']
          simp [harg, Real.sin_pi]
        · have hle : ¬ (x ≤ (8 / 10) / ε) := fun h ↦ h2 (lt_of_le_of_ne h h3)
          simp [h2, hle]
  rw [hf_eq]
  refine Continuous.if_le continuous_const hg_cont continuous_id continuous_const ?_
  intro x hx
  rw [hx]
  have hle : (4 / 10 : ℝ) / ε ≤ (8 / 10) / ε :=
    div_le_div_of_nonneg_right (by norm_num) hε.le
  dsimp [g]
  simp only [hle, ↓reduceIte]
  have harg : (Real.pi * ε / (8 / 10)) * ((4 / 10) / ε) = Real.pi / 2 := by
    field_simp [hε.ne']; ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- Discrete uniform-grid $L^1$ distance $\|u - v\|_1 = \Delta x \sum_{j=0}^{N-1} |u_j - v_j|$. -/
def l1GridDist (dx : ℝ) {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  dx * ∑ j : Fin N, |u j - v j|

theorem l1GridDist_def (dx : ℝ) {N : ℕ} (u v : Fin N → ℝ) :
    l1GridDist dx u v = dx * ∑ j : Fin N, |u j - v j| := by rfl

@[simp, grind =]
theorem l1GridDist_self (dx : ℝ) {N : ℕ} (u : Fin N → ℝ) :
    l1GridDist dx u u = 0 := by
  simp [l1GridDist]

/-- Symmetry `l1GridDist dx u v = l1GridDist dx v u`. -/
theorem l1GridDist_comm (dx : ℝ) {N : ℕ} (u v : Fin N → ℝ) :
    l1GridDist dx u v = l1GridDist dx v u := by
  simp only [l1GridDist_def, abs_sub_comm]

/-- Nonnegativity `0 ≤ l1GridDist dx u v` for $\Delta x \ge 0$. -/
theorem l1GridDist_nonneg {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ} (u v : Fin N → ℝ) :
    0 ≤ l1GridDist dx u v :=
  mul_nonneg hdx (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Triangle inequality for `l1GridDist` when $\Delta x \ge 0$. -/
theorem l1GridDist_triangle {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ} (u v w : Fin N → ℝ) :
    l1GridDist dx u w ≤ l1GridDist dx u v + l1GridDist dx v w := by
  rw [l1GridDist_def, l1GridDist_def, l1GridDist_def, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ abs_sub_le (u j) (v j) (w j)) hdx

/-- Runge experimental convergence-rate formula
$\mathrm{Rate}_{\Delta x} = \log_2(\mathrm{err}_{\mathrm{coarse}} / \mathrm{err}_{\mathrm{fine}})$.
-/
def rungeConvergenceRate (errCoarse errFine : ℝ) : ℝ :=
  Real.logb 2 (errCoarse / errFine)

theorem rungeConvergenceRate_def (errCoarse errFine : ℝ) :
    rungeConvergenceRate errCoarse errFine = Real.logb 2 (errCoarse / errFine) := by rfl

/-- Exact order recovery: for any power-law mesh error $e(\Delta x) = C (\Delta x)^p$ with $C > 0$
and $\Delta x > 0$, `rungeConvergenceRate` recovers the exact convergence rate $p$. -/
theorem rungeConvergenceRate_power_law {C dx : ℝ} (hC : 0 < C) (hdx : 0 < dx) (p : ℝ) :
    rungeConvergenceRate (C * (2 * dx) ^ p) (C * dx ^ p) = p := by
  rw [rungeConvergenceRate_def, Real.mul_rpow zero_le_two hdx.le]
  have hdxp : dx ^ p ≠ 0 := (Real.rpow_pos_of_pos hdx p).ne'
  have hquot : (C * ((2 : ℝ) ^ p * dx ^ p)) / (C * dx ^ p) = (2 : ℝ) ^ p := by
    field_simp [hC.ne', hdxp]
  rw [hquot]
  exact Real.logb_rpow two_pos (by norm_num)

end NumericalTests

end ConservationLaw.PipeNetwork

end
