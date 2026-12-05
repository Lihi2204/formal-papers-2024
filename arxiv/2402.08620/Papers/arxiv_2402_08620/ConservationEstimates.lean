module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan C. Muñoz-Sánchez, J. Tomás Lázaro, Julia Hillung, María J. Olmo-Uceda, Josep Sardanyés, and
Santiago F. Elena, "Quasineutral multistability in an epidemiological-like model for
defective-helper betacoronavirus infection in cell cultures", arXiv:2402.08620 (v2),
https://arxiv.org/abs/2402.08620. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_08620.LyapunovBoundedness
public import Papers.arxiv_2402_08620.Model
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Cell Culture Dynamics: Conservation Laws, Integral Estimates, and Bounds on Final Viral Loads

This module formalizes the exact differential conservation laws, finite-horizon integral estimates
with explicit residuals and $\varepsilon$-threshold approximations, asymptotic ($t \to +\infty$)
identities and parameter-identification formulas, and next-passage MOI bounds of Section 4.2 of the
paper, together with a rigorous convergence proof to $\Pi_{V D}$ when $V_0 > C_0$ and an explicit
intended-domain trajectory witness.

## Main declarations

* **Barrier invariance and nonnegativity**:
  * `stateC_eq_mul_exp_neg_integral`: exact exponential formula
    $C(t) = C(0) \exp(-\iota \int_0^t (V(s) + D(s))\,ds)$.
  * `stateC_eq_zero_invariant`, `stateC_nonneg_of_nonneg`, `stateC_pos_of_pos`: invariance of
    $\{C = 0\}$ and strict positivity preservation $C(0) > 0 \implies C(t) > 0$ for all $t \ge 0$
    (clarifying the footnote in Section 4.2).
* **Exact algebraic & differential combinations**:
  * `hasDerivAt_C_add_CD_sub_V`, `hasDerivAt_CV_add_C_sub_D`, `hasDerivAt_infected_cells`.
* **Finite-horizon integral laws and $\varepsilon$-threshold estimates on $[0, t]$**:
  * `integral_C_add_CD_eq`, `integral_CV_add_C_eq`, `integral_totalCells_eq`,
    `integral_infected_cells_eq`, `integral_susceptible_cells_eq`.
  * `accumCV`, `accumCDV`: finite-horizon lysis integrals $I_V(t) = \int_0^t \alpha C_V(s)\,ds$ and
    $I_{DV}(t) = \int_0^t \alpha C_{DV}(s)\,ds$.
  * `finite_V_eq`, `finite_D_eq`, `finite_accumCV_add_accumCDV_eq`, `finite_sum_eq_add_accumCV`,
    `finite_sum_eq_sub_accumCDV`, `finite_alpha_eq_div_integral`, `finite_iota_eq_div_integral`,
    `finite_iota_div_alpha_eq_ratio`: exact finite-time identities with explicit residual cell terms
    (without assuming finite-time cell extinction, which would contradict `stateC_pos_of_pos`).
  * `approx_extinction_sum_bounds`: quantitative $\varepsilon$-cutoff bounds on $V(t) + D(t)$ and
    $(V(t) + D(t)) / C_0$ when $C_T(t) \le \varepsilon$ (reflecting the numerical $10^{-10}$
    threshold).
* **Asymptotic ($t \to +\infty$, `Ioi 0`) exact conservation laws and MOI bounds**:
  * `accumCVInf`, `accumCDVInf`: improper integrals $I_V = \int_0^\infty \alpha C_V(s)\,ds$ and
    $I_{DV} = \int_0^\infty \alpha C_{DV}(s)\,ds$, with automatic integrability on $(0, \infty)$ for
    every nonnegative trajectory with $C_T(t) \to 0$.
  * `accumCVInf_add_accumCDVInf_eq`, `finalV_eq_at_infinity`, `finalD_eq_at_infinity`: exact
    asymptotic values $V_f$, $D_f$, and $I_V + I_{DV} = C(0)$.
  * `alpha_eq_div_integral_Ioi`, `iota_eq_div_integral_Ioi`, `iota_div_alpha_eq_ratio_Ioi`: exact
    asymptotic integral formulas for $\alpha$, $\iota$, and $\iota / \alpha$.
  * `final_sum_eq_add_accumCVInf`, `final_sum_eq_sub_accumCDVInf` (the repaired Eq.
    `\label{eq:vfinalDfinal:2}` with $-I_{DV}$ in place of $+I_{DV}$), and
    `next_passage_moi_bounds_Ioi`.
* **Global convergence & non-vacuity on real ODE solutions**:
  * `tendsto_planeVD_of_high_V0`: for any initial state $(C_0, 0, 0, 0, V_0, D_0)$ with $C_0 > 0$,
    $V_0 > C_0$, $D_0 \ge 0$, the global forward solution satisfies $V(t) \ge V_0 - C_0 > 0$,
    $C(t) + C_D(t) \le C_0 e^{-\iota(V_0 - C_0)t}$, $C_T(t) \to 0$, and converges to an equilibrium
    $(0, 0, 0, 0, V_f, D_f) \in \Pi_{V D}$.
  * `section42_global_solution_witness`: concrete witness on `Params.exampleGlobalAttractor` and
    initial condition $(1, 0, 0, 0, 5, 2)$ confirming joint satisfiability of all Section 4.2
    asymptotic hypotheses and strict positivity $I_V > 0, I_{DV} > 0$.
  * `final_sum_eq_add_accumCDV_solution_counterexample`: counterexample on the genuine ODE
    trajectory `globalForwardSolution Params.exampleGlobalAttractor (mkState 1 0 0 0 5 2)`
    disproving $+ I_{DV}$ in Eq. `\label{eq:vfinalDfinal:2}`.

## Source correspondence

All references are to `MunozLazHillOlmSardElena24_v2.tex`
(`arXiv:2402.08620v2`), Section 4.2 (`\label{se:general:estimates:vf:Df}`, lines 572–734):
* Footnote on $C = 0$ invariance (line 577): `stateC_eq_zero_invariant`, `stateC_nonneg_of_nonneg`,
  `stateC_pos_of_pos`.
* Numerical cutoff discussion (lines 577, 608–613): `finite_*`, `approx_extinction_sum_bounds`.
* Eqs. `\label{cd:c}`, `\label{c:cd:1}`: `hasDerivAt_C_add_CD_sub_V`,
  `hasDerivAt_CV_add_C_sub_D`, `integral_C_add_CD_eq`, `integral_CV_add_C_eq`.
* Eqs. `\label{eq:v:t_dv}`, `\label{lameua}`:
  `finalV_eq_at_infinity`, `finalD_eq_at_infinity`, `accumCVInf_add_accumCDVInf_eq`,
  `alpha_eq_div_integral_Ioi`, `iota_eq_div_integral_Ioi`, `iota_div_alpha_eq_ratio_Ioi`.
* Eq. `\label{eq:vfinalDfinal}`, `\label{eq:ineq:vf:Df:C0}`:
  `final_sum_eq_add_accumCVInf`, `final_sum_eq_sub_accumCDVInf`, `next_passage_moi_bounds_Ioi`.

## Formalization Notes

Eq. `\label{eq:vfinalDfinal:2}` (line 718) writes $V_f + D_f = (m - 1 + B) C_0 + I_{DV}$ when
substituting $I_V = C_0 - I_{DV}$ into Eq. `\label{eq:vfinalDfinal}`, which has a sign typo on
$I_{DV}$: the exact identity is $V_f + D_f = (m - 1 + B) C_0 - I_{DV}$
(`final_sum_eq_sub_accumCDVInf`, trajectory counterexample
`final_sum_eq_add_accumCDV_solution_counterexample`). The subsequent inequality Eq.
`\label{eq:ineq:vf:Df:C0}` is unaffected and holds verbatim.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08620

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! ### Invariance of the hyperplane $C = 0$ -/

/-- Along any continuous solution on $[0, T]$, the susceptible-cell coordinate satisfies the exact
exponential representation $C(t) = C(0) \exp(-\iota \int_0^t (V(s) + D(s))\,ds)$. -/
theorem stateC_eq_mul_exp_neg_integral {p : Params} {x : ℝ → State} {T : ℝ}
    (hsol : IsSolutionOn p x (Icc 0 T)) (hcont : ContinuousOn x (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      stateC (x t) =
        stateC (x 0) * Real.exp (-p.ι * ∫ s in (0 : ℝ)..t, (stateV (x s) + stateD (x s))) := by
  have hVD_cont : ContinuousOn (fun s => stateV (x s) + stateD (x s)) (Icc 0 T) := by
    have hV : ContinuousOn (fun s => stateV (x s)) (Icc 0 T) :=
      (continuous_apply (4 : Fin 6)).comp_continuousOn
        ((EuclideanSpace.equiv (Fin 6) ℝ).continuous.comp_continuousOn hcont)
    have hD : ContinuousOn (fun s => stateD (x s)) (Icc 0 T) :=
      (continuous_apply (5 : Fin 6)).comp_continuousOn
        ((EuclideanSpace.equiv (Fin 6) ℝ).continuous.comp_continuousOn hcont)
    exact hV.add hD
  have hq_cont : ContinuousOn (fun s => p.ι * (stateV (x s) + stateD (x s))) (Icc 0 T) :=
    continuousOn_const.mul hVD_cont
  have hC_cont : ContinuousOn (fun s => stateC (x s)) (Icc 0 T) :=
    (continuous_apply (0 : Fin 6)).comp_continuousOn
      ((EuclideanSpace.equiv (Fin 6) ℝ).continuous.comp_continuousOn hcont)
  intro t ht
  have hqInt : IntervalIntegrable (fun s => p.ι * (stateV (x s) + stateD (x s))) volume 0 t :=
    (hq_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hlo : stateC (x 0) * Real.exp (-(∫ s in (0 : ℝ)..t, p.ι * (stateV (x s) + stateD (x s)))) ≤
      stateC (x t) := by
    refine TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 (hC_cont.mono hsub)
      (hq_cont.mono (Ioo_subset_Icc_self.trans hsub)) hqInt
      (fun s hs => hsol.hasDerivAt_C (hsub (Ioo_subset_Icc_self hs))) ?_
    intro s _
    linarith
  have hhi : stateC (x t) ≤
      stateC (x 0) * Real.exp (∫ s in (0 : ℝ)..t, -(p.ι * (stateV (x s) + stateD (x s)))) := by
    refine TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 (hC_cont.mono hsub)
      (hq_cont.neg.mono (Ioo_subset_Icc_self.trans hsub)) hqInt.neg
      (fun s hs => hsol.hasDerivAt_C (hsub (Ioo_subset_Icc_self hs))) ?_
    intro s _
    linarith
  rw [intervalIntegral.integral_neg] at hhi
  have heq : stateC (x t) =
      stateC (x 0) * Real.exp (-(∫ s in (0 : ℝ)..t, p.ι * (stateV (x s) + stateD (x s)))) :=
    le_antisymm hhi hlo
  rw [heq, intervalIntegral.integral_const_mul, neg_mul]

/-- The hyperplane $\{C = 0\}$ is invariant: if $C(0) = 0$ then $C(t) = 0$ for all $t \in [0, T]$.
-/
theorem stateC_eq_zero_invariant {p : Params} {x : ℝ → State} {T : ℝ}
    (hsol : IsSolutionOn p x (Icc 0 T)) (hcont : ContinuousOn x (Icc 0 T))
    (h0 : stateC (x 0) = 0) : ∀ t ∈ Icc 0 T, stateC (x t) = 0 := by
  intro t ht
  rw [stateC_eq_mul_exp_neg_integral hsol hcont t ht, h0, zero_mul]

/-- Nonnegativity preservation for $C$: if $C(0) \ge 0$ then $C(t) \ge 0$ for all $t \in [0, T]$.
-/
theorem stateC_nonneg_of_nonneg {p : Params} {x : ℝ → State} {T : ℝ}
    (hsol : IsSolutionOn p x (Icc 0 T)) (hcont : ContinuousOn x (Icc 0 T))
    (h0 : 0 ≤ stateC (x 0)) : ∀ t ∈ Icc 0 T, 0 ≤ stateC (x t) := by
  intro t ht
  rw [stateC_eq_mul_exp_neg_integral hsol hcont t ht]
  exact mul_nonneg h0 (Real.exp_pos _).le

/-- Strict positivity preservation for $C$: if $C(0) > 0$ then $C(t) > 0$ for all $t \in [0, T]$.
-/
theorem stateC_pos_of_pos {p : Params} {x : ℝ → State} {T : ℝ}
    (hsol : IsSolutionOn p x (Icc 0 T)) (hcont : ContinuousOn x (Icc 0 T))
    (h0 : 0 < stateC (x 0)) : ∀ t ∈ Icc 0 T, 0 < stateC (x t) := by
  intro t ht
  rw [stateC_eq_mul_exp_neg_integral hsol hcont t ht]
  exact mul_pos h0 (Real.exp_pos _)

/-! ### Exact differential conservation identities -/

/-- Eq. `\label{cd:c}` and following display: along any ODE solution,
$\frac{d}{dt}(C + C_D - V) = -(\alpha \eta C_V + (\alpha \eta / \kappa) C_{DV})$. -/
lemma hasDerivAt_C_add_CD_sub_V {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateC (x s) + stateCD (x s) - stateV (x s))
      (-(p.α * p.eta * stateCV (x t) + (p.α * p.eta / p.kappa) * stateCDV (x t))) t := by
  have h := ((hx.hasDerivAt_C ht).add (hx.hasDerivAt_CD ht)).sub (hx.hasDerivAt_V ht)
  exact h.congr_deriv (by ring)

/-- Eq. `\label{cv:c}` and following display: along any ODE solution,
$\frac{d}{dt}(C_V + C - D) = -\alpha (\beta \eta + 1) C_V -
(\alpha \eta / \kappa)(\beta + \delta) C_{DV}$. -/
lemma hasDerivAt_CV_add_C_sub_D {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateCV (x s) + stateC (x s) - stateD (x s))
      (-(p.α * (p.β * p.eta + 1) * stateCV (x t) +
        (p.α * p.eta / p.kappa) * (p.β + p.δ) * stateCDV (x t))) t := by
  have h := ((hx.hasDerivAt_CV ht).add (hx.hasDerivAt_C ht)).sub (hx.hasDerivAt_D ht)
  exact h.congr_deriv (by ring)

/-- Total infected cells derivative identity (Section 4.2, line 685):
$\frac{d}{dt}(C_V + C_D + C_{DV}) = \iota C (V + D) - \alpha (C_V + C_{DV})$. -/
lemma hasDerivAt_infected_cells {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hx : IsSolutionOn p x I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => stateCV (x s) + stateCD (x s) + stateCDV (x s))
      (p.ι * stateC (x t) * (stateV (x t) + stateD (x t)) -
        p.α * (stateCV (x t) + stateCDV (x t))) t := by
  have h := ((hx.hasDerivAt_CV ht).add (hx.hasDerivAt_CD ht)).add (hx.hasDerivAt_CDV ht)
  exact h.congr_deriv (by ring)

/-! ### Exact finite-time integral conservation laws on $[0, t]$ -/

private lemma continuousOn_coord {x : ℝ → State} {s : Set ℝ} (hcont : ContinuousOn x s)
    (i : Fin 6) : ContinuousOn (fun t => x t i) s :=
  (continuous_apply i).comp_continuousOn
    ((EuclideanSpace.equiv (Fin 6) ℝ).continuous.comp_continuousOn hcont)

private lemma continuousOn_of_isSolutionOn {p : Params} {x : ℝ → State} {I : Set ℝ}
    (hsol : IsSolutionOn p x I) : ContinuousOn x I := fun t ht =>
  (hsol t ht).continuousAt.continuousWithinAt

/-- Eq. `\label{c:cd:1}`: integrating $\dot{C} + \dot{C}_D - \dot{V}$ over $[0, t]$ yields
$C(t) - C(0) + C_D(t) - C_D(0) = V(t) - V(0) - \alpha \eta \int_0^t C_V(s)\,ds
- (\alpha \eta / \kappa) \int_0^t C_{DV}(s)\,ds$. -/
theorem integral_C_add_CD_eq {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t)) :
    stateC (x t) - stateC (x 0) + stateCD (x t) - stateCD (x 0) =
      stateV (x t) - stateV (x 0) - p.α * p.eta * (∫ s in (0 : ℝ)..t, stateCV (x s)) -
        (p.α * p.eta / p.kappa) * (∫ s in (0 : ℝ)..t, stateCDV (x s)) := by
  have hCV : IntervalIntegrable (fun s => stateCV (x s)) volume 0 t :=
    (continuousOn_coord hcont 1).intervalIntegrable_of_Icc ht
  have hCDV : IntervalIntegrable (fun s => stateCDV (x s)) volume 0 t :=
    (continuousOn_coord hcont 3).intervalIntegrable_of_Icc ht
  have hftc : (∫ s in (0 : ℝ)..t,
      (-(p.α * p.eta * stateCV (x s) + (p.α * p.eta / p.kappa) * stateCDV (x s)))) =
      (stateC (x t) + stateCD (x t) - stateV (x t)) -
        (stateC (x 0) + stateCD (x 0) - stateV (x 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s =>
        stateC (x s) + stateCD (x s) - stateV (x s))
      (f' := fun s => -(p.α * p.eta * stateCV (x s) +
        (p.α * p.eta / p.kappa) * stateCDV (x s))) (fun s hs => ?_) ?_
    · rw [uIcc_of_le ht] at hs
      exact hasDerivAt_C_add_CD_sub_V hsol hs
    · exact ((hCV.const_mul (p.α * p.eta)).add (hCDV.const_mul (p.α * p.eta / p.kappa))).neg
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_add (hCV.const_mul _) (hCDV.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Integrating $\dot{C}_V + \dot{C} - \dot{D}$ over $[0, t]$ yields (line 650):
$C_V(t) - C_V(0) + C(t) - C(0) = D(t) - D(0) - \alpha(\beta \eta + 1)\int_0^t C_V(s)\,ds
- (\alpha \eta / \kappa)(\beta + \delta)\int_0^t C_{DV}(s)\,ds$. -/
theorem integral_CV_add_C_eq {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t)) :
    stateCV (x t) - stateCV (x 0) + stateC (x t) - stateC (x 0) =
      stateD (x t) - stateD (x 0) -
        p.α * (p.β * p.eta + 1) * (∫ s in (0 : ℝ)..t, stateCV (x s)) -
        (p.α * p.eta / p.kappa) * (p.β + p.δ) * (∫ s in (0 : ℝ)..t, stateCDV (x s)) := by
  have hCV : IntervalIntegrable (fun s => stateCV (x s)) volume 0 t :=
    (continuousOn_coord hcont 1).intervalIntegrable_of_Icc ht
  have hCDV : IntervalIntegrable (fun s => stateCDV (x s)) volume 0 t :=
    (continuousOn_coord hcont 3).intervalIntegrable_of_Icc ht
  have hftc : (∫ s in (0 : ℝ)..t,
      (-(p.α * (p.β * p.eta + 1) * stateCV (x s) +
        (p.α * p.eta / p.kappa) * (p.β + p.δ) * stateCDV (x s)))) =
      (stateCV (x t) + stateC (x t) - stateD (x t)) -
        (stateCV (x 0) + stateC (x 0) - stateD (x 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s =>
        stateCV (x s) + stateC (x s) - stateD (x s))
      (f' := fun s => -(p.α * (p.β * p.eta + 1) * stateCV (x s) +
        (p.α * p.eta / p.kappa) * (p.β + p.δ) * stateCDV (x s))) (fun s hs => ?_) ?_
    · rw [uIcc_of_le ht] at hs
      exact hasDerivAt_CV_add_C_sub_D hsol hs
    · exact ((hCV.const_mul _).add (hCDV.const_mul _)).neg
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_add (hCV.const_mul _) (hCDV.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Integrating $\dot{C}_T = -\alpha (C_V + C_{DV})$ over $[0, t]$ yields
$C_T(t) - C_T(0) = -\alpha \int_0^t (C_V(s) + C_{DV}(s))\,ds$. -/
theorem integral_totalCells_eq {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t)) :
    totalCells (x t) - totalCells (x 0) =
      -p.α * ((∫ s in (0 : ℝ)..t, stateCV (x s)) + (∫ s in (0 : ℝ)..t, stateCDV (x s))) := by
  have hCV : IntervalIntegrable (fun s => stateCV (x s)) volume 0 t :=
    (continuousOn_coord hcont 1).intervalIntegrable_of_Icc ht
  have hCDV : IntervalIntegrable (fun s => stateCDV (x s)) volume 0 t :=
    (continuousOn_coord hcont 3).intervalIntegrable_of_Icc ht
  have hftc : (∫ s in (0 : ℝ)..t, (-p.α * (stateCV (x s) + stateCDV (x s)))) =
      totalCells (x t) - totalCells (x 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => totalCells (x s))
      (f' := fun s => -p.α * (stateCV (x s) + stateCDV (x s))) (fun s hs => ?_) ?_
    · rw [uIcc_of_le ht] at hs
      exact hsol.hasDerivAt_totalCells hs
    · exact (hCV.add hCDV).const_mul (-p.α)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hCV hCDV] at hftc
  exact hftc.symm

/-- Integrating $\dot{C}_V + \dot{C}_D + \dot{C}_{DV} = \iota C (V + D) - \alpha (C_V + C_{DV})$
over $[0, t]$. -/
theorem integral_infected_cells_eq {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t)) :
    (stateCV (x t) + stateCD (x t) + stateCDV (x t)) -
        (stateCV (x 0) + stateCD (x 0) + stateCDV (x 0)) =
      p.ι * (∫ s in (0 : ℝ)..t, stateC (x s) * (stateV (x s) + stateD (x s))) -
        p.α * ((∫ s in (0 : ℝ)..t, stateCV (x s)) + (∫ s in (0 : ℝ)..t, stateCDV (x s))) := by
  have hCV : IntervalIntegrable (fun s => stateCV (x s)) volume 0 t :=
    (continuousOn_coord hcont 1).intervalIntegrable_of_Icc ht
  have hCDV : IntervalIntegrable (fun s => stateCDV (x s)) volume 0 t :=
    (continuousOn_coord hcont 3).intervalIntegrable_of_Icc ht
  have hCVD : IntervalIntegrable (fun s => stateC (x s) * (stateV (x s) + stateD (x s)))
      volume 0 t :=
    ((continuousOn_coord hcont 0).mul
      ((continuousOn_coord hcont 4).add (continuousOn_coord hcont 5))).intervalIntegrable_of_Icc ht
  have hftc : (∫ s in (0 : ℝ)..t,
      (p.ι * stateC (x s) * (stateV (x s) + stateD (x s)) -
        p.α * (stateCV (x s) + stateCDV (x s)))) =
      (stateCV (x t) + stateCD (x t) + stateCDV (x t)) -
        (stateCV (x 0) + stateCD (x 0) + stateCDV (x 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => stateCV (x s) + stateCD (x s) + stateCDV (x s))
      (f' := fun s => p.ι * stateC (x s) * (stateV (x s) + stateD (x s)) -
        p.α * (stateCV (x s) + stateCDV (x s))) (fun s hs => ?_) ?_
    · rw [uIcc_of_le ht] at hs
      exact hasDerivAt_infected_cells hsol hs
    · have h1 : IntervalIntegrable
          (fun s => p.ι * stateC (x s) * (stateV (x s) + stateD (x s))) volume 0 t := by
        simpa only [mul_assoc] using hCVD.const_mul p.ι
      exact h1.sub ((hCV.add hCDV).const_mul p.α)
  have hrewrite : (fun s => p.ι * stateC (x s) * (stateV (x s) + stateD (x s)) -
      p.α * (stateCV (x s) + stateCDV (x s))) =
      fun s => p.ι * (stateC (x s) * (stateV (x s) + stateD (x s))) -
        p.α * (stateCV (x s) + stateCDV (x s)) := by
    ext s; ring
  rw [hrewrite, intervalIntegral.integral_sub (hCVD.const_mul p.ι) ((hCV.add hCDV).const_mul p.α),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hCV hCDV] at hftc
  exact hftc.symm

/-- Integrating $\dot{C} = -\iota C (V + D)$ directly over $[0, t]$ yields
$C(0) - C(t) = \iota \int_0^t C(s)(V(s) + D(s))\,ds$. -/
theorem integral_susceptible_cells_eq {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t)) :
    stateC (x 0) - stateC (x t) =
      p.ι * ∫ s in (0 : ℝ)..t, stateC (x s) * (stateV (x s) + stateD (x s)) := by
  have hCVD : IntervalIntegrable (fun s => stateC (x s) * (stateV (x s) + stateD (x s)))
      volume 0 t :=
    ((continuousOn_coord hcont 0).mul
      ((continuousOn_coord hcont 4).add (continuousOn_coord hcont 5))).intervalIntegrable_of_Icc ht
  have hftc : (∫ s in (0 : ℝ)..t, -p.ι * stateC (x s) * (stateV (x s) + stateD (x s))) =
      stateC (x t) - stateC (x 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => stateC (x s))
      (f' := fun s => -p.ι * stateC (x s) * (stateV (x s) + stateD (x s))) (fun s hs => ?_) ?_
    · rw [uIcc_of_le ht] at hs
      exact hsol.hasDerivAt_C hs
    · simpa only [mul_assoc] using hCVD.const_mul (-p.ι)
  have hrewrite : (fun s => -p.ι * stateC (x s) * (stateV (x s) + stateD (x s))) =
      fun s => (-p.ι) * (stateC (x s) * (stateV (x s) + stateD (x s))) := by
    ext s; ring
  rw [hrewrite, intervalIntegral.integral_const_mul] at hftc
  linarith

/-! ### Finite-time accumulation integrals, residual identities, and $\varepsilon$-cutoff bounds -/

/-- Accumulated HV-only infected cell lysis integral on $[0, t]$:
$I_V(t) = \int_0^t \alpha C_V(s)\,ds$. -/
noncomputable def accumCV (p : Params) (x : ℝ → State) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, p.α * stateCV (x s)

/-- Accumulated coinfected cell lysis integral on $[0, t]$:
$I_{DV}(t) = \int_0^t \alpha C_{DV}(s)\,ds$. -/
noncomputable def accumCDV (p : Params) (x : ℝ → State) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, p.α * stateCDV (x s)

/-- Definitional equation for `accumCV`. -/
lemma accumCV_def (p : Params) (x : ℝ → State) (t : ℝ) :
    accumCV p x t = ∫ s in (0 : ℝ)..t, p.α * stateCV (x s) := rfl

/-- Definitional equation for `accumCDV`. -/
lemma accumCDV_def (p : Params) (x : ℝ → State) (t : ℝ) :
    accumCDV p x t = ∫ s in (0 : ℝ)..t, p.α * stateCDV (x s) := rfl

/-- Pulling $\alpha$ out of `accumCV`. -/
lemma accumCV_eq_mul_integral (p : Params) (x : ℝ → State) (t : ℝ) :
    accumCV p x t = p.α * ∫ s in (0 : ℝ)..t, stateCV (x s) :=
  intervalIntegral.integral_const_mul _ _

/-- Pulling $\alpha$ out of `accumCDV`. -/
lemma accumCDV_eq_mul_integral (p : Params) (x : ℝ → State) (t : ℝ) :
    accumCDV p x t = p.α * ∫ s in (0 : ℝ)..t, stateCDV (x s) :=
  intervalIntegral.integral_const_mul _ _

/-- Exact finite-horizon form of Eq. `\label{eq:v:t_dv}` with residual cells
$C(t) + C_D(t)$: under $C_D(0) = 0$,
$V(t) = V(0) - C(0) + \eta I_V(t) + (\eta / \kappa) I_{DV}(t) + (C(t) + C_D(t))$. -/
theorem finite_V_eq {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hCD0 : stateCD (x 0) = 0) :
    stateV (x t) = stateV (x 0) - stateC (x 0) + p.eta * accumCV p x t +
      (p.eta / p.kappa) * accumCDV p x t + (stateC (x t) + stateCD (x t)) := by
  have h := integral_C_add_CD_eq ht hsol hcont
  rw [hCD0] at h
  rw [accumCV_eq_mul_integral, accumCDV_eq_mul_integral]
  set i1 := ∫ s in (0 : ℝ)..t, stateCV (x s)
  set i2 := ∫ s in (0 : ℝ)..t, stateCDV (x s)
  linear_combination -h

/-- Exact finite-horizon form of Eq. `\label{eq:D:t_dv}` with residual cells
$C_V(t) + C(t)$: under $C_V(0) = 0$,
$D(t) = D(0) - C(0) + (\beta \eta + 1) I_V(t) + (\eta / \kappa)(\beta + \delta) I_{DV}(t)
+ (C_V(t) + C(t))$. -/
theorem finite_D_eq {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hCV0 : stateCV (x 0) = 0) :
    stateD (x t) = stateD (x 0) - stateC (x 0) + (p.β * p.eta + 1) * accumCV p x t +
      (p.eta / p.kappa) * (p.β + p.δ) * accumCDV p x t + (stateCV (x t) + stateC (x t)) := by
  have h := integral_CV_add_C_eq ht hsol hcont
  rw [hCV0] at h
  rw [accumCV_eq_mul_integral, accumCDV_eq_mul_integral]
  set i1 := ∫ s in (0 : ℝ)..t, stateCV (x s)
  set i2 := ∫ s in (0 : ℝ)..t, stateCDV (x s)
  linear_combination -h

/-- Exact finite-horizon form of Eq. `\label{eq:Iv:Idv}`: under initial conditions
$C_V(0) = C_D(0) = C_{DV}(0) = 0$, $I_V(t) + I_{DV}(t) = C(0) - C_T(t)$. -/
theorem finite_accumCV_add_accumCDV_eq {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0) :
    accumCV p x t + accumCDV p x t = stateC (x 0) - totalCells (x t) := by
  have h := integral_totalCells_eq ht hsol hcont
  simp only [totalCells_def, hCV0, hCD0, hCDV0, add_zero] at h
  rw [accumCV_eq_mul_integral, accumCDV_eq_mul_integral, totalCells_def]
  linarith

/-- Exact finite-horizon form of Eq. `\label{eq:vfinalDfinal}` with residual cell terms:
under $C_V(0) = C_D(0) = C_{DV}(0) = 0$ and $V(0) + D(0) = m C(0)$,
$V(t) + D(t) = (m - 2 + B) C(0) + I_V(t) + ((2 - B) C(t) + (1 - B) C_V(t) +
(1 - B) C_D(t) - B C_{DV}(t))$. -/
theorem finite_sum_eq_add_accumCV {p : Params} {x : ℝ → State} {t m : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hm : stateV (x 0) + stateD (x 0) = m * stateC (x 0))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0) :
    stateV (x t) + stateD (x t) = (m - 2 + p.B) * stateC (x 0) + accumCV p x t +
      ((2 - p.B) * stateC (x t) + (1 - p.B) * stateCV (x t) +
        (1 - p.B) * stateCD (x t) - p.B * stateCDV (x t)) := by
  have hV := finite_V_eq ht hsol hcont hCD0
  have hD := finite_D_eq ht hsol hcont hCV0
  have hI := finite_accumCV_add_accumCDV_eq ht hsol hcont hCV0 hCD0 hCDV0
  have hB1 : p.eta * (1 + p.β) = p.B := p.eta_mul_one_add_β
  have hB2 : (1 + p.β + p.δ) * (p.eta / p.kappa) = p.B := p.coinfected_burst_size
  rw [hV, hD, totalCells_def] at *
  linear_combination hm + p.B * hI + accumCV p x t * hB1 + accumCDV p x t * hB2

/-- Exact finite-horizon form of repaired Eq. `\label{eq:vfinalDfinal:2}` with residual cell
terms: $V(t) + D(t) = (m - 1 + B) C(0) - I_{DV}(t) + ((1 - B) C(t) - B C_V(t) -
B C_D(t) - (1 + B) C_{DV}(t))$. -/
theorem finite_sum_eq_sub_accumCDV {p : Params} {x : ℝ → State} {t m : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hm : stateV (x 0) + stateD (x 0) = m * stateC (x 0))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0) :
    stateV (x t) + stateD (x t) = (m - 1 + p.B) * stateC (x 0) - accumCDV p x t +
      ((1 - p.B) * stateC (x t) - p.B * stateCV (x t) -
        p.B * stateCD (x t) - (1 + p.B) * stateCDV (x t)) := by
  have hsum := finite_sum_eq_add_accumCV ht hsol hcont hm hCV0 hCD0 hCDV0
  have hI := finite_accumCV_add_accumCDV_eq ht hsol hcont hCV0 hCD0 hCDV0
  rw [totalCells_def] at hI
  linarith

/-- Finite-horizon formula for $\alpha$: whenever $C(0) - C_T(t) > 0$,
$\alpha = (C(0) - C_T(t)) / \int_0^t (C_V(s) + C_{DV}(s))\,ds$. -/
theorem finite_alpha_eq_div_integral {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hpos : 0 < stateC (x 0) - totalCells (x t)) :
    p.α = (stateC (x 0) - totalCells (x t)) /
      (∫ s in (0 : ℝ)..t, (stateCV (x s) + stateCDV (x s))) := by
  have hCV : IntervalIntegrable (fun s => stateCV (x s)) volume 0 t :=
    (continuousOn_coord hcont 1).intervalIntegrable_of_Icc ht
  have hCDV : IntervalIntegrable (fun s => stateCDV (x s)) volume 0 t :=
    (continuousOn_coord hcont 3).intervalIntegrable_of_Icc ht
  have h := integral_totalCells_eq ht hsol hcont
  simp only [totalCells_def, hCV0, hCD0, hCDV0, add_zero] at h
  rw [← intervalIntegral.integral_add hCV hCDV] at h
  have hmul : p.α * (∫ s in (0 : ℝ)..t, (stateCV (x s) + stateCDV (x s))) =
      stateC (x 0) - totalCells (x t) := by
    rw [totalCells_def]; linarith
  have hne : (∫ s in (0 : ℝ)..t, (stateCV (x s) + stateCDV (x s))) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    linarith
  exact (eq_div_iff hne).mpr hmul

/-- Finite-horizon formula for $\iota$: whenever $C(0) - C(t) > 0$,
$\iota = (C(0) - C(t)) / \int_0^t C(s)(V(s) + D(s))\,ds$. -/
theorem finite_iota_eq_div_integral {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hpos : 0 < stateC (x 0) - stateC (x t)) :
    p.ι = (stateC (x 0) - stateC (x t)) /
      (∫ s in (0 : ℝ)..t, stateC (x s) * (stateV (x s) + stateD (x s))) := by
  have h := integral_susceptible_cells_eq ht hsol hcont
  have hne : (∫ s in (0 : ℝ)..t, stateC (x s) * (stateV (x s) + stateD (x s))) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    linarith
  exact (eq_div_iff hne).mpr h.symm

/-- Finite-horizon formula for $\iota / \alpha$ with residual factors $(C(0) - C(t))$ and
$(C(0) - C_T(t))$. -/
theorem finite_iota_div_alpha_eq_ratio {p : Params} {x : ℝ → State} {t : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hposT : 0 < stateC (x 0) - totalCells (x t)) (hposC : 0 < stateC (x 0) - stateC (x t)) :
    p.ι / p.α = ((stateC (x 0) - stateC (x t)) / (stateC (x 0) - totalCells (x t))) *
      ((∫ s in (0 : ℝ)..t, (stateCV (x s) + stateCDV (x s))) /
        (∫ s in (0 : ℝ)..t, stateC (x s) * (stateV (x s) + stateD (x s)))) := by
  have hα := finite_alpha_eq_div_integral ht hsol hcont hCV0 hCD0 hCDV0 hposT
  have hι := finite_iota_eq_div_integral ht hsol hcont hposC
  set num := ∫ s in (0 : ℝ)..t, (stateCV (x s) + stateCDV (x s))
  set den := ∫ s in (0 : ℝ)..t, stateC (x s) * (stateV (x s) + stateD (x s))
  have hα_ne : p.α ≠ 0 := ne_of_gt p.α_pos
  have hι_ne : p.ι ≠ 0 := ne_of_gt p.ι_pos
  have hnum_ne : num ≠ 0 := by intro h0; rw [h0, div_zero] at hα; exact hα_ne hα
  have hden_ne : den ≠ 0 := by intro h0; rw [h0, div_zero] at hι; exact hι_ne hι
  have hposT_ne : stateC (x 0) - totalCells (x t) ≠ 0 := ne_of_gt hposT
  rw [hι, hα]
  field_simp [hnum_ne, hden_ne, hposT_ne]

/-- Quantitative $\varepsilon$-threshold approximation to Eq. `\label{eq:ineq:vf:Df:C0}` (modeling
the numerical $10^{-10}$ cell-extinction cutoff in Section 4.2): along any nonnegative solution on
$[0, t]$ with $C_T(t) \le \varepsilon$, $V(t) + D(t)$ and $(V(t) + D(t)) / C(0)$ satisfy
$(m - 2 + B) C(0) - B \varepsilon \le V(t) + D(t) \le (m - 1 + B) C(0) + \varepsilon$ and
$B + m - 2 - B \varepsilon / C(0) \le (V(t) + D(t)) / C(0) \le B + m - 1 + \varepsilon / C(0)$. -/
theorem approx_extinction_sum_bounds {p : Params} {x : ℝ → State} {t m ε : ℝ} (ht : 0 ≤ t)
    (hsol : IsSolutionOn p x (Icc 0 t)) (hcont : ContinuousOn x (Icc 0 t))
    (hnn : ∀ s ∈ Icc 0 t, x s ∈ nonnegOrthant) (hC0 : 0 < stateC (x 0))
    (hm : stateV (x 0) + stateD (x 0) = m * stateC (x 0))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hε : totalCells (x t) ≤ ε) :
    ((m - 2 + p.B) * stateC (x 0) - p.B * ε ≤ stateV (x t) + stateD (x t) ∧
      stateV (x t) + stateD (x t) ≤ (m - 1 + p.B) * stateC (x 0) + ε) ∧
    (p.B + m - 2 - p.B * ε / stateC (x 0) ≤ (stateV (x t) + stateD (x t)) / stateC (x 0) ∧
      (stateV (x t) + stateD (x t)) / stateC (x 0) ≤ p.B + m - 1 + ε / stateC (x 0)) := by
  have hsum1 := finite_sum_eq_add_accumCV ht hsol hcont hm hCV0 hCD0 hCDV0
  have hsum2 := finite_sum_eq_sub_accumCDV ht hsol hcont hm hCV0 hCD0 hCDV0
  have hmem := (mem_nonnegOrthant_iff (x t)).mp (hnn t ⟨ht, le_rfl⟩)
  have hIV_nn : 0 ≤ accumCV p x t := by
    rw [accumCV_def]
    exact intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg p.α_pos.le ((mem_nonnegOrthant_iff (x s)).mp (hnn s hs)).2.1
  have hIDV_nn : 0 ≤ accumCDV p x t := by
    rw [accumCDV_def]
    exact intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg p.α_pos.le ((mem_nonnegOrthant_iff (x s)).mp (hnn s hs)).2.2.2.1
  have hCT_def : totalCells (x t) =
      stateC (x t) + stateCV (x t) + stateCD (x t) + stateCDV (x t) := rfl
  have hB_le : p.B * stateC (x t) + p.B * stateCV (x t) + p.B * stateCD (x t) +
      p.B * stateCDV (x t) ≤ p.B * ε := by
    have hmul : p.B * totalCells (x t) ≤ p.B * ε := mul_le_mul_of_nonneg_left hε p.B_pos.le
    rw [hCT_def] at hmul
    linarith
  have hB_nn : 0 ≤ p.B * stateC (x t) + p.B * stateCV (x t) + p.B * stateCD (x t) +
      p.B * stateCDV (x t) := by
    have hCT_nn : 0 ≤ totalCells (x t) := by
      rw [hCT_def]
      linarith [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]
    have hmul : 0 ≤ p.B * totalCells (x t) := mul_nonneg p.B_pos.le hCT_nn
    rw [hCT_def] at hmul
    linarith
  have hlo : (m - 2 + p.B) * stateC (x 0) - p.B * ε ≤ stateV (x t) + stateD (x t) := by
    linarith [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]
  have hhi : stateV (x t) + stateD (x t) ≤ (m - 1 + p.B) * stateC (x 0) + ε := by
    have hC_le : stateC (x t) ≤ ε := by
      rw [hCT_def] at hε
      linarith [hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]
    linarith [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1]
  refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hC0]
    have hmul : p.B * ε / stateC (x 0) * stateC (x 0) = p.B * ε :=
      div_mul_cancel₀ _ (ne_of_gt hC0)
    nlinarith
  · rw [div_le_iff₀ hC0]
    have hmul : ε / stateC (x 0) * stateC (x 0) = ε := div_mul_cancel₀ _ (ne_of_gt hC0)
    nlinarith

/-! ### Asymptotic ($t \to +\infty$) exact conservation laws and parameter formulas -/

/-- Asymptotic accumulated HV-only infected cell lysis integral over $(0, \infty)$:
$I_V = \int_0^\infty \alpha C_V(s)\,ds$. -/
noncomputable def accumCVInf (p : Params) (x : ℝ → State) : ℝ :=
  ∫ s in Ioi (0 : ℝ), p.α * stateCV (x s)

/-- Asymptotic accumulated coinfected cell lysis integral over $(0, \infty)$:
$I_{DV} = \int_0^\infty \alpha C_{DV}(s)\,ds$. -/
noncomputable def accumCDVInf (p : Params) (x : ℝ → State) : ℝ :=
  ∫ s in Ioi (0 : ℝ), p.α * stateCDV (x s)

/-- Definitional equation for `accumCVInf`. -/
lemma accumCVInf_def (p : Params) (x : ℝ → State) :
    accumCVInf p x = ∫ s in Ioi (0 : ℝ), p.α * stateCV (x s) := rfl

/-- Definitional equation for `accumCDVInf`. -/
lemma accumCDVInf_def (p : Params) (x : ℝ → State) :
    accumCDVInf p x = ∫ s in Ioi (0 : ℝ), p.α * stateCDV (x s) := rfl

/-- Pulling $\alpha$ out of `accumCVInf`. -/
lemma accumCVInf_eq_mul_integral (p : Params) (x : ℝ → State) :
    accumCVInf p x = p.α * ∫ s in Ioi (0 : ℝ), stateCV (x s) :=
  MeasureTheory.integral_const_mul _ _

/-- Pulling $\alpha$ out of `accumCDVInf`. -/
lemma accumCDVInf_eq_mul_integral (p : Params) (x : ℝ → State) :
    accumCDVInf p x = p.α * ∫ s in Ioi (0 : ℝ), stateCDV (x s) :=
  MeasureTheory.integral_const_mul _ _

/-- Nonnegativity of `accumCVInf` for nonnegative trajectories. -/
lemma accumCVInf_nonneg (p : Params) {x : ℝ → State} (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant) :
    0 ≤ accumCVInf p x := by
  rw [accumCVInf_def]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg p.α_pos.le ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)).2.1

/-- Nonnegativity of `accumCDVInf` for nonnegative trajectories. -/
lemma accumCDVInf_nonneg (p : Params) {x : ℝ → State} (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant) :
    0 ≤ accumCDVInf p x := by
  rw [accumCDVInf_def]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg p.α_pos.le ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)).2.2.2.1

private lemma tendsto_cellCoords_zero {x : ℝ → State}
    (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0)) :
    Tendsto (fun t => stateC (x t)) atTop (𝓝 0) ∧
    Tendsto (fun t => stateCV (x t)) atTop (𝓝 0) ∧
    Tendsto (fun t => stateCD (x t)) atTop (𝓝 0) ∧
    Tendsto (fun t => stateCDV (x t)) atTop (𝓝 0) := by
  have squeeze : ∀ (f : ℝ → ℝ), (∀ t ≥ 0, 0 ≤ f t) → (∀ t ≥ 0, f t ≤ totalCells (x t)) →
      Tendsto f atTop (𝓝 0) := fun f h0 hle =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCT_lim
      (eventually_ge_atTop 0 |>.mono h0) (eventually_ge_atTop 0 |>.mono hle)
  refine ⟨squeeze _ ?_ ?_, squeeze _ ?_ ?_, squeeze _ ?_ ?_, squeeze _ ?_ ?_⟩
  · intro t ht; exact ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).1
  · intro t ht; have h := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht)
    rw [totalCells_def]; linarith [h.2.1, h.2.2.1, h.2.2.2.1]
  · intro t ht; exact ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.1
  · intro t ht; have h := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht)
    rw [totalCells_def]; linarith [h.1, h.2.2.1, h.2.2.2.1]
  · intro t ht; exact ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.2.1
  · intro t ht; have h := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht)
    rw [totalCells_def]; linarith [h.1, h.2.1, h.2.2.2.1]
  · intro t ht; exact ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.2.2.1
  · intro t ht; have h := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht)
    rw [totalCells_def]; linarith [h.1, h.2.1, h.2.2.1]

private lemma integrableOn_of_const_mul {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : IntegrableOn (fun t => c * f t) s) : IntegrableOn f s := by
  have h : Integrable (fun t => c⁻¹ * (c * f t)) (volume.restrict s) := hf.const_mul c⁻¹
  simpa [IntegrableOn, inv_mul_cancel_left₀ hc] using h

/-- Automatic integrability of $C_V$, $C_{DV}$, and $\alpha(C_V + C_{DV})$ on $(0, \infty)$ for
any global nonnegative solution with $C_T(t) \to 0$. -/
theorem integrableOn_CV_CDV_Ioi {p : Params} {x : ℝ → State}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0)) :
    IntegrableOn (fun t => stateCV (x t)) (Ioi 0) ∧
    IntegrableOn (fun t => stateCDV (x t)) (Ioi 0) ∧
    IntegrableOn (fun t => p.α * (stateCV (x t) + stateCDV (x t))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), p.α * (stateCV (x t) + stateCDV (x t)) = totalCells (x 0) := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => -totalCells (x s)) (p.α * (stateCV (x t) + stateCDV (x t))) t :=
    fun t ht => (hsol.hasDerivAt_totalCells ht).neg.congr_deriv (by ring)
  have hnn_deriv : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ p.α * (stateCV (x t) + stateCDV (x t)) :=
    fun t ht => by
      have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
      exact mul_nonneg p.α_pos.le (add_nonneg hm.2.1 hm.2.2.2.1)
  have htot_int : IntegrableOn (fun t => p.α * (stateCV (x t) + stateCDV (x t))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn_deriv (by simpa only [neg_zero] using hCT_lim.neg)
  have htot_eq : ∫ t in Ioi (0 : ℝ), p.α * (stateCV (x t) + stateCDV (x t)) = totalCells (x 0) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn_deriv
      (by simpa only [neg_zero] using hCT_lim.neg)
    simpa using h
  have hcont : ContinuousOn x (Ici 0) := continuousOn_of_isSolutionOn hsol
  have hαCV : IntegrableOn (fun t => p.α * stateCV (x t)) (Ioi 0) := by
    have haes : AEStronglyMeasurable (fun t => p.α * stateCV (x t)) (volume.restrict (Ioi 0)) :=
      (continuousOn_const.mul ((continuousOn_coord hcont 1).mono Ioi_subset_Ici_self)
        ).aestronglyMeasurable measurableSet_Ioi
    refine htot_int.mono' haes ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p.α_pos.le hm.2.1)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm.2.2.2.1) p.α_pos.le
  have hαCDV : IntegrableOn (fun t => p.α * stateCDV (x t)) (Ioi 0) := by
    have haes : AEStronglyMeasurable (fun t => p.α * stateCDV (x t)) (volume.restrict (Ioi 0)) :=
      (continuousOn_const.mul ((continuousOn_coord hcont 3).mono Ioi_subset_Ici_self)
        ).aestronglyMeasurable measurableSet_Ioi
    refine htot_int.mono' haes ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg p.α_pos.le hm.2.2.2.1)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm.2.1) p.α_pos.le
  have hα_ne : p.α ≠ 0 := ne_of_gt p.α_pos
  exact ⟨integrableOn_of_const_mul hα_ne hαCV, integrableOn_of_const_mul hα_ne hαCDV,
    htot_int, htot_eq⟩

/-- Automatic integrability of $C (V + D)$ on $(0, \infty)$ and exact integral identity
$\iota \int_0^\infty C(s)(V(s) + D(s))\,ds = C(0)$ for any nonnegative solution with
$C_T(t) \to 0$. -/
theorem integrableOn_infectionFlux_Ioi {p : Params} {x : ℝ → State}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0)) :
    IntegrableOn (fun t => stateC (x t) * (stateV (x t) + stateD (x t))) (Ioi 0) ∧
    p.ι * ∫ t in Ioi (0 : ℝ), stateC (x t) * (stateV (x t) + stateD (x t)) = stateC (x 0) := by
  have hC_lim := (tendsto_cellCoords_zero hnn hCT_lim).1
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => -stateC (x s))
        (p.ι * (stateC (x t) * (stateV (x t) + stateD (x t)))) t := fun t ht =>
    (hsol.hasDerivAt_C ht).neg.congr_deriv (by ring)
  have hnn_deriv : ∀ t ∈ Ioi (0 : ℝ),
      0 ≤ p.ι * (stateC (x t) * (stateV (x t) + stateD (x t))) := fun t ht => by
    have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
    exact mul_nonneg p.ι_pos.le (mul_nonneg hm.1 (add_nonneg hm.2.2.2.2.1 hm.2.2.2.2.2))
  have hint_mul : IntegrableOn (fun t => p.ι * (stateC (x t) * (stateV (x t) + stateD (x t))))
      (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnn_deriv (by simpa only [neg_zero] using hC_lim.neg)
  have heq_mul : ∫ t in Ioi (0 : ℝ), p.ι * (stateC (x t) * (stateV (x t) + stateD (x t))) =
      stateC (x 0) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn_deriv
      (by simpa only [neg_zero] using hC_lim.neg)
    simpa using h
  have hint : IntegrableOn (fun t => stateC (x t) * (stateV (x t) + stateD (x t))) (Ioi 0) :=
    integrableOn_of_const_mul (ne_of_gt p.ι_pos) hint_mul
  rw [MeasureTheory.integral_const_mul] at heq_mul
  exact ⟨hint, heq_mul⟩

/-- Eq. `\label{eq:Iv:Idv}` at $t = +\infty$: along any nonnegative global solution with
$C_V(0) = C_D(0) = C_{DV}(0) = 0$ and $C_T(t) \to 0$, $I_V + I_{DV} = C(0)$. -/
theorem accumCVInf_add_accumCDVInf_eq {p : Params} {x : ℝ → State}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0)) :
    accumCVInf p x + accumCDVInf p x = stateC (x 0) := by
  obtain ⟨hCV, hCDV, _, htot_eq⟩ := integrableOn_CV_CDV_Ioi hsol hnn hCT_lim
  rw [accumCVInf_def, accumCDVInf_def, ← MeasureTheory.integral_add (hCV.const_mul p.α)
    (hCDV.const_mul p.α)]
  have hrewrite : (fun s => p.α * stateCV (x s) + p.α * stateCDV (x s)) =
      fun s => p.α * (stateCV (x s) + stateCDV (x s)) := by
    ext s; ring
  rw [hrewrite, htot_eq, totalCells_def, hCV0, hCD0, hCDV0, add_zero, add_zero, add_zero]

/-- Eq. `\label{eq:v:t_dv}` at $t = +\infty$: under $C_D(0) = 0$, $C_T(t) \to 0$, and
$V(t) \to V_f$, $V_f = V(0) - C(0) + \eta I_V + (\eta / \kappa) I_{DV}$. -/
theorem finalV_eq_at_infinity {p : Params} {x : ℝ → State} {Vf : ℝ}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hCD0 : stateCD (x 0) = 0) (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0))
    (hV_lim : Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf)) :
    Vf = stateV (x 0) - stateC (x 0) + p.eta * accumCVInf p x +
      (p.eta / p.kappa) * accumCDVInf p x := by
  obtain ⟨hCV, hCDV, _, _⟩ := integrableOn_CV_CDV_Ioi hsol hnn hCT_lim
  have hcoords := tendsto_cellCoords_zero hnn hCT_lim
  have hlim : Tendsto (fun t => stateC (x t) + stateCD (x t) - stateV (x t)) atTop
      (𝓝 (0 + 0 - Vf)) := (hcoords.1.add hcoords.2.2.1).sub hV_lim
  have hint : IntegrableOn
      (fun t => -(p.α * p.eta * stateCV (x t) + (p.α * p.eta / p.kappa) * stateCDV (x t)))
      (Ioi 0) :=
    ((hCV.const_mul (p.α * p.eta)).add (hCDV.const_mul (p.α * p.eta / p.kappa))).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hasDerivAt_C_add_CD_sub_V hsol ht) hint hlim
  rw [MeasureTheory.integral_neg,
    MeasureTheory.integral_add (hCV.const_mul (p.α * p.eta))
      (hCDV.const_mul (p.α * p.eta / p.kappa)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hCD0] at hftc
  rw [accumCVInf_eq_mul_integral, accumCDVInf_eq_mul_integral]
  set i1 := ∫ s in Ioi (0 : ℝ), stateCV (x s)
  set i2 := ∫ s in Ioi (0 : ℝ), stateCDV (x s)
  linear_combination hftc

/-- Eq. `\label{eq:D:t_dv}` at $t = +\infty$: under $C_V(0) = 0$, $C_T(t) \to 0$, and
$D(t) \to D_f$, $D_f = D(0) - C(0) + (\beta \eta + 1) I_V +
(\eta / \kappa)(\beta + \delta) I_{DV}$. -/
theorem finalD_eq_at_infinity {p : Params} {x : ℝ → State} {Df : ℝ}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hCV0 : stateCV (x 0) = 0) (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0))
    (hD_lim : Tendsto (fun t => stateD (x t)) atTop (𝓝 Df)) :
    Df = stateD (x 0) - stateC (x 0) + (p.β * p.eta + 1) * accumCVInf p x +
      (p.eta / p.kappa) * (p.β + p.δ) * accumCDVInf p x := by
  obtain ⟨hCV, hCDV, _, _⟩ := integrableOn_CV_CDV_Ioi hsol hnn hCT_lim
  have hcoords := tendsto_cellCoords_zero hnn hCT_lim
  have hlim : Tendsto (fun t => stateCV (x t) + stateC (x t) - stateD (x t)) atTop
      (𝓝 (0 + 0 - Df)) := (hcoords.2.1.add hcoords.1).sub hD_lim
  have hint : IntegrableOn
      (fun t => -(p.α * (p.β * p.eta + 1) * stateCV (x t) +
        (p.α * p.eta / p.kappa) * (p.β + p.δ) * stateCDV (x t))) (Ioi 0) :=
    ((hCV.const_mul (p.α * (p.β * p.eta + 1))).add
      (hCDV.const_mul ((p.α * p.eta / p.kappa) * (p.β + p.δ)))).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hasDerivAt_CV_add_C_sub_D hsol ht) hint hlim
  rw [MeasureTheory.integral_neg,
    MeasureTheory.integral_add (hCV.const_mul (p.α * (p.β * p.eta + 1)))
      (hCDV.const_mul ((p.α * p.eta / p.kappa) * (p.β + p.δ))),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hCV0] at hftc
  rw [accumCVInf_eq_mul_integral, accumCDVInf_eq_mul_integral]
  set i1 := ∫ s in Ioi (0 : ℝ), stateCV (x s)
  set i2 := ∫ s in Ioi (0 : ℝ), stateCDV (x s)
  linear_combination hftc

/-- Asymptotic parameter-identification identity for $\alpha$ (Section 4.2, lines 675–680):
if $C(0) > 0$, $C_V(0) = C_D(0) = C_{DV}(0) = 0$, and $C_T(t) \to 0$, then
$\alpha = C(0) / \int_0^\infty (C_V(s) + C_{DV}(s))\,ds$. -/
theorem alpha_eq_div_integral_Ioi {p : Params} {x : ℝ → State}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hC0 : 0 < stateC (x 0))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0)) :
    p.α = stateC (x 0) / (∫ s in Ioi (0 : ℝ), (stateCV (x s) + stateCDV (x s))) := by
  obtain ⟨hCV, hCDV, _, htot_eq⟩ := integrableOn_CV_CDV_Ioi hsol hnn hCT_lim
  rw [MeasureTheory.integral_const_mul, totalCells_def, hCV0, hCD0, hCDV0,
    add_zero, add_zero, add_zero] at htot_eq
  have hne : (∫ s in Ioi (0 : ℝ), (stateCV (x s) + stateCDV (x s))) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htot_eq
    linarith
  exact (eq_div_iff hne).mpr htot_eq

/-- Asymptotic parameter-identification identity for $\iota$ (Section 4.2, line 693):
if $C(0) > 0$ and $C_T(t) \to 0$, then
$\iota = C(0) / \int_0^\infty C(s)(V(s) + D(s))\,ds$. -/
theorem iota_eq_div_integral_Ioi {p : Params} {x : ℝ → State}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hC0 : 0 < stateC (x 0))
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0)) :
    p.ι = stateC (x 0) /
      (∫ s in Ioi (0 : ℝ), stateC (x s) * (stateV (x s) + stateD (x s))) := by
  obtain ⟨_, hι_eq⟩ := integrableOn_infectionFlux_Ioi hsol hnn hCT_lim
  have hne : (∫ s in Ioi (0 : ℝ), stateC (x s) * (stateV (x s) + stateD (x s))) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hι_eq
    linarith
  exact (eq_div_iff hne).mpr hι_eq

/-- Eq. `\label{lameua}` at $t = +\infty$: efficiency ratio of DVG production,
$\iota / \alpha = (\int_0^\infty (C_V(s) + C_{DV}(s))\,ds) /
(\int_0^\infty C(s)(V(s) + D(s))\,ds)$. -/
theorem iota_div_alpha_eq_ratio_Ioi {p : Params} {x : ℝ → State}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hC0 : 0 < stateC (x 0))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0)) :
    p.ι / p.α =
      (∫ s in Ioi (0 : ℝ), (stateCV (x s) + stateCDV (x s))) /
        (∫ s in Ioi (0 : ℝ), stateC (x s) * (stateV (x s) + stateD (x s))) := by
  have hα := alpha_eq_div_integral_Ioi hsol hnn hC0 hCV0 hCD0 hCDV0 hCT_lim
  have hι := iota_eq_div_integral_Ioi hsol hnn hC0 hCT_lim
  have hC0_ne : stateC (x 0) ≠ 0 := ne_of_gt hC0
  have hα_ne : p.α ≠ 0 := ne_of_gt p.α_pos
  have hι_ne : p.ι ≠ 0 := ne_of_gt p.ι_pos
  set num := ∫ s in Ioi (0 : ℝ), (stateCV (x s) + stateCDV (x s))
  set den := ∫ s in Ioi (0 : ℝ), stateC (x s) * (stateV (x s) + stateD (x s))
  have hnum_ne : num ≠ 0 := by intro h0; rw [h0, div_zero] at hα; exact hα_ne hα
  have hden_ne : den ≠ 0 := by intro h0; rw [h0, div_zero] at hι; exact hι_ne hι
  rw [hι, hα]
  field_simp [hC0_ne, hnum_ne, hden_ne]

/-- Eq. `\label{eq:vfinalDfinal}` at $t = +\infty$: with initial MOI $m = (V_0 + D_0) / C_0$ (so
$V_0 + D_0 = m C_0$), $V_f + D_f = (m - 2 + B) C_0 + I_V$. -/
theorem final_sum_eq_add_accumCVInf {p : Params} {x : ℝ → State} {m Vf Df : ℝ}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hm : stateV (x 0) + stateD (x 0) = m * stateC (x 0))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0))
    (hV_lim : Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf))
    (hD_lim : Tendsto (fun t => stateD (x t)) atTop (𝓝 Df)) :
    Vf + Df = (m - 2 + p.B) * stateC (x 0) + accumCVInf p x := by
  have hV := finalV_eq_at_infinity hsol hnn hCD0 hCT_lim hV_lim
  have hD := finalD_eq_at_infinity hsol hnn hCV0 hCT_lim hD_lim
  have hI := accumCVInf_add_accumCDVInf_eq hsol hnn hCV0 hCD0 hCDV0 hCT_lim
  have hB1 : p.eta * (1 + p.β) = p.B := p.eta_mul_one_add_β
  have hB2 : (1 + p.β + p.δ) * (p.eta / p.kappa) = p.B := p.coinfected_burst_size
  rw [hV, hD]
  linear_combination hm + p.B * hI + accumCVInf p x * hB1 + accumCDVInf p x * hB2

/-- Repaired Eq. `\label{eq:vfinalDfinal:2}` at $t = +\infty$: substituting
$I_V = C_0 - I_{DV}$ into Eq. `\label{eq:vfinalDfinal}` yields
$V_f + D_f = (m - 1 + B) C_0 - I_{DV}$ (correcting the sign typo $+ I_{DV}$ in the source). -/
theorem final_sum_eq_sub_accumCDVInf {p : Params} {x : ℝ → State} {m Vf Df : ℝ}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hm : stateV (x 0) + stateD (x 0) = m * stateC (x 0))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0))
    (hV_lim : Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf))
    (hD_lim : Tendsto (fun t => stateD (x t)) atTop (𝓝 Df)) :
    Vf + Df = (m - 1 + p.B) * stateC (x 0) - accumCDVInf p x := by
  have hsum := final_sum_eq_add_accumCVInf hsol hnn hm hCV0 hCD0 hCDV0 hCT_lim hV_lim hD_lim
  have hI := accumCVInf_add_accumCDVInf_eq hsol hnn hCV0 hCD0 hCDV0 hCT_lim
  linarith

/-- Eqs. `\label{eq:ineq:vf:Df}` and `\label{eq:ineq:vf:Df:C0}` at $t = +\infty$: for any
nonnegative global solution with $C_0 > 0$, $C_V(0) = C_D(0) = C_{DV}(0) = 0$, $C_T(t) \to 0$,
$V(t) \to V_f$, and $D(t) \to D_f$,
$(m - 2 + B) C_0 \le V_f + D_f \le (m - 1 + B) C_0$ and
$B + m - 2 \le (V_f + D_f) / C_0 \le B + m - 1$. -/
theorem next_passage_moi_bounds_Ioi {p : Params} {x : ℝ → State} {m Vf Df : ℝ}
    (hsol : IsSolutionOn p x (Ici 0)) (hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant)
    (hC0 : 0 < stateC (x 0)) (hm : stateV (x 0) + stateD (x 0) = m * stateC (x 0))
    (hCV0 : stateCV (x 0) = 0) (hCD0 : stateCD (x 0) = 0) (hCDV0 : stateCDV (x 0) = 0)
    (hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0))
    (hV_lim : Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf))
    (hD_lim : Tendsto (fun t => stateD (x t)) atTop (𝓝 Df)) :
    ((m - 2 + p.B) * stateC (x 0) ≤ Vf + Df ∧ Vf + Df ≤ (m - 1 + p.B) * stateC (x 0)) ∧
    (p.B + m - 2 ≤ (Vf + Df) / stateC (x 0) ∧ (Vf + Df) / stateC (x 0) ≤ p.B + m - 1) := by
  have hsum1 := final_sum_eq_add_accumCVInf hsol hnn hm hCV0 hCD0 hCDV0 hCT_lim hV_lim hD_lim
  have hsum2 := final_sum_eq_sub_accumCDVInf hsol hnn hm hCV0 hCD0 hCDV0 hCT_lim hV_lim hD_lim
  have hIV_nn : 0 ≤ accumCVInf p x := accumCVInf_nonneg p hnn
  have hIDV_nn : 0 ≤ accumCDVInf p x := accumCDVInf_nonneg p hnn
  have hlo : (m - 2 + p.B) * stateC (x 0) ≤ Vf + Df := by linarith
  have hhi : Vf + Df ≤ (m - 1 + p.B) * stateC (x 0) := by linarith
  refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hC0]; linarith
  · rw [div_le_iff₀ hC0]; linarith

/-! ### Global convergence to $\Pi_{V D}$ when $V_0 > C_0$ and intended-domain witnesses -/

/-- For any initial state $x_0 = (C_0, 0, 0, 0, V_0, D_0)$ with $C_0 > 0$, $V_0 > C_0$, and
$D_0 \ge 0$, the unique global forward solution `x = globalForwardSolution p x₀ hx₀` satisfies
$V(t) \ge V_0 - C_0 > 0$, $C(t) + C_D(t) \le C_0 \exp(-\iota(V_0 - C_0)t)$, $C_T(t) \to 0$, and
converges as $t \to +\infty$ to an equilibrium $(0, 0, 0, 0, V_f, D_f) \in \Pi_{V D}$. -/
theorem tendsto_planeVD_of_high_V0 (p : Params) {C₀ V₀ D₀ : ℝ}
    (hC0 : 0 < C₀) (hV0 : C₀ < V₀) (hD0 : 0 ≤ D₀) :
    let x₀ := mkState C₀ 0 0 0 V₀ D₀
    have hx₀ : x₀ ∈ nonnegOrthant := by
      rw [mem_nonnegOrthant_iff]
      simp [x₀, hC0.le, (hC0.trans hV0).le, hD0]
    let x := globalForwardSolution p x₀ hx₀
    ∃ Vf Df : ℝ,
      (∀ t ≥ 0, V₀ - C₀ ≤ stateV (x t)) ∧
      (∀ t ≥ 0, stateC (x t) + stateCD (x t) ≤ C₀ * Real.exp (-p.ι * (V₀ - C₀) * t)) ∧
      Tendsto (fun t => totalCells (x t)) atTop (𝓝 0) ∧
      Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf) ∧
      Tendsto (fun t => stateD (x t)) atTop (𝓝 Df) ∧
      mkState 0 0 0 0 Vf Df ∈ planeVD ∧
      Tendsto x atTop (𝓝 (mkState 0 0 0 0 Vf Df)) := by
  intro x₀ hx₀ x
  have hsol : IsSolutionOn p x (Ici 0) := isSolutionOn_globalForwardSolution p x₀ hx₀
  have hcont : Continuous x := continuous_globalForwardSolution p x₀ hx₀
  have hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant :=
    fun t ht => mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ ht
  have hx0_eq : x 0 = x₀ := globalForwardSolution_zero p x₀ hx₀
  -- Step 1: C(t) + C_D(t) - V(t) is nonincreasing, so V(t) ≥ V₀ - C₀ > 0 for all t ≥ 0.
  have hV_lb : ∀ t ≥ 0, V₀ - C₀ ≤ stateV (x t) := fun t ht => by
    have h := integral_C_add_CD_eq ht (fun s hs => hsol s hs.1) hcont.continuousOn
    have hCV_nn : 0 ≤ ∫ s in (0 : ℝ)..t, stateCV (x s) :=
      intervalIntegral.integral_nonneg ht fun s hs =>
        ((mem_nonnegOrthant_iff (x s)).mp (hnn s hs.1)).2.1
    have hCDV_nn : 0 ≤ ∫ s in (0 : ℝ)..t, stateCDV (x s) :=
      intervalIntegral.integral_nonneg ht fun s hs =>
        ((mem_nonnegOrthant_iff (x s)).mp (hnn s hs.1)).2.2.2.1
    have hC_nn : 0 ≤ stateC (x t) := ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).1
    have hCD_nn : 0 ≤ stateCD (x t) := ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.2.1
    have ht1 : 0 ≤ p.α * p.eta * ∫ s in (0 : ℝ)..t, stateCV (x s) :=
      mul_nonneg (mul_nonneg p.α_pos.le p.eta_pos.le) hCV_nn
    have ht2 : 0 ≤ (p.α * p.eta / p.kappa) * ∫ s in (0 : ℝ)..t, stateCDV (x s) :=
      mul_nonneg (div_nonneg (mul_nonneg p.α_pos.le p.eta_pos.le) p.kappa_pos.le) hCDV_nn
    rw [hx0_eq] at h
    simp only [x₀, stateC_mkState, stateCD_mkState, stateV_mkState] at h
    linarith
  -- Step 2: Exponential decay of C(t) + C_D(t) at rate r = ι * (V₀ - C₀) > 0.
  let r : ℝ := p.ι * (V₀ - C₀)
  have hr_pos : 0 < r := mul_pos p.ι_pos (sub_pos.mpr hV0)
  have hCCD_exp : ∀ t ≥ 0, stateC (x t) + stateCD (x t) ≤ C₀ * Real.exp (-r * t) := fun t ht => by
    have hC_cont : ContinuousOn (fun s => stateC (x s) + stateCD (x s)) (Icc 0 t) :=
      ((continuousOn_coord hcont.continuousOn 0).add
        (continuousOn_coord hcont.continuousOn 2))
    have hle := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hC_cont continuousOn_const
      intervalIntegrable_const
      (f' := fun s => -p.ι * stateV (x s) * (stateC (x s) + stateCD (x s)))
      (q := fun _ => -r) (fun s hs => by
        have hd := (hsol.hasDerivAt_C hs.1.le).add (hsol.hasDerivAt_CD hs.1.le)
        exact hd.congr_deriv (by ring))
      (fun s hs => by
        have hm := (mem_nonnegOrthant_iff (x s)).mp (hnn s hs.1.le)
        have hsum_nn : 0 ≤ stateC (x s) + stateCD (x s) := add_nonneg hm.1 hm.2.2.1
        have hVs := hV_lb s hs.1.le
        have : r ≤ p.ι * stateV (x s) := mul_le_mul_of_nonneg_left hVs p.ι_pos.le
        nlinarith)
    have hint_eq : (∫ _ in (0 : ℝ)..t, (-r : ℝ)) = -r * t := by
      simp [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [hint_eq, hx0_eq] at hle
    simpa [x₀] using hle
  -- Step 3: C + C_D → 0 and C_V + C_{DV} is integrable with integrable derivative,
  -- hence C_V + C_{DV} → 0.
  have hexp_lim : Tendsto (fun t => C₀ * Real.exp (-r * t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t => Real.exp (-r * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr_pos))
    simpa using h0.const_mul C₀
  have hCCD_lim : Tendsto (fun t => stateC (x t) + stateCD (x t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (eventually_ge_atTop 0 |>.mono fun t ht =>
        add_nonneg ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).1
          ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.2.1)
      (eventually_ge_atTop 0 |>.mono hCCD_exp)
  have hCT_anti : Antitone (fun t => totalCells (x (max t 0))) := by
    intro a b hab
    have hmax : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    have h0b : 0 ≤ max b 0 := le_max_right _ _
    have ha_mem : max a 0 ∈ Icc 0 (max b 0) := ⟨le_max_right _ _, hmax⟩
    have hb_mem : max b 0 ∈ Icc 0 (max b 0) := right_mem_Icc.mpr h0b
    exact antitoneOn_totalCells (fun s hs => hsol s hs.1) hcont.continuousOn
      (fun s hs => hnn s hs.1) ha_mem hb_mem hmax
  have hCT_lim_gen : Tendsto (fun t => totalCells (x t)) atTop
      (𝓝 (⨅ t : ℝ, totalCells (x (max t 0)))) := by
    have hbdd : BddBelow (Set.range fun t : ℝ => totalCells (x (max t 0))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hm := (mem_nonnegOrthant_iff (x (max t 0))).mp (hnn _ (le_max_right _ _))
      dsimp only
      rw [totalCells_def]
      linarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
    refine (tendsto_atTop_ciInf hCT_anti hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
  have hf_int : IntegrableOn (fun t => stateCV (x t) + stateCDV (x t)) (Ioi 0) := by
    have hint_mul : IntegrableOn (fun t => p.α * (stateCV (x t) + stateCDV (x t))) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg' (g := fun t => -totalCells (x t))
        (fun t ht => (hsol.hasDerivAt_totalCells ht).neg.congr_deriv (by ring))
        (fun t ht => by
          have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
          exact mul_nonneg p.α_pos.le (add_nonneg hm.2.1 hm.2.2.2.1))
        hCT_lim_gen.neg
    exact integrableOn_of_const_mul (ne_of_gt p.α_pos) hint_mul
  let M : ℝ := V₀ + D₀ + p.B * C₀
  have hV_ub : ∀ t ≥ 0, stateV (x t) ≤ M := fun t ht => by
    have hbd := viral_load_le_initial_energy (p := p) (fun s hs => hsol s hs.1) hcont.continuousOn
      (fun s hs => hnn s hs.1) (right_mem_Icc.mpr ht)
    have hD_nn : 0 ≤ stateD (x t) := ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.2.2.2.2
    rw [hx0_eq] at hbd
    have : totalCells x₀ = C₀ := by simp [x₀, totalCells_def]
    simp only [x₀, stateV_mkState, stateD_mkState, this] at hbd
    linarith [hbd.2]
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => stateCV (x s) + stateCDV (x s))
        (p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)) -
          p.α * (stateCV (x t) + stateCDV (x t))) t := fun t ht =>
    ((hsol.hasDerivAt_CV ht.le).add (hsol.hasDerivAt_CDV ht.le)).congr_deriv (by ring)
  have hflux_int : IntegrableOn (fun t => p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)))
      (Ioi 0) := by
    have haes : AEStronglyMeasurable
        (fun t => p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)))
        (volume.restrict (Ioi 0)) := by
      have hc4 := continuousOn_coord (hcont.continuousOn (s := Ioi 0)) 4
      have hc0 := continuousOn_coord (hcont.continuousOn (s := Ioi 0)) 0
      have hc2 := continuousOn_coord (hcont.continuousOn (s := Ioi 0)) 2
      exact ((continuousOn_const.mul hc4).mul (hc0.add hc2)).aestronglyMeasurable
        measurableSet_Ioi
    have hdom : IntegrableOn (fun t => (p.ι * M * C₀) * Real.exp (-r * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hr_pos).const_mul (p.ι * M * C₀)
    refine hdom.mono' haes ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have hm := (mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)
    have hterm_nn : 0 ≤ p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)) :=
      mul_nonneg (mul_nonneg p.ι_pos.le hm.2.2.2.2.1) (add_nonneg hm.1 hm.2.2.1)
    rw [Real.norm_eq_abs, abs_of_nonneg hterm_nn]
    have h1 : p.ι * stateV (x t) ≤ p.ι * M := mul_le_mul_of_nonneg_left (hV_ub t ht.le) p.ι_pos.le
    have h2 : p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)) ≤
        (p.ι * M) * (C₀ * Real.exp (-r * t)) :=
      mul_le_mul h1 (hCCD_exp t ht.le) (add_nonneg hm.1 hm.2.2.1) (by
        have : 0 ≤ p.ι * stateV (x t) := mul_nonneg p.ι_pos.le hm.2.2.2.2.1
        exact this.trans h1)
    linarith [show (p.ι * M) * (C₀ * Real.exp (-r * t)) = (p.ι * M * C₀) * Real.exp (-r * t) by
      ring]
  have hf_deriv_int : IntegrableOn
      (fun t => p.ι * stateV (x t) * (stateC (x t) + stateCD (x t)) -
        p.α * (stateCV (x t) + stateCDV (x t))) (Ioi 0) :=
    hflux_int.sub (hf_int.const_mul p.α)
  have hf_lim : Tendsto (fun t => stateCV (x t) + stateCDV (x t)) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hf_deriv hf_deriv_int hf_int
  have hCT_lim : Tendsto (fun t => totalCells (x t)) atTop (𝓝 0) := by
    have heq : (fun t => totalCells (x t)) =
        fun t => (stateC (x t) + stateCD (x t)) + (stateCV (x t) + stateCDV (x t)) := by
      ext t; rw [totalCells_def]; ring
    rw [heq]
    simpa only [add_zero] using hCCD_lim.add hf_lim
  -- Step 4: V(t) → Vf and D(t) → Df using integrable derivatives of C + C_D - V and C_V + C - D.
  obtain ⟨hCV_int, hCDV_int, _, _⟩ := integrableOn_CV_CDV_Ioi hsol hnn hCT_lim
  have hcoords := tendsto_cellCoords_zero hnn hCT_lim
  have hg3_int : IntegrableOn
      (fun t => -(p.α * p.eta * stateCV (x t) + (p.α * p.eta / p.kappa) * stateCDV (x t)))
      (Ioi 0) :=
    ((hCV_int.const_mul (p.α * p.eta)).add (hCDV_int.const_mul (p.α * p.eta / p.kappa))).neg
  have hg3_lim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hasDerivAt_C_add_CD_sub_V hsol ht.le) hg3_int
  let Vf : ℝ := -limUnder atTop (fun t => stateC (x t) + stateCD (x t) - stateV (x t))
  have hV_lim : Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf) := by
    have heq : (fun t => stateV (x t)) =
        fun t => (stateC (x t) + stateCD (x t)) -
          (stateC (x t) + stateCD (x t) - stateV (x t)) := by
      ext t; ring
    rw [heq]
    simpa only [Vf, zero_sub] using hCCD_lim.sub hg3_lim
  have hg4_int : IntegrableOn
      (fun t => -(p.α * (p.β * p.eta + 1) * stateCV (x t) +
        (p.α * p.eta / p.kappa) * (p.β + p.δ) * stateCDV (x t))) (Ioi 0) :=
    ((hCV_int.const_mul (p.α * (p.β * p.eta + 1))).add
      (hCDV_int.const_mul ((p.α * p.eta / p.kappa) * (p.β + p.δ)))).neg
  have hg4_lim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hasDerivAt_CV_add_C_sub_D hsol ht.le) hg4_int
  let Df : ℝ := -limUnder atTop (fun t => stateCV (x t) + stateC (x t) - stateD (x t))
  have hD_lim : Tendsto (fun t => stateD (x t)) atTop (𝓝 Df) := by
    have heq : (fun t => stateD (x t)) =
        fun t => (stateCV (x t) + stateC (x t)) -
          (stateCV (x t) + stateC (x t) - stateD (x t)) := by
      ext t; ring
    rw [heq]
    simpa only [Df, zero_sub, add_zero] using (hcoords.2.1.add hcoords.1).sub hg4_lim
  have hVf_ge : V₀ - C₀ ≤ Vf :=
    ge_of_tendsto hV_lim (eventually_ge_atTop (0 : ℝ) |>.mono hV_lb)
  have hDf_nn : 0 ≤ Df :=
    ge_of_tendsto hD_lim (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht =>
      ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht)).2.2.2.2.2)
  have hmem_VD : mkState 0 0 0 0 Vf Df ∈ planeVD := by
    refine ⟨Vf, Df, (sub_pos.mpr hV0).le.trans hVf_ge, hDf_nn, ?_, rfl⟩
    intro hpair
    have hVf0 : Vf = 0 := (Prod.mk.inj hpair).1
    linarith [sub_pos.mpr hV0]
  have hx_lim : Tendsto x atTop (𝓝 (mkState 0 0 0 0 Vf Df)) := by
    have hpi : Tendsto (fun t => (EuclideanSpace.equiv (Fin 6) ℝ) (x t)) atTop
        (𝓝 ((EuclideanSpace.equiv (Fin 6) ℝ) (mkState 0 0 0 0 Vf Df))) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · exact hcoords.1
      · exact hcoords.2.1
      · exact hcoords.2.2.1
      · exact hcoords.2.2.2
      · exact hV_lim
      · exact hD_lim
    simpa [Function.comp_def] using
      ((EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.tendsto _).comp hpi
  refine ⟨Vf, Df, hV_lb, fun t ht => by simpa [r, neg_mul] using hCCD_exp t ht,
    hCT_lim, hV_lim, hD_lim, hmem_VD, hx_lim⟩

private lemma eventually_pos_nhdsGT_of_hasDerivAt {f : ℝ → ℝ} {a c : ℝ}
    (hf : HasDerivAt f c a) (hfa : f a = 0) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] a, 0 < f t := by
  have htend : Tendsto (fun t => (t - a)⁻¹ * f t) (𝓝[>] a) (𝓝 c) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono a (fun _ (ht : _ ∈ Ioi a) => ne_of_gt ht))
    exact hslope.congr fun t => by simp [slope_def_module, hfa, smul_eq_mul]
  have hpos_slope : ∀ᶠ t in 𝓝[>] a, 0 < (t - a)⁻¹ * f t := htend (Ioi_mem_nhds hc)
  have hpos_t : ∀ᶠ t in 𝓝[>] a, 0 < t - a :=
    eventually_mem_nhdsWithin.mono fun _ ht => sub_pos.mpr ht
  filter_upwards [hpos_slope, hpos_t] with t h1 h2
  have hpos_inv : 0 < t - a := h2
  have : 0 < (t - a) * ((t - a)⁻¹ * f t) := mul_pos hpos_inv h1
  rwa [← mul_assoc, mul_inv_cancel₀ hpos_inv.ne', one_mul] at this

private lemma setIntegral_pos_of_nonneg_continuousOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hint : IntegrableOn f (Ioi 0))
    (hnn : ∀ t > 0, 0 ≤ f t) {t₀ : ℝ} (ht₀ : 0 < t₀) (hft₀ : 0 < f t₀) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  have hf_at : ContinuousAt f t₀ := hcont.continuousAt (Ici_mem_nhds ht₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_at (f t₀ / 2) (half_pos hft₀)
  let r : ℝ := min δ (t₀ / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (half_pos ht₀)
  let a : ℝ := t₀ - r / 2
  let b : ℝ := t₀ + r / 2
  have ha_pos : 0 < a := by
    have hr_le : r ≤ t₀ / 2 := min_le_right _ _
    dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsub : Ioc a b ⊆ Ioi 0 := fun s hs => ha_pos.trans hs.1
  have hbound : ∀ s ∈ Icc a b, f t₀ / 2 ≤ f s := fun s hs => by
    have hdist : dist s t₀ < δ := by
      dsimp only [a, b] at hs
      rw [Real.dist_eq, abs_lt]
      have hr_le : r ≤ δ := min_le_left _ _
      constructor <;> linarith [hs.1, hs.2, hr_pos, hr_le]
    have habs := hδ hdist
    rw [Real.dist_eq, abs_lt] at habs
    linarith
  have hIoc_int : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hint.mono_set hsub
  have hmono_int : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t := by
    have h1 := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hIoc_int
      (fun s hs => hbound s hs)
    have hconst : ∫ _ in a..b, f t₀ / 2 = (b - a) * (f t₀ / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hpos_int : 0 < ∫ t in Ioc a b, f t := by
    rw [← intervalIntegral.integral_of_le hab.le]
    have hbm : 0 < (b - a) * (f t₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hft₀)
    linarith
  have hle_tot : ∫ t in Ioc a b, f t ≤ ∫ t in Ioi 0, f t :=
    MeasureTheory.setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hnn t ht) hsub.eventuallySubset
  linarith

/-- Intended-domain witness on `Params.exampleGlobalAttractor` ($B = 100, \beta = 1/5, \delta = 2,
\iota = 10, \alpha = 1$) and initial state $(1, 0, 0, 0, 5, 2)$ ($m = 7$): verifies all Section 4.2
asymptotic hypotheses simultaneously on an actual global ODE trajectory, including
$0 < I_V$, $0 < I_{DV}$, and $I_V + I_{DV} = 1$. -/
theorem section42_global_solution_witness :
    let p := Params.exampleGlobalAttractor
    let x₀ := mkState 1 0 0 0 5 2
    have hx₀ : x₀ ∈ nonnegOrthant := by
      rw [mem_nonnegOrthant_iff]
      simp only [x₀, stateC_mkState, stateCV_mkState, stateCD_mkState, stateCDV_mkState,
        stateV_mkState, stateD_mkState]
      norm_num
    let x := globalForwardSolution p x₀ hx₀
    ∃ Vf Df : ℝ,
      IsSolutionOn p x (Ici 0) ∧
      (∀ t ≥ 0, x t ∈ nonnegOrthant) ∧
      Tendsto (fun t => totalCells (x t)) atTop (𝓝 0) ∧
      Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf) ∧
      Tendsto (fun t => stateD (x t)) atTop (𝓝 Df) ∧
      mkState 0 0 0 0 Vf Df ∈ planeVD ∧
      0 < accumCVInf p x ∧ 0 < accumCDVInf p x ∧
      accumCVInf p x + accumCDVInf p x = 1 ∧
      Vf + Df = (7 - 2 + p.B) * 1 + accumCVInf p x ∧
      Vf + Df = (7 - 1 + p.B) * 1 - accumCDVInf p x ∧
      (p.B + 5 ≤ Vf + Df ∧ Vf + Df ≤ p.B + 6) := by
  intro p x₀ hx₀ x
  obtain ⟨Vf, Df, _, _, hCT_lim, hV_lim, hD_lim, hmem_VD, _⟩ :=
    tendsto_planeVD_of_high_V0 p (C₀ := 1) (V₀ := 5) (D₀ := 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hsol : IsSolutionOn p x (Ici 0) := isSolutionOn_globalForwardSolution p x₀ hx₀
  have hcont : Continuous x := continuous_globalForwardSolution p x₀ hx₀
  have hnn : ∀ t ≥ 0, x t ∈ nonnegOrthant :=
    fun t ht => mem_nonnegOrthant_globalForwardSolution p x₀ hx₀ ht
  have hx0_eq : x 0 = x₀ := globalForwardSolution_zero p x₀ hx₀
  have hC0 : stateC (x 0) = 1 := by simp [hx0_eq, x₀]
  have hCV0 : stateCV (x 0) = 0 := by simp [hx0_eq, x₀]
  have hCD0 : stateCD (x 0) = 0 := by simp [hx0_eq, x₀]
  have hCDV0 : stateCDV (x 0) = 0 := by simp [hx0_eq, x₀]
  have hm : stateV (x 0) + stateD (x 0) = 7 * stateC (x 0) := by
    simp [hx0_eq, x₀]
    norm_num
  have hsum_I := accumCVInf_add_accumCDVInf_eq hsol hnn hCV0 hCD0 hCDV0 hCT_lim
  have hsum1 := final_sum_eq_add_accumCVInf hsol hnn hm hCV0 hCD0 hCDV0 hCT_lim hV_lim hD_lim
  have hsum2 := final_sum_eq_sub_accumCDVInf hsol hnn hm hCV0 hCD0 hCDV0 hCT_lim hV_lim hD_lim
  have hbds := next_passage_moi_bounds_Ioi hsol hnn (by linarith) hm hCV0 hCD0 hCDV0
    hCT_lim hV_lim hD_lim
  obtain ⟨hCV_int, hCDV_int, _, _⟩ := integrableOn_CV_CDV_Ioi hsol hnn hCT_lim
  have hCV_pos_near0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < stateCV (x t) := by
    have hd0 := hsol.hasDerivAt_CV (mem_Ici.mpr le_rfl)
    have hval : p.ι * stateC (x 0) * stateV (x 0) -
        stateCV (x 0) * (p.ι * stateD (x 0) + p.α) = p.ι * 5 := by
      simp [hx0_eq, x₀]
    rw [hval] at hd0
    exact eventually_pos_nhdsGT_of_hasDerivAt hd0 hCV0 (mul_pos p.ι_pos (by norm_num))
  have hD_pos_near0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < stateD (x t) := by
    have hcontD : ContinuousAt (fun t => stateD (x t)) 0 :=
      ((continuous_apply (5 : Fin 6)).comp
        ((EuclideanSpace.equiv (Fin 6) ℝ).continuous.comp hcont)).continuousAt
    have hD0_pos : 0 < stateD (x 0) := by
      rw [hx0_eq]
      dsimp only [x₀]
      rw [stateD_mkState]
      norm_num
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < stateD (x t) := hcontD (Ioi_mem_nhds hD0_pos)
    exact hev.filter_mono nhdsWithin_le_nhds
  obtain ⟨t₁, ht₁_pos, ht₁_CV, ht₁_D⟩ :=
    (eventually_mem_nhdsWithin.and (hCV_pos_near0.and hD_pos_near0)).exists
  have hIV_pos : 0 < accumCVInf p x := by
    rw [accumCVInf_def]
    refine setIntegral_pos_of_nonneg_continuousOn
      (continuousOn_const.mul (continuousOn_coord hcont.continuousOn 1))
      (hCV_int.const_mul p.α)
      (fun t ht => mul_nonneg p.α_pos.le ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)).2.1)
      ht₁_pos (mul_pos p.α_pos ht₁_CV)
  have hIDV_pos : 0 < accumCDVInf p x := by
    have ht₁_CDV_nn : 0 ≤ stateCDV (x t₁) :=
      ((mem_nonnegOrthant_iff (x t₁)).mp (hnn t₁ ht₁_pos.le)).2.2.2.1
    obtain ⟨t₂, ht₂_pos, ht₂_CDV⟩ : ∃ t₂ > 0, 0 < stateCDV (x t₂) := by
      rcases eq_or_lt_of_le ht₁_CDV_nn with h0 | hpos
      · have hd1 := hsol.hasDerivAt_CDV ht₁_pos.le
        have hm1 := (mem_nonnegOrthant_iff (x t₁)).mp (hnn t₁ ht₁_pos.le)
        have hderiv_pos : 0 < p.ι * (stateCD (x t₁) * stateV (x t₁) +
            stateCV (x t₁) * stateD (x t₁)) - p.α * stateCDV (x t₁) := by
          rw [← h0, mul_zero, sub_zero]
          have h1 : 0 ≤ stateCD (x t₁) * stateV (x t₁) :=
            mul_nonneg hm1.2.2.1 hm1.2.2.2.2.1
          have h2 : 0 < stateCV (x t₁) * stateD (x t₁) := mul_pos ht₁_CV ht₁_D
          exact mul_pos p.ι_pos (by linarith)
        have hev2 := eventually_pos_nhdsGT_of_hasDerivAt hd1 h0.symm hderiv_pos
        obtain ⟨t₂, ht₂_gt, ht₂_pos_val⟩ := (eventually_mem_nhdsWithin.and hev2).exists
        exact ⟨t₂, ht₁_pos.trans ht₂_gt, ht₂_pos_val⟩
      · exact ⟨t₁, ht₁_pos, hpos⟩
    rw [accumCDVInf_def]
    refine setIntegral_pos_of_nonneg_continuousOn
      (continuousOn_const.mul (continuousOn_coord hcont.continuousOn 3))
      (hCDV_int.const_mul p.α)
      (fun t ht => mul_nonneg p.α_pos.le ((mem_nonnegOrthant_iff (x t)).mp (hnn t ht.le)).2.2.2.1)
      ht₂_pos (mul_pos p.α_pos ht₂_CDV)
  rw [hC0] at hsum_I hsum1 hsum2 hbds
  refine ⟨Vf, Df, hsol, hnn, hCT_lim, hV_lim, hD_lim, hmem_VD, hIV_pos, hIDV_pos,
    hsum_I, hsum1, hsum2, by linarith [hbds.1.1], by linarith [hbds.1.2]⟩

/-- Concrete ODE-trajectory counterexample demonstrating that Eq. `\label{eq:vfinalDfinal:2}`
cannot carry `+ I_{DV}`: along the actual global solution `x` through $(1, 0, 0, 0, 5, 2)$ under
`Params.exampleGlobalAttractor` ($m = 7$), $I_{DV} > 0$ and
$V_f + D_f = (m - 1 + B) C_0 - I_{DV} \ne (m - 1 + B) C_0 + I_{DV}$. -/
theorem final_sum_eq_add_accumCDV_solution_counterexample :
    let p := Params.exampleGlobalAttractor
    let x₀ := mkState 1 0 0 0 5 2
    have hx₀ : x₀ ∈ nonnegOrthant := by
      rw [mem_nonnegOrthant_iff]
      simp only [x₀, stateC_mkState, stateCV_mkState, stateCD_mkState, stateCDV_mkState,
        stateV_mkState, stateD_mkState]
      norm_num
    let x := globalForwardSolution p x₀ hx₀
    ∃ Vf Df : ℝ,
      Tendsto (fun t => stateV (x t)) atTop (𝓝 Vf) ∧
      Tendsto (fun t => stateD (x t)) atTop (𝓝 Df) ∧
      0 < accumCDVInf p x ∧
      Vf + Df = (7 - 1 + p.B) * stateC (x 0) - accumCDVInf p x ∧
      Vf + Df ≠ (7 - 1 + p.B) * stateC (x 0) + accumCDVInf p x := by
  intro p x₀ hx₀ x
  have hw := section42_global_solution_witness
  dsimp only at hw
  obtain ⟨Vf, Df, _, _, _, hV_lim, hD_lim, _, _, hIDV_pos, _, _, hsum2, _⟩ := hw
  have hx0_eq : x 0 = x₀ := globalForwardSolution_zero p x₀ hx₀
  have hC0 : stateC (x 0) = 1 := by simp [hx0_eq, x₀]
  have hsum2' : Vf + Df = (7 - 1 + p.B) * stateC (x 0) - accumCDVInf p x := by
    rw [hC0]
    exact hsum2
  refine ⟨Vf, Df, hV_lim, hD_lim, hIDV_pos, hsum2', ?_⟩
  intro hbad
  linarith

end Papers.arxiv_2402_08620
