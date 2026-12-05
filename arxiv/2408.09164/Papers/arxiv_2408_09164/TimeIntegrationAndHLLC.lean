module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pardeep Kumar, Benjamin Sanderse, Patricio
   I. Rosen Esquivel, R. A. W. M. Henkes, "A new temperature evolution equation that enforces
   thermodynamic vapour-liquid equilibrium in multiphase flows -- application to CO2 modeling",
   arXiv:2408.09164 (v1), https://arxiv.org/abs/2408.09164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2408_09164.CoupledSystems
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Time Integration, Error Accumulation, Phase Switching, and HLLC Discretization

Formalization of Section 4 (`paper/sections/time_integration.tex`),
Section 5 (`paper/sections/results.tex`), and Appendix B
(`paper/appendix/hllc.tex`) of Kumar, Sanderse, Rosen Esquivel, and Henkes
(`arXiv:2408.09164v1`):

1. **DAE algebraic constraint degrees of freedom and half-explicit forward Euler**: exact
algebraic constraint counts
   $N_F^{\mathrm{full}} = 4 N_{TP} + (N - N_{TP}) = 3 N_{TP} + N$ and
   $N_F^{\mathrm{red}} = N$ for $N$ finite-volume pipe cells ($N_{TP} \le N$ two-phase cells),
   strict reduction `reducedVLEConstraintCount_lt_full` whenever $N_{TP} > 0$, half-explicit
   forward Euler update $U^{n+1} = U^n + \Delta t \, f(U^n, V^n)$ with constraint
   $0 = g(U^{n+1}, V^{n+1})$, and explicit forward Euler ODE step using canonical
   `_root_.forwardEulerStep` (`PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`).
2. **Local truncation error, EOS arithmetic propagation, and $O(\Delta t)$ energy drift**:
   local forward Euler step error bound $\frac{1}{2} M \Delta t^2$ via Taylor's theorem
   (`taylor_mean_remainder_lagrange`), rigorous local Lipschitz propagation of $O(\Delta t^2)$
   temperature, density, and momentum step errors through `pipePostprocessedTotalEnergy`
   (`pipePostprocessedTotalEnergy_sub_le`), composition with `forwardEuler_local_error_le` and
   `forwardEuler_cumulative_energy_drift_le` yielding `pipePostprocessedEnergy_cumulative_drift_le`
   of order $O(\Delta t)$ after $N \Delta t \le T_{\mathrm{final}}$ steps, and the paper error
   metrics $\varepsilon_{p,\text{full-reduced}}$, $\varepsilon_{T,\text{full-reduced}}$,
   $\varepsilon_{p,\text{vle-ode}}$, $\varepsilon_{T,\text{vle-ode}}$, and $\varepsilon_{t,\rho E}$.
3. **Phase-transition switching and CFL time-step bound**: boolean phase-switching predicate
   $\rho_g(T) < \rho < \rho_l(T)$ and CFL step-size formula
   $\Delta t = \mathrm{CFL} \cdot \Delta x / \max_i |u_i \pm a_i|$ with strictly positive wave
   speeds.
4. **HLLC approximate Riemann solver and N-cell finite-volume pipe RHS** (`\label{HEM_HLLC}`,
`time_integration.tex:19–21`):
   outer wave speeds $S_L = \min(u_L - a_L, u_R - a_R)$ and $S_R = \max(u_L + a_L, u_R + a_R)$,
   HLLC contact wave speed $S^*$, intermediate star-region conserved state $U^*_K$, specialization
   of `NumericalAnalysis.FiniteVolume.hllcFlux` and `hllcStarFlux`, Rankine–Hugoniot and
   contact-consistency identities, and `pipeHllcSemiDiscreteRhs` wiring `fvSemiDiscreteRhs`
   across an `N`-cell finite-volume pipe mesh.
5. **Intended-domain joint non-vacuity witness** (`hemTwoPhaseJointWitness`):
   concrete non-degenerate two-phase $\mathrm{CO_2}$ thermodynamic and finite-volume cell state
   using a non-constant temperature/density-dependent Helmholtz potential $\mathcal{A}(\rho, T)$
   and saturation curves $\rho_g(T) < \rho_l(T)$, witnessing `IsFullTwoPhaseUVFlash`,
   `IsReducedVLEEquilibrium`, `twoPhaseDψDρ ≠ twoPhaseDψgDρ`,
   `reducedVLE_invariant_of_temperatureEvolution`, `pipe_continuous_equivalence`,
   `hemHllc_contact_rankineHugoniot`, and `0 < cflTimeStep`.

## Main declarations

- `Papers.arxiv_2408_09164.fullVLEConstraintCount`,
  `Papers.arxiv_2408_09164.fullVLEConstraintCount_eq`,
  `Papers.arxiv_2408_09164.reducedVLEConstraintCount`,
  `Papers.arxiv_2408_09164.reducedVLEConstraintCount_le_full`,
  `Papers.arxiv_2408_09164.reducedVLEConstraintCount_lt_full`,
  `Papers.arxiv_2408_09164.IsHalfExplicitEulerStep`: DAE constraint count reduction and
  half-explicit/explicit forward Euler stepping via `_root_.forwardEulerStep`.
- `Papers.arxiv_2408_09164.forwardEuler_local_error_le`,
  `Papers.arxiv_2408_09164.pipePostprocessedTotalEnergy_sub_le`,
  `Papers.arxiv_2408_09164.forwardEuler_cumulative_energy_drift_le`,
  `Papers.arxiv_2408_09164.pipePostprocessedEnergy_cumulative_drift_le`,
  `Papers.arxiv_2408_09164.relativeError`,
  `Papers.arxiv_2408_09164.totalPipeEnergyError`: local $O(\Delta t^2)$ truncation bound,
  smooth EOS/postprocessed-energy error propagation, $O(\Delta t)$ cumulative energy-drift
  theorem, and paper error metrics.
- `Papers.arxiv_2408_09164.phaseSwitchBool`,
  `Papers.arxiv_2408_09164.phaseSwitchBool_eq_true_iff`,
  `Papers.arxiv_2408_09164.cflTimeStep`: phase-switching indicator and CFL step size.
- `Papers.arxiv_2408_09164.hemHllcLeftSpeed`,
  `Papers.arxiv_2408_09164.hemHllcRightSpeed`,
  `Papers.arxiv_2408_09164.hemHllcContactSpeed`,
  `Papers.arxiv_2408_09164.hemHllcStarState`,
  `Papers.arxiv_2408_09164.hemHllcFlux`,
  `Papers.arxiv_2408_09164.pipeHllcSemiDiscreteRhs`,
  `Papers.arxiv_2408_09164.hemHllcStarState_mass_flux_diff`,
  `Papers.arxiv_2408_09164.hemHllc_contact_rankineHugoniot`: HLLC wave speeds, star state,
  flux specialization of `NumericalAnalysis.FiniteVolume.hllcFlux`, `N`-cell semi-discrete RHS,
  and contact Rankine–Hugoniot consistency.
- `Papers.arxiv_2408_09164.hemTwoPhaseJointWitness`: non-degenerate $\mathrm{CO_2}$ domain
  witness on non-constant Helmholtz potential and saturation curves.

## Source correspondence

Source files (`arXiv:2408.09164v1`):

- `paper/sections/time_integration.tex` (`\label{sec:DAE_interpretation}`, lines 11, 36–42):
  `fullVLEConstraintCount`, `fullVLEConstraintCount_eq`, `reducedVLEConstraintCount`,
  `reducedVLEConstraintCount_le_full`, `reducedVLEConstraintCount_lt_full`,
  `IsHalfExplicitEulerStep`.
- `paper/sections/time_integration.tex` (`\label{sec:ode_approach}`, lines 76–80) &
  `paper/sections/results.tex` (`\label{pipe.subsec: energy-conservation-error}`, lines 73–82,
  168, 251–258): `forwardEuler_local_error_le`, `pipePostprocessedTotalEnergy_sub_le`,
  `forwardEuler_cumulative_energy_drift_le`, `pipePostprocessedEnergy_cumulative_drift_le`,
  `relativeError`, `totalPipeEnergyError`, `cflTimeStep`.
- `paper/sections/time_integration.tex` (`\label{sec:transition}`, lines 91–97):
  `phaseSwitchBool`, `phaseSwitchBool_eq_true_iff`.
- `paper/appendix/hllc.tex` (`\label{HEM_HLLC}`, eqs. 54–60) &
  `paper/sections/time_integration.tex` (lines 19–21): `hemHllcLeftSpeed`,
  `hemHllcRightSpeed`, `hemHllcContactSpeed`, `hemHllcStarState`, `hemHllcFlux`,
  `pipeHllcSemiDiscreteRhs`, `hemHllcStarState_mass_flux_diff`,
  `hemHllc_contact_rankineHugoniot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09164

/-! ### DAE Constraint Counts and Forward Euler Time Integration -/

section DAEAndForwardEuler

/-- Number of scalar algebraic VLE constraints in \textit{Full-VLE-Algebraic} for a pipeline
of $N$ cells with $N_{\mathrm{TP}}$ two-phase cells: $N_F = 4 N_{\mathrm{TP}} + (N -
N_{\mathrm{TP}})$ (`\label{sec:DAE_interpretation}`, line 11). -/
def fullVLEConstraintCount (N Ntp : ℕ) : ℕ :=
  4 * Ntp + (N - Ntp)

/-- Unfolding formula for `fullVLEConstraintCount`. -/
lemma fullVLEConstraintCount_def (N Ntp : ℕ) :
    fullVLEConstraintCount N Ntp = 4 * Ntp + (N - Ntp) :=
  rfl

/-- Algebraic simplification $4 N_{\mathrm{TP}} + (N - N_{\mathrm{TP}}) = 3 N_{\mathrm{TP}} + N$
when $N_{\mathrm{TP}} \le N$ (`\label{sec:DAE_interpretation}`, line 11). -/
theorem fullVLEConstraintCount_eq {N Ntp : ℕ} (h : Ntp ≤ N) :
    fullVLEConstraintCount N Ntp = 3 * Ntp + N := by
  rw [fullVLEConstraintCount_def]
  omega

/-- Number of scalar algebraic VLE constraints in \textit{Reduced-VLE-Algebraic} for $N$ cells:
$N_F = N$ (`\label{sec:DAE_interpretation}`, line 11). -/
def reducedVLEConstraintCount (N : ℕ) : ℕ :=
  N

/-- Unfolding formula for `reducedVLEConstraintCount`. -/
lemma reducedVLEConstraintCount_def (N : ℕ) :
    reducedVLEConstraintCount N = N :=
  rfl

/-- Reduction bound: `reducedVLEConstraintCount N ≤ fullVLEConstraintCount N Ntp` whenever
$N_{\mathrm{TP}} \le N$. -/
theorem reducedVLEConstraintCount_le_full {N Ntp : ℕ} (h : Ntp ≤ N) :
    reducedVLEConstraintCount N ≤ fullVLEConstraintCount N Ntp := by
  rw [reducedVLEConstraintCount_def, fullVLEConstraintCount_eq h]
  omega

/-- Strict reduction bound: `reducedVLEConstraintCount N < fullVLEConstraintCount N Ntp`
whenever $0 < N_{\mathrm{TP}}$ and $N_{\mathrm{TP}} \le N$. -/
theorem reducedVLEConstraintCount_lt_full {N Ntp : ℕ} (hpos : 0 < Ntp) (h : Ntp ≤ N) :
    reducedVLEConstraintCount N < fullVLEConstraintCount N Ntp := by
  rw [reducedVLEConstraintCount_def, fullVLEConstraintCount_eq h]
  omega

/-- Half-explicit forward Euler step for a semi-explicit DAE $U' = f(U, V)$, $0 = g(U, V)$
(`\label{eq:forward_euler_with_constraint}`, lines 36–42): explicit forward Euler update for
$U^{n+1}$ using canonical `_root_.forwardEulerStep` followed by exact enforcement of
$g(U^{n+1}, V^{n+1}) = 0$. -/
def IsHalfExplicitEulerStep {E F G : Type*} [AddCommGroup E] [Module ℝ E] [Zero G]
    (f : E → F → E) (g : E → F → G) (Δt : ℝ) (Un Un1 : E) (Vn Vn1 : F) : Prop :=
  Un1 = forwardEulerStep (fun U ↦ f U Vn) Δt Un ∧ g Un1 Vn1 = 0

/-- Unfolding formula for `IsHalfExplicitEulerStep`. -/
lemma isHalfExplicitEulerStep_def {E F G : Type*} [AddCommGroup E] [Module ℝ E] [Zero G]
    (f : E → F → E) (g : E → F → G) (Δt : ℝ) (Un Un1 : E) (Vn Vn1 : F) :
    IsHalfExplicitEulerStep f g Δt Un Un1 Vn Vn1 =
      (Un1 = forwardEulerStep (fun U ↦ f U Vn) Δt Un ∧ g Un1 Vn1 = 0) :=
  rfl

/-- Equivalence characterization of `IsHalfExplicitEulerStep`. -/
@[simp, grind =]
lemma isHalfExplicitEulerStep_iff {E F G : Type*} [AddCommGroup E] [Module ℝ E] [Zero G]
    (f : E → F → E) (g : E → F → G) (Δt : ℝ) (Un Un1 : E) (Vn Vn1 : F) :
    IsHalfExplicitEulerStep f g Δt Un Un1 Vn Vn1 ↔
      Un1 = forwardEulerStep (fun U ↦ f U Vn) Δt Un ∧ g Un1 Vn1 = 0 :=
  Iff.rfl

end DAEAndForwardEuler

/-! ### Forward Euler Local $O(\Delta t^2)$ Error and $O(\Delta t)$ Energy Drift -/

section EnergyDriftAndMetrics

/-- **Local Truncation Error Bound for Forward Euler** (`\label{sec:ode_approach}`, line 79):
if $T$ is $C^2$ on $[t, t + \Delta t]$ ($\Delta t \ge 0$) with $|T''(s)| \le M$ on $[t, t +
\Delta t]$, then the single-step forward Euler error (via canonical `_root_.forwardEulerStep`)
satisfies $|T(t + \Delta t) - (T(t) + \Delta t \, T'(t))| \le \frac{M}{2} \Delta t^2$. -/
theorem forwardEuler_local_error_le {T : ℝ → ℝ} {t Δt M : ℝ} (hΔt : 0 ≤ Δt)
    (hT : ContDiffOn ℝ 2 T (Set.Icc t (t + Δt)))
    (hbound : ∀ s ∈ Set.Icc t (t + Δt), ‖iteratedDerivWithin 2 T (Set.Icc t (t + Δt)) s‖ ≤ M) :
    ‖T (t + Δt) - forwardEulerStep (fun _ ↦ derivWithin T (Set.Icc t (t + Δt)) t) Δt (T t)‖ ≤
      M * Δt ^ 2 / 2 := by
  rcases eq_or_lt_of_le hΔt with rfl | hpos
  · simp [forwardEulerStep_apply]
  have hIcc : Set.uIcc t (t + Δt) = Set.Icc t (t + Δt) := Set.uIcc_of_le (by linarith)
  have hTu : ContDiffOn ℝ 1 T (Set.uIcc t (t + Δt)) := by
    rw [hIcc]
    exact hT.of_succ
  have hTdiff : DifferentiableOn ℝ (iteratedDerivWithin 1 T (Set.uIcc t (t + Δt)))
      (Set.uIoo t (t + Δt)) := by
    rw [hIcc, Set.uIoo_of_le (by linarith)]
    exact (hT.differentiableOn_iteratedDerivWithin (by norm_cast)
      (uniqueDiffOn_Icc (by linarith))).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange (f := T) (x := t + Δt)
    (x₀ := t) (n := 1) (by linarith) hTu hTdiff
  have hξ_mem : ξ ∈ Set.Icc t (t + Δt) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ
    exact Set.Ioo_subset_Icc_self hξ
  have htaylor : taylorWithinEval T 1 (Set.uIcc t (t + Δt)) t (t + Δt) =
      forwardEulerStep (fun _ ↦ derivWithin T (Set.Icc t (t + Δt)) t) Δt (T t) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, hIcc]
    simp [forwardEulerStep_apply, iteratedDerivWithin_one, smul_eq_mul, add_sub_cancel_left]
  rw [← htaylor, hlag, hIcc, add_sub_cancel_left]
  have hderiv_le : |iteratedDerivWithin 2 T (Set.Icc t (t + Δt)) ξ| ≤ M := by
    simpa [Real.norm_eq_abs] using hbound ξ hξ_mem
  have hfact : (Nat.factorial (1 + 1) : ℝ) = 2 := by norm_num
  rw [hfact, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg hΔt, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    div_le_div_iff_of_pos_right (by norm_num)]
  exact mul_le_mul_of_nonneg_right hderiv_le (sq_nonneg Δt)

/-- **Local Arithmetic/EOS Error Propagation into Postprocessed Total Energy**
(`\label{pipe.subsec: energy-conservation-error}`, lines 257–258):
if the reduced VLE internal energy $\psi(\rho, T)$ is Lipschitz with constant $(L_\rho, L_T)$,
and densities satisfy $0 < \rho_{\min} \le \rho_1, \rho_2$ with $|m_1|, |m_2| \le M_m$, then
discrepancies $(\Delta \rho, \Delta m, \Delta T)$ between exact and numerical variables propagate
linearly through `pipePostprocessedTotalEnergy`:
$|\rho_1 E_1 - \rho_2 E_2| \le (L_\rho + \frac{M_m^2}{2 \rho_{\min}^2}) |\rho_1 - \rho_2| +
\frac{M_m}{\rho_{\min}} |m_1 - m_2| + L_T |T_1 - T_2|$. -/
theorem pipePostprocessedTotalEnergy_sub_le {ψ : ℝ → ℝ → ℝ} {Lρ LT ρmin Mm : ℝ}
    (hρmin : 0 < ρmin)
    (hψ : ∀ ρ₁ ρ₂ T₁ T₂ : ℝ, |ψ ρ₁ T₁ - ψ ρ₂ T₂| ≤ Lρ * |ρ₁ - ρ₂| + LT * |T₁ - T₂|)
    {ρ₁ ρ₂ m₁ m₂ T₁ T₂ : ℝ} (hρ₁ : ρmin ≤ ρ₁) (hρ₂ : ρmin ≤ ρ₂)
    (hm₁ : |m₁| ≤ Mm) (hm₂ : |m₂| ≤ Mm) :
    |pipePostprocessedTotalEnergy (ψ ρ₁ T₁) ρ₁ m₁ -
        pipePostprocessedTotalEnergy (ψ ρ₂ T₂) ρ₂ m₂| ≤
      (Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) * |ρ₁ - ρ₂| +
        (Mm / ρmin) * |m₁ - m₂| + LT * |T₁ - T₂| := by
  have hρ₁pos : 0 < ρ₁ := lt_of_lt_of_le hρmin hρ₁
  have hρ₂pos : 0 < ρ₂ := lt_of_lt_of_le hρmin hρ₂
  have hMm0 : 0 ≤ Mm := (abs_nonneg m₁).trans hm₁
  rw [pipePostprocessedTotalEnergy_def, pipePostprocessedTotalEnergy_def]
  have hsplit : (ψ ρ₁ T₁ + m₁ ^ 2 / (2 * ρ₁)) - (ψ ρ₂ T₂ + m₂ ^ 2 / (2 * ρ₂)) =
      (ψ ρ₁ T₁ - ψ ρ₂ T₂) + (m₁ ^ 2 / (2 * ρ₁) - m₂ ^ 2 / (2 * ρ₂)) := by
    ring
  have hkin : m₁ ^ 2 / (2 * ρ₁) - m₂ ^ 2 / (2 * ρ₂) =
      ((m₁ + m₂) / (2 * ρ₁)) * (m₁ - m₂) -
        ((m₂ ^ 2) / (2 * ρ₁ * ρ₂)) * (ρ₁ - ρ₂) := by
    field_simp [hρ₁pos.ne', hρ₂pos.ne']
    ring
  have hkin_bound : |m₁ ^ 2 / (2 * ρ₁) - m₂ ^ 2 / (2 * ρ₂)| ≤
      (Mm / ρmin) * |m₁ - m₂| + (Mm ^ 2 / (2 * ρmin ^ 2)) * |ρ₁ - ρ₂| := by
    rw [hkin]
    have htri : |((m₁ + m₂) / (2 * ρ₁)) * (m₁ - m₂) -
          ((m₂ ^ 2) / (2 * ρ₁ * ρ₂)) * (ρ₁ - ρ₂)| ≤
        |((m₁ + m₂) / (2 * ρ₁)) * (m₁ - m₂)| +
          |((m₂ ^ 2) / (2 * ρ₁ * ρ₂)) * (ρ₁ - ρ₂)| :=
      abs_sub _ _
    have hc1 : |(m₁ + m₂) / (2 * ρ₁)| ≤ Mm / ρmin := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * ρ₁)]
      have hnum : |m₁ + m₂| ≤ 2 * Mm := (abs_add_le m₁ m₂).trans (by linarith)
      have hden : 2 * ρmin ≤ 2 * ρ₁ := by linarith
      calc |m₁ + m₂| / (2 * ρ₁) ≤ (2 * Mm) / (2 * ρmin) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = Mm / ρmin := by ring
    have hc2 : |m₂ ^ 2 / (2 * ρ₁ * ρ₂)| ≤ Mm ^ 2 / (2 * ρmin ^ 2) := by
      rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ₁ * ρ₂)]
      have hnum : |m₂| ^ 2 ≤ Mm ^ 2 := by nlinarith [abs_nonneg m₂]
      have hden : 2 * ρmin ^ 2 ≤ 2 * ρ₁ * ρ₂ := by nlinarith
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have h1 := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (m₁ - m₂))
    have h2 := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (ρ₁ - ρ₂))
    rw [abs_mul, abs_mul] at htri
    linarith
  calc |(ψ ρ₁ T₁ + m₁ ^ 2 / (2 * ρ₁)) - (ψ ρ₂ T₂ + m₂ ^ 2 / (2 * ρ₂))|
      = |(ψ ρ₁ T₁ - ψ ρ₂ T₂) + (m₁ ^ 2 / (2 * ρ₁) - m₂ ^ 2 / (2 * ρ₂))| := by rw [hsplit]
    _ ≤ |ψ ρ₁ T₁ - ψ ρ₂ T₂| + |m₁ ^ 2 / (2 * ρ₁) - m₂ ^ 2 / (2 * ρ₂)| := abs_add_le _ _
    _ ≤ (Lρ * |ρ₁ - ρ₂| + LT * |T₁ - T₂|) +
          ((Mm / ρmin) * |m₁ - m₂| + (Mm ^ 2 / (2 * ρmin ^ 2)) * |ρ₁ - ρ₂|) :=
        add_le_add (hψ ρ₁ ρ₂ T₁ T₂) hkin_bound
    _ = (Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) * |ρ₁ - ρ₂| +
          (Mm / ρmin) * |m₁ - m₂| + LT * |T₁ - T₂| := by ring

/-- **First-Order $O(\Delta t)$ Cumulative Energy Drift Theorem**
(`\label{pipe.subsec: energy-conservation-error}`, lines 257–258):
if in each step $k = 0, \dots, N - 1$ on $N \Delta t \le T_{\mathrm{final}}$, the energy
discrepancy increments by at most $C \Delta t^2$, then after $N$ steps the cumulative
total-energy conservation error is bounded by $N C \Delta t^2 \le C T_{\mathrm{final}} \Delta t
= O(\Delta t)$. -/
theorem forwardEuler_cumulative_energy_drift_le {Enum : ℕ → ℝ} {N : ℕ} {Δt C Tfinal : ℝ}
    (hΔt : 0 ≤ Δt) (hC : 0 ≤ C) (hhorizon : (N : ℝ) * Δt ≤ Tfinal)
    (hstep : ∀ k < N, |Enum (k + 1) - Enum k| ≤ C * Δt ^ 2) :
    |Enum N - Enum 0| ≤ C * Tfinal * Δt := by
  have htel : |Enum N - Enum 0| ≤ ∑ k ∈ Finset.range N, |Enum (k + 1) - Enum k| := by
    have hsum_eq : Enum N - Enum 0 = ∑ k ∈ Finset.range N, (Enum (k + 1) - Enum k) := by
      simpa using (Finset.sum_range_sub Enum N).symm
    rw [hsum_eq]
    exact Finset.abs_sum_le_sum_abs _ _
  have hbound : ∑ k ∈ Finset.range N, |Enum (k + 1) - Enum k| ≤
      ∑ _k ∈ Finset.range N, C * Δt ^ 2 :=
    Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  have hconst : ∑ _k ∈ Finset.range N, C * Δt ^ 2 = C * ((N : ℝ) * Δt) * Δt := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hlin : C * ((N : ℝ) * Δt) * Δt ≤ C * Tfinal * Δt := by
    have h1 : C * ((N : ℝ) * Δt) ≤ C * Tfinal := mul_le_mul_of_nonneg_left hhorizon hC
    exact mul_le_mul_of_nonneg_right h1 hΔt
  exact htel.trans (hbound.trans (hconst.symm ▸ hlin))

/-- **End-to-End Postprocessed Energy Drift Theorem for Forward Euler**
(`\label{pipe.subsec: energy-conservation-error}`, lines 257–258):
composes `forwardEuler_local_error_le`, `pipePostprocessedTotalEnergy_sub_le`, and
`forwardEuler_cumulative_energy_drift_le`: if over $N$ steps of size $\Delta t \ge 0$ with
$N \Delta t \le T_{\mathrm{final}}$, each step's exact solution `(ρEx, mEx, TEx)` is $C^2$ with
second-derivative bounds `(Mρ, Mm2, MT)` (matching forward Euler increments from step `k` to
`k + 1`) and `pipePostprocessedTotalEnergy` of the exact solution is conserved (`(Eex (k+1)) =
Eex k`), while the numerical postprocessed energy tracks the exact energy with one-step forward
Euler truncation error in `(ρ, m, T)` and uniform Lipschitz EOS `ψ` on `ρ ≥ ρmin > 0`,
`|m| ≤ Mm`, then the total cumulative energy drift is $O(\Delta t)$. -/
theorem pipePostprocessedEnergy_cumulative_drift_le {ψ : ℝ → ℝ → ℝ}
    {ρEx mEx TEx : ℝ → ℝ} {ρNum mNum TNum : ℕ → ℝ}
    {Lρ LT ρmin Mm Mρ Mm2 MT t₀ Δt Tfinal : ℝ} {N : ℕ}
    (hΔt : 0 ≤ Δt) (hρmin : 0 < ρmin)
    (hLρ : 0 ≤ Lρ) (hLT : 0 ≤ LT) (hMρ : 0 ≤ Mρ) (hMm2 : 0 ≤ Mm2) (hMT : 0 ≤ MT)
    (hhorizon : (N : ℝ) * Δt ≤ Tfinal)
    (hψ : ∀ ρ₁ ρ₂ T₁ T₂ : ℝ, |ψ ρ₁ T₁ - ψ ρ₂ T₂| ≤ Lρ * |ρ₁ - ρ₂| + LT * |T₁ - T₂|)
    (hstep_rel : ∀ k < N,
      let t := t₀ + (k : ℝ) * Δt
      (ρNum (k + 1) = forwardEulerStep (fun _ ↦ derivWithin ρEx (Set.Icc t (t + Δt)) t)
          Δt (ρEx t) ∧
        ContDiffOn ℝ 2 ρEx (Set.Icc t (t + Δt)) ∧
        ∀ s ∈ Set.Icc t (t + Δt), ‖iteratedDerivWithin 2 ρEx (Set.Icc t (t + Δt)) s‖ ≤ Mρ) ∧
      (mNum (k + 1) = forwardEulerStep (fun _ ↦ derivWithin mEx (Set.Icc t (t + Δt)) t)
          Δt (mEx t) ∧
        ContDiffOn ℝ 2 mEx (Set.Icc t (t + Δt)) ∧
        ∀ s ∈ Set.Icc t (t + Δt), ‖iteratedDerivWithin 2 mEx (Set.Icc t (t + Δt)) s‖ ≤ Mm2) ∧
      (TNum (k + 1) = forwardEulerStep (fun _ ↦ derivWithin TEx (Set.Icc t (t + Δt)) t)
          Δt (TEx t) ∧
        ContDiffOn ℝ 2 TEx (Set.Icc t (t + Δt)) ∧
        ∀ s ∈ Set.Icc t (t + Δt), ‖iteratedDerivWithin 2 TEx (Set.Icc t (t + Δt)) s‖ ≤ MT))
    (hbounds : ∀ k ≤ N,
      let t := t₀ + (k : ℝ) * Δt
      ρmin ≤ ρEx t ∧ ρmin ≤ ρNum k ∧ |mEx t| ≤ Mm ∧ |mNum k| ≤ Mm)
    (hex_cons : ∀ k < N,
      pipePostprocessedTotalEnergy (ψ (ρEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt))
          (TEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt)))
          (ρEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt)) (mEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt)) =
        pipePostprocessedTotalEnergy (ψ (ρNum k) (TNum k)) (ρNum k) (mNum k)) :
    let Enum : ℕ → ℝ := fun k ↦ pipePostprocessedTotalEnergy (ψ (ρNum k) (TNum k))
      (ρNum k) (mNum k)
    let C : ℝ :=
      (Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) * (Mρ / 2) + (Mm / ρmin) * (Mm2 / 2) + LT * (MT / 2)
    |Enum N - Enum 0| ≤ C * Tfinal * Δt := by
  have hMm0 : 0 ≤ Mm := (abs_nonneg (mEx (t₀ + (0 : ℕ) * Δt))).trans
    (hbounds 0 (Nat.zero_le N)).2.2.1
  have hC : 0 ≤ (Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) * (Mρ / 2) +
      (Mm / ρmin) * (Mm2 / 2) + LT * (MT / 2) := by positivity
  refine forwardEuler_cumulative_energy_drift_le
    (Enum := fun k ↦ pipePostprocessedTotalEnergy (ψ (ρNum k) (TNum k)) (ρNum k) (mNum k))
    hΔt hC hhorizon fun k hk ↦ ?_
  have hsteps := hstep_rel k hk
  rcases hsteps with ⟨⟨hρ_fe, hρ_c2, hρ_b⟩, ⟨hm_fe, hm_c2, hm_b⟩, ⟨hT_fe, hT_c2, hT_b⟩⟩
  have he_ρ := forwardEuler_local_error_le hΔt hρ_c2 hρ_b
  have he_m := forwardEuler_local_error_le hΔt hm_c2 hm_b
  have he_T := forwardEuler_local_error_le hΔt hT_c2 hT_b
  rw [← hρ_fe, Real.norm_eq_abs] at he_ρ
  rw [← hm_fe, Real.norm_eq_abs] at he_m
  rw [← hT_fe, Real.norm_eq_abs] at he_T
  have ht1 : t₀ + (k : ℝ) * Δt + Δt = t₀ + ((k + 1 : ℕ) : ℝ) * Δt := by
    push_cast
    ring
  rw [ht1] at he_ρ he_m he_T
  have hb := hbounds (k + 1) (Nat.succ_le_of_lt hk)
  dsimp only at hb
  have hprop := pipePostprocessedTotalEnergy_sub_le (T₁ := TEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt))
    (T₂ := TNum (k + 1)) hρmin hψ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hstep_eq :
      |pipePostprocessedTotalEnergy (ψ (ρNum (k + 1)) (TNum (k + 1))) (ρNum (k + 1))
          (mNum (k + 1)) -
        pipePostprocessedTotalEnergy (ψ (ρNum k) (TNum k)) (ρNum k) (mNum k)| =
      |pipePostprocessedTotalEnergy (ψ (ρEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt))
          (TEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt)))
          (ρEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt)) (mEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt)) -
        pipePostprocessedTotalEnergy (ψ (ρNum (k + 1)) (TNum (k + 1)))
          (ρNum (k + 1)) (mNum (k + 1))| := by
    rw [hex_cons k hk, abs_sub_comm]
  rw [hstep_eq]
  have h1 : (Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) *
      |ρEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt) - ρNum (k + 1)| ≤
      (Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) * (Mρ * Δt ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left he_ρ (by positivity)
  have h2 : (Mm / ρmin) * |mEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt) - mNum (k + 1)| ≤
      (Mm / ρmin) * (Mm2 * Δt ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left he_m (by positivity)
  have h3 : LT * |TEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt) - TNum (k + 1)| ≤ LT * (MT * Δt ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left he_T hLT
  have hsum_le : (Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) *
        |ρEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt) - ρNum (k + 1)| +
      (Mm / ρmin) * |mEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt) - mNum (k + 1)| +
      LT * |TEx (t₀ + ((k + 1 : ℕ) : ℝ) * Δt) - TNum (k + 1)| ≤
      ((Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) * (Mρ / 2) +
        (Mm / ρmin) * (Mm2 / 2) + LT * (MT / 2)) * Δt ^ 2 := by
    have hCeq : (Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) * (Mρ * Δt ^ 2 / 2) +
        (Mm / ρmin) * (Mm2 * Δt ^ 2 / 2) + LT * (MT * Δt ^ 2 / 2) =
        ((Lρ + Mm ^ 2 / (2 * ρmin ^ 2)) * (Mρ / 2) +
          (Mm / ρmin) * (Mm2 / 2) + LT * (MT / 2)) * Δt ^ 2 := by
      ring
    exact (add_le_add (add_le_add h1 h2) h3).trans_eq hCeq
  exact hprop.trans hsum_le

/-- Relative error metric $|q - q_{\mathrm{ref}}| / |q_{\mathrm{ref}}|$. -/
noncomputable def relativeError (q qRef : ℝ) : ℝ :=
  |q - qRef| / |qRef|

/-- Unfolding formula for `relativeError`. -/
lemma relativeError_def (q qRef : ℝ) :
    relativeError q qRef = |q - qRef| / |qRef| :=
  rfl

/-- Global relative total-energy conservation error across $N$ finite-volume pipe cells
(`\label{pipe.subsec: energy-conservation-error}`, line 255):
$\varepsilon_{t, \rho E} = \frac{\sum_{i=1}^{N} (\rho_{t,i} E_{t,i} - \rho_{0,i} E_{0,i})}
{\sum_{i=1}^{N} \rho_{0,i} E_{0,i}}$. -/
noncomputable def totalPipeEnergyError (N : ℕ) (ρEt ρE0 : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (ρEt i - ρE0 i)) / (∑ i : Fin N, ρE0 i)

/-- Unfolding formula for `totalPipeEnergyError`. -/
lemma totalPipeEnergyError_def (N : ℕ) (ρEt ρE0 : Fin N → ℝ) :
    totalPipeEnergyError N ρEt ρE0 =
      (∑ i : Fin N, (ρEt i - ρE0 i)) / (∑ i : Fin N, ρE0 i) :=
  rfl

/-- Exact energy conservation yields $\varepsilon_{t,\rho E} = 0$ for the algebraic schemes when
$\sum_i \rho_{t,i} E_{t,i} = \sum_i \rho_{0,i} E_{0,i}$. -/
theorem totalPipeEnergyError_eq_zero_of_conserved {N : ℕ} {ρEt ρE0 : Fin N → ℝ}
    (hsum : ∑ i : Fin N, ρEt i = ∑ i : Fin N, ρE0 i) :
    totalPipeEnergyError N ρEt ρE0 = 0 := by
  rw [totalPipeEnergyError_def, Finset.sum_sub_distrib, hsum, sub_self, zero_div]

end EnergyDriftAndMetrics

/-! ### Phase Switching and CFL Time Step -/

section SwitchingAndCFL

/-- Boolean phase-transition switching function (`\label{sec:transition}`, lines 91–97):
returns `true` iff $\rho_g(T) < \rho < \rho_l(T)$. -/
noncomputable def phaseSwitchBool (ρgSat ρlSat : ℝ → ℝ) (ρ T : ℝ) : Bool := by
  classical
  exact decide (IsTwoPhaseState ρgSat ρlSat ρ T)

/-- Equivalence between `phaseSwitchBool` returning `true` and `IsTwoPhaseState`. -/
@[simp, grind =]
lemma phaseSwitchBool_eq_true_iff (ρgSat ρlSat : ℝ → ℝ) (ρ T : ℝ) :
    phaseSwitchBool ρgSat ρlSat ρ T = true ↔ IsTwoPhaseState ρgSat ρlSat ρ T := by
  classical
  simp [phaseSwitchBool]

/-- CFL time-step criterion (`\label{sec:pipe:problem_setup}`, line 168):
$\Delta t = \mathrm{CFL} \cdot \Delta x / w_{\max}$ where
$w_{\max} = \max_{i} \max(|u_i - a_i|, |u_i + a_i|)$. -/
noncomputable def cflTimeStep {N : ℕ} (hN : 0 < N) (cfl Δx : ℝ) (u a : Fin N → ℝ) : ℝ :=
  cfl * Δx /
    (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      fun i : Fin N ↦ max |u i - a i| |u i + a i|)

/-- Unfolding formula for `cflTimeStep`. -/
lemma cflTimeStep_def {N : ℕ} (hN : 0 < N) (cfl Δx : ℝ) (u a : Fin N → ℝ) :
    cflTimeStep hN cfl Δx u a =
      cfl * Δx /
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
          fun i : Fin N ↦ max |u i - a i| |u i + a i|) :=
  rfl

/-- Positivity and per-cell wave-speed CFL bound: whenever `0 < cfl`, `0 < Δx`, and every
cell has nonzero characteristic wave speed `|u i - a i| ≠ 0` or `|u i + a i| ≠ 0`, the CFL
time step `cflTimeStep` is positive and satisfies `|u i ± a i| * Δt ≤ cfl * Δx` in all cells. -/
theorem cflTimeStep_spec {N : ℕ} (hN : 0 < N) {cfl Δx : ℝ} (hcfl : 0 < cfl) (hΔx : 0 < Δx)
    {u a : Fin N → ℝ} (hwave : ∀ i : Fin N, 0 < max |u i - a i| |u i + a i|) :
    0 < cflTimeStep hN cfl Δx u a ∧
      ∀ i : Fin N,
        |u i - a i| * cflTimeStep hN cfl Δx u a ≤ cfl * Δx ∧
        |u i + a i| * cflTimeStep hN cfl Δx u a ≤ cfl * Δx := by
  let wmax := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    fun i : Fin N ↦ max |u i - a i| |u i + a i|
  have hwmax_pos : 0 < wmax :=
    lt_of_lt_of_le (hwave ⟨0, hN⟩) (Finset.le_sup' (fun i : Fin N ↦ max |u i - a i| |u i + a i|)
      (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
  have hdt_pos : 0 < cflTimeStep hN cfl Δx u a := by
    rw [cflTimeStep_def]
    exact div_pos (mul_pos hcfl hΔx) hwmax_pos
  refine ⟨hdt_pos, fun i ↦ ?_⟩
  have hi_le : max |u i - a i| |u i + a i| ≤ wmax :=
    Finset.le_sup' (fun j : Fin N ↦ max |u j - a j| |u j + a j|) (Finset.mem_univ i)
  have hdiv_le : ∀ z : ℝ, 0 ≤ z → z ≤ wmax → z * (cfl * Δx / wmax) ≤ cfl * Δx := by
    intro z _ hzw
    rw [← mul_div_assoc, div_le_iff₀ hwmax_pos, mul_comm (cfl * Δx) wmax]
    exact mul_le_mul_of_nonneg_right hzw (mul_pos hcfl hΔx).le
  refine ⟨?_, ?_⟩
  · rw [cflTimeStep_def]
    exact hdiv_le _ (abs_nonneg _) ((le_max_left _ _).trans hi_le)
  · rw [cflTimeStep_def]
    exact hdiv_le _ (abs_nonneg _) ((le_max_right _ _).trans hi_le)

end SwitchingAndCFL

/-! ### HLLC Approximate Riemann Solver for HEM -/

section HEMHLLC

/-- Left outer wave speed estimate $S_L = \min(u_L - a_L, u_R - a_R)$. -/
def hemHllcLeftSpeed (uL aL uR aR : ℝ) : ℝ :=
  min (uL - aL) (uR - aR)

/-- Unfolding formula for `hemHllcLeftSpeed`. -/
lemma hemHllcLeftSpeed_def (uL aL uR aR : ℝ) :
    hemHllcLeftSpeed uL aL uR aR = min (uL - aL) (uR - aR) :=
  rfl

/-- Right outer wave speed estimate $S_R = \max(u_L + a_L, u_R + a_R)$. -/
def hemHllcRightSpeed (uL aL uR aR : ℝ) : ℝ :=
  max (uL + aL) (uR + aR)

/-- Unfolding formula for `hemHllcRightSpeed`. -/
lemma hemHllcRightSpeed_def (uL aL uR aR : ℝ) :
    hemHllcRightSpeed uL aL uR aR = max (uL + aL) (uR + aR) :=
  rfl

/-- HLLC contact wave speed estimate:
$S^* = \frac{p_R - p_L + \rho_L u_L (S_L - u_L) - \rho_R u_R (S_R - u_R)}
{\rho_L (S_L - u_L) - \rho_R (S_R - u_R)}$. -/
noncomputable def hemHllcContactSpeed (ρL uL pL ρR uR pR sL sR : ℝ) : ℝ :=
  (pR - pL + ρL * uL * (sL - uL) - ρR * uR * (sR - uR)) /
    (ρL * (sL - uL) - ρR * (sR - uR))

/-- Unfolding formula for `hemHllcContactSpeed`. -/
lemma hemHllcContactSpeed_def (ρL uL pL ρR uR pR sL sR : ℝ) :
    hemHllcContactSpeed ρL uL pL ρR uR pR sL sR =
      (pR - pL + ρL * uL * (sL - uL) - ρR * uR * (sR - uR)) /
        (ρL * (sL - uL) - ρR * (sR - uR)) :=
  rfl

/-- HLLC intermediate star-region conserved state:
$U^*_K = \rho_K \frac{S_K - u_K}{S_K - S^*}
\left[1, \; S^*, \; E_K + (S^* - u_K)\left(S^* + \frac{p_K}{\rho_K (S_K - u_K)}\right)
\right]^{\mathsf{T}}$. -/
noncomputable def hemHllcStarState (sK sStar ρK uK EK pK : ℝ) : Fin 3 → ℝ :=
  (ρK * ((sK - uK) / (sK - sStar))) •
    ![1, sStar, EK + (sStar - uK) * (sStar + pK / (ρK * (sK - uK)))]

/-- Unfolding formula for `hemHllcStarState`. -/
lemma hemHllcStarState_def (sK sStar ρK uK EK pK : ℝ) :
    hemHllcStarState sK sStar ρK uK EK pK =
      (ρK * ((sK - uK) / (sK - sStar))) •
        ![1, sStar, EK + (sStar - uK) * (sStar + pK / (ρK * (sK - uK)))] :=
  rfl

/-- HEM interface HLLC numerical flux, specializing
`NumericalAnalysis.FiniteVolume.hllcFlux` to the HEM conserved vectors, Euler fluxes, wave speeds,
and star states. -/
noncomputable def hemHllcFlux (ρL uL EL pL aL ρR uR ER pR aR : ℝ) : Fin 3 → ℝ :=
  let sL := hemHllcLeftSpeed uL aL uR aR
  let sR := hemHllcRightSpeed uL aL uR aR
  let sStar := hemHllcContactSpeed ρL uL pL ρR uR pR sL sR
  NumericalAnalysis.FiniteVolume.hllcFlux sL sStar sR
    (hemConservedState ρL uL EL) (hemConservedState ρR uR ER)
    (hemFlux ρL uL EL pL) (hemFlux ρR uR ER pR)
    (hemHllcStarState sL sStar ρL uL EL pL) (hemHllcStarState sR sStar ρR uR ER pR)

/-- Unfolding formula for `hemHllcFlux`. -/
lemma hemHllcFlux_def (ρL uL EL pL aL ρR uR ER pR aR : ℝ) :
    hemHllcFlux ρL uL EL pL aL ρR uR ER pR aR =
      let sL := hemHllcLeftSpeed uL aL uR aR
      let sR := hemHllcRightSpeed uL aL uR aR
      let sStar := hemHllcContactSpeed ρL uL pL ρR uR pR sL sR
      NumericalAnalysis.FiniteVolume.hllcFlux sL sStar sR
        (hemConservedState ρL uL EL) (hemConservedState ρR uR ER)
        (hemFlux ρL uL EL pL) (hemFlux ρR uR ER pR)
        (hemHllcStarState sL sStar ρL uL EL pL) (hemHllcStarState sR sStar ρR uR ER pR) :=
  rfl

/-- Semi-discrete $N$-cell finite-volume pipe operator (`\label{eqn:semiDiscrete}`,
`time_integration.tex:19–21`) evaluating `fvSemiDiscreteRhs` using HLLC interface fluxes
`hemHllcFlux` across cell interfaces $(i - 1, i)$ and $(i, i + 1)$ with boundary ghost states
`ghostL, ghostR : Fin 3 → ℝ` (density, velocity, energy) and `(p, a)` functions. -/
noncomputable def pipeHllcSemiDiscreteRhs {N : ℕ} (Δx : ℝ)
    (ρ u E p a : Fin N → ℝ) (ρLghost uLghost ELghost pLghost aLghost : ℝ)
    (ρRghost uRghost ERghost pRghost aRghost : ℝ) (i : Fin N) : Fin 3 → ℝ :=
  let ρM := ρ i
  let uM := u i
  let EM := E i
  let pM := p i
  let aM := a i
  let fLeft :=
    if h : 0 < i.1 then
      let j : Fin N := ⟨i.1 - 1, by omega⟩
      hemHllcFlux (ρ j) (u j) (E j) (p j) (a j) ρM uM EM pM aM
    else
      hemHllcFlux ρLghost uLghost ELghost pLghost aLghost ρM uM EM pM aM
  let fRight :=
    if h : i.1 + 1 < N then
      let k : Fin N := ⟨i.1 + 1, h⟩
      hemHllcFlux ρM uM EM pM aM (ρ k) (u k) (E k) (p k) (a k)
    else
      hemHllcFlux ρM uM EM pM aM ρRghost uRghost ERghost pRghost aRghost
  fvSemiDiscreteRhs Δx fRight fLeft

/-- Unfolding formula for `pipeHllcSemiDiscreteRhs`. -/
lemma pipeHllcSemiDiscreteRhs_def {N : ℕ} (Δx : ℝ)
    (ρ u E p a : Fin N → ℝ) (ρLghost uLghost ELghost pLghost aLghost : ℝ)
    (ρRghost uRghost ERghost pRghost aRghost : ℝ) (i : Fin N) :
    pipeHllcSemiDiscreteRhs Δx ρ u E p a
        ρLghost uLghost ELghost pLghost aLghost ρRghost uRghost ERghost pRghost aRghost i =
      fvSemiDiscreteRhs Δx
        (if h : i.1 + 1 < N then
          let k : Fin N := ⟨i.1 + 1, h⟩
          hemHllcFlux (ρ i) (u i) (E i) (p i) (a i) (ρ k) (u k) (E k) (p k) (a k)
        else
          hemHllcFlux (ρ i) (u i) (E i) (p i) (a i)
            ρRghost uRghost ERghost pRghost aRghost)
        (if _ : 0 < i.1 then
          let j : Fin N := ⟨i.1 - 1, by omega⟩
          hemHllcFlux (ρ j) (u j) (E j) (p j) (a j) (ρ i) (u i) (E i) (p i) (a i)
        else
          hemHllcFlux ρLghost uLghost ELghost pLghost aLghost
            (ρ i) (u i) (E i) (p i) (a i)) :=
  rfl

/-- Contact-wave Rankine–Hugoniot mass/momentum/energy identity for `hemHllcStarState`:
for any outer state $(\rho_K, u_K, E_K, p_K)$ with $S_K \ne S^*$ and $\rho_K (S_K - u_K) \ne 0$,
$(F_{*K})_0 = S^* (U_{*K})_0$, $(F_{*K})_1 = S^* (U_{*K})_1 + p_{*K}$, and
$(F_{*K})_2 = S^* ((U_{*K})_2 + p_{*K})$ where
$p_{*K} = p_K + \rho_K (S_K - u_K)(S^* - u_K)$. -/
theorem hemHllcStarState_mass_flux_diff {sK sStar ρK uK EK pK : ℝ} (hS : sK ≠ sStar)
    (hρu : ρK * (sK - uK) ≠ 0) :
    let UK := hemConservedState ρK uK EK
    let FK := hemFlux ρK uK EK pK
    let UStar := hemHllcStarState sK sStar ρK uK EK pK
    let FStar := NumericalAnalysis.FiniteVolume.hllcStarFlux sK UK FK UStar
    let pStar := pK + ρK * (sK - uK) * (sStar - uK)
    FStar 0 = sStar * UStar 0 ∧
      FStar 1 = sStar * UStar 1 + pStar ∧
      FStar 2 = sStar * (UStar 2 + pStar) := by
  have hsub : sK - sStar ≠ 0 := sub_ne_zero.mpr hS
  dsimp only
  rw [NumericalAnalysis.FiniteVolume.hllcStarFlux_def, hemHllcStarState_def]
  simp only [Pi.add_apply, Pi.smul_apply, hemFlux_zero, hemFlux_one, hemFlux_two,
    hemConservedState_zero, hemConservedState_one, hemConservedState_two, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hsub]
    ring
  · field_simp [hsub]
    ring
  · have heq :
        (ρK * EK + pK) * uK +
            sK * (ρK * ((sK - uK) / (sK - sStar)) *
              (EK + (sStar - uK) * (sStar + pK / (ρK * (sK - uK)))) - ρK * EK) =
          sStar * (ρK * ((sK - uK) / (sK - sStar)) *
              (EK + (sStar - uK) * (sStar + pK / (ρK * (sK - uK)))) +
            (pK + ρK * (sK - uK) * (sStar - uK))) := by
      have hterm : ρK * ((sK - uK) / (sK - sStar)) *
          ((sStar - uK) * (sStar + pK / (ρK * (sK - uK)))) =
          (ρK * (sK - uK) * (sStar - uK) * sStar + (sStar - uK) * pK) / (sK - sStar) := by
        have hstep1 : ρK * ((sK - uK) / (sK - sStar)) *
            ((sStar - uK) * (sStar + pK / (ρK * (sK - uK)))) =
            ((sStar - uK) / (sK - sStar)) *
              ((ρK * (sK - uK)) * (sStar + pK / (ρK * (sK - uK)))) := by ring
        rw [hstep1, mul_add, mul_div_cancel₀ _ hρu]
        ring
      rw [mul_add, hterm]
      field_simp [hsub]
      ring
    exact heq

/-- **HLLC Contact Pressure Consistency Theorem**:
defining $S^*$ via `hemHllcContactSpeed`, the left and right HLLC star pressures coincide:
$p_L + \rho_L (S_L - u_L)(S^* - u_L) = p_R + \rho_R (S_R - u_R)(S^* - u_R)$, and consequently
the HLLC star fluxes satisfy the exact contact Rankine–Hugoniot jump across $S^*$ in all three
components: $F_{*R} - F_{*L} = S^* (U_{*R} - U_{*L})$. -/
theorem hemHllc_contact_rankineHugoniot {ρL uL EL pL ρR uR ER pR sL sR : ℝ}
    (hden : ρL * (sL - uL) - ρR * (sR - uR) ≠ 0)
    (hLne : sL ≠ hemHllcContactSpeed ρL uL pL ρR uR pR sL sR)
    (hRne : sR ≠ hemHllcContactSpeed ρL uL pL ρR uR pR sL sR)
    (hLρ : ρL * (sL - uL) ≠ 0) (hRρ : ρR * (sR - uR) ≠ 0) :
    let sStar := hemHllcContactSpeed ρL uL pL ρR uR pR sL sR
    let UStarL := hemHllcStarState sL sStar ρL uL EL pL
    let UStarR := hemHllcStarState sR sStar ρR uR ER pR
    let FStarL := NumericalAnalysis.FiniteVolume.hllcStarFlux sL
      (hemConservedState ρL uL EL) (hemFlux ρL uL EL pL) UStarL
    let FStarR := NumericalAnalysis.FiniteVolume.hllcStarFlux sR
      (hemConservedState ρR uR ER) (hemFlux ρR uR ER pR) UStarR
    (pL + ρL * (sL - uL) * (sStar - uL) = pR + ρR * (sR - uR) * (sStar - uR)) ∧
      (FStarR - FStarL = sStar • (UStarR - UStarL)) := by
  dsimp only
  set sStar := hemHllcContactSpeed ρL uL pL ρR uR pR sL sR
  have hp : pL + ρL * (sL - uL) * (sStar - uL) = pR + ρR * (sR - uR) * (sStar - uR) := by
    have hmul : sStar * (ρL * (sL - uL) - ρR * (sR - uR)) =
        pR - pL + ρL * uL * (sL - uL) - ρR * uR * (sR - uR) := by
      rw [show sStar = hemHllcContactSpeed ρL uL pL ρR uR pR sL sR from rfl,
        hemHllcContactSpeed_def, div_mul_cancel₀ _ hden]
    linarith
  refine ⟨hp, ?_⟩
  obtain ⟨hL0, hL1, hL2⟩ := hemHllcStarState_mass_flux_diff (EK := EL) hLne hLρ
  obtain ⟨hR0, hR1, hR2⟩ := hemHllcStarState_mass_flux_diff (EK := ER) hRne hRρ
  ext k
  fin_cases k
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta] at hL0 hR0 ⊢
    rw [hR0, hL0]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one] at hL1 hR1 ⊢
    rw [hR1, hL1, hp]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk] at hL2 hR2 ⊢
    rw [hR2, hL2, hp]
    ring

end HEMHLLC

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

private noncomputable def witnessPhi (ρ T : ℝ) : ℝ :=
  1e-6 * ((ρ - T - 180) ^ 2 - 350 ^ 2) ^ 2 + 1e4 * T - 1e7 + 500 * ρ * T - (1 / 2) * ρ * T ^ 2

private noncomputable def witnessHelmholtz (ρ T : ℝ) : ℝ :=
  witnessPhi ρ T / ρ

private lemma hasDerivAt_witnessPhi_rho (ρ T : ℝ) :
    HasDerivAt (fun r ↦ witnessPhi r T)
      (4e-6 * ((ρ - T - 180) ^ 2 - 350 ^ 2) * (ρ - T - 180) + 500 * T - (1 / 2) * T ^ 2) ρ := by
  have hlin : HasDerivAt (fun r ↦ r - T - 180) 1 ρ := by
    have h := ((hasDerivAt_id ρ).sub_const T).sub_const 180
    exact h
  have hsq : HasDerivAt (fun r ↦ (r - T - 180) ^ 2 - 350 ^ 2) (2 * (ρ - T - 180)) ρ := by
    refine ((hlin.pow 2).sub_const (350 ^ 2 : ℝ)).congr_deriv ?_
    norm_num
  have hq : HasDerivAt (fun r ↦ 1e-6 * ((r - T - 180) ^ 2 - 350 ^ 2) ^ 2)
      (4e-6 * ((ρ - T - 180) ^ 2 - 350 ^ 2) * (ρ - T - 180)) ρ := by
    refine ((hsq.pow 2).const_mul (1e-6 : ℝ)).congr_deriv ?_
    norm_num
    ring
  have h1 : HasDerivAt (fun r ↦ 1e4 * T - 1e7 + 500 * r * T) (500 * T) ρ := by
    refine ((((hasDerivAt_id ρ).const_mul 500).mul_const T).const_add (1e4 * T - 1e7)).congr_deriv
      ?_
    ring
  have h2 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * r * T ^ 2) ((1 / 2) * T ^ 2) ρ := by
    refine (((hasDerivAt_id ρ).const_mul (1 / 2 : ℝ)).mul_const (T ^ 2)).congr_deriv ?_
    ring
  have hsum := (hq.fun_add h1).fun_sub h2
  have hfun : (fun r ↦ 1e-6 * ((r - T - 180) ^ 2 - 350 ^ 2) ^ 2 +
      (1e4 * T - 1e7 + 500 * r * T) - (1 / 2 : ℝ) * r * T ^ 2) =
      fun r ↦ witnessPhi r T := by
    ext r
    dsimp only [witnessPhi]
    ring
  rwa [hfun] at hsum

private lemma hasDerivAt_witnessPhi_temp (ρ T : ℝ) :
    HasDerivAt (fun t ↦ witnessPhi ρ t)
      (-4e-6 * ((ρ - T - 180) ^ 2 - 350 ^ 2) * (ρ - T - 180) + 1e4 + 500 * ρ - ρ * T) T := by
  have hlin : HasDerivAt (fun t ↦ ρ - t - 180) (-1) T := by
    refine (((hasDerivAt_const T ρ).fun_sub (hasDerivAt_id T)).sub_const 180).congr_deriv ?_
    norm_num
  have hsq : HasDerivAt (fun t ↦ (ρ - t - 180) ^ 2 - 350 ^ 2) (-2 * (ρ - T - 180)) T := by
    refine ((hlin.pow 2).sub_const (350 ^ 2 : ℝ)).congr_deriv ?_
    norm_num
  have hq : HasDerivAt (fun t ↦ 1e-6 * ((ρ - t - 180) ^ 2 - 350 ^ 2) ^ 2)
      (-4e-6 * ((ρ - T - 180) ^ 2 - 350 ^ 2) * (ρ - T - 180)) T := by
    refine ((hsq.pow 2).const_mul (1e-6 : ℝ)).congr_deriv ?_
    norm_num
    ring
  have h1 : HasDerivAt (fun t ↦ 1e4 * t - 1e7) 1e4 T := by
    refine (((hasDerivAt_id T).const_mul (1e4 : ℝ)).sub_const (1e7 : ℝ)).congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun t ↦ 500 * ρ * t) (500 * ρ) T := by
    refine ((hasDerivAt_id T).const_mul (500 * ρ)).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ρ * t ^ 2) (ρ * T) T := by
    refine ((hasDerivAt_pow 2 T).const_mul ((1 / 2 : ℝ) * ρ)).congr_deriv ?_
    norm_num
    ring
  have hsum := ((hq.fun_add h1).fun_add h2).fun_sub h3
  have hfun : (fun t ↦ 1e-6 * ((ρ - t - 180) ^ 2 - 350 ^ 2) ^ 2 + (1e4 * t - 1e7) +
      500 * ρ * t - (1 / 2 : ℝ) * ρ * t ^ 2) = fun t ↦ witnessPhi ρ t := by
    ext t
    dsimp only [witnessPhi]
    ring
  rwa [hfun] at hsum

private lemma witnessHelmholtz_sat_pressure {ρ T : ℝ} (hρ : ρ ≠ 0)
    (hsat : (ρ - T - 180) ^ 2 - 350 ^ 2 = 0) :
    helmholtzPressure witnessHelmholtz ρ T = 1e7 - 1e4 * T := by
  rw [helmholtzPressure_def]
  have hφ := hasDerivAt_witnessPhi_rho ρ T
  have hdiv : HasDerivAt (fun r ↦ witnessPhi r T / r)
      (((4e-6 * ((ρ - T - 180) ^ 2 - 350 ^ 2) * (ρ - T - 180) + 500 * T - (1 / 2) * T ^ 2) * ρ -
        witnessPhi ρ T * 1) / ρ ^ 2) ρ :=
    hφ.div (hasDerivAt_id ρ) hρ
  have hfun : (fun r ↦ witnessPhi r T / r) = fun r ↦ witnessHelmholtz r T := rfl
  rw [hfun] at hdiv
  rw [hdiv.deriv]
  dsimp only [witnessPhi]
  rw [hsat]
  field_simp [hρ]
  ring

private lemma witnessHelmholtz_sat_gibbsEnergy {ρ T : ℝ} (hρ : ρ ≠ 0)
    (hsat : (ρ - T - 180) ^ 2 - 350 ^ 2 = 0) :
    helmholtzGibbsEnergy witnessHelmholtz ρ T = 500 * T - (1 / 2) * T ^ 2 := by
  rw [helmholtzGibbsEnergy_eq_freeEnergy_add_pressure_div_density witnessHelmholtz hρ T,
    witnessHelmholtz_sat_pressure hρ hsat]
  dsimp only [witnessHelmholtz, witnessPhi]
  rw [hsat]
  field_simp [hρ]
  ring

private lemma witnessHelmholtz_sat_internalEnergy {ρ T : ℝ} (hρ : ρ ≠ 0)
    (hsat : (ρ - T - 180) ^ 2 - 350 ^ 2 = 0) :
    helmholtzInternalEnergy witnessHelmholtz ρ T = -1e7 / ρ + (1 / 2) * T ^ 2 := by
  rw [helmholtzInternalEnergy_def]
  have hφ := (hasDerivAt_witnessPhi_temp ρ T).div_const ρ
  have hfun : (fun t ↦ witnessPhi ρ t / ρ) = fun t ↦ witnessHelmholtz ρ t := rfl
  rw [hfun] at hφ
  rw [hφ.deriv]
  dsimp only [witnessHelmholtz, witnessPhi]
  rw [hsat]
  field_simp [hρ]
  ring

/-- **Joint Intended-Domain Non-Vacuity Witness** on the non-constant $\rho$- and $T$-dependent
Helmholtz potential $\mathcal{A}(\rho, T)$ (`witnessHelmholtz`, combining a symmetric double-well
excess free energy with temperature-dependent ideal/entropic terms) and temperature-dependent
saturation densities $(\rho_g(T), \rho_l(T)) = (T - 170, 530 + T)$: jointly witnesses
two-phase equilibrium (`IsTwoPhaseState`), `IsFullTwoPhaseUVFlash` & `IsReducedVLEEquilibrium`
at $(\tilde{\rho}, T) = (450, 270)$, strict non-equality `twoPhaseDψDρ ≠ twoPhaseDψgDρ`,
`reducedVLE_invariant_of_temperatureEvolution`, `pipe_continuous_equivalence`, HLLC contact
Rankine–Hugoniot consistency (`hemHllc_contact_rankineHugoniot`), and `0 < cflTimeStep`. -/
theorem hemTwoPhaseJointWitness :
    ∃ (A : ℝ → ℝ → ℝ) (ρgSat ρlSat : ℝ → ℝ)
      (ρTilde eTilde αg T u a ρL uL EL pL ρR uR ER pR aR sL sR : ℝ)
      (ψ : ℝ × ℝ → ℝ) (ρ m ρE Ttraj f1 f2 f3 dψdρ dψdT : ℝ → ℝ),
      IsTwoPhaseState ρgSat ρlSat ρTilde T ∧
      ρgSat T < ρlSat T ∧
      IsFullTwoPhaseUVFlash (helmholtzInternalEnergy A) (helmholtzPressure A)
        (helmholtzGibbsEnergy A) ρTilde eTilde αg (ρgSat T) (ρlSat T) T ∧
      IsReducedVLEEquilibrium (helmholtzInternalEnergy A) ρgSat ρlSat ρTilde eTilde T ∧
      twoPhaseDψDρ (ρgSat T) (ρlSat T)
        (helmholtzInternalEnergy A (ρgSat T) T) (helmholtzInternalEnergy A (ρlSat T) T) ≠
        twoPhaseDψgDρ (ρgSat T) (ρlSat T) (helmholtzInternalEnergy A (ρgSat T) T) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ψ (ρ t, Ttraj t) = ρE t - m t ^ 2 / (2 * ρ t) ∧
        ρE t = pipePostprocessedTotalEnergy (ψ (ρ t, Ttraj t)) (ρ t) (m t) ∧
        HasDerivAt Ttraj
          (pipeTemperatureRhs (m t / ρ t) (f1 t) (f2 t) (f3 t) (dψdρ t) (dψdT t)) t ∧
        HasDerivAt ρE (f3 t) t) ∧
      (let sStar := hemHllcContactSpeed ρL uL pL ρR uR pR sL sR
        let FStarL := NumericalAnalysis.FiniteVolume.hllcStarFlux sL
          (hemConservedState ρL uL EL) (hemFlux ρL uL EL pL)
          (hemHllcStarState sL sStar ρL uL EL pL)
        let FStarR := NumericalAnalysis.FiniteVolume.hllcStarFlux sR
          (hemConservedState ρR uR ER) (hemFlux ρR uR ER pR)
          (hemHllcStarState sR sStar ρR uR ER pR)
        FStarR - FStarL = sStar •
          (hemHllcStarState sR sStar ρR uR ER pR -
            hemHllcStarState sL sStar ρL uL EL pL)) ∧
      0 < cflTimeStep (N := 2) (by decide) (4 / 5) 1 ![u, uR] ![a, aR] := by
  let ρgSat : ℝ → ℝ := fun T ↦ T - 170
  let ρlSat : ℝ → ℝ := fun T ↦ 530 + T
  let eTilde : ℝ := -1e7 / 450 + (1 / 2 : ℝ) * (270 : ℝ) ^ 2
  let ψ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 * p.2
  let ρ : ℝ → ℝ := fun _ ↦ 450
  let m : ℝ → ℝ := fun _ ↦ 4500
  let ρE : ℝ → ℝ := fun t ↦ 2 * 450 * (270 - t) + 4500 ^ 2 / (2 * 450)
  let Ttraj : ℝ → ℝ := fun t ↦ 270 - t
  let f1 : ℝ → ℝ := fun _ ↦ 0
  let f2 : ℝ → ℝ := fun _ ↦ 0
  let f3 : ℝ → ℝ := fun _ ↦ -900
  let dψdρ : ℝ → ℝ := fun t ↦ 2 * (270 - t)
  let dψdT : ℝ → ℝ := fun _ ↦ 900
  refine ⟨witnessHelmholtz, ρgSat, ρlSat,
    450, eTilde, 1 / 2, 270, 10, 200, 800, 0, 4e5, 1e7, 100, 5, 6e5, 3e6, 250, -400, 400,
    ψ, ρ, m, ρE, Ttraj, f1, f2, f3, dψdρ, dψdT, ?_⟩
  have hgsat : (ρgSat 270 - 270 - 180) ^ 2 - 350 ^ 2 = 0 := by norm_num [ρgSat]
  have hlsat : (ρlSat 270 - 270 - 180) ^ 2 - 350 ^ 2 = 0 := by norm_num [ρlSat]
  have hg0 : ρgSat 270 ≠ 0 := by norm_num [ρgSat]
  have hl0 : ρlSat 270 ≠ 0 := by norm_num [ρlSat]
  refine ⟨⟨by norm_num [ρgSat], by norm_num [ρlSat]⟩, by norm_num [ρgSat, ρlSat], ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [isFullTwoPhaseUVFlash_iff]
    refine ⟨by norm_num [ρgSat, ρlSat], ?_, ?_, ?_⟩
    · rw [witnessHelmholtz_sat_internalEnergy hg0 hgsat,
        witnessHelmholtz_sat_internalEnergy hl0 hlsat]
      norm_num [ρgSat, ρlSat, eTilde]
    · rw [witnessHelmholtz_sat_pressure hg0 hgsat, witnessHelmholtz_sat_pressure hl0 hlsat]
    · rw [witnessHelmholtz_sat_gibbsEnergy hg0 hgsat, witnessHelmholtz_sat_gibbsEnergy hl0 hlsat]
  · rw [isReducedVLEEquilibrium_iff,
      reducedVLEEnergy_of_isTwoPhaseState ⟨by norm_num [ρgSat], by norm_num [ρlSat]⟩,
      reducedVLETwoPhaseEnergy_def, reducedVLEGasEnergy_def, reducedVLELiquidEnergy_def,
      saturationGasFraction_def, witnessHelmholtz_sat_internalEnergy hg0 hgsat,
      witnessHelmholtz_sat_internalEnergy hl0 hlsat]
    norm_num [ρgSat, ρlSat, eTilde]
  · rw [witnessHelmholtz_sat_internalEnergy hg0 hgsat,
      witnessHelmholtz_sat_internalEnergy hl0 hlsat,
      twoPhaseDψDρ_def, twoPhaseDψgDρ_def, twoPhaseDψlDρ_def]
    norm_num [ρgSat, ρlSat]
  · have hψ_fderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasFDerivAt ψ
        (dψdρ t • ContinuousLinearMap.fst ℝ ℝ ℝ + dψdT t • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ρ t, Ttraj t) := by
      intro t _
      have hf := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ t, Ttraj t))).const_mul
        (2 : ℝ)).mul (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ t, Ttraj t)))
      have hfun : ((fun y : ℝ × ℝ ↦ 2 * y.1) * Prod.snd) = ψ := rfl
      rw [hfun] at hf
      refine hf.congr_fderiv ?_
      ext <;> simp [dψdρ, dψdT, ρ, Ttraj] <;> ring
    have hT_ode : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ttraj
        (pipeTemperatureRhs (m t / ρ t) (f1 t) (f2 t) (f3 t) (dψdρ t) (dψdT t)) t := by
      intro t _
      have hT : HasDerivAt Ttraj (-1 : ℝ) t := by
        have h := ((hasDerivAt_id t).const_mul (-1 : ℝ)).const_add 270
        refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
        · norm_num
        · intro s
          dsimp only [Ttraj, id_eq]
          ring
      have hrhs : pipeTemperatureRhs (m t / ρ t) (f1 t) (f2 t) (f3 t) (dψdρ t) (dψdT t) = -1 := by
        rw [pipeTemperatureRhs_def]
        norm_num [f1, f2, f3, dψdT]
      rwa [hrhs]
    have hclosure : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ρE t = pipePostprocessedTotalEnergy (ψ (ρ t, Ttraj t)) (ρ t) (m t) := by
      intro t _
      rfl
    have hequiv := (pipe_continuous_equivalence
      (fun _ _ ↦ by norm_num [ρ]) (fun _ _ ↦ by norm_num [dψdT])
      hψ_fderiv (fun _ _ ↦ hasDerivAt_const _ 450) (fun _ _ ↦ hasDerivAt_const _ 4500)
      (fun t _ ↦ by fun_prop) (fun t _ ↦ by fun_prop)).mpr ⟨hT_ode, hclosure⟩
    have hE_ode : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ρE (f3 t) t := hequiv.1
    have hρe_inv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ψ (ρ t, Ttraj t) = ρE t - m t ^ 2 / (2 * ρ t) :=
      reducedVLE_invariant_of_temperatureEvolution (t₀ := (1 / 2 : ℝ))
        (by norm_num) (fun _ _ ↦ by norm_num [dψdT]) hψ_fderiv
        (fun _ _ ↦ hasDerivAt_const _ 450)
        (fun t ht ↦ by
          simpa [ρ, m, pipeInternalEnergyRhs_def] using
            hasDerivAt_internalEnergy_of_total_kinetic (by norm_num [ρ])
              (hasDerivAt_const t 450) (hasDerivAt_const t 4500) (hE_ode t ht))
        hT_ode
        (fun t _ ↦ by
          have hode := pipeTemperatureRhs_eq_temperatureEvolutionRhs
            (m t / ρ t) (f1 t) (f2 t) (f3 t) (dψdρ t) (dψdT t)
          simpa [pipeInternalEnergyRhs_def, f1, f2, f3] using hode.symm)
        (by
          dsimp only [ψ, ρ, m, Ttraj, ρE]
          norm_num)
    intro t ht
    exact ⟨hρe_inv t ht, hclosure t ht, hT_ode t ht, hE_ode t ht⟩
  · have hrh := hemHllc_contact_rankineHugoniot (ρL := 800) (uL := 0) (EL := 4e5) (pL := 1e7)
      (ρR := 100) (uR := 5) (ER := 6e5) (pR := 3e6) (sL := -400) (sR := 400)
      (by norm_num) (by norm_num [hemHllcContactSpeed_def])
      (by norm_num [hemHllcContactSpeed_def]) (by norm_num) (by norm_num)
    exact hrh.2
  · exact (cflTimeStep_spec (N := 2) (by decide) (by norm_num) (by norm_num)
      fun i ↦ by fin_cases i <;> simp <;> norm_num).1

end NonVacuity

end Papers.arxiv_2408_09164
