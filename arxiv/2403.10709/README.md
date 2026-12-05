# Optimal Dosing Schedules for Substances Inducing Tolerance (`arXiv:2403.10709v1`)

Lean 4 formalization of Golrokh Nouri and Paul Tupper, *"Optimal Dosing Schedules for Substances
Inducing Tolerance"*, `arXiv:2403.10709` (`arXiv:2403.10709v1`), formalized inside
`namespace Papers.arxiv_2403_10709` and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies found when formalizing Golrokh Nouri and Paul
Tupper, *"Optimal Dosing Schedules for Substances Inducing Tolerance"*, `arXiv:2403.10709v1`
(`optimal_consumption.tex`), together with their Lean 4
counterexamples and amended theorems in `namespace Papers.arxiv_2403_10709`.

### 1. Prefactor in the Integral Representation of $C_{\mathrm{mem}}(t)$ (Section 2)

- **Source location**: `optimal_consumption.tex`, Section 2 ("Model"),
  Equation (2) (line 165) and the unnumbered display immediately following it (lines
  169–173).
- **Statement in source**: Given $\frac{d}{dt} C_{\mathrm{mem}}(t) = k_5 (C(t) - C_{\mathrm{mem}}(t))$
  with $C_{\mathrm{mem}}(0) = 0$, the preprint writes
  $$C_{\mathrm{mem}}(t) = k_5^{-1} \int_0^t e^{-k_5(t-s)} C(s)\,ds.$$
- **Note**: Differentiating $\int_0^t e^{-k_5(t-s)} C(s)\,ds$ with respect to $t$ gives
  $C(t) - k_5 \int_0^t e^{-k_5(t-s)} C(s)\,ds$, so solving $\frac{d}{dt} C_{\mathrm{mem}}(t) = k_5(C(t) - C_{\mathrm{mem}}(t))$
  with $C_{\mathrm{mem}}(0) = 0$ requires prefactor $k_5$ rather than $k_5^{-1}$:
  $$C_{\mathrm{mem}}(t) = k_5 \int_0^t e^{-k_5(t-s)} C(s)\,ds.$$
  For a constant plasma concentration $C(s) \equiv C_0 > 0$, the true solution approaches
  $C_0$ as $t \to \infty$, whereas the printed expression approaches $k_5^{-2} C_0$, which
  disagrees with $C_0$ whenever $k_5 \neq 1$ (for instance under the Table 1 caffeine parameter
  $k_5 = 0.5\text{ day}^{-1}$).
- **Formalized counterexamples & repair (`Papers/arxiv-2403.10709/Dynamics.lean`)**:
  - **Formalization**: `concMem_eq_mul_integral_of_init_zero` proves that any trajectory with
    $C_{\mathrm{mem}}(0) = 0$ satisfies $C_{\mathrm{mem}}(t) = k_5 \int_0^t e^{-k_5(t-s)} C(s)\,ds$.
  - **Counterexamples**: `printed_concMem_integral_ne` proves that for any $k_5 > 0$ with $k_5 \neq 1$,
    $t > 0$, and nonzero constant $C_0$, the printed expression
    $k_5^{-1} \int_0^t e^{-k_5(t-s)} C_0\,ds$ differs from $C_{\mathrm{mem}}(t)$;
    `caffeineParams_printed_concMem_integral_ne` instantiates this discrepancy directly for the
    Table 1 `caffeineParams` model.

### 2. Day 1 vs. Day 2 Peak Alertness Under Daily Caffeine Consumption (Section 3.2)

- **Source location**: `optimal_consumption.tex`, Section 3.2
  ("Caffeine"), line 369 (describing Regimen 1, Figure 1 left).
- **Statement in source**: Under the Table 1 caffeine parameters ($E_0 = 0$, $k_1 = 0.002\text{ min}^{-1}$,
  $k_2 = 0.1\text{ min}^{-1}$, $k_3 = 0.5\text{ day}^{-1}$, $k_4 = 0.3\text{ mL}/\mu\text{g}$,
  $k_5 = 0.5\text{ day}^{-1}$, $k_6 = 0.4\text{ mL}/\mu\text{g}$, $k_7 = 0.0125\text{ min}/\text{mL}$,
  $C_{\mathrm{half}} = \infty$) and a daily 100 mg (1-cup) dose administered over 15 minutes starting
  at noon from a caffeine-free initial state, the preprint states: *"The highest peak occurs on
  the first day of consumption. Peak height lowers on each subsequent day, assymptoting to a lower
  value after a couple of weeks."*
- **Note**: Because $k_1 = 0.002\text{ min}^{-1}$ corresponds to a 5.78-hour elimination time
  constant, over one 24-hour cycle ($\Delta t = 1440\text{ min}$) plasma caffeine decays by
  $e^{-0.002 \times 1440} = e^{-2.88} \approx 0.05613$, leaving a non-negligible residual plasma
  concentration at the start of Day 2. Starting from $(C(0), C_{\mathrm{mem}}(0), E_b(0), F(0)) = (0, 0, 0, 0)$,
  this residual plasma concentration increases the Day 2 direct drug peak $F$ by more than the
  initial drop in homeostatic baseline $\lvert E_b \rvert$ (which accumulates quadratically at rate
  $k_3 k_5$), so the Day 2 peak of $E(t)$ strictly exceeds the Day 1 peak. Monotone daily
  attenuation holds strictly from Day 2 onward.
- **Formalized counterexample & repair (`Papers/arxiv-2403.10709/CaffeineRegimes.lean`)**:
  - **Counterexample**: `dailyRegimen_day2_peak_gt_day1_peak` proves that under `caffeineParams`
    starting from the caffeine-free initial state `⟨0, 0, 0, 0⟩`, the Day 2 peak alertness of
    `dailyRegimen` is strictly greater than the Day 1 peak alertness.
  - **Repairs**: `dailyRegimen_effect_strictAnti_from_day2` and `dailyRegimen_peak_strictAnti_from_day2`
    prove that for every day $n \ge 1$ (Day 2 onward, using 0-based day indexing), the alertness
    trajectory and its daily peak strictly decrease from day $n$ to day $n + 1$.

## Source & Attribution

- **Title**: *Optimal Dosing Schedules for Substances Inducing Tolerance*
- **Author(s)**: Golrokh Nouri, Paul Tupper
- **Copyright**: Copyright © 2024 Golrokh Nouri, Paul Tupper (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10709 (`arXiv:2403.10709`, `arXiv:2403.10709v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers the mathematical model, qualitative and quantitative dosing-regime
analyses, and weekly dosing schedule optimization results in `optimal_consumption.tex`
(`arXiv:2403.10709v1`):

1. **Four-ODE Pharmacodynamic Tolerance Model (Section 2)**:
   - Blood plasma concentration $C(t)$, exponentially weighted concentration memory $C_{\mathrm{mem}}(t)$,
     idealized direct effect $F(t)$, and dynamic homeostatic baseline $E_b(t)$, together with the
     observable effect $E(t) = E_b(t) + F(t) / (1 + C_{\mathrm{mem}}(t) / C_{\mathrm{half}})$
     (`Dynamics.lean`).
   - Exact variation-of-constants formulas, integral representation of $C_{\mathrm{mem}}(t)$ for
     $C_{\mathrm{mem}}(0) = 0$ (correcting the prefactor $k_5$ vs. $k_5^{-1}$; see
     `## Formalization Notes`), and the four tolerance-mechanism regimes (both mechanisms,
     long-term only, acute only, and no tolerance).
2. **Analytical Limits, Steady-State Calibration & Qualitative Regimes (Sections 2.1–2.2 & 3)**:
   - Single-bolus pulse response and fast-$k_2$ limit (`Regimes.lean`).
   - Constant-dose equilibria $E_{\mathrm{drug}}$, $E_{\mathrm{drug+tol}}$, and $E_{\mathrm{withdrawal}}$,
     long-term tolerance calibration formula $k_4 = k_6 (E_{\mathrm{drug}} - E_{\mathrm{drug+tol}}) / (E_{\mathrm{drug}} - E_0)$,
     and the structural dichotomy between acute-only tolerance (second-dose peak attenuation without
     withdrawal below $E_0$) and long-term tolerance (rebound/withdrawal below $E_0$ upon cessation).
   - Table 1 nicotine and caffeine parameter specializations and three 4-week caffeine regimens
     (daily 100 mg, two-week 200 mg followed by two-week hiatus, and weekday 140 mg with weekend
     washout; `Regimes.lean` and `CaffeineRegimes.lean`), including the Day 2 peak overshoot and
     monotone peak attenuation from Day 2 onward under Table 1 caffeine parameters (see `## Formalization Notes`).
3. **Discretization & Optimal Weekly Dosing Schedules (Section 4 & Table 2)**:
   - Convergence of fixed-step forward Euler approximations to exact ODE solutions and exact
     linearity of third-week 3:00 pm alertness $e = e_{\mathrm{init}} + R d$ in the weekly schedule
     $d \in \mathbb{R}^7$ (`Optimization.lean`).
   - Continuity, concavity, compactness, and existence of global maximizers of the weighted
     square-root alertness objective $f(d) = \sum_{i=1}^7 w_i \sqrt{\max(e_i(d), 0)}$ over the
     daily-cap and weekly-cap constraint sets (`Optimization.lean`).
   - Complete characterization of all four optimization conditions in Section 4 and Table 2:
     - **Condition 1** (no tolerance, daily cap $\le 2$): unique global maximizer $d = (2,2,2,2,2,2,2)$ (`Optimization.lean`).
     - **Condition 2** (with tolerance, daily cap $\le 2$): strict suboptimality of the uniform
       2-cup daily schedule $d = (2,2,2,2,2,2,2)$ (`CaffeineOptimization.lean`).
     - **Condition 3** (no tolerance, weekly cap $\le 10$): full 10-cup budget saturation and strict
       improvement over the equal Monday/Thursday split $(5,0,0,5,0,0,0)$ by allocating $1/1000$
       cup to Sunday (`WeeklyOptimization.lean`).
     - **Condition 4** (with tolerance, weekly cap $\le 10$): existence and uniqueness of the
       Monday/Thursday-only global maximizer $d^\star = (a^\star, 0, 0, 10 - a^\star, 0, 0, 0)$ with
       $0 < a^\star < 5$, allocating zero caffeine to off-days and strictly more caffeine to
       Thursday than Monday (`WeeklyOptimization.lean`).

## Module Map

| Module | Contents & Key Declarations |
|:--- |:--- |
| [`Papers/arxiv-2403.10709.lean`](Papers/arxiv_2403_10709/) | Root umbrella importing all six submodules below |
| [`Dynamics.lean`](Papers/arxiv_2403_10709/Dynamics.lean) | `SubstanceParams`, `SubstanceState`, `effect`, `vectorField`, `IsTrajectory`, `evolve`, `concMem_eq_mul_integral_of_init_zero`, `caffeineParams_printed_concMem_integral_ne`, `nicotineParams`, `caffeineParams`, `caffeineNoToleranceParams` |
| [`Regimes.lean`](Papers/arxiv_2403_10709/Regimes.lean) | `rectPulse`, `bolusConc`, `bolusEffect`, `effectDrug`, `effectDrugAndTol`, `effectWithdrawal`, `caffeineParams_calibration`, `effect_ge_baseline₀_of_acuteOnly`, `acute_second_dose_attenuation`, `eventually_effect_lt_baseline₀_after_cessation`, `dailyRegimen`, `onThenOffRegimen`, `weekdayRegimen` |
| [`CaffeineRegimes.lean`](Papers/arxiv_2403_10709/CaffeineRegimes.lean) | `dailyRegimen_day2_peak_gt_day1_peak`, `dailyRegimen_effect_strictAnti_from_day2`, `dailyRegimen_peak_strictAnti_from_day2`, `onThenOffRegimen_eventually_withdrawal`, `onThenOffRegimen_washout`, `weekdayRegimen_monday_baseline_gt_daily`, `weekdayRegimen_monday_peak_gt_daily` |
| [`Optimization.lean`](Papers/arxiv_2403_10709/Optimization.lean) | `eulerTrajectory`, `tendsto_eulerTrajectory_of_lipschitzOn`, `week3Alertness`, `responseMatrix`, `week3Alertness_eq_sum`, `concaveOn_scheduleObjective`, `exists_isMaxOn_dailyConstraintSet`, `exists_isMaxOn_weeklyConstraintSet`, `unique_isMaxOn_dailyConstraintSet_caffeineNoToleranceParams` |
| [`CaffeineOptimization.lean`](Papers/arxiv_2403_10709/CaffeineOptimization.lean) | `responseMatrix_caffeineParams_entry_bounds`, `responseMatrix_caffeineParams_cross_asymmetry`, `exists_scheduleObjective_gt_caffeineNoToleranceParams`, `exists_scheduleObjective_gt_caffeineParams`, `strict_suboptimal_const_two_caffeineParams` |
| [`WeeklyOptimization.lean`](Papers/arxiv_2403_10709/WeeklyOptimization.lean) | `sum_eq_of_isMaxOn_weeklyConstraintSet_caffeineNoToleranceParams`, `exists_sunday_pos_gt_of_monThu_caffeineNoToleranceParams`, `monThuSchedule`, `exists_unique_isMaxOn_weeklyConstraintSet_caffeineParams`, `unique_isMaxOn_monThuSchedule_caffeineParams` |
