# Passive Stability and Adaptive Control of Teleoperated System using Wave Variables and Predictor Techniques (`arXiv:2408.07878`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, passivity theorems, wave-scattering equivalences, predictor formulations, delay-stability analysis, and impedance-calibration derivations from:

> Sridhar B Mudhangulla, Naveen K Rajarajan, and Olugbenga Moses Anubi,
> *Passive Stability and Adaptive Control of Teleoperated System using Wave Variables and Predictor Techniques*,
> `arXiv:2408.07878v1` (2024).

## Formalization Notes

Notes recorded while formalizing the compiled TeX source `main.tex` (`arXiv:2408.07878v1`). All core mathematical equations and passivity/predictor derivations in Sections 3–4 and the impedance calibration $b = 7.5$ in Section 5.2 are formalized faithfully without modification.

1. **Feedback interval sign typo in Section 5.2 (`main.tex`, line 321)**
   - **Compiled TeX statement**: *"For our experimental setup, with an input range $\mathbf{x_o}$ from [-1, 1], the corresponding feedback $\mathbf{y_o}$ ranges from [7.5, 7.5], and in the absence of system delay, when $\mathbf{x_0}(t) = 1$, then $\mathbf{y_0}(t) = \mathbf{y_r}(t)$ = 7.5."*
   - **Formalization note**: The interval `[7.5, 7.5]` omits the leading minus sign on the lower endpoint for the symmetric range `[-7.5, 7.5]` corresponding to `x_o ∈ [-1, 1]` under linear scaling `y_o = 7.5 * x_o`. In `Papers.arxiv_2408_07878.scalar_calibrated_output_mem_Icc`, we state the symmetric interval `b * x_o ∈ Set.Icc (-b) b` for `x_o ∈ Set.Icc (-1) 1` and `0 ≤ b`.

2. **Half-amplitude step equilibrium value in Section 5.2.1 Case 1 (`main.tex`, line 329)**
   - **Compiled TeX statement**: *"In the absence of any imposed delays within the system, indicating a 0-delay communication layer, a step input with an amplitude equal to half of the maximum allowable input is applied. Mathematically, the equilibrium point for this specified input is determined to be 3.5 m/s."*
   - **Formalization note**: With maximum allowable input $1$ and calibrated wave impedance $b = 7.5$ (from line 321), a half-amplitude step input $x_o = 0.5$ yields $b x_o = 7.5 \times 0.5 = 3.75$ under the zero-delay impedance-matched relation $y_o = y_r = b x_o$, whereas the reported empirical/model equilibrium in Case 1 is $3.5\text{ m/s}$ (corresponding to an effective gain of $7.0$ rather than $7.5$). Both the exact algebraic relation `7.5 * 0.5 = 3.75` and the inequality `(3.75 : ℝ) ≠ 3.5` are formalized in `Papers.arxiv_2408_07878.experimental_half_input_scaling_7_5`.

3. **Figure cross-reference in Section 4 (`main.tex`, line 231)**
   - **Compiled TeX statement**: *"Using the additional termination elements to the setup shown in Fig. 2, the modified setup will be the setup shown in Fig. 3, using which the wave transformations are then governed by Eq. (9)"*.
   - **Formalization note**: The cross-reference to Figure 3 points to the Smith Predictor schematic (Section 3.3), whereas the impedance-matched wave transformation diagram is Figure 4 (Section 4). The algebraic impedance-matched wave-transformation equations themselves (Eq. (9)) are unaffected and are formalized directly in `Papers.arxiv_2408_07878.Calibration` and `Papers.arxiv_2408_07878.WaveStability`.

## Source & Attribution

- **Title**: *Passive Stability and Adaptive Control of Teleoperated System using Wave Variables and Predictor Techniques*
- **Author(s)**: Sridhar B Mudhangulla, Naveen K Rajarajan, Olugbenga Moses Anubi
- **Copyright**: Copyright © 2024 Sridhar B Mudhangulla, Naveen K Rajarajan, Olugbenga Moses Anubi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07878 (`arXiv:2408.07878v1`); arXiv `math.OC` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, algebraic identities, calculus/variational theorems, passivity and delay-stability proofs, and calibration derivations in Sections 2–4 and Section 5.2 of `main.tex` (excluding commented-out and conditionally suppressed draft blocks). Empirical Simulink/ROS plots and hardware time-series measurements in Section 5 (Figures 7–13) are empirical validation data and are outside the scope of deductive formalization, except for the analytical impedance-calibration and equilibrium calculations in Section 5.2 and Section 5.2.1.

## Module Structure

All declarations reside inside `namespace Papers.arxiv_2408_07878`:

- [`Papers/arxiv_2408_07878.lean`](Papers/arxiv_2408_07878/) — top-level module importing all submodules.
- [`Papers/arxiv_2408_07878/Defs.lean`](Papers/arxiv_2408_07878/Defs.lean) — one-port and two-port passivity, losslessness, strict passivity (`IsPassiveOn`, `IsLosslessOn`, `IsStrictlyPassiveOn`, `IsTwoPortPassiveOn`, `IsTwoPortLosslessOn`), wave impedance parameters `waveAlpha b = 1 / √(2b)` and `waveBeta b = √(b/2)`, forward and inverse wave scattering linear equivalences `operatorWaveEquiv` and `remoteWaveEquiv`, two-port wave power `wavePower`, and non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)`.
- [`Papers/arxiv_2408_07878/Predictors.lean`](Papers/arxiv_2408_07878/Predictors.lean) — time-domain (`smithOutput`) and Laplace-domain (`smithTransfer`) Smith predictor cancellation and mismatch bounds, quintic Minimum Jerk Trajectory polynomial `mjtPoly` and trajectory `mjtCurve` with derivatives 1–5, exact jerk energy `720 * ‖x₂ - x₁‖² / (t₂ - t₁)⁵`, and full variational optimality and uniqueness (`mjtCurve_minimizes_jerk_sq`) via three-fold integration by parts.
- [`Papers/arxiv_2408_07878/WaveStability.lean`](Papers/arxiv_2408_07878/WaveStability.lean) — integral energy balance (`integral_power_eq_sub_add_integral_dissipation`), Lyapunov storage monotonicity (`antitoneOn_storage_of_nonpos_power`, `strictAntiOn_storage_of_nonpos_power`), parallel/negative-feedback/cascade passivity interconnections (`IsPassiveOn.parallel`, `IsPassiveOn.negativeFeedback`, `IsTwoPortPassiveOn.cascade`), general two-port power / wave-power equivalence (`twoPortPower_eq_wavePower`), wave passivity integral inequality (`integral_outputWave_le_integral_inputWave`), Section 4 delayed power-variable decomposition and non-passivity theorem (`twoPortPower_delayed_decomposition`, `not_isTwoPortPassiveOn_delayed_power`), lossless two-port passivity of delayed wave-variable transmission for arbitrary constant delay `τ ≥ 0` (`isTwoPortLosslessOn_delayed_wave`), impedance-matched termination identities, and Smith/MJ predictor wave equations (`smithPredictedOperatorWave`, `smithPredictedOperatorFeedback`, `mjPredictedRemoteCommand`).
- [`Papers/arxiv_2408_07878/Calibration.lean`](Papers/arxiv_2408_07878/Calibration.lean) — zero-delay impedance-matched wave reductions, equilibrium-tracking equivalence `y_o = y_r ↔ b • x_o = y_r`, uniqueness and norm/Rayleigh formulas for `b`, and experimental F1/10th calibration theorems (`experimental_impedance_calibration_7_5`, `experimental_f1_tenth_calibration_fin2`, `experimental_half_input_scaling_7_5`).

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2408_07878
lake exe axioms --module Papers.arxiv_2408_07878
```
