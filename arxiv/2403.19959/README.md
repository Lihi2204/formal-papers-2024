# Exact Solutions of Stochastic Burgers-KdV Equation with variable coefficients (`arXiv:2403.19959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of:

> Kolade Adjibi, Allan Martinez, Miguel Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, and Erwin Suazo,
> *Exact Solutions of Stochastic Burgers-KdV Equation with variable coefficients*,
> `arXiv:2403.19959v1` (`math-ph`, `math.MP`), 2024.

All results are proved inside `namespace Papers.arxiv_2403_19959` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record discrepancies between formulas printed in `main.tex` (`arXiv:2403.19959v1`) and the formalized statements verified in Lean 4 under standard Lean axioms. For each item below, the directory includes both a compiling counterexample demonstrating why the literal printed formula fails under the paper's standing assumptions and a verified sharp formulation.

### 1. Remark 1 and Example 1 (`main.tex` lines 490–504, 565–592, Eq. (3.21))

- **Compiled statement**: Remark 1 (lines 493–503) states that $\partial_t U = \delta \partial_{xxx} U + \mu \partial_{xx} U + \beta U \partial_x U$ has the exact solution
  $$U(t, x) = \frac{3\mu^2}{25\beta\delta}\mathrm{sech}^2\!\left(\frac{\mu}{10\delta}x - \frac{6\mu^3}{250\delta^2}t\right) - \frac{6\mu^2}{25\beta\delta}\tanh\!\left(\frac{\mu}{10\delta}x - \frac{6\mu^3}{250\delta^2}t\right) + \frac{6\mu^2}{25\beta\delta}.$$
  Example 1 ($\delta = \beta = \mu = \alpha = \sigma = 1$, lines 565–592, Eq. (3.21)) substitutes this expression with $\mu = 1$ (and without the Itô viscosity shift $\tilde{\mu} = \mu - \sigma^2/2 = 1/2$ noted on lines 561–562) into $u(t, z) = U(t, z + t + W_t)$.
- **Note**:
  1. The formula printed in Remark 1 (`(3.12)`), using $-\tanh(\cdots)$ and $-\frac{6\mu^3}{250\delta^2}t$ (`Papers.arxiv_2403_19959.kdvBurgersPaperWave`), satisfies the opposite-dispersion/opposite-advection PDE $\partial_t U = -\delta\partial_{xxx}U + \mu\partial_{xx}U - \beta U\partial_x U$ (`Papers.arxiv_2403_19959.kdvBurgersPaperWave_solves_negated`) rather than $\partial_t U = \delta\partial_{xxx}U + \mu\partial_{xx}U + \beta U\partial_x U$ (`(3.11)`). Changing both signs from $-$ to $+\tanh(\cdots)$ and $+\frac{6\mu^3}{250\delta^2}t$ yields `Papers.arxiv_2403_19959.kdvBurgersTravelingWave`, which solves $\partial_t U = \delta\partial_{xxx}U + \mu\partial_{xx}U + \beta U\partial_x U$.
  2. In Example 1 ($\delta = \beta = \mu = \alpha = \sigma = 1$), the effective viscosity in Lemma 3 part (1) is $\mu - \sigma^2/2 = 1/2$ rather than $1$, so evaluating Remark 1 at $\mu = 1$ fails both the direct PDE and the effective-viscosity PDE, even up to sign flip.
- **Counterexamples**:
  - Deterministic counterexamples (`Papers/arxiv_2403_19959/TravelingWaves.lean`): `not_solvesDetKdVBurgers_kdvBurgersPaperWave`, `not_solvesDetKdVBurgersOn_example1_paperWave`, `not_solvesDetKdVBurgersOn_example1_paperWave_negated`.
  - Stochastic counterexample on standard Wiener space `stdWienerInfinitePi` (`Papers/arxiv_2403_19959/ExactExamples.lean`): `not_solvesAdvectionKdVBurgersSPDEOn_example1PaperSolution`.
- **Verified formulation**: `kdvBurgersTravelingWave` solves $\partial_t U = \delta\partial_{xxx}U + \mu\partial_{xx}U + \beta U\partial_x U$ (`kdvBurgersTravelingWave_solvesDetKdVBurgers`), and using `example1RepairedWave := kdvBurgersTravelingWave 1 (1 / 2) 1` ($\tilde{\mu} = 1/2$), `example1RepairedSolution` solves Eq. (3.18) on $[0, 1]$ (`example1_repaired_solvesAdvectionKdVBurgersSPDEOn`).

### 2. Example 2, Equation `(3.28)` (`main.tex` lines 637–640)

- **Compiled statement**: Line 615 writes $u(t, z) = V(t, Z_t) + \dot{Z}_t$ with $\ddot{Z}_t = \sigma(t)\dot{W}_t$ (Eq. (3.26)) and notes on line 635 that $\dot{Z}_t = \int_0^t \sigma(r)\,dW_r$. Equation (3.28) (lines 637–640) then evaluates $V$ at $z + \int_0^t \sigma(s)\,dW_s$ (which equals $z + \dot{Z}_t$ rather than $Z_t = z + \int_0^t \dot{Z}_s\,ds$).
- **Note**: Substituting $z + \int_0^t \sigma(s)\,dW_s$ inside $V(t, \cdot)$ introduces an Itô diffusion term $\sigma(t)\,\partial_x V(t, z + \int_0^t \sigma(s)\,dW_s)$ in addition to $\sigma(t)\,dW_t$ from $\dot{Z}_t$, so the total diffusion coefficient is $(\partial_x V + 1)\sigma(t) \neq \sigma(t)$ whenever $\partial_x V \neq 0$ (which holds everywhere for the traveling wave). Additionally, Eq. (3.28) carries Remark 1's negated signs in $V$.
- **Counterexample (`Papers/arxiv_2403_19959/Example2.lean`)**: `not_solvesAdditiveKdVBurgersSPDEOn_example2_paperEq328` shows that at $\sigma = 1$ on `stdWienerInfinitePi`, neither $V_{\mathrm{paper}}(t, z + W_t) + W_t$ nor $V_{\mathrm{repaired}}(t, z + W_t) + W_t$ satisfies Eqs. (3.22)–(3.23) on $[0, 1]$.
- **Verified formulation**: `example2_general_solution_on_Icc` establishes the solution $u(t, z) = V(t, Z_t) + \dot{Z}_t$ with $V = \text{kdvBurgersTravelingWave}\;1\;1\;1$ and integrated velocity displacement $Z_t = z + \int_0^t \dot{Z}_s\,ds$.

### 3. Example 2, Displacement Signs for $\sigma(t) = 1$ and $\sigma(t) = t^n$ (`main.tex` lines 644–677)

- **Compiled statement**: Line 645 writes $Z_t = z - \int_0^t W_s\,ds$ for $\sigma(t) = 1$, and lines 661–666, 676–677 write
  $$Z_t = z - \int_0^t (t - s) s^n\,dW_s = z - t\left(t^n W_t - \int_0^t n s^{n-1} W_s\,ds\right) + t^{n+1} W_t - \int_0^t (n + 1) s^n W_s\,ds$$
  for $\sigma(t) = t^n$, while keeping $+\dot{Z}_t$ in $u(t, z) = V(t, Z_t) + \dot{Z}_t$.
- **Note**: Integrating $\dot{Z}_t = \int_0^t \sigma(r)\,dW_r$ gives $Z_t = z + \int_0^t (t - s)\sigma(s)\,dW_s$, which for $\sigma(t) = 1$ is $z + \int_0^t W_s\,ds$, and for $\sigma(t) = t^n$ ($n \ge 1$) is
  $$z + t\int_0^t s^n\,dW_s - \int_0^t s^{n+1}\,dW_s = z - t\int_0^t n s^{n-1} W_s\,ds + \int_0^t (n + 1) s^n W_s\,ds$$
  (notice the boundary terms $t \cdot t^n W_t - t^{n+1} W_t$ cancel identically). Pairing the negated displacement $z - \int_0^t (t - s)\sigma(s)\,dW_s$ with $+\dot{Z}_t$ fails the drift cancellation $+N_t\partial_x V - N_t\partial_x V = 0$ in Eq. (3.10).
- **Counterexamples (`Papers/arxiv_2403_19959/Example2.lean`)**:
  - `not_solvesAdditiveKdVBurgersSPDEOn_example2_negatedPosition` proves on `stdWienerInfinitePi` at $\sigma = 1$ that pairing $z - \int_0^t W_s\,ds$ with $+W_t$ fails Eqs. (3.22)–(3.23) on $[0, 1]$ for both `kdvBurgersTravelingWave 1 1 1` and `kdvBurgersPaperWave 1 1 1`.
  - `not_solvesAdditiveKdVBurgersSPDEOn_example2_pow_negatedPosition` proves on `stdWienerInfinitePi` for all $n \ge 1$ (including $\sigma(t) = t$ and $\sigma(t) = t^2$) that pairing the printed negated-displacement formula from lines 661–678 with $+\dot{Z}_t$ fails Eqs. (3.22)–(3.23) on $[0, 1]$ for both `kdvBurgersTravelingWave 1 1 1` and `kdvBurgersPaperWave 1 1 1`.
- **Verified formulation**: `example2_const_sigma_solution_on_Icc` ($\sigma = 1$), `example2_pow_sigma_position_ae_eq`, and `example2_pow_sigma_solution_on_Icc` ($\sigma(t) = t^n$, $n \ge 1$).

### 4. Proposition 1, Gauge Integral Notation and Spatial Uniformity (`main.tex` lines 506–523, Eqs. (3.13) and (1.3))

- **Compiled statement**: Equation (3.13) (line 509) writes $X_t(x) = x + \frac{1}{2}\int_0^t \sigma^2(s)\,ds - \int_0^t \sigma(s) W_s$ and sets $v(t, x) = u(t, x) e^{X_t(x)}$ to reduce $du = f(u)\,dt + \sigma(t)u\,dW_t$ to $dv = f(v)\,dt$.
- **Note**:
  1. Eq. (3.13) omits the stochastic differential $d$ in the last integral, which must be the Itô integral $-\int_0^t \sigma(s)\,dW_s$ for Eq. (3.15) ($d e^{X_t} = e^{X_t}(\sigma^2(t)\,dt - \sigma(t)\,dW_t)$) to hold. Under a Lebesgue integral $-\int_0^t W_s\,ds$ ($\sigma = 1$), $e^{X_t}$ has bounded-variation paths and zero diffusion.
  2. When applying Proposition 1 to the linear KdV SPDE (1.3) (where $f$ is a spatial differential operator), the reference parameter $x = x_0$ inside $X_t(x_0)$ must be held fixed across the spatial coordinate $z$, since differentiating $v(t, z) e^z$ in $z$ produces extra terms proportional to $v$.
- **Counterexamples (`Papers/arxiv_2403_19959/MultiplicativeNoise.lean`)**:
  - `not_isItoProcess_lebesgue_stochastic_dE` proves that reading Eq. (3.13) literally as $x + \frac{1}{2}t - \int_0^t W_s\,ds$ fails Eq. (3.15) on `stdWienerInfinitePi`.
  - `deriv_mul_exp_multiplicativeGaugeExponent` and `not_solvesDetLinearKdVOn_xDependent_gauge_dispWave` demonstrate that transforming the linear KdV dispersive wave `linearKdVDispWave 1 0 1 0 1` by the $z$-dependent factor $e^z$ fails `SolvesDetLinearKdVOn 0 1`.
- **Verified formulation**: `multiplicativeGaugeExponent` (using $-\int_0^t \sigma(s)\,dW_s$), `multiplicativeNoise_reduction_pointwiseLinear` (pointwise at any fixed $x$), and `multiplicativeLinearKdV_iff_detLinearKdV` / `solvesMultiplicativeLinearKdVSPDE[On]_of_solvesDetLinearKdV[On]` (using a spatially uniform gauge $X_t(x_0)$).

### 5. Initial-Condition Time Index on $[t_0, T]$ (`main.tex` lines 135–143, 324–330, 340–349)

- **Compiled statement**: Lines 135–143 state Eqs. (1.1)–(1.3) for $t \in [t_0, T]$ with initial data written as $u(0, z) = \phi(z)$, and Lemma 3 (lines 324–349) writes $U(0, x) = \phi(x)$ and $V(0, x) = \phi(x)$ while prescribing SDE initial states $X_{t_0} = z$ and $Z_{t_0} = z$ for $t \in [t_0, T]$.
- **Note**: For $t_0 > 0$, solving an SPDE on $[t_0, T]$ with $X_{t_0} = z$ or $Z_{t_0} = z$ yields initial value $u(t_0, z) = U(t_0, z)$ (respectively $u(t_0, z) = V(t_0, z)$ since $R(t_0) = 1$ and $\dot{Z}_{t_0} = 0$) at the interval's left endpoint $t_0$, which generally differs from $U(0, z)$ or $V(0, z)$ (while coinciding with $t = 0$ when $t_0 = 0$).
- **Counterexamples**:
  - Advection noise (`Papers/arxiv_2403_19959/AdvectionNoise.lean`): `advectionKdVBurgers_initial_time_shift_discrepancy` (`t₀ = 1`, `T = 2`, `expBurgersWave`).
  - Additive noise (`Papers/arxiv_2403_19959/AdditiveNoise.lean`): `expBurgersWave_initial_time_shift_ne` and `additiveKdVBurgers_initial_time_shift_discrepancy`.
- **Verified formulation**: `advectionKdVBurgers_solution_on_Icc[_continuous]`, `additiveKdVBurgers_solution_on_Icc[_continuous]`, and `solvesMultiplicativeLinearKdVSPDEOn_of_solvesDetLinearKdVOn` prescribe initial data $\phi$ at $t = t_0$ ($U(t_0, \cdot) = \phi$, $V(t_0, \cdot) = \phi$, $u(t_0, \cdot, \omega) = \phi$), together with global $t_0 = 0$ versions where $u(0, \cdot, \omega) = \phi$.

### 6. Section 2 Coefficient Measurability and Raw-Filtration Convention (`main.tex` lines 182–183, 203–307)

- **Compiled statement**: Section 2 assumes deterministic coefficients (e.g., $C(t), E(t), B(t), K(t)$) are Lebesgue measurable functions bounded on $[t_0, T]$, and applies Lemmas 1–2 on $[t_0, t]$ without assuming continuity except where pathwise derivatives are taken.
- **Formalization convention**: Because `TauCeti.BrownianIntegrable` requires predictability with respect to the raw filtration $\mathcal{F}$ (without assuming filtration completion) and `deterministicItoIntegral` defines $\int_{t_0}^t = \int_0^t - \int_0^{t_0}$, `Papers/arxiv_2403_19959/DeterministicIto.lean` and `Papers/arxiv_2403_19959/GaussianSDE.lean` formulate Lemmas 1–2 for Borel-measurable (`Measurable`) coefficients locally bounded on $(0, T]$ for every $T \in \mathbb{R}_{\ge 0}$, retaining `Continuous B` / `ContDiff ℝ 1 B` only where pathwise continuity or differentiability of `langevinVelocity` and `langevinPositionPath` is asserted.

### 7. Section 3 Localized Deterministic PDE Regularity (`main.tex` lines 312–352, 506–523)

- **Compiled statement**: Lemma 3 and Proposition 1 consider classical deterministic solutions $U, V, v$ on $[t_0, T] \times \mathbb{R}$ ($t \in [t_0, T]$, $x \in \mathbb{R}$).
- **Formalization convention**: `SolvesDetKdVBurgersOn` and `SolvesDetLinearKdVOn` in `Papers/arxiv_2403_19959/TravelingWaves.lean` require joint $C^2$ regularity only on an open time-slab neighborhood $s \times \mathbb{R}$ containing $[t_0, T] \times \mathbb{R}$ together with spatial $C^3$ regularity at each $t \in [t_0, T]$, rather than global regularity on $\mathbb{R} \times \mathbb{R}$. Inside `AdvectionNoise.lean`, `AdditiveNoise.lean`, and `MultiplicativeNoise.lean`, local solutions are extended via a smooth $C^2$ temporal cutoff (`exists_contDiff_extension`) before invoking the space-time Itô formula.

## Source & Attribution

- **Title**: *Exact Solutions of Stochastic Burgers-KdV Equation with variable coefficients*
- **Author(s)**: Kolade Adjibi, Allan Martinez, Miguel Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo
- **Copyright**: Copyright © 2024 Kolade Adjibi, Allan Martinez, Miguel Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19959 (`arXiv:2403.19959v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Source Coverage (`main.tex` up to `\end{document}`)**:
  - **Section 2 (Preliminaries)**: Stochastic integration, bivariate space-time $C^2$ Itô formula (2.2), **Lemma 1** on linear additive-noise Gaussian SDEs, and **Lemma 2** on second-order Langevin SDEs (pathwise derivative `Ż_t`, SDE, Gaussianity, mean, variance, covariance with `W_t`, and conditional distributions given `W_t = w` for `0 < t`).
  - **Section 3 (Stochastic Burgers-KdV Equation)**:
    - **Lemma 3 part (1)** (advection noise (1.1) → (3.1) + (3.2)).
    - **Lemma 3 part (2)** (additive noise (1.2) → (3.3) + (3.4), including intermediate Itô equations (3.6), (3.7), (3.10), extended directly to continuous nonvanishing $\beta$ via `isItoProcess_langevinVelocity_div_continuous`).
    - **Remark 1**: Exact traveling-wave verification (`kdvBurgersTravelingWave_solvesDetKdVBurgers`) together with analysis and counterexample for the opposite-sign convention in the printed formula.
    - **Proposition 1** (Eqs. (3.13)–(3.15)) and linear KdV SPDE (1.3) (bidirectional gauge equivalence and localized `[t₀, T]` / global exact solutions).
    - **Wiener integration by parts** (line 546, `itoIntegral_deterministic_ibp`).
    - **Examples 1–3**: Exact solutions for advection-noise KdV–Burgers (Example 1), additive-noise KdV–Burgers for general continuous $\sigma$, $\sigma(t) = 1$, and $\sigma(t) = t^n$ ($n \ge 1$) (Example 2), and variable-coefficient stochastic Burgers (Example 3).
- **Non-theorem visualization figures & commented material**: Figures `EX1_1.pdf`, `EX1_2.pdf`, `EX2_1.pdf`–`EX2_4.pdf`, `EX4_1.pdf`, and `EX4_2.pdf` display numerical sample-path realizations of Examples 1–3 rather than mathematical definitions or proofs; commented-out LaTeX blocks (`% ...`, lines 690–740 and 799–1016) are excluded from the compiled preprint. Discrepancies in the compiled text are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Overview

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| [DeterministicIto.lean](Papers/arxiv_2403_19959/DeterministicIto.lean) | Deterministic-integrand Itô integrals, moments, covariance, joint Gaussianity, conditional normal laws | `deterministicItoIntegral`, `variance_deterministicItoIntegral`, `isGaussianProcess_deterministicItoIntegral`, `condDistrib_gaussianReal_of_jointGaussian` |
| [GaussianSDE.lean](Papers/arxiv_2403_19959/GaussianSDE.lean) | Section 2 Lemma 1 and Lemma 2 | `linearAdditiveSDE`, `linearAdditiveSDE_{isGaussianProcess,mean,variance,covariance_brownian,condDistrib}`, `langevinPosition`, `langevinPositionPath`, `langevinVelocity`, `ae_hasDerivAt_langevinPositionPath`, `langevinVelocity_ae_eq_sde`, `langevinPosition_*`, `langevinVelocity_*` |
| [ItoChainRule.lean](Papers/arxiv_2403_19959/ItoChainRule.lean) | Itô product rule, separable sums, $C^1$ deterministic processes, Wiener integration by parts (line 546) | `isItoProcess_mul`, `isItoProcess_det_mul`, `isItoProcess_separable_sum`, `itoIntegral_deterministic_ibp` |
| [SpaceTimeIto.lean](Papers/arxiv_2403_19959/SpaceTimeIto.lean) | Space-time $C^2$ Itô formula ((2.2), (3.5)) via Bernstein approximation & spatial localization | `isItoProcess_comp_spaceTime` |
| [TravelingWaves.lean](Papers/arxiv_2403_19959/TravelingWaves.lean) | Classical deterministic PDE predicates, `sech²/tanh` traveling waves, Remark 1 sign repair, exponential Burgers & dispersive KdV profiles | `SolvesDetKdVBurgers[On]`, `SolvesDetLinearKdV[On]`, `kdvBurgersTravelingWave`, `kdvBurgersPaperWave`, `kdvBurgersTravelingWave_solvesDetKdVBurgers`, `expBurgersWave_solvesDetKdVBurgers`, `linearKdVDispWave_solvesDetLinearKdV` |
| [Defs.lean](Papers/arxiv_2403_19959/Defs.lean) | SPDE integral predicates ((1.1), (1.2), (1.3)), clamping extensions, interval localization | `kdvBurgersSpatialOp`, `linearKdVSpatialOp`, `restrictIcc`, `SolvesAdvectionKdVBurgersSPDE[On]`, `SolvesAdditiveKdVBurgersSPDE[On]`, `SolvesMultiplicativeLinearKdVSPDE[On]` |
| [AdvectionNoise.lean](Papers/arxiv_2403_19959/AdvectionNoise.lean) | Section 3 Lemma 3(1) ((1.1)) | `itoProcess_comp_detKdVBurgers_advection`, `advectionKdVBurgers_of_detKdVBurgers_itoProcess`, `advectionKdVBurgers_solution_zero`, `advectionKdVBurgers_solution_on_Icc`, `advectionKdVBurgers_solution_on_Icc_continuous`, `advectionKdVBurgers_initial_time_shift_discrepancy` |
| [AdditiveNoise.lean](Papers/arxiv_2403_19959/AdditiveNoise.lean) | Section 3 Lemma 3(2) ((1.2), (3.6), (3.7), (3.10)) | `dampingFactor`, `scaledBurgersCoeff`, `isItoProcess_langevinVelocity_zero`, `itoProcess_comp_detKdVBurgers_position`, `isItoProcess_langevinVelocity_div`, `isItoProcess_langevinVelocity_div_continuous`, `additiveKdVBurgers_L_isItoProcess`, `additiveKdVBurgers_of_detKdVBurgers_itoProcess`, `additiveKdVBurgers_solution_on_Icc[_continuous]`, `additiveKdVBurgers_initial_time_shift_discrepancy` |
| [MultiplicativeNoise.lean](Papers/arxiv_2403_19959/MultiplicativeNoise.lean) | Section 3 Proposition 1 ((3.13)–(3.15)) & linear KdV SPDE (1.3) | `multiplicativeGaugeExponent`, `isItoProcess_exp_[neg_]multiplicativeGaugeExponent`, `multiplicativeNoise_reduction_pointwiseLinear`, `multiplicativeLinearKdV_iff_detLinearKdV`, `solvesMultiplicativeLinearKdVSPDE[On]_of_solvesDetLinearKdV[On]`, `not_isItoProcess_lebesgue_stochastic_dE`, `not_solvesDetLinearKdVOn_xDependent_gauge_dispWave` |
| [ItoUniqueness.lean](Papers/arxiv_2403_19959/ItoUniqueness.lean) | Shared Itô drift/diffusion uniqueness and regularity utilities on `[0, 1]` | `deterministicItoIntegral_{const,one}_indist`, `isItoProcess_intervalIntegral_of_pred`, `ae_{drift,diff}_eq_of_ito_vs_decomp`, `not_ae_eq_zero_of_isPreBrownianReal` |
| [Example2.lean](Papers/arxiv_2403_19959/Example2.lean) | Section 3 Example 2 exact solutions ($\sigma$ continuous, $\sigma = 1$, $\sigma = t^n$) & stochastic counterexamples | `example2_{general,const_sigma,pow_sigma}_solution_on_Icc`, `example2_pow_sigma_position_ae_eq`, `not_solvesAdditiveKdVBurgersSPDEOn_example2_{paperEq328,negatedPosition,pow_negatedPosition}` |
| [ExactExamples.lean](Papers/arxiv_2403_19959/ExactExamples.lean) | Section 3 Examples 1 & 3 exact solutions and Eq. (3.21) stochastic counterexample | `example1_general_solution_on_Icc`, `example1_repaired_solvesAdvectionKdVBurgersSPDEOn`, `not_solvesAdvectionKdVBurgersSPDEOn_example1PaperSolution`, `example3_position_ae_eq`, `example3Solution_solvesAdditiveKdVBurgersSPDEOn` |
| [WienerNonVacuity.lean](Papers/arxiv_2403_19959/WienerNonVacuity.lean) | Conditional-variance non-negativity guards and joint non-vacuity witnesses on nontrivial Wiener spaces | `deterministicIto_condVar_nonneg`, `linearAdditiveSDE_condVar_nonneg`, `langevinPosition_condVar_nonneg`, `langevinVelocity_condVar_nonneg`, `nonvacuity_*_wiener`, `nonvacuous_*_witness` |

## Building and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2403_19959
lake exe axioms --root Papers
```
