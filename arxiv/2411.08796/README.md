# Optimal Stopping for Markov Processes with Positive Jumps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, verification theorems, Green-kernel identities,
and Lévy-driven Ornstein–Uhlenbeck formulas in Fabián Crocce and Ernesto Mordecki, *"Optimal
stopping for Markov processes with positive jumps"* (`arXiv:2411.08796v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source
`crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`).

### 1. Theorem 2.2(iv) (line 502): Inequality Domain `x ≥ x*` vs. `x ≤ x*`

- **Source location**: Section 2.1, Theorem 2.2, condition `(iv)` (line 502 of
  `crocce_mordecki_OSP_jumps.tex`, `arXiv:2411.08796v1`):
  > "(iv) $\int_{x^*}^{\infty} f(y) G_\alpha(x,dy)\geq g(x)$ for $x\geq x^*$."
- **Note**: In the stopping region $\{x \ge x^*\}$, conditions `(i)` and `(v)` together with
  Lemma 3.2 already force equality
  $g(x) = \tilde{g}(x) = \int_{x^*}^\infty f(y)\,G_\alpha(x, dy)$ for all $x \ge x^*$, leaving the
  majorant condition $V_\alpha(x) \ge g(x)$ unconstrained in the continuation region $\{x \le x^*\}$.
  Compare the informal overview at line 477 (`V_α(x) ≥ g(x) for all x ≤ x*`), Corollary 2.3 at
  line 543 (`If V_α(x) ≥ g(x) for all x ≤ x*`), and line 649 of the Section 3 proof
  (`By hypothesis we obtain that V_α dominates g in {x ≤ x*}`). Under the literal printed domain
  $x \ge x^*$, the theorem fails for every standard Markov process without negative jumps.
- **Formal counterexample**:
  `Papers.arxiv_2411_08796.IsStandardMarkovProcess.counterexample_literal_huntVerif_iv` in
  `Papers/arxiv_2411_08796/VerificationTheorem.lean` shows that for any standard Markov process
  $(\mathcal{F}, P, X)$ and any $\alpha > 0$, taking $g(x) = \min(\max(-x, 0), 1)$, $\tilde{g} = 0$,
  $f = 0$, and $x^* = 0$ satisfies every hypothesis of Theorem 2.2 with the literal printed `(iv)`
  (`∀ x ≥ xStar, ...`), yet at $x = -1$ the optimal stopping value is $V_\alpha(-1) = 1 \ne 0 =
  \int_{[x^*, \infty)} f(y)\,G_\alpha(-1, dy)$.
- **Amended formalization**:
  `Papers.arxiv_2411_08796.IsStandardMarkovProcess.optimalStopping_of_greenKernel_threshold` in
  `Papers/arxiv_2411_08796/VerificationTheorem.lean` states condition `(iv)` on the intended domain
  `∀ x ≤ xStar, g x ≤ ∫ y in Ici xStar, f y ∂(greenMeasure P X α x)` and proves optimality of
  $\tau^* = \inf\{t \ge 0 : X_t \ge x^*\}$ and the least $\alpha$-excessive majorant property of
  $V_\alpha$.

### 2. Section 4 (line 806): Omitted Initial-State Term `|x| e^{-γ t}` in First-Moment Bound

- **Source location**: Section 4, line 806 of `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`):
  > "With similar arguments we obtain $\mathbb{E}_x|X_t|\leq \frac{1}{\sqrt{\pi \gamma}} + \frac{\lambda t}{\beta}$."
- **Note**: From the explicit solution $X_t = x e^{-\gamma t} + \sigma \int_0^t e^{-\gamma(t-s)}\,dB_s + \int_0^t e^{-\gamma(t-s)}\,dJ_s$,
  taking expectations of absolute values retains the decaying initial-state contribution
  $|x| e^{-\gamma t}$ (as well as the volatility factor $|\sigma|$ when $\sigma \ne 1$). At $t = 0$,
  $\mathbb{E}_x(|X_0|) = |x|$, so the printed inequality fails whenever
  $|x| > \frac{1}{\sqrt{\pi\gamma}}$.
- **Formal counterexample**:
  `Papers.arxiv_2411_08796.not_forall_integral_abs_levyOUProcess_le_without_init` in
  `Papers/arxiv_2411_08796/LevyOUSDE/Noise.lean` proves that for every $\gamma > 0$, $\sigma \in \mathbb{R}$,
  $\lambda \ge 0$, and $\beta > 0$, choosing $x = (\pi\gamma)^{-1/2} + 1$ at $t = 0$ refutes
  $\forall x \in \mathbb{R}, \forall t \ge 0,\; \mathbb{E}_x(|X_t|) \le (\pi\gamma)^{-1/2} + \lambda t / \beta$.
- **Amended formalization**:
  `Papers.arxiv_2411_08796.integral_abs_levyOUProcess_le` in
  `Papers/arxiv_2411_08796/LevyOUSDE/Noise.lean` proves the sharp global bound
  $\mathbb{E}_x(|X_t|) \le |x| e^{-\gamma t} + \frac{|\sigma|}{\sqrt{\pi\gamma}} + \frac{\lambda t}{\beta}$
  for all $\gamma > 0$, $\lambda \ge 0$, $\beta > 0$, $\sigma, x \in \mathbb{R}$, and $t \ge 0$,
  which suffices for all subsequent Fubini interchangeability arguments.

### 3. Section 4 (lines 803, 831–843, 851–905): Unit-Volatility Specialization `σ = 1` and Display Notation

- **Source location**: Section 4, lines 803, 831–843 (the characteristic function generator
  equation), and 851–905 (the Green Fourier ODE and explicit quadrature formula) of
  `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`).
- **Formalization notes**:
  - Line 803 writes $\mathbb{E}_x(\int_0^t e^{\gamma s}\sigma\,dJ_s)$ in an intermediate display; the
    next line (line 804) evaluates the jump expectation without the spurious $\sigma$ factor as
    $(1 - e^{-\gamma t})\frac{\lambda}{\beta\gamma} + x e^{-\gamma t}$, which is formalized in
    `Papers.arxiv_2411_08796.integral_levyOUProcess` (`Papers/arxiv_2411_08796/LevyOUSDE/Noise.lean`).
  - Starting at line 831 (`Lu(x) = -\gamma x i z u(x) + \frac{-z^2}{2} u(x) + ...`) and continuing
    through the characteristic function generator equation, the Green Fourier ODE, $H(z)$, and
    the explicit Green Fourier integral formula, the diffusion
    coefficient is written with $\sigma = 1$ rather than the general $\sigma$ introduced at line 754.
    Both the general-$\sigma$ equations (`levyOUCharFun_sub_exp_eq_integral`,
    `levyOUGreenFourier_ode`, `levyOUGreenFourier_eq_explicit_integral`) and their $\sigma = 1$
    specializations (`levyOUCharFun_one_sub_exp_eq_integral`, `levyOUGreenFourier_one_ode`,
    `levyOUGreenFourier_one_eq_explicit_integral`) are formalized.

### 4. Sections 1–3 (lines 250–266, 436, 524–545, 702): Integrability Guards and Display Notation

- **Source location**: Sections 1–3, lines 250–266 ($\alpha$-excessive functions), line 436
  ($\mathcal{D} \subseteq \mathcal{D}_\alpha$), lines 524–545 (Corollary 2.3), and line 702
  (Lemma 3.4) of `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`).
- **Formalization notes**:
  - `IsAlphaExcessive` (`Papers/arxiv_2411_08796/VerificationTheorem/Basic.lean`) explicitly
    conjoins `∀ (t : ℝ≥0) (x : ℝ), Integrable (fun ω ↦ u (X t ω)) (P x)` alongside the Bochner
    expectation inequality $e^{-\alpha t} \mathbb{E}_x[u(X_t)] \le u(x)$ and right-limit
    $t \downarrow 0$ condition, preventing non-integrable functions from satisfying the inequality
    vacuously via Mathlib's `integral_undef = 0` convention.
  - `inKilledExtendedDomain_of_inExtendedDomain`
    (`Papers/arxiv_2411_08796/MarkovPreliminaries/Generator.lean`) and
    `optimalStopping_of_extendedDomain` (`Papers/arxiv_2411_08796/VerificationTheorem.lean`) include
    an explicit local space-time $L^1$ integrability hypothesis `hloc`
    ($\int_0^t \mathbb{E}_x[|f(X_s)| + |Af(X_s)|]\,ds < \infty$) to justify Fubini integration by
    parts on `[0, t] × Ω` (not required by the killed-domain form
    `optimalStopping_of_killedExtendedDomain`).
  - Line 702 in Lemma 3.4 prints $F_S(X_{h_B})$ for $F_B(X_{h_B})$;
    `setIntegral_greenMeasure_eq_integral_hittingAfter`
    (`Papers/arxiv_2411_08796/VerificationTheorem/GreenLemmas.lean`) uses $F_B$ consistently.

## Source & Attribution

- **Title**: *Optimal stopping for Markov processes with positive jumps*
- **Author(s)**: Fabián Crocce, Ernesto Mordecki
- **Copyright**: Copyright © 2024 Fabián Crocce, Ernesto Mordecki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08796 (`arXiv:2411.08796v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2411_08796/` are isolated inside `namespace Papers.arxiv_2411_08796`
and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero extra axioms:

- **Section 1** (discounted optimal stopping problem and α-excessive Riesz representation):
  discounted optimal stopping value function, admissible stopping-time optimization, and
  α-excessive functions.
- **Section 2** (Definition 2.1, resolvent and Green-kernel formulas, extended generator inversion,
  Dynkin's resolvent formula, Theorem 2.2, Corollary 2.3): standard Markov processes, Borel
  début measurability, strong Markov post-shift disintegration, α-Green measures and
  resolvents, α-killed processes and extended generator domains
  $\mathcal{D} \subseteq \mathcal{D}_\alpha$, Dynkin's resolvent formula, the general verification
  theorem for processes without negative jumps (with formal counterexample to the literal
  printed `x ≥ x*` condition in Theorem 2.2(iv) and proof of the intended `x ≤ x*` version), and
  the extended-generator verification corollary.
- **Section 3** (Lemmas 3.1–3.4): Green-kernel factorization below intermediate thresholds without
  negative jumps, tail Green-integral equality above the threshold, Green-kernel hitting
  harmonicity, and hitting-time identities for Green potentials.
- **Section 4** (Lévy-OU SDE and explicit solution, moment/Fourier ODE identities, and
  `Complex.erf` formulas for Examples 4.1 and 4.3): pathwise Lévy-driven Ornstein–Uhlenbeck SDE
  and unique càdlàg solution, concrete Wiener–Poisson driving Lévy process
  $L_t = \sigma B_t + J_t$ with positive exponential jumps, Poisson random measure compensator,
  discounted Itô–Dynkin expectation identity, first-moment and $L^1$ bounds (with counterexample
  when the initial-state term $|x| e^{-\gamma t}$ is omitted), infinite-horizon Green-operator
  inversion, transition and α-Green Lebesgue densities, first-order frequency ODE for
  $\widehat{G}_\alpha(x, z)$, homogeneous integrating factor $H(z)$, explicit quadrature
  representation, zero-frequency limit $1/\alpha$, and closed-form `Complex.erf` formulas for both
  worked Ornstein–Uhlenbeck examples ($\alpha = \gamma = \lambda = 1$ in Example 4.1 and
  $\alpha = \gamma = 1, \lambda = 0$ in Example 4.3). The source preprint's subsequent threshold
  determinations in Examples 4.1 and 4.3 ($x^* \approx 1.1442$ and $x^* \approx 0.5939$, Figures 1–2)
  are numerical discrete-Fourier-transform and root-finding computations (via an external R script)
  rather than symbolic theorems; accordingly, `levyOUProcess` is studied directly at the SDE,
  density, and Fourier-transform level without instantiating `IsStandardMarkovProcess`.

## Section-to-Module Mapping

| Source Section (`crocce_mordecki_OSP_jumps.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2411_08796.*`) |
|:--- |:--- |:--- |
| Sec. 2 (Definition 2.1, resolvent & Green-measure identity) | `MarkovPreliminaries/Basic.lean` | `IsLeftQuasiContinuous`, `IsStandardMarkovProcess`, `greenMeasure`, `resolvent`, `resolvent_eq_integral_greenMeasure` |
| Sec. 2 (Dynkin's resolvent formula, ΔX_t ≥ 0) | `MarkovPreliminaries/Dynkin.lean` | `lintegral_greenMeasure_eq_preTau_add_postTau`, `dynkin_formula_resolvent`, `HasNoNegativeJumps` |
| Sec. 2 (extended generator inversion, 𝒟 ⊆ 𝒟_α) | `MarkovPreliminaries/Generator.lean` | `killedProcess`, `InExtendedDomain`, `InKilledExtendedDomain`, `inKilledExtendedDomain_of_inExtendedDomain`, `eq_integral_neg_killedGenerator_greenMeasure` |
| Sec. 1–2 (optimal stopping problem, α-excessiveness) | `VerificationTheorem/Basic.lean` | `stoppedDiscountedReward`, `optimalStoppingValue`, `IsAlphaExcessive`, `isAlphaExcessive_greenPotential` |
| Sec. 3 (Lemmas 3.1–3.4) | `VerificationTheorem/GreenLemmas.lean` | `greenMeasure_apply_eq_mul_of_lt`, `eq_setIntegral_Ici_greenMeasure_of_lt`, `greenMeasure_apply_eq_lintegral_hittingAfter`, `setIntegral_greenMeasure_eq_integral_hittingAfter` |
| Sec. 2–3 (Theorem 2.2, Corollary 2.3) | `VerificationTheorem.lean` | `optimalStopping_of_greenKernel_threshold`, `counterexample_literal_huntVerif_iv`, `optimalStopping_of_killedExtendedDomain`, `optimalStopping_of_extendedDomain` |
| Sec. 4 (Lévy-OU SDE & explicit solution) | `LevyOUSDE/Pathwise.lean` | `ornsteinUhlenbeckDrivenPath`, `ornsteinUhlenbeckDrivenPath_eq_integral_pathLeftLim`, `eq_ornsteinUhlenbeckDrivenPath_of_integral_pathLeftLim`, `ornsteinUhlenbeckDrivenPath_add_time` |
| Sec. 4 (L_t = σ B_t + J_t, jump measure, moments) | `LevyOUSDE/Noise.lean` | `expJumpLevyMeasure`, `LevyOUNoiseSpace`, `levyOUNoiseMeasure`, `levyOUDriver`, `levyOUProcess`, `integral_levyOUProcess`, `integral_abs_levyOUProcess_le`, `not_forall_integral_abs_levyOUProcess_le_without_init` |
| Sec. 4 (Itô–Dynkin expectation & characteristic function equation) | `LevyOUSDE/CharFun.lean` | `integral_exp_neg_mul_levyOUProcess_sub_eq`, `integral_Ioi_integral_levyOUProcess_eq`, `levyOUCharFun`, `levyOUCharFun_eq`, `levyOUCharFun_sub_exp_eq_integral` |
| Sec. 4 (Green density & Fourier transform) | `GreenFourier/Density.lean` | `levyOUGreenFourier`, `levyOUTransitionDensity`, `levyOUGreenDensity`, `withDensity_levyOUGreenDensity_apply`, `levyOUGreenFourier_eq_integral_levyOUGreenDensity` |
| Sec. 4 (Green Fourier ODE, explicit quadrature, z → 0) | `GreenFourier/FourierODE.lean` | `levyOUGreenFourier_ode`, `levyOUGreenFourier_one_ode`, `levyOUHomogeneousFactor`, `levyOUGreenFourier_eq_explicit_integral`, `tendsto_explicit_levyOUGreenFourier_zero` |
| Sec. 4 (Examples 4.1 and 4.3 `Complex.erf` formulas) | `GreenFourier/Examples.lean` | `exampleJumpOUGreenFourierFormula`, `integral_exp_neg_mul_levyOUCharFun_one_eq_erf`, `exampleDiffusionOUGreenFourierFormula`, `integral_exp_neg_mul_levyOUCharFun_zero_jump_eq_erf` |
