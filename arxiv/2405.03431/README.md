# Phase Transition Between Shock Formation and Stability in Cosmological Fluids (`arXiv:2405.03431v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equations, theorem, energy estimates,
asymptotic scaling laws, and characteristic shock-formation proofs from
`arXiv:2405.03431v1`.

## Source & Attribution

- **Title**: Phase transition between shock formation and stability in cosmological fluids
- **Authors**: David Fajman, Maciej Maliborski, Maximilian Ofner, Todd Oliynyk, and Zoe Wyatt
- **Copyright**: Copyright © 2024 David Fajman, Maciej Maliborski, Maximilian Ofner, Todd Oliynyk, and Zoe Wyatt (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: <https://arxiv.org/abs/2405.03431> (formalized version: `arXiv:2405.03431v1`, submitted 2024-05-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical summary: <https://creativecommons.org/licenses/by/4.0/>; full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without representations or warranties of any kind, as described in Section 5 of the CC BY 4.0 legal code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2405_03431.lean` and `Papers/arxiv_2405_03431/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint `arXiv:2405.03431v1`, translating the mathematical definitions, theorems, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every analytical definition, PDE reduction, bootstrap energy inequality, symmetric hyperbolic
well-posedness and continuation step, global nonlinear stability theorem,
diagnostic norm identity, asymptotic scaling relation, and characteristic shock-formation proof
across Sections I–V of `arXiv:2405.03431v1` is formalized inside `namespace Papers.arxiv_2405_03431`
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section I (Introduction — Fluid stabilization & Conditions for instability)**:
  Barotropic equation of state $p = K\rho$, sound speed $c_S = \sqrt{K}$,
  power-law scale factor $a(t) = t^\alpha$, parameter space
  $(\alpha, K) \in (0, 1) \times [0, 1/3]$, critical sound-speed curve
  $K_{\mathrm{crit}}(\alpha) = 1 - \frac{2}{3\alpha}$, inverse critical
  expansion exponent $\alpha_*(K) = \frac{2}{3(1 - K)}$, uncoupled Burgers stabilization threshold
  $K_{\mathrm{Burgers}}(\alpha) = \frac{2}{3} - \frac{1}{3\alpha}$, and all six phase-transition
  observations.
- **Section II (Equations)**:
  Lorentz 4-velocity normalization $-(u^0)^2 + t^{2\alpha}(u^1)^2 = -1$ on
  $-dt^2 + t^{2\alpha}\delta_{ij}dx^idx^j$, expansion-normalized
  variables $v = t^\alpha u^1 / u^0$ and $L = \log(t^{3\alpha(1 + K)}\rho)$, full forward and
  inverse equivalence between covariant FLRW Euler solutions and the normalized
  first-order PDE system, quiet fluid equilibrium solutions, and the exact
  Leibniz differentiation-under-the-integral proof of the mean-velocity evolution equation.
- **Section III (Decay of perturbations in the stable regime — Theorem 1 `\label{thm-main}`)**:
  Complete self-contained proof of Theorem 1 for $0 < K < 1/3$ and
  $(1 - K)\alpha > 2/3$, without any external PDE axioms or megatheorems:
  - Symmetrization $(w, z) = (\operatorname{artanh} v, \frac{\sqrt{K}}{1 + K}(L - \overline{L}))$,
    exact cancellation of $(1 - Kv^2)$ denominators, $L^2$ and $H^2$ energy estimates, explicit
    4th/5th-order chain rules, tame $H^5$ composition and commutator estimates, and superlinear
    $H^5$ energy inequality.
  - Real trigonometric Fourier basis and periodic Sobolev spaces $H^m(\mathbb{S}^1)$ on
    $[0, 2\pi]$, Sobolev embeddings, Galerkin projection error bounds, Picard–Lindelöf ODE
    existence for Galerkin approximants, uniform $H^5$ bounds, Cauchy convergence, $C^3$ local
    existence, uniqueness, and gluing on `[a, b]`.
  - Choice of bootstrap exponent $\delta$, rescaled mean-velocity cubic
    absorption, 1D periodic Poincaré inequality, coercive first- and second-order corrected
    energies $E_c[v, L]$ and $E_c^{(2)}[v, L]$, bootstrap closure on `[T₀, T]`, global continuity
    continuation on `[1, ∞)` (`thm_main_parameterized`, `thm_main`, `thm_main_printed`,
    `thm_main_exact_covariant`), and unconditional sinusoidal non-vacuity witness
    (`thm_main_nonvacuous_witness`).
- **Section IV (Numerics on small data shock formation)**:
  Pseudospectral collocation grid points $x_j = 2\pi j / N$, logarithmic time $\tau = \ln t$,
  weighted $k$-th order Sobolev energies $\|(v, L)\|_k$, diagnostic ratio
  $\|(v, L)\|_3 / \|(v, L)\|_0$, exact evaluation on $(v_0, L_0) = (\varepsilon \sin x, 0)$, and
  asymptotic breaking-time scaling laws.
- **Section V (Bounds on the shock formation time)**:
  Decoupled dust equation, conservation of $t^{2\alpha}u$ along characteristics,
  exact $\alpha = 1/2$ trajectories and envelopes $\gamma_i^+(t)$, $\gamma_1^-(t)$, exact breaking
  time $T_+$, Intermediate Value Theorem proof of characteristic
  intersection $x^1(t_*) = x^2(t_*)$, small-amplitude rescaling limit, subcritical dust shock
  formation ($0 < \alpha < 1/2$), and radiation ($K = 1/3$) Riemann invariants and Riccati
  finite-time blow-up for all $\alpha \in (0, 1]$.

## Formalization Notes

1. **Reaction-term time factor in `\eqref{eq:evol}` (`fluid_instabilities.tex:274–275`)**:
   In Section II of `arXiv:2405.03431v1`, reducing the covariant FLRW relativistic Euler equations
   `\eqref{Euler}` in the normalized variables $v = t^\alpha u^1 / u^0$ and
   $L = \log(t^{3\alpha(1 + K)}\rho)$ yields the reaction factor $\frac{t^{-1}}{1 - Kv^2}$ (since
   $\partial_t(t^\alpha u^1) = \alpha t^{\alpha - 1} u^1 + t^\alpha \partial_t u^1$ introduces
   $t^{-1}$ rather than $t^{-\alpha}$). Equations `\eqref{eq:evol}` print $t^{-\alpha}$ in the
   final cubic/quadratic reaction terms (`printedEulerVelRhs`, `printedEulerLogRhoRhs`), whereas
   the exact covariant reduction (`exactEulerVelRhs`, `exactEulerLogRhoRhs`) carries $t^{-1}$. Both
   versions satisfy $|w(t)| \le t^{-\alpha}$ on $[1, \infty)$ for $0 < \alpha \le 1$, so Theorem 1
   holds for both systems (`thm_main` and `thm_main_printed`, proved jointly via
   `thm_main_parameterized` in `Papers.arxiv_2405_03431.GlobalStability`). Furthermore,
   `Papers.arxiv_2405_03431.RelativisticEuler` formalizes the full forward and inverse equivalence
   between `IsExactEulerSolution` ($w(t) = t^{-1}$) and `IsCovariantBarotropicEulerFLRW`
   (`exactEuler_of_isCovariantBarotropicEulerFLRW` and
   `isCovariantBarotropicEulerFLRW_of_isExactEulerSolution`), together with counterexamples
   demonstrating that spatially homogeneous tilted dust fails the printed $w(t) = t^{-\alpha}$
   velocity equation at $t > 1$ (`tiltedDust_isExactEulerSolution_and_not_printed`).

2. **Polynomial homogeneity remark in `\eqref{meanvalue}` (`fluid_instabilities.tex:280–285`)**:
   In Section II of `arXiv:2405.03431v1`, integrating the velocity equation `\eqref{eq:evol}` over
   $\mathbb{S}^1$ yields the spatial-mean evolution `\eqref{meanvalue}` with polynomial factor
   $h(\partial_x L, v) = -\frac{K(K - 2)}{1 + K}\partial_x L - \frac{K}{1 + K} v^2 \partial_x L +
   \alpha(1 - K)(1 - 3K) v$ (`meanVelPoly`). While `fluid_instabilities.tex:285` describes $h$ as
   a homogeneous polynomial, $h$ mixes degree-$1$ and degree-$3$ terms and is therefore not
   homogeneous of any degree $d \in \mathbb{N}$ for $0 < \alpha < 1$, $0 < K < 1/3$
   (`not_homogeneous_meanVelPoly` in `Papers.arxiv_2405_03431.RelativisticEuler`). However,
   $h(0, 0) = 0$ and the full integrand factor $\frac{v^2}{1 - Kv^2} h(\partial_x L, v)$ satisfies
   the cubic remainder bound $\le 2(|v|^3 + |v|^2 |\partial_x L|)$ for $|v| \le 1/2$
   (`abs_mul_meanVelPolyWith_le`), which is all that Section III's bootstrap closure requires.

3. **Sign of the logarithmic amplitude term in `\eqref{eq:scaling1}` (`fluid_instabilities.tex:410–428`)**:
   In Section IV, `fluid_instabilities.tex:412` prints the subcritical
   breaking-time scaling fit as $\log t_* \approx -A \log \varepsilon + B$ with a fitted negative
   slope $-A$ shown in Figure 3a (`fig3a.pdf`).
   In `fluid_instabilities.tex:425`, the unnegated power-law formula $t_* \sim \varepsilon^A$
   with positive $A = \frac{K + 2/3}{\alpha_* - \alpha} > 0$ is written, which approaches $0$ as
   $\varepsilon \to 0^+$ rather than diverging to $+\infty$ (`tendsto_printedSubcriticalBreakingTimeScale_zero`,
   `not_exists_printedSubcritical_eq_exp_logFit`, and witness
   `printedSubcriticalBreakingTimeScale_nonvacuous_witness` in `Papers.arxiv_2405_03431.NumericsAndScaling`),
   whereas the intended negative exponent $-A$ gives
   `subcriticalBreakingTimeScale K α B ε = exp B * ε ^ (-breakingTimeSlopeFit (K + 2/3) (criticalExpansionRate K) α)`,
   which diverges to $+\infty$ as $\varepsilon \to 0^+$ (`tendsto_subcriticalBreakingTimeScale_atTop`).

4. **Numerical Runge–Kutta datasets in Figures 1–3 (`fig1.pdf`–`fig3b.pdf`)**:
   Figures 1–3 display discrete pseudospectral collocation and Runge–Kutta numerical time
   integrations generated by external numerical code not bundled in the arXiv source tarball. All
   analytical definitions underlying those plots—the critical curve $K_{\mathrm{crit}}(\alpha)$,
   collocation nodes $x_j = 2\pi j / N$, logarithmic time $\tau = \ln t$, Sobolev diagnostic
   energies $\|(v, L)\|_k$, diagnostic ratio $\|(v, L)\|_3 / \|(v, L)\|_0$,
   sinusoidal initial data evaluations, and asymptotic breaking-time scaling formulas
   `\eqref{eq:scaling1}` and `\eqref{eq:scaling2}`—are formalized with complete proofs in
   `Papers.arxiv_2405_03431.NumericsAndScaling`.

## Section-to-Module Mapping

| Source Section (`fluid_instabilities.tex`) | Lean Modules | Key Declarations |
| :--- | :--- | :--- |
| Section I: Introduction | `FluidSystem` | `barotropicPressure`, `barotropicSoundSpeed`, `powerLawScaleFactor`, `IsDeceleratedFluidParam`, `criticalSoundSpeedSq`, `criticalExpansionRate`, `burgersThresholdSq`, `IsInStableFluidRegion`, `IsInUnstableFluidRegion`, `IsInCouplingInstabilityRegion`, `phase_transition_at_criticalSoundSpeedSq`, `exists_unstable_fluid_for_every_decelerated_epoch`, `dust_vs_positive_soundSpeed_intermediate_epoch` |
| Section II: Equations | `FluidSystem`, `RelativisticEuler` | `IsLorentzNormalizedVel`, `expansionNormVel`, `expansionNormLogRho`, `eulerVelRhsWith`, `eulerLogRhoRhsWith`, `IsExactEulerSolution`, `IsPrintedEulerSolution`, `IsCovariantBarotropicEulerFLRW`, `exactEuler_of_isCovariantBarotropicEulerFLRW`, `isCovariantBarotropicEulerFLRW_of_isExactEulerSolution`, `hasDerivWithinAt_periodicMean2Pi_of_parameterizedEulerOn`, `hasDerivAt_periodicMean2Pi_of_printedEuler` |
| Section III: Decay of perturbations | `EnergyEstimates`, `EulerEnergyDecay`, `EulerBootstrap`, `EulerBootstrapOrder2`, `EulerEnergyClosure`, `PeriodicFourier`, `SymmetrizedEuler`, `SymmetrizedH2Bounds`, `SymmetrizedEstimates`, `SymmetrizedTameH5`, `GalerkinODE`, `GalerkinJetContinuity`, `GalerkinExistence`, `SymmetrizedBridge`, `GlobalStability`, `CovariantStability` | `perturbationH2Norm`, `IsBootstrapExponent`, `SatisfiesBootstrapBoundsOn`, `poincare_periodic_2pi`, `correctedFluidEnergy`, `correctedFluidEnergy2`, `bootstrap_closure_on_Icc`, `IsPeriodicSobolev`, `symmVelRhsWith`, `symmDensRhsWith`, `symm_tame_h5_energy_inner_bound`, `symm_local_existence_on_Icc`, `symm_continue_on_Icc_of_h2_bound`, `thm_main_parameterized`, `thm_main`, `thm_main_printed`, `thm_main_exact_covariant`, `thm_main_nonvacuous_witness` |
| Section IV: Numerics on small data shock formation | `NumericsAndScaling` | `collocationGridPoint`, `logarithmicTime`, `weightedSobolevEnergy`, `diagnosticSobolevRatio`, `sinusoidalInitVel`, `sinusoidalInitLogRho`, `perturbationH2Norm_sinusoidalInit`, `diagnosticSobolevRatio_sinusoidalInit`, `logBreakingTimeScalingFit`, `breakingTimeSlopeFit`, `subcriticalBreakingTimeScale`, `tendsto_printedSubcriticalBreakingTimeScale_zero`, `not_exists_printedSubcritical_eq_exp_logFit`, `criticalLineBreakingTimeScale`, `tendsto_criticalLineBreakingTimeScale_atTop`, `boundary_behavior_summary` |
| Section V: Bounds on the shock formation time | `DustShockBounds`, `RadiationShockBounds` | `dustCharSpeed`, `IsDustVelocitySolution`, `dustCharacteristic_conserved_velocity`, `dustExactCharHalf`, `dustBreakingTimeHalf`, `exists_dust_characteristic_intersection_half`, `tendsto_dustBreakingTimeCorrection_smallAmplitude`, `exists_dust_characteristic_intersection_subcritical`, `radRiemannR`, `radRiemannS`, `radRiccatiRhs`, `radBlowUpTimeSubcrit`, `radBlowUpTimeLinear`, `radRiccati_blowUp_subcritical`, `radRiccati_blowUp_linear`, `no_global_radRiccati_solution` |
