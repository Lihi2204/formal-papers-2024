# Optimal Control of Collective Electrotaxis in Epithelial Monolayers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, linear stability analysis, and Pontryagin optimal
control derivations of `arXiv:2402.08700v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of `main.tex` (`arXiv:2402.08700v1`), six
localized algebraic sign or parameter-substitution discrepancies (grouped into three sections below)
were identified in intermediate closed-form expressions. In each case, the paper's qualitative
conclusions and stated differential equations remain intact; concrete counterexamples evaluated on
the calibrated MDCK monolayer parameter set `defaultParams` ($\gamma = 1.765$, $\alpha = 149.92$,
$\tau_e = 0.260$, $\tau_a = 2.038$) are proved in `Papers/arxiv_2402_08700/ErrataCounterexamples.lean`,
and the repaired ODE-consistent expressions are proved in `AdaptationDynamics.lean`,
`DistanceOptimalControl.lean`, and `VelocityAndBangBangControl.lean`.

1. **Sign of entry $(1, 3)$ in $A^{-1}$ (`main.tex`, Section 3.2, lines 135--147)**:
   For the state matrix
   $$A = \begin{pmatrix} -\gamma & \alpha & 0 \\ 0 & -\tau_e^{-1} & -\tau_e^{-1} \\
   0 & 0 & -\tau_a^{-1} \end{pmatrix},$$
   the $(1, 3)$ entry of $A^{-1}$ is $+\frac{\alpha \tau_a}{\gamma}$ rather than
   $-\frac{\alpha \tau_a}{\gamma}$ as printed on line 136 (and solving $A x^\star + b(s) = 0$ gives
   $x^\star = -A^{-1} b(s) = (0, 0, s)^T$).
   - *Counterexample*: `publishedMatrixInv_not_right_inv_defaultParams` in
     `ErrataCounterexamples.lean`.
   - *Repair*: `systemMatrixInv`, `systemMatrix_mul_inv`, `systemMatrix_inv_mul`, and
     `steadyState_iff` in `AdaptationDynamics.lean`.

2. **Sign and prefactor in the distance-problem closed-form costates (`main.tex`, Section 3.4, lines 245, 260--265, 268--277)**:
   - Substituting $\lambda_v(0) = -(e^{-\gamma T} - 1)/\gamma$ (line 243) into the general solution
     on line 241 yields $\lambda_v(t) = (1 - e^{\gamma(t - T)})/\gamma$ rather than the
     sign-flipped $(e^{\gamma(t - T)} - 1)/\gamma$ on line 245.
   - Combining $\frac{\alpha}{\tau_e^{-1} \gamma} + \frac{\alpha}{\gamma(\gamma - \tau_e^{-1})}$ on
     line 260 gives $\frac{\alpha}{\tau_e^{-1}(\gamma - \tau_e^{-1})}$ without the extra numerator
     factor $\gamma$ printed on lines 260 and 264; with that extra $\gamma$, the printed expression
     on line 264 does not vanish at $t = T$.
   - Solving $\dot{\lambda}_I = \tau_e^{-1} \lambda_{s_{\mathrm{eff}}} + \tau_a^{-1} \lambda_I$
     (`chapter3_eq:adjointI`, line 227) with $\lambda_I(T) = 0$ uses the integrating factor
     $e^{-\tau_a^{-1} t}$, giving
     $$\lambda_I(t) = e^{\tau_a^{-1} t} \left(\tau_e^{-1} \int_0^t \lambda_{s_{\mathrm{eff}}}(\xi)
       e^{-\tau_a^{-1} \xi}\,\mathrm{d}\xi - \tau_e^{-1} \int_0^T \lambda_{s_{\mathrm{eff}}}(\xi)
       e^{-\tau_a^{-1} \xi}\,\mathrm{d}\xi\right),$$
     whereas lines 268--273 omit $\tau_e^{-1}$ and flip the exponent signs on $e^{\pm \tau_a^{-1} t}$.
   - *Counterexamples*: `publishedDistLamV_fails_ode_defaultParams`,
     `publishedDistLamSeff_fails_terminal_defaultParams`, and
     `publishedDistLamI_fails_terminal_defaultParams` in `ErrataCounterexamples.lean`.
   - *Repair*: `distLamV`, `distLamSeff`, `distLamI`, and `distAdjoint_solves` in
     `DistanceOptimalControl.lean`.

3. **Exponent rate and forcing term in the terminal-velocity costates (`main.tex`, Section 3.5, lines 292--302)**:
   - Solving $\dot{\lambda}_v = \gamma + \gamma \lambda_v$ (line 292) with $\lambda_v(T) = 0$ yields
     $\lambda_v(t) = e^{\gamma(t - T)} - 1$, with decay rate $\gamma$ rather than $\alpha$ as
     printed on lines 297 and 301.
   - Because the integrand in line 288 is $-\gamma v + \alpha s_{\mathrm{eff}}$, the Hamiltonian is
     $(1 + \lambda_v)(-\gamma v + \alpha s_{\mathrm{eff}}) + \cdots$, so
     $\dot{\lambda}_{s_{\mathrm{eff}}} = -\partial H / \partial s_{\mathrm{eff}} =
     -\alpha(1 + \lambda_v) + \tau_e^{-1} \lambda_{s_{\mathrm{eff}}} =
     -\alpha e^{\gamma(t - T)} + \tau_e^{-1} \lambda_{s_{\mathrm{eff}}}$, whose solution with
     $\lambda_{s_{\mathrm{eff}}}(T) = 0$ is
     $\lambda_{s_{\mathrm{eff}}}(t) = \frac{\alpha}{\gamma - \tau_e^{-1}}(e^{\tau_e^{-1}(t - T)} -
     e^{\gamma(t - T)})$ (matching the structural form on line 301 once the exponent and
     denominator $\alpha$ are replaced by $\gamma$).
   - *Counterexamples*: `publishedTermLamV_fails_ode_defaultParams` and
     `publishedTermLamSeff_fails_printed_ode_defaultParams` in `ErrataCounterexamples.lean`.
   - *Repair*: `termLamV`, `termLamSeff`, `termLamI`, and `termAdjoint_solves` in
     `VelocityAndBangBangControl.lean`.

## Source & Attribution

- **Title**: *Optimal control of collective electrotaxis in epithelial monolayers*
- **Author(s)**: Simon F. Martina-Perez, Isaac B. Breinyn, Daniel J. Cohen, Ruth E. Baker
- **Copyright**: Copyright © 2024 Simon F. Martina-Perez, Isaac B. Breinyn, Daniel J. Cohen, Ruth E. Baker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08700 (`arXiv:2402.08700v1`); arXiv q-bio.QM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, ordinary differential equation models, linear stability identities,
and analytical Pontryagin optimal control derivations in the compiled source (`main.tex`,
`arXiv:2402.08700v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external axioms or unproven hypotheses. Empirical experimental descriptions
(MDCK monolayer culture protocols, particle image velocimetry, PINTS Markov chain Monte Carlo
sampling, and `SciPy` `bvp4c` numerical collocation plots) are non-theorem experimental and
computational components; the calibrated parameter point ($\gamma = 1.765\,\mathrm{h}^{-1}$,
$\alpha = 149.92\,\mu\mathrm{m}/\mathrm{h}^2$, $\tau_e = 0.260\,\mathrm{h}$,
$\tau_a = 2.038\,\mathrm{h}$) is represented explicitly as `defaultParams` and verified to satisfy
all analytical hypotheses. Minor algebraic typos in printed closed-form expressions are documented
with concrete counterexamples and exact ODE-consistent repairs in `## Formalization Notes` and
`ErrataCounterexamples.lean`.

## Module Map

- `Papers/arxiv_2402_08700.lean`: Umbrella module re-exporting all formalization components.
- `Papers/arxiv_2402_08700/Defs.lean`: Parameter carrier `ModelParams` and calibrated point
  `defaultParams`, adaptation-excitation and force-balance ODE predicates, $3 \times 3$ linear
  state-space matrix `systemMatrix`, step-response functions `stepEffectiveSignal` and
  `stepInhibitor`, and critical peak timescale `peakTime` ($\tau_{\max}$).
- `Papers/arxiv_2402_08700/AdaptationDynamics.lean`: Exact solution of the Heaviside step response,
  non-negativity ($s_{\mathrm{eff}}(t) \ge 0$ for $\tau_e < \tau_a$ and $t \ge 0$), asymptotic
  adaptation ($s_{\mathrm{eff}}(t) \to 0$, $I(t) \to 1$), stationarity and global maximality at
  $t = \tau_{\max}$, equivalence of scalar and $3 \times 3$ linear systems, characteristic
  polynomial $(X + \gamma)(X + \tau_e^{-1})(X + \tau_a^{-1})$, exact inverse `systemMatrixInv`,
  uniqueness of the steady state $(0, 0, s)^T$, and post-stimulation exponential velocity decay
  $v(t) = v(t_{\mathrm{end}}) e^{-\gamma(t - t_{\mathrm{end}})}$.
- `Papers/arxiv_2402_08700/DistanceOptimalControl.lean`: Isoperimetric total-displacement problem
  ($\max \int_0^T v\,\mathrm{d}t$ subject to $\int_0^T s^2\,\mathrm{d}t = s_{\mathrm{budget}}$),
  Pontryagin Hamiltonian, partial derivatives, strict global concavity maximization of $S^\star$,
  closed-form costates `distLamV`, `distLamSeff`, `distLamI`, and exact charge-budget normalization
  `distMuStar`.
- `Papers/arxiv_2402_08700/VelocityAndBangBangControl.lean`: Terminal-velocity optimal control and
  closed-form costates (`termLamV`, `termLamSeff`, `termLamI`), constant-velocity squared
  acceleration functional and physically clipped control `clippedStim` ($\min(s^\star, s_{\max})$),
  smooth double-logistic bump `smoothBump` ($\Phi(t) \in (0, 1)$, symmetric window reflection) and
  windowed tracking costates, and box-constrained bang-bang Hamiltonian maximization on
  $[0, s_{\max}]$.
- `Papers/arxiv_2402_08700/ErrataCounterexamples.lean`: Machine-checked counterexamples evaluated
  on `defaultParams` for the printed formula discrepancies recorded in `## Formalization Notes`, paired with
  `defaultParams_full_model_verification`.
