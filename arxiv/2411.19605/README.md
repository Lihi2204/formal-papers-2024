# Hamiltonian Control of Synchronized Dynamics in 1D Swarmalator Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, Hamiltonian embedding, Vittot perturbative
control derivation, order-parameter reformulations, and parameter-regime / control-law identities
from Sar, Anwar, Moriamé, Ghosh, and Carletti, *"A strategy to control synchronized dynamics in
swarmalator systems"* (`arXiv:2411.19605v1`, `CarlettiEtAl.tex`).

## Formalization Notes

The notes below record verified mathematical discrepancies found while formalizing Sar, Anwar,
Moriamé, Ghosh, and Carletti, *"A strategy to control synchronized dynamics in swarmalator
systems"*, `arXiv:2411.19605v1` (compiled main source: `CarlettiEtAl.tex`).

### 1. Factor of $1/2$ in Eq. `\eqref{phase_control_term}` (`CarlettiEtAl.tex:162-181`) and Eq. `\eqref{ctrl_term_op}` (`CarlettiEtAl.tex:193-195`)

- **Compiled statement**: Starting from $H(\boldsymbol{\theta}, \mathbf{I}) = H_0(\mathbf{I}) +
  V(\boldsymbol{\theta}, \mathbf{I})$ in Eqs. `\eqref{hamiltonian}`–`\eqref{hamiltonian-1}`
  (`CarlettiEtAl.tex:129-138`) and Vittot's first-order control term $f_1 = \frac{1}{2}\{-\Gamma V,
  V\}$ from Eq. (10) (`CarlettiEtAl.tex:154-160`), Section 4 (`CarlettiEtAl.tex:162-181`) states
  that adding $f_1$ yields Eq. `\eqref{eq:ctrlswarm}` with phase control term $\theta_i^C$ in
  Eq. `\eqref{phase_control_term}` carrying overall prefactor $-\frac{K^2}{4N^2}$ (equivalently
  $-\frac{K^2}{16}$ in Eq. `\eqref{ctrl_term_op}`, `CarlettiEtAl.tex:193-195`).
- **Note**: For every $N$ and every configuration on the positive action orthant with
  pairwise non-resonant frequencies ($\omega_i \neq \omega_j$ for $i \neq j$), the exact
  homological inverse $\Gamma V$ satisfying $\{H_0, \Gamma V\} = V$ produces $f_1 =
  \frac{1}{2}\{-\Gamma V, V\}$ whose phase flow along the Kuramoto invariant torus
  $\mathcal{T}^K = \{I_i = 1/2\}$ satisfies
  $$\frac{\partial (H_0 + V + f_1)}{\partial I_i}\Big|_{\mathcal{T}^K} =
    \omega_i + \frac{K}{N}\sum_{j=1}^N \sin(\theta_j - \theta_i)\cos(x_j - x_i) +
    2\,\theta_i^C,$$
  so the exact first-order control correction carries prefactor $-\frac{K^2}{2N^2}$ (or
  $-\frac{K^2}{8}$ in the order-parameter representation of Eq. `\eqref{ctrl_term_op}`), twice the
  printed expression. (Equations `\eqref{phase_control_term}` and `\eqref{ctrl_term_op}` are
  algebraically identical to one another.)
- **Lean verification**:
  - `Papers.arxiv_2411_19605.vittotOperator_pseudoinversePotential`
    ([HamiltonianControl.lean](Papers/arxiv_2411_19605/HamiltonianControl.lean)) proves $\{H_0, \Gamma V\} = V$.
  - `Papers.arxiv_2411_19605.kuramotoTorus_controlled_angle_dynamics`
    ([HamiltonianControl.lean](Papers/arxiv_2411_19605/HamiltonianControl.lean)) and
    `Papers.arxiv_2411_19605.kuramotoTorus_controlled_angle_dynamics_orderParam`
    ([ControlOrderParameters.lean](Papers/arxiv_2411_19605/ControlOrderParameters.lean)) establish the exact factor
    $2\,\theta_i^C$.
  - `Papers.arxiv_2411_19605.phaseControlTerm_factor_two_counterexample`
    ([HamiltonianControl.lean](Papers/arxiv_2411_19605/HamiltonianControl.lean)) exhibits the explicit $N = 2$
    non-resonant witness $\omega = (1, 2)$, $x = (0, 0)$, $\theta = (0, 0)$, $I = (1/2, 1/2)$,
    $K = 1$, where the Hamiltonian vector field yields $(X_{H_{\mathrm{ctrl}}})_{1,0} = 3/4$
    while Eq. `\eqref{eq:ctrlswarm}` yields $7/8$.

### 2. Missing prefactor and sign in the truncated control formula (`CarlettiEtAl.tex:269`)

- **Compiled statement**: In Section 5.4 (`CarlettiEtAl.tex:269`), after recalling Eq.
  `\eqref{ctrl_term_op}`:
  $$\theta_i^C = -\frac{K^2}{16}\Big[ S_+\tilde{S}^i_+\cos(\psi_+ - \psi^i_+) + \cdots -
    \mathcal{P}_i \Big],$$
  the text defines the truncated control term by neglecting $\mathcal{P}_i$, writing the literal
  identity $\theta_i^{\mathrm{tr}} = \theta_i^C - \mathcal{P}_i$.
- **Note**: Because $\mathcal{P}_i$ enters Eq. `\eqref{ctrl_term_op}` inside the bracket
  multiplied by $-\frac{K^2}{16}$ (with a minus sign), neglecting $\mathcal{P}_i$ inside Eq.
  `\eqref{ctrl_term_op}` gives
  $$\theta_i^{\mathrm{tr}} = -\frac{K^2}{16}\Big[ S_+\tilde{S}^i_+\cos(\psi_+ - \psi^i_+) +
    \cdots \Big] = \theta_i^C - \frac{K^2}{16}\mathcal{P}_i,$$
  not $\theta_i^C - \mathcal{P}_i$ (unless $\mathcal{P}_i = 0$ or $K^2 = 16$).
- **Lean verification**:
  - `Papers.arxiv_2411_19605.truncatedControlTerm_eq_sub`
    ([ControlledDynamics.lean](Papers/arxiv_2411_19605/ControlledDynamics.lean)) proves the exact identity
    `truncatedControlTerm = phaseControlTerm - (K ^ 2 / 16) * controlFeedbackTerm`.
  - `Papers.arxiv_2411_19605.truncatedControlTermLiteral_ne_counterexample`
    ([ControlledDynamics.lean](Papers/arxiv_2411_19605/ControlledDynamics.lean)) exhibits the explicit $N = 2$
    non-resonant witness $\omega = (1, 2)$, $x = (0, 0)$, $\theta = (0, \pi/2)$, $K = 0$, where
    the $\mathcal{P}_0$-omitted truncation equals $0$ whereas literal $\theta_0^C - \mathcal{P}_0$
    equals $1$.

## Source & Attribution

- **Title**: *A strategy to control synchronized dynamics in swarmalator systems*
- **Author(s)**: Gourab Kumar Sar, Md Sayeed Anwar, Martin Moriamé, Dibakar Ghosh, Timoteo
  Carletti
- **Copyright**: Copyright © 2024 Gourab Kumar Sar, Md Sayeed Anwar, Martin Moriamé, Dibakar Ghosh,
  Timoteo Carletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19605 (`arXiv:2411.19605v1`); arXiv nlin.AO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Verification

All formalized definitions, derivations, algebraic/trigonometric equivalences, and counterexamples
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero extra axioms. Numerical time-integration experiments and figure plots in
Section 5 (`CarlettiEtAl.tex:204-305`) are empirical simulations outside the scope of deductive
theorem proving; the underlying tunable, minimally invasive, and truncated control laws and all
analytic coupling-regime criteria from Sections 2–5 are formalized in full.

Two mathematical discrepancies in the compiled preprint (`arXiv:2411.19605v1`) are documented in
`## Formalization Notes` together with compiling Lean counterexamples and exact derivations.

## Module Map

- [Papers/arxiv_2411_19605.lean](Papers/arxiv_2411_19605/): root umbrella module exporting all
  five formalization leaves.
- [SwarmalatorModel.lean](Papers/arxiv_2411_19605/SwarmalatorModel.lean): 1D periodic swarmalator equations (`\eqref{sw_position_xeq}`–`\eqref{sw_phase_eq}`), global rainbow order parameters (`\eqref{op}`), order-parameter velocity rewrites (`\eqref{sw_position_xeq2}`–`\eqref{sw_phase_eq2}`), and collective-state order-parameter examples (Section 2).
- [HamiltonianFormulation.lean](Papers/arxiv_2411_19605/HamiltonianFormulation.lean): canonical phase-action symplectic space, Hamiltonian $H = H_0 + V$ (`\eqref{hamiltonian}`–`\eqref{hamiltonian-1}`), Hamilton's equations on the positive action orthant, energy conservation along Hamiltonian flows, invariance of uniform-action tori $\{I_i = c > 0\}$, and recovery of 1D swarmalator phase dynamics on the Kuramoto torus $\mathcal{T}^K = \{I_i = 1/2\}$ (Section 3).
- [HamiltonianControl.lean](Papers/arxiv_2411_19605/HamiltonianControl.lean): Vittot adjoint Poisson operator $\{H_0\}$, pairwise non-resonant homological pseudoinverse $\Gamma V$ with $\{H_0, \Gamma V\} = V$, first-order control Hamiltonian $f_1 = \frac{1}{2}\{-\Gamma V, V\}$, invariance of uniform-action tori under $H_{\mathrm{ctrl}} = H_0 + V + f_1$, exact controlled phase flow on $\mathcal{T}^K$, printed $\theta_i^C$ (`\eqref{phase_control_term}`), and $N = 2$ factor-of-2 counterexample (Section 4).
- [ControlOrderParameters.lean](Papers/arxiv_2411_19605/ControlOrderParameters.lean): local frequency-weighted order parameters $\tilde{W}^k_\pm = \tilde{S}^k_\pm e^{\mathrm{i}\tilde{\psi}^k_\pm}$, polar decompositions, feedback term $\mathcal{P}_i$ (`\eqref{pk}`), exact equivalence between `\eqref{phase_control_term}` and `\eqref{ctrl_term_op}`, and order-parameter form of the exact Hamiltonian flow on $\mathcal{T}^K$ (Section 4).
- [ControlledDynamics.lean](Papers/arxiv_2411_19605/ControlledDynamics.lean): tunable control gain $\gamma\theta_i^C$ (and reduction to uncontrolled dynamics at $\gamma = 0$ and $K = 0$), coupling-regime thresholds (`SyncStabilityCondition`, `AsyncRegimeCondition`, `PhaseWaveThreshold`) checked at $(9, 5)$ and $(9, -6)$, minimally invasive $M$-of-$N$ restricted control with consistency at $M = N$, truncated control $\theta_i^{\mathrm{tr}}$ comparison with $K = 0$ counterexample, and a concrete $N = 3$ joint non-vacuity witness (Section 5).
- `## Formalization Notes`: verified mathematical discrepancies and counterexamples.
