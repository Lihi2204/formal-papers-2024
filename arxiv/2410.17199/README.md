# Constant-Input Control of Hopfield Recurrent Neural Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the control of recurrent neural networks using constant inputs*
- **Author(s)**: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching
- **Copyright**: Copyright © 2025 Cyprien Tamekue, Ruiqi Chen, ShiNung Ching (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17199 (`arXiv:2410.17199v2`); DOI: https://doi.org/10.1109/TAC.2025.3615934; arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical theory
from Cyprien Tamekue, Ruiqi Chen, and ShiNung Ching, *"On the control of recurrent neural networks
using constant inputs"* (`arXiv:2410.17199v2`, `tamekue2024control.tex`).

- **Axiom basis**: Every theorem, proposition, lemma, corollary, witness, and counterexample
  compiles **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
  custom axioms.
- **Mathematical scope**: All mathematical definitions, lemmas, propositions, theorems,
  corollaries, and formal remarks across Sections 1–4 and Appendices A–C are formalized inside
  `namespace Papers.arxiv_2410_17199`. Section 5 (`L892–949`) describes Python/PyTorch/fMRI
  numerical experiments (`Fig. 2–4`) and is outside the mathematical theorem scope.
- **Statement discrepancies**: Five statements across Sections 3.2.1–3.2.2 and 3.4.2 are
  disproved by compiling counterexamples on genuine `HopfieldNetwork` carriers and proved in
  repaired form; see [Formalization Notes](#formalization-notes) for details.

## Module Architecture

Root entry point: [`Papers/arxiv_2410_17199.lean`](Papers/arxiv_2410_17199/).

1. [`Defs.lean`](Papers/arxiv_2410_17199/Defs.lean): Defines `HopfieldNetwork d k` (positive diagonal decay `D`, connectivity
   `W`, input matrix `B` with `k ≤ d`, and `C²` componentwise activations `f_i` with `f_i(0) = 0`,
   `‖f_i'‖_∞ = 1`, bounded `f_i''`), autonomous/inverse flows `flow`/`invFlow`, controlled solution
   `stateSol`, two-piece `stepControl`/`stepStateSol`, general `PiecewiseControl`, reachable sets
   `cReachableSet`/`scReachableSet`, `IsStepControllable`/`IsCompletelyCControllable`,
   `SpectralNonResonance`, and `linearNetwork`.
2. [`FlowEstimates.lean`](Papers/arxiv_2410_17199/FlowEstimates.lean): Establishes `C²` drift regularity, Jacobian bounds
   `Λ` and `Λ₁` (Lemma 7.1), joint `C²` flow regularity, variational ODEs and
   `[Dφ_t]⁻¹ = Dψ_t`, logarithmic-norm exponential estimates (Lemmas 9.1 and 9.2),
   dissipative flow contraction (Lemma 7.3), and time-reparameterized bounds
   (Lemma 7.2, Part 1).
3. [`SecondDerivFlow.lean`](Papers/arxiv_2410_17199/SecondDerivFlow.lean): Proves joint `C¹` regularity of `Dφ_t`, symmetry
   of `D²φ_t`, second-order variational equations, a general Duhamel propagator formula for
   `ODE.l1LinearPropagator`, exponential bounds on `D²φ_t`, `D²ψ_t`, and `D²φ_{γ(t)}`
   (Lemma 7.2, Part 2), and drift-flow commutation (Lemma 9.4).
4. [`LinearControl.lean`](Papers/arxiv_2410_17199/LinearControl.lean): Formalizes linear variation-of-constants solutions
   (Corollary 2.3), the linear integral identity and constant-input equation in Section 3.1,
   spectral non-resonance equivalences, Moore–Penrose minimum-norm constant controls
   (Proposition 3.2, Corollary 3.3), dissipativity sufficiency (Remark 3.4), and the `2 × 2`
   skew-oscillator counterexample comparing constant and Gramian time-varying controls (Remark 3.1).
5. [`Representations.lean`](Papers/arxiv_2410_17199/Representations.lean): Proves the backward and forward chronological
   solution representations together with `C³` regularity converses (Theorems 2.2 and 2.4),
   specialization to the linear case, time-varying `L¹` controls (Remark 2.5), and step-control
   bridges via `stepPiecewiseControl`.
6. [`ForwardExpansion.lean`](Papers/arxiv_2410_17199/ForwardExpansion.lean): Defines `forwardKappa`, `forwardEta`,
   `forwardVarphi` (and step versions), proves `O(T³)`/`O(τ³)` remainder bounds
   (Proposition 3.6), implicit forward nominal-state synthesis for constant and step controls
   (Theorems 3.7 and 3.12), Moore–Penrose solvability (Corollary 3.11), and forward final-state
   synthesis (Section 3.3(ii)).
7. [`BackwardExpansion.lean`](Papers/arxiv_2410_17199/BackwardExpansion.lean): Defines `backwardXi`, `backwardChi`,
   `backwardZeta`, proves summability and `O(t³)` remainder bounds (Lemma 9.3, Proposition 3.14),
   implicit backward synthesis (Theorem 3.15) with a 1D `arctan` non-sufficiency witness,
   Moore–Penrose solvability (Corollary 3.18), and backward initial-state synthesis
   (Section 3.3(ii)).
8. [`ForwardAsymptotics.lean`](Papers/arxiv_2410_17199/ForwardAsymptotics.lean): Establishes uniform small-time bounds on
   `oneSubExpNegDivSelf`, `Dφ_T`, and `forwardSynthOp` (Remark 3.9), proves the repaired
   `+T U_T(x⁰)` synthesis expansion (Proposition 3.8), and proves repaired `O(T³)`/`O(τ³)`
   explicit endpoint error estimates under bounded control or `O(T)`/`O(τ)` target shifts
   (Theorems 3.10 and 3.13).
9. [`BackwardAsymptotics.lean`](Papers/arxiv_2410_17199/BackwardAsymptotics.lean): Proves `Dψ_T` linearization, `O(T⁻¹)`
   operator bounds, repaired `O(T³)`/`O(τ³)` explicit backward endpoint estimates under `O(T)`/`O(τ)`
   target shifts (Theorems 3.17 and 3.19), and 1D `tanh` asymmetry witnesses for Remark 3.20.
10. [`Reachability.lean`](Papers/arxiv_2410_17199/Reachability.lean): Characterizes linear and nonlinear reachability
    (Section 3.4): complete controllability iff `k = d` and surjective/invertible `B`, Haar-null
    `cReachableSet` and `scReachableSet` otherwise via Grönwall Lipschitz bounds, exact
    `scReachableSet` characterizations for `T = τ`, `T < τ`, and `0 < τ ≤ T`, small-time Banach
    contraction controllability and arbitrary-horizon two-piece step controllability when `k = d`
    and `B` is surjective, the `φ_T(x⁰) + ker M_T(x⁰)` characterization with QR orthonormal kernel
    basis (Proposition 3.21, Remark 3.22), and Section 4 contraction and unbounded `C²` drift
    (`UnboundedC2Drift`) with `Real.softplus` witnesses.
11. [`Errata.lean`](Papers/arxiv_2410_17199/Errata.lean): Constructs non-trivial `Real.tanh` `HopfieldNetwork` witnesses
    (`coupledTanhNetwork` with joint non-vacuity verification, `tanhScalarNetwork`) and formal
    disproofs for all five discrepancies in [Formalization Notes](#formalization-notes).

## Verification

Run scoped build, linter, module-system, and axiom checks from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_17199
lake exe axioms --module Papers.arxiv_2410_17199
```

## Formalization Notes

This section records statement discrepancies found in the compiled LaTeX source
`tamekue2024control.tex` (`arXiv:2410.17199v2`) during
formalization in Lean 4, together with compiling counterexamples on genuine `HopfieldNetwork`
carriers (`Papers/arxiv_2410_17199/Errata.lean`) and verified repaired theorems.

### 1. Exponent sign in small-time control synthesis (Proposition 3.8)

- **Source location**: Section 3.2.1, Proposition 3.8, second displayed expansion (lines 512–514).
- **Discrepancy**: The second displayed equation of Proposition 3.8 (line 513) states
  $$\mathrm{Id} - \mathcal{A}_T(x^0)\varphi_u(T) \underset{T\sim 0}{=} D\phi_T(x^0)^{-1} e^{-T U_T(x^0)} + \mathcal{O}(T^2).$$
  Because $\mathcal{A}_T(x^0) = D\psi_T(\phi_T(x^0)) [\mathrm{Id} - e^{-T U_T(x^0)}]^{-1} U_T(x^0)$
  and the leading term of $\varphi_u(T)$ is
  $(\mathrm{Id} - e^{-T U_T(x^0)}) U_T(x^0)^{-1} D\phi_T(x^0) - (e^{T U_T(x^0)} - \mathrm{Id}) U_T(x^0)^{-1}$,
  multiplying on the left gives
  $$[\mathrm{Id} - e^{-T U_T(x^0)}]^{-1} (e^{T U_T(x^0)} - \mathrm{Id}) = e^{+T U_T(x^0)},$$
  so the exponential carries $+T U_T(x^0)$ rather than $-T U_T(x^0)$.
- **Counterexample**: [`erratum1_prop513_disproof`](Papers/arxiv_2410_17199/Errata.lean#L601)
  evaluates `tanhScalarNetwork (1 / 2)` at $x^0 = 0$ and $u = 0$: $\varphi_0(T) = 0$ so the
  left-hand side equals $\mathrm{Id}$, while $D\phi_T(0)^{-1} e^{-T U_T(0)} = e^T \mathrm{Id}$,
  leaving norm difference $|1 - e^T| \ge T$ rather than $\mathcal{O}(T^2)$.
- **Repaired formalization**:
  [`HopfieldNetwork.isBigO_id_sub_forwardSynthOp_comp_forwardVarphi`](Papers/arxiv_2410_17199/ForwardAsymptotics.lean#L834)
  (and `isBigO_id_sub_forwardSynthOp_comp_forwardVarphi_ringInverse`, verified at $x^0 = 0, u = 0$
  in [`erratum1_prop513_repaired`](Papers/arxiv_2410_17199/Errata.lean#L633)).

### 2. Target-shift scaling in forward explicit endpoint estimates (Theorems 3.10 and 3.13)

- **Source location**: Section 3.2.1, Theorem 3.10 (first and third displayed equations, lines 533–535 and 541–543) and Theorem 3.13 (endpoint error estimate, lines 613–615).
- **Discrepancy**: The statements allow fixed initial and target states $(x^0, x^1) \in (\mathbb{R}^d)^2$
  independent of $T$ (resp. $\tau$) and conclude that $Bu(T) - B\tilde{u} = \mathcal{O}(T^2)$
  and $|\tilde{x}(T) - x^1| = \mathcal{O}(T^2)$ (resp. $|\tilde{x}_\tau(T) - x^1| = \mathcal{O}(\tau^2)$).
  When $x^1 \neq x^0$ is fixed as $T \to 0^+$, the synthesized control $B\tilde{u}$ scales as
  $T^{-1}$, causing the $\mathcal{O}(T^3)$ remainder $\varphi_{\tilde{u}}(T) B\tilde{u}$ (and
  $B\tilde{u}$ times the $\mathcal{O}(T^2)$ discrepancy in Proposition 3.8) to contribute an
  $\mathcal{O}(T)$ (resp. $\mathcal{O}(\tau)$) endpoint error and $\mathcal{O}(1)$ control error
  in nonlinear networks.
- **Counterexamples**: On `tanhScalarNetwork (1 / 2)` with fixed $x^0 = 0$ and $x^1 = (1)$:
  - [`erratum2_forwardExplicit_endpoint_disproof`](Papers/arxiv_2410_17199/Errata.lean#L732)
    shows $\tilde{x}(T) - x^1 = T \cdot \frac{\log(\cosh 1) - 1/2}{2} + \mathcal{O}(T^2)$ with
    $\frac{\log(\cosh 1) - 1/2}{2} < 0$, disproving the $\mathcal{O}(T^2)$ endpoint error in
    Theorem 3.10 (lines 541–543).
  - [`erratum2_forwardStepExplicit_endpoint_disproof`](Papers/arxiv_2410_17199/Errata.lean#L761)
    deduces the analogous $\Theta(\tau)$ failure for step controls ($T = 1$) in
    Theorem 3.13 (lines 613–615).
  - [`erratum2_forward_control_diff_disproof`](Papers/arxiv_2410_17199/Errata.lean#L831)
    constructs exact steering controls `u_exact T` for small $T > 0$ via the intermediate value
    theorem and proves $B u_{\mathrm{exact}}(T) - B\tilde{u}(T)$ is not $\mathcal{O}(T^2)$,
    disproving the control-difference expansion in Theorem 3.10 (lines 533–535).
- **Repaired formalization**: In [`ForwardAsymptotics.lean`](Papers/arxiv_2410_17199/ForwardAsymptotics.lean),
  assuming bounded $\|Bu(T)\|$ gives `O(T²)` control error
  ([`isBigO_inputOp_sub_forwardExplicitRhs`](Papers/arxiv_2410_17199/ForwardAsymptotics.lean#L1007)),
  and assuming a small-time target shift $\|x^1(T) - \phi_T(x^0)\| \le C T$ (resp.
  $\|x^1(\tau) - \phi_T(x^0)\| \le C \tau$ for $0 < \tau \le T$) yields the sharper $\mathcal{O}(T^3)$ (hence
  $\mathcal{O}(T^2)$) and $\mathcal{O}(\tau^3)$ (hence $\mathcal{O}(\tau^2)$) endpoint bounds in
  [`isBigO_stateSol_sub_target_of_forwardExplicitRhs`](Papers/arxiv_2410_17199/ForwardAsymptotics.lean#L1175)
  and [`isBigO_stepStateSol_sub_target_of_forwardStepExplicitRhs`](Papers/arxiv_2410_17199/ForwardAsymptotics.lean#L1247).

### 3. Target-shift scaling in backward explicit endpoint estimates (Theorem 3.17)

- **Source location**: Section 3.2.2, Theorem 3.17 (endpoint error estimate, lines 696–698).
- **Discrepancy**: For fixed $x^1 \neq x^0$ independent of $T$, the backward explicit control
  $B\overline{u}$ similarly scales as $T^{-1}$, producing a nonzero $\Theta(T)$ endpoint error in nonlinear
  networks rather than $\mathcal{O}(T^2)$.
- **Counterexample**: [`erratum3_backwardExplicit_endpoint_disproof`](Papers/arxiv_2410_17199/Errata.lean#L1161)
  evaluates `tanhScalarNetwork (1 / 2)` with fixed $x^0 = 0$ and $x^1 = (2)$ and proves
  $\overline{x}(T) - x^1 = T \cdot \bigl(\frac{1}{4}\log(\cosh 2) - \frac{1}{2}\tanh 2 + \frac{1}{2}\operatorname{sech}^2 2\bigr) + \mathcal{O}(T^2)$
  with negative linear coefficient, disproving the endpoint error estimate in Theorem 3.17 (lines 696–698).
- **Repaired formalization**:
  [`HopfieldNetwork.isBigO_stateSol_sub_target_of_backwardExplicitRhs`](Papers/arxiv_2410_17199/BackwardAsymptotics.lean#L639)
  and `isBigO_sq_stateSol_sub_target_of_backwardExplicitRhs` prove uniform $\mathcal{O}(T^3)$
  (hence $\mathcal{O}(T^2)$) endpoint error under $\|x^1(T) - \phi_T(x^0)\| \le C T$.

### 4. Horizon index and initial state in backward step-function synthesis (Theorem 3.19)

- **Source location**: Section 3.2.2, Theorem 3.19 (step-control equation at lines 719–721 and endpoint error estimate at lines 730–732).
- **Discrepancy**: The step-control equation at lines 719–721 and the spectral condition at line 718 write
  $$B\overline{u}_\tau = \left[\mathrm{Id} - e^{-\tau V_T(x^1)}\right]^{-1} V_T(x^1)\left(\psi_T(x^1) - x^0\right), \qquad V_T(x^1) = DN(\psi_T(x^1)),$$
  and line 726 refers to $\overline{u}$ instead of $\overline{u}_\tau$. Because the step control is
  zero on $[0, T - \tau]$ and constant on $(T - \tau, T]$, the state at $t = T - \tau$ is
  $\phi_{T - \tau}(x^0)$ and the remaining control interval has length $\tau$, so both the
  Jacobian evaluation point and the inverse-flow displacement should use $\tau$ and
  $\phi_{T - \tau}(x^0)$: $V_\tau(x^1) = DN(\psi_\tau(x^1))$ and $\psi_\tau(x^1) - \phi_{T - \tau}(x^0)$,
  together with the small-time target shift $\|x^1(\tau) - \phi_T(x^0)\| \le C\tau$.
- **Counterexample**: [`erratum4_backwardStep_paper_formula_disproof`](Papers/arxiv_2410_17199/Errata.lean#L1322)
  evaluates the lines 719–721 formula on the 1D linear network ($D = 1$, $W = 0$, $B = 1$) with $T = 1$, $x^0 = 0$,
  and $x^1 = (1)$, proving $x(1) = e^{1 - \tau} \to e \neq 1$ and $|x(1) - 1| \ge 1$ for
  $0 < \tau \le 1 - \log 2$.
- **Repaired formalization**:
  [`HopfieldNetwork.backwardStepExplicitRhs`](Papers/arxiv_2410_17199/BackwardAsymptotics.lean#L688)
  and [`HopfieldNetwork.isBigO_stepStateSol_sub_target_of_backwardStepExplicitRhs`](Papers/arxiv_2410_17199/BackwardAsymptotics.lean#L717)
  (and `isBigO_sq_stepStateSol_sub_target_of_backwardStepExplicitRhs`) establish the repaired
  $\mathcal{O}(\tau^3)$ (hence $\mathcal{O}(\tau^2)$) error estimate.

### 5. Step-function reachable set for $T < \tau$ and spectral non-resonance typo (Section 3.4.2)

- **Source location**: Section 3.4.2 (line 799).
- **Discrepancy**: Line 799 states: *"let $\tau > 0$ be such that for any $\ell \in \mathbb{Z}$, $\frac{2\pi\ell}{\tau} \notin \sigma(DN(\phi_T(x^0))$. Then, for $T \le \tau$, we have $\mathcal{R}_{sc}(\tau, T, x^0) = \mathcal{R}_c(\tau, x^0)$."* (also omitting the imaginary unit $i$ and closing parenthesis in $i\frac{2\pi\ell}{\tau} \notin \sigma(DN(\phi_T(x^0)))$). While $\mathcal{R}_{sc}(\tau, \tau, x^0) = \mathcal{R}_c(\tau, x^0)$ holds at $T = \tau$, for $0 < T < \tau$ the step control $u_{sf,\tau}$ on $[0, T]$ switches on at $T - \tau < 0$ and is identically $u$ over $[0, T]$, giving $\mathcal{R}_{sc}(\tau, T, x^0) = \mathcal{R}_c(T, x^0) \neq \mathcal{R}_c(\tau, x^0)$ in general (and likewise $\mathcal{R}_c(\tau, \phi_{T - \tau}(x^0)) \neq \mathcal{R}_c(\tau, x^0)$ if the $\tau \le T$ formula $\phi_{T-\tau}(x^0)$ is evaluated unguarded).
- **Counterexample**: [`erratum5_scReachableSet_lt_disproof`](Papers/arxiv_2410_17199/Errata.lean#L1432)
  constructs the non-trivial underactuated 2D linear network ($D = \mathrm{diag}(1, 1)$, $W = 0$, $B = [e_1]$, $k = 1 < d = 2$) with $x^0 = (0, 1)^\top$, $T = 1 < \tau = 2$, verifies both `SpectralNonResonance` and the literal condition $\frac{2\pi\ell}{\tau} \notin \sigma(DN(\phi_T(x^0)))$ for all $\ell \in \mathbb{Z}$, and proves $\mathcal{R}_{sc}(\tau, T, x^0) \neq \mathcal{R}_c(\tau, x^0)$ as well as $\mathcal{R}_c(\tau, \phi_{T - \tau}(x^0)) \neq \mathcal{R}_c(\tau, x^0)$.
- **Repaired formalization**:
  [`HopfieldNetwork.scReachableSet_self_eq_cReachableSet`](Papers/arxiv_2410_17199/Reachability.lean#L421) proves $\mathcal{R}_{sc}(\tau, \tau, x^0) = \mathcal{R}_c(\tau, x^0)$ for $\tau \ge 0$, [`HopfieldNetwork.scReachableSet_eq_cReachableSet_of_lt`](Papers/arxiv_2410_17199/Reachability.lean#L431) proves $\mathcal{R}_{sc}(\tau, T, x^0) = \mathcal{R}_c(T, x^0)$ for $T < \tau$, and [`HopfieldNetwork.scReachableSet_eq_cReachableSet_flow`](Papers/arxiv_2410_17199/Reachability.lean#L414) proves $\mathcal{R}_{sc}(\tau, T, x^0) = \mathcal{R}_c(\tau, \phi_{T - \tau}(x^0))$ for $0 < \tau \le T$.

### Proof-Step Notes

- **Lemma 9.3 (Appendix C, lines 1182 and 1212)**: Line 1212 drops the factor
  $|x'(s)|$ on $\|W\|$ in the differential inequality for $|x'(s)|$, and line 1182 drops the
  $n = 1$ summand ($\Lambda^0 = 1$). In [`BackwardExpansion.lean`](Papers/arxiv_2410_17199/BackwardExpansion.lean),
  applying logarithmic-norm bounds to $x''(s) = DN(x(s)) x'(s)$ recovers
  $\|x'(s)\| \le (\Lambda\|x^0\| + \|Bu\|) e^{\Lambda s}$ (`norm_deriv_stateSol_le`), yielding the
  global $C e^{4\Lambda t} t^3$ estimate (`norm_backwardZeta_le`) as well as $C e^{3\Lambda t} t^3$
  both on bounded horizons $[0, T]$ (`exists_norm_backwardZeta_le_on_Icc`) and globally under
  dissipativity $\|W\| \le \lambda_{\min}(D)$ (`norm_backwardZeta_le_of_norm_W_le`).
- **Appendix C (proof of Proposition 3.8, intermediate approximation bounds at lines 1288–1291)**: The intermediate bounds
  $\kappa_u(T) = \mathcal{O}(T^4)$ and $\eta_u(T) = \eta(T) + \mathcal{O}(T^4)$
  fail at order $T^3$ in general when $u \neq 0$. Nevertheless, the first displayed expansion of Proposition 3.8 (lines 506–509) holds unconditionally as proved directly in
  [`ForwardAsymptotics.lean`](Papers/arxiv_2410_17199/ForwardAsymptotics.lean)
  (`isBigO_forwardVarphi_sub_oneSubExp`).
