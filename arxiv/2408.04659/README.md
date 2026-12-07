# RG Approach to the Inviscid Limit for Shell Models of Turbulence

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the renormalization group (RG) framework, scaling and phase symmetries,
truncated eddy-viscosity canonical regularizations, viscous-to-auxiliary matching identities, and
exact stationary RG eigenvalue derivation from Alexei A. Mailybaev, *RG approach to the inviscid
limit for shell models of turbulence* (`arXiv:2408.04659v2`).

## Source & Attribution

- **Title**: *RG approach to the inviscid limit for shell models of turbulence*
- **Author(s)**: Alexei A. Mailybaev
- **Copyright**: Copyright © 2025 Alexei A. Mailybaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04659 (`arXiv:2408.04659v2`); DOI: https://doi.org/10.1088/1361-6544/adf407; *Nonlinearity*, 38, 085010 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2408_04659` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero external megatheorems.

### Formalized Analytical Content

1. **Ideal and Viscous Dyadic Shell Models and Symmetries (Section 2)**:
   - Geometric shell scales $l_n = \lambda^{-n}$, wavenumbers $k_n = \lambda^n$, Desnyansky–Novikov
     coupling $f_n = u_{n-1}^2 - \lambda u_n u_{n+1}$, finite kinetic energy
     $E = \sum_{n \ge 1} u_n^2 < \infty$, and spatial shift-scaling operators $S^+$ and $S^-$.
   - Exact space-scaling and time-scaling symmetries of the ideal initial-boundary value problem
     (IBVP), and failure of fixed-viscosity time-scale invariance for the viscous system
     $\dot{u}_n = k_n f_n - \nu k_n^2 u_n$ ($\nu > 0$).
2. **Flow Maps, Renormalizability, RG Operator, and Canonical Regularizations (Section 3)**:
   - Causal non-autonomous flow maps (`ShellFlowMap`) over finite-energy initial sequences
     $a \in \ell^2$ (`HasFiniteShellEnergy a`) and continuously differentiable boundary forcings
     $b \in C^1([0, \infty))$ (`ContDiffOn ℝ 1 b (Ici 0)`), satisfying initial-value and
     time-shifted semigroup relations, $N$-level regularizations, and renormalizable flow maps
     (Definition 1).
   - Construction of the RG operator $\mathcal{R}[\Phi]$ as a well-defined `ShellFlowMap` (including
     gluing proofs of causality and the non-autonomous semigroup identity) and proof of
     Proposition 1: $\mathcal{R}$ maps renormalizable $N$-level regularizations to $(N+1)$-level
     regularizations.
   - Elimination of the $\alpha$-rescaling ambiguity under time-scale invariance, preservation of
     time-scale invariance under $\mathcal{R}$, and characterization of canonical regularizations
     (Definition 2).
3. **Global ODE Well-Posedness and Exact RG Recursion for Truncated Models (Section 3 & Appendices 9.1–9.2)**:
   - Exact telescoping cancellation $\sum_{n=1}^{N+J} k_n u_n f_n = k_1 b(t)^2 u_1$, dissipation
     drop inequalities, global a priori Euclidean norm bound
     $\|u(t)\| \le \|u(0)\| + k_1 \int_0^t b(s)^2\,ds$, and global existence and uniqueness on
     $[0, \infty)$ for the truncated eddy-viscosity system $\Phi^{(N, J)}$.
   - Proof that $\Phi^{(N, J)}$ ($J \ge 1$) is a canonical regularization satisfying the exact RG
     identity $\Phi^{(N+1, J)} = \mathcal{R}[\Phi^{(N, J)}]$, instantiated on the paper's regular
     and rough initial states $\mathrm{IC}_1$, $\mathrm{IC}_2$ and smooth boundary forcing
     $b(t) = 2 - \cos t$.
4. **Fixed-Point RG Attractor, Auxiliary/Viscous Matching, and RG Eigenvalue $\rho = -1/2$ (Sections 4–5 & Appendix 9.3)**:
   - Formalization of the Section 4 fixed-point RG attractor and linearized eigenmode conjectures
     as explicit `Prop` predicates (`DyadicRGFixedPointConjecture`, `DyadicRGEigenmodeAsymptotic`),
     together with unconditional proofs that compact-interval shellwise uniform convergence of
     $N$-level regularizations yields ideal dyadic IBVP solutions, universality across the basin of
     attraction, and the RG fixed-point relation $\Phi^\infty = \mathcal{R}[\Phi^\infty]$.
   - Time-scale invariance of the auxiliary $(N, \beta)$ regularization, strict inequality
     $\rho_* = 2^{-4/3} < |\rho| = 1/2$ governing first-shell perturbation decay, exact
     instantaneous velocity-field and right-derivative matching between the viscous and auxiliary
     systems at $\beta = \nu k_N / |u_N(t)|$, finiteness and $N_t^{(\nu)} \to \infty$ divergence of
     the viscous cutoff shell as $\nu \to 0^+$, and viscosity-sequence parameter cancellation along
     $\nu_N = 2^{-4N/3}$.
   - Existence and global uniqueness (without assuming positivity a priori) of the stationary
     equilibrium $\hat{u}^{(N)}$ of the $(N, 1)$ truncated dyadic model under $b_0 \equiv 1$,
     unique algebraic determination of $\rho = -1/2$, convergence to the Kolmogorov stationary
     state $\hat{u}^\infty = (2^{-n/3})_{n \ge 1}$, and first-order Taylor eigenmode expansion
     $\hat{u}^{(N)}_n = \hat{u}^\infty_n + \rho^N v_n + O(\rho^{2N})$.
5. **Five-Neighbor Gledzer and Sabra Models, Closed-Curve Attractors, and Perturbations (Sections 6–7)**:
   - Real Gledzer and complex Sabra five-neighbor couplings, exact telescoping energy-conservation
     identities, space/time scaling symmetries, and Fibonacci phase symmetry
     $F_n = F_{n-1} + F_{n-2}$ ($n \ge 1$) of the ideal and viscous Sabra models.
   - Two-boundary flow maps (`TwoBoundaryFlowMap`) on $a \in \ell^2$ and $b \in C^1([0, \infty))$
     and five-neighbor RG operator $\mathcal{R}$ preserving $N$-level regularization, time-scale
     invariance, and Fibonacci phase invariance, together with the proof that any surjective
     $\mathcal{R}$-invariant closed curve $\Phi^{(\theta)}$ ($\theta \in S^1$) produces exact
     solutions of the ideal Gledzer IBVP.
   - Global ODE well-posedness on $[0, \infty)$, active-shell ODE and high-wavenumber cutoff
     specifications, and exact RG recursions $\Phi^{(N+1, J)} = \mathcal{R}[\Phi^{(N, J)}]$ and
     $\Phi^{(N+1, J, \varepsilon)} = \mathcal{R}[\Phi^{(N, J, \varepsilon)}]$ ($J \ge 2$,
     nonnegative Gledzer damping weights $c_n \ge 0$ with strict flow-map sensitivity to $c_n$,
     and Sabra perturbation $\varepsilon \ge -1$), $\ell^2$ perturbation norms $\|\delta u(t)\|$
     (with strict positivity $\|\delta u(t)\| > 0$ for $\varepsilon \ne 0$), and verification on
     the Gledzer and Sabra benchmark initial and boundary data.

### Numerical Phenomenology Outside Formal Proof Scope

In Sections 4–7 (Figures 1–6), the source paper presents high-precision MATLAB `ode45`/`ode15s`
simulations as numerical evidence for post-blowup RG convergence in the dyadic model, convergence
to a closed invariant curve in the Gledzer model, and super-exponential / double-exponential
separation of perturbed RG orbits in the Sabra model; the author explicitly notes that global
convergence of $\mathcal{R}^N[\Phi]$, well-posedness of the untruncated auxiliary system, and the
$n \to \infty$ Kolmogorov asymptotic law are empirical/conjectural rather than proved in the paper.
Accordingly, those numerical experiments and heuristic asymptotic steps (such as Section 5.3's
infinitesimal expansion) are not overclaimed as unconditional theorems; all rigorous analytical
definitions, symmetries, well-posedness theorems, RG recursions, stationary solutions, and
conditional attractor consequences are proved in full.

## Conditional Hypotheses

The following empirical conjectures from Section 4 of the paper are formalized as explicit `Prop`
predicates (not axioms) and taken as explicit hypotheses in conditional universality/attractor
statements:

- `DyadicRGFixedPointConjecture`: existence of a fixed-point RG attractor $\Phi^\infty$ with a
  nontrivial basin of canonical regularizations converging shellwise uniformly on compact time
  intervals.
- `DyadicRGEigenmodeAsymptotic`: linearized RG eigenmode asymptotic $\Phi^{(N)} \approx \Phi^\infty + c \rho^N \Omega$ ($\rho \ne 0$).

## Formalization Notes

- **Flow-map domain ($\ell^2 \times C^1$)**: `ShellFlowMap`, `TwoBoundaryFlowMap`, and the RG
  predicates and operators (`IsRenormalizable`, `rgOp`, `IsTwoBoundaryRenormalizable`,
  `twoBoundaryRgOp`) restrict initial sequences to finite kinetic energy (`HasFiniteShellEnergy a` /
  `HasFiniteTwoBoundaryEnergy a`) and boundary forcings to continuously differentiable functions on
  $[0, \infty)$ (`ContDiffOn ℝ 1 b (Ici 0)`), matching Sections 2–3 and Section 6 of the paper.
- **Five-neighbor buffer condition ($J \ge 2$)**: In `GledzerSabra.lean`, the five-neighbor RG
  recursion and canonical regularization theorems require $2 \le J$ so that the first-shell coupling
  $(b_{-1}, b_0, u_1, u_2, u_3)$ stays inside the active non-dissipative/active window; this holds
  for all simulations in Sections 6–7 ($J = 2, 3$).
- **Zero-based Lean shell indexing**: Shell $n \ge 1$ in the paper corresponds to `n - 1 : ℕ`
  (`0`-indexed `ℕ → ℝ` or `ℕ → ℂ`); in `auxDyadicShellField`, the parameter `N : ℕ` shifts shell
  indices by `+1` to match $k_{N+1}$ and avoid division by $u_0$.
- **Explicit analytical passage-to-limit hypotheses**: `isRGFixedPointRelation_of_tendsto_rgIter`
  uses `ConvergesBoundaryContinuouslyOnCompactTime` to justify interchanging the boundary coupling
  $u_1^{(N)}$ inside the limit, and `gledzerClosedCurve_isIdealGledzerSolution` states `Surjective rMap`
  and `IsTwoBoundaryRenormalizable` explicitly.

## Module Mapping

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Sections 2–3 | `Papers/arxiv_2408_04659/DyadicBasic.lean` | Dyadic scales, ideal/viscous IBVPs, scaling symmetries, `ShellFlowMap`, Definition 1 (`IsRenormalizable`, `rgOp`), Proposition 1 (`isNLevelRegularization_rgOp`), Definition 2 (`IsCanonicalRegularization`) |
| Section 3, Section 4 data, Appendices 9.1–9.2 | `Papers/arxiv_2408_04659/DyadicTruncated.lean` | Truncated eddy-viscosity vector field, telescoping energy flux, global norm bound and $[0, \infty)$ well-posedness, `truncatedFlowMap`, exact RG recursion $\Phi^{(N+1,J)} = \mathcal{R}[\Phi^{(N,J)}]$, benchmark data $\mathrm{IC}_1, \mathrm{IC}_2, b(t) = 2 - \cos t$ |
| Sections 4–5, Appendix 9.3 | `Papers/arxiv_2408_04659/AttractorEigenvalue.lean` | Fixed-point RG convergence and ideal-solution / fixed-point consequences, auxiliary $(N, \beta)$ time-scale invariance, $\rho_* = 2^{-4/3} < |\rho| = 1/2$, viscous-to-auxiliary instantaneous matching, cutoff shell $N_t^{(\nu)} \to \infty$, unique $(N, 1)$ equilibrium $\hat{u}^{(N)}$, $\rho = -1/2$, Taylor eigenmode asymptotics |
| Sections 6.1–6.2, Section 7 | `Papers/arxiv_2408_04659/FiveNeighbor.lean` | Gledzer & Sabra five-neighbor couplings and energy identities, Fibonacci phase symmetry, `TwoBoundaryFlowMap`, five-neighbor `twoBoundaryRgOp`, closed-invariant-curve ideal Gledzer solutions |
| Sections 6–7, Appendices 9.1–9.2 | `Papers/arxiv_2408_04659/GledzerSabra.lean` | Global ODE well-posedness and exact RG recursions for truncated Gledzer ($c_n \ge 0$) and perturbed Sabra ($\varepsilon \ge -1$) regularizations, $\ell^2$ perturbation norm $\|\delta u(t)\|$, Gledzer & Sabra benchmark data |
