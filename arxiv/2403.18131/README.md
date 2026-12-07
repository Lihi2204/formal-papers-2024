# Convergence of Iterative Quadratic Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luke S. Baker, Andre Luiz P. de Lima, Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, *"Convergence of Iterative Quadratic Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems"* (`arXiv:2403.18131v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing `main.tex` (`arXiv:2403.18131v2`).

### 1. Non-commuting matrix exponential derivative in discretization-then-linearization (Section III-A, lines 266–274 and line 323)

- **Source location**: `main.tex`, Section III-A (Discretization Followed by Linearization), lines 266–274 (Eqs. (16)–(17)) and Section III-B, line 323.
- **Note**:
  1. In lines 266–274 (Eqs. (16)–(17)), the power series expansion of $\exp\!\left(\Delta t_k \left(A + \sum_{i=1}^m (\overline U_i(t_k) + \delta u_i(t_k)) B_i\right)\right)$ is differentiated with respect to $\delta u_i(t_k)$ as if $\overline A_k = A + \sum_{i=1}^m \overline U_i(t_k) B_i$ commuted with $\delta M_k = \sum_{i=1}^m \delta u_i(t_k) B_i$, yielding $\sum_{j=1}^{\infty} \frac{\Delta t_k^j}{(j-1)!} \overline A_k^{j-1} \delta M_k = \Delta t_k \exp(\Delta t_k \overline A_k) \delta M_k$ (and line 273 / Eq. (17) also prints $U_i(t_k)$ in the exponential in place of $\overline U_i(t_k)$).
  2. Line 323 consequently states that the exact zero-order-hold transition $x_k$ in Eq. (15) and the approximate transition $\overline x_k + \delta x_k$ in Eq. (18) agree up to and including first-order terms in both the state and control perturbation variables.
  3. When $[\overline A_k, B_i] \neq 0$, Duhamel's formula gives the exact Fréchet derivative of the zero-order-hold transition map $(x_k, u_k) \mapsto \exp\!\left(\Delta t_k \left(A + \sum_{i=1}^m u_k^i B_i\right)\right) x_k$ at $(\overline x_k, \overline u_k)$ as
     $$\delta x_{k+1} = \exp(\Delta t_k \overline A_k) \delta x_k + \left(\int_{t_k}^{t_{k+1}} \exp((t_{k+1} - \tau)\overline A_k) \overline B(\tau) \, d\tau\right) \delta u_k,$$
     which coincides with the linearization-then-discretization transition in Eq. (23) rather than its left-endpoint quadrature approximation $\bm B(t_k) = \Delta t_k \exp(\Delta t_k \overline A_k) \overline B(t_k)$ in Eq. (20). Whenever $[\overline A_k, \sum_i \delta u_k^i B_i] \overline x_k \neq 0$, the two expressions differ at first order in $\delta u_k$ by $\frac{1}{2} \Delta t_k^2 [\overline A_k, \sum_i \delta u_k^i B_i] \overline x_k + O(\Delta t_k^3)$.
- **Formalized counterexample & resolution**:
  - **Counterexample**: `Papers.arxiv_2403_18131.Discretization.noncommuting_exp_deriv_ne_discThenLinB` (using `noncommWitnessA = !![0, 1; 0, 0]`, `noncommWitnessB 0 = !![0, 0; 1, 0]`, `noncommWitnessX = ![1, 0]`, $\Delta t = 1$, $\overline u = 0$) in [`Papers/arxiv_2403_18131/LinearizationDiscretization.lean`](Papers/arxiv_2403_18131/LinearizationDiscretization.lean) proves that the exact directional derivative of $\varepsilon \mapsto \exp(1 \cdot (A + \varepsilon B_0)) \overline x$ at $\varepsilon = 0$ is $[1/2, 1]'$, whereas `(discThenLinB A B 1 0 x_bar).mulVec (fun _ ↦ 1)` evaluates to $[1, 1]'$.
  - **Exact Fréchet derivative & Proposition 1**: `Discretization.hasFDerivAt_zohStep` establishes the exact Fréchet derivative of the zero-order-hold transition via Duhamel's formula (`linThenDiscStep`), while `Discretization.prop_leftEndpoint_eq_discrete_lin`, `Discretization.norm_linThenDiscB_sub_discThenLinB_le`, and `Discretization.norm_linThenDiscRollout_sub_discThenLinRollout_le` formalize Proposition 1 and the $O(\Delta t_k^2)$ local quadrature / $O(T \max_k \Delta t_k)$ global trajectory convergence bounds without modification.

## Source & Attribution

- **Title**: Convergence of Iterative Quadratic Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems
- **Authors**: Luke S. Baker, Andre Luiz P. de Lima, Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin
- **Source**: <https://arxiv.org/abs/2403.18131> (`arXiv:2403.18131v2`, submitted 2024-03-26)
- **Copyright**: Copyright © 2024 the author(s)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation (`README.md`) are an AI-generated adaptation translating the mathematical definitions, propositions, and models of `arXiv:2403.18131v2` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

All declarations live inside `namespace Papers.arxiv_2403_18131` across the six modules under [`Papers/arxiv_2403_18131/`](Papers/arxiv_2403_18131/):

| Module | Paper Section | Formalized Content |
|:--- |:--- |:--- |
| [`EnsembleOCP.lean`](Papers/arxiv_2403_18131/EnsembleOCP.lean) | Section II-A | Instantaneous generators `bilinearGen` and `bilinearEnsembleGen`, ODE trajectory predicates, propagator flows (`bilinearFlow`, `bilinearEnsembleFlow`), global existence and uniqueness, zero-input equilibrium invariance, and skew-symmetric $\ell^2$ norm conservation. |
| [`OptimalControlProblem.lean`](Papers/arxiv_2403_18131/OptimalControlProblem.lean) | Section II-B | Uniform initial/terminal endpoint equalities, control amplitude and slew-rate bounds with convexity of feasible sets, minimum-energy objective `controlEnergy` with parallelogram identity and strict convexity, relaxed projected terminal constraint `HasRelaxedProjectedTerminalState`, and full OCP admissibility predicates. |
| [`LegendreMoments.lean`](Papers/arxiv_2403_18131/LegendreMoments.lean) | Section II-C | Affine parameter-interval maps to $[-1, 1]$, normalized Legendre polynomials, $L^2([-1,1])$ orthonormality, three-term recurrence, endpoint moment projections ($x_{0,0} = 2X_0$), differentiation under the double integral for the moment ODEs, symmetric Jacobi recurrence matrices $C_\gamma$, and Kronecker-product bilinear ODE equivalence. |
| [`LinearizationDiscretization.lean`](Papers/arxiv_2403_18131/LinearizationDiscretization.lean) | Section III | Time grids and zero-order-hold (ZOH) matrix-exponential transitions, discretization-then-linearization vs. linearization-then-discretization, exact Duhamel Fréchet sensitivity of the ZOH step, **Proposition 1** (left-endpoint quadrature equivalence `prop_leftEndpoint_eq_discrete_lin`), $O(\Delta t_k^2)$ local quadrature error, $O(T \max_k \Delta t_k)$ global trajectory convergence, and a $2 \times 2$ non-commuting matrix exponential directional derivative witness. |
| [`IterativeQP.lean`](Papers/arxiv_2403_18131/IterativeQP.lean) | Section IV | Recursive state-transition products $\Phi_{k,j}$, closed-form rollout, condensed terminal sensitivity matrix $H$, discrete amplitude/slew-rate feasible polytope (convexity and compactness), diagonal step-size weighting $\Lambda$, and strict convexity, existence and uniqueness of global minimizers, and monotone descent for the Stage 1 and Stage 2 quadratic programs. |
| [`QuantumApplications.lean`](Papers/arxiv_2403_18131/QuantumApplications.lean) | Section V | Nuclear magnetic resonance (NMR) Bloch ensemble equations (Section V-A, $\mathfrak{so}(3)$ commutation relations, Bloch sphere norm conservation, equilibrium vs. non-equilibrium targets, relaxed-endpoint energy positivity and admissibility witness) and Raman–Nath matter-wave splitting Bose–Einstein condensate (BEC) ensemble equations (Section V-B, complex-to-real ODE equivalence and quantum probability conservation). |

## Scope

- All theorems and definitions are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical MATLAB solver timings, iteration counts, and contour plots reported in Section V are excluded as computational experiments, while the exact mathematical systems, generators, constraints, and conservation laws of both quantum control benchmarks are formalized.
- See `## Formalization Notes` for a mathematical note regarding the non-commuting matrix exponential directional derivative in Section III-A of `arXiv:2403.18131v2`.
