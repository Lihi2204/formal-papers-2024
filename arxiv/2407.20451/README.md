# Formalization of `arXiv:2407.20451v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sarah K. Wyse and Eric Foxall, *Opinion response functions are key to understanding tipping of social conventions* (`arXiv:2407.20451v3`, *J. Stat. Mech.* (2024) 113403).

## Formalization Notes

The following discrepancies between the compiled source text (`main.tex`, `arXiv:2407.20451v3`) and the formalized mathematical statements were identified and resolved during formalization:

1. **Index orientation in population mass sums (`Section 2.3`, equations `(3)`–`(4)`, `main.tex` lines 139 and 142)**
   - **Source text**: Equations `(3)` and `(4)` define $P_A, p_A(y)$ as sums over states with $N(x) < M/2$ and $P_B, p_B(y)$ as sums over states with $N(x) > M/2$.
   - **Note**: Throughout the rest of the manuscript—Table 1 and Section 2.1 (where an individual holds opinion $A$ when $N(x) > M/2$ and opinion $B$ when $N(x) < M/2$), equation `(9)` defining $s(x)$, Sections 2.3.1–2.3.4, and the identity $p_A(y) + \frac{1}{2} p_U(y) = \sum_{x \in S} y_x s(x)$ used in the proof of Theorem 2.1 (`thm:ODEeq`, line 278)—$p_A(y)$ denotes the mass holding opinion $A$ ($N(x) > M/2$) and $p_B(y)$ denotes the mass holding opinion $B$ ($N(x) < M/2$). For $M = 1$, $\mathcal{C_M} = 0$, and $(y_A, y_B) = (1, 0)$, literal equation `(4)` gives $r_A(y) = 0$, whereas equation `(9)` and Section 2.3.1 give $r_A(y) = 1$.
   - **Resolution**: `popA` and `popB` in `Papers/arxiv_2407_20451/Model.lean` use $M < 2 \cdot N(x)$ and $2 \cdot N(x) < M$, respectively, matching the paper's majority convention and all downstream results.

2. **Second derivative of $\Phi$ for the modified $M = 2$ model (`Appendix B`, `main.tex` line 535)**
   - **Source text**: For $\Phi(r) = \frac{r^2 + r}{2(r^2 - r + 1)}$ with $\Phi'(r) = \frac{-2r^2 + 2r + 1}{2(r^2 - r + 1)^2}$, line 535 writes
     $$\Phi''(r) = \frac{(-2r + 1)(-2r^2 + r + 2)}{(r^2 - r + 1)^3}.$$
   - **Note**: Differentiating $\Phi'(r)$ gives
     $$\Phi''(r) = \frac{(-2r + 1)(-r^2 + r + 2)}{(r^2 - r + 1)^3}.$$
     At $r = 1$, the actual second derivative is $-2$, whereas the printed expression evaluates to $-1$. On $[0, 1/2)$, $-r^2 + r + 2 = \frac{9}{4} - (r - \frac{1}{2})^2 > 0$, so positivity of $\Phi''$ on $[0, 1/2)$ remains valid.
   - **Resolution**: Formalized with the exact second derivative in `modM2Phi_second_hasDerivAt` (`Papers/arxiv_2407_20451/EquilibriaAndCases.lean`).

3. **Critical limit notation and boundary differentiability in Theorem C.1 (`Appendix C`, `main.tex` lines 544–548 and 561)**
   - **Source text**: Line 547 states that $r_-, r_+$ are $C^1$ functions of $\mathcal{C_M}$ defined on $[0, \mathcal{C_M}^*]$ and writes $\lim_{\mathcal{C_M} \to \mathcal{C_M}^*} r_-(\mathcal{C_M}) = \lim_{\mathcal{C_M} \to \mathcal{C_M}^*} r_+(\mathcal{C_M}) = \Psi(\mathcal{C_M}^*)$ (and line 561 writes $r \ne \mathcal{C_M}^*$ in place of $r \ne r^*$).
   - **Note**:
     1. $\Psi_{\mathcal{C_M}}(r) = \mathcal{C_M} + (1 - \mathcal{C_M})\Phi(r)$ is a two-variable map, and the common limit of $r_-(\mathcal{C_M})$ and $r_+(\mathcal{C_M})$ as $\mathcal{C_M} \to (\mathcal{C_M}^*)^-$ is the unique critical fixed point $r^* \in (0, 1/2)$ satisfying $r^* = \Psi_{\mathcal{C_M}^*}(r^*)$, rather than $\mathcal{C_M}^*$. For $M = 3$ ($\Phi_3(r) = 3r^2 - 2r^3$), $\mathcal{C_M}^* = 1/9$ while $r^* = 1/4 \ne 1/9$ (`errata_M3_critical_limit_ne_threshold` in `Papers/arxiv_2407_20451/SaddleNodeBifurcation.lean`).
     2. At the saddle-node point $\mathcal{C_M} = \mathcal{C_M}^*$, $\partial_r F(\mathcal{C_M}^*, r^*) = 0$ while $\partial_{\mathcal{C_M}} F(\mathcal{C_M}^*, r^*) = 1 - \Phi(r^*) > 0$, so $r_-'(\mathcal{C_M}) \to +\infty$ and $r_+'(\mathcal{C_M}) \to -\infty$ as $\mathcal{C_M} \to (\mathcal{C_M}^*)^-$; hence $r_-, r_+$ are continuous on $[0, \mathcal{C_M}^*]$ and $C^1$ on the half-open interval $[0, \mathcal{C_M}^*)$, as established in lines 557–561 of the proof (`errata_M3_branch_not_differentiable_at_threshold` in `Papers/arxiv_2407_20451/SaddleNodeBifurcation.lean`).
   - **Resolution**: `saddle_node_bifurcation` (`Papers/arxiv_2407_20451/SaddleNodeBifurcation.lean`) states the common limit as $r^* = \Psi_{\mathcal{C_M}^*}(r^*)$ and states $C^1$ regularity on $[0, \mathcal{C_M}^*)$ together with continuity on $[0, \mathcal{C_M}^*]$.

## Source & Attribution

- **Title**: *Opinion response functions are key to understanding tipping of social conventions*
- **Author(s)**: Sarah K. Wyse, Eric Foxall
- **Copyright**: Copyright © 2024 Sarah K. Wyse, Eric Foxall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20451 (`arXiv:2407.20451v3`); DOI: https://doi.org/10.1088/1742-5468/ad86b6; J. Stat. Mech. (2024) 113403
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, lemmas, propositions, theorems, and appendix derivations in `arXiv:2407.20451v3` (`main.tex`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Mean-field ODE & decoupled Markov chain framework** (`Sections 2.1–2.4`, `Lemma 2.1`, `Definition 2.1`, `Theorem 2.1`): state space $\{A, B\}^M$, FIFO update $\sigma_O$, group masses $p_A, p_U, p_B$, speaking/listening rates $r_A, r_B$, identity $r_B(y) = 1 - r_A(y)$ on the simplex $\sum_x y_x = 1 - \mathcal{C_M}$, equivalence of the density-dependent jump-rate vector field with the inflow-outflow ODE system, and the one-to-one correspondence $y = (1 - \mathcal{C_M})\pi_r$ between simplex ODE equilibria and fixed points $r = \Psi_{\mathcal{C_M}}(r)$.
- **Explicit low-memory models** (`Sections 2.3.1–2.3.4`, `3.2.1–3.2.4`, `Appendix A`, `Appendix B`): $M = 1$ ODEs, closed-form exponential solution, and asymptotic consensus for $\mathcal{C_M} > 0$; $M = 2$ four-compartment ODEs and unique consensus equilibrium for $\mathcal{C_M} > 0$; modified $M = 2$ model with combined undecided compartment $U$, detailed balance, equilibrium characterization, and sigmoid analysis of $\Phi^{\mathrm{mod}}(r) = \frac{r^2 + r}{2(r^2 - r + 1)}$; and $M = 3$ rates and $\Phi_3(r) = 3r^2 - 2r^3$.
- **Opinion response function properties & asymptotics** (`Section 3.3`, `Lemma 3.1`, `Theorem 3.1`, `Theorem 3.2`): binomial expansion of $\Phi_M(r)$, reflection symmetry $\Phi_M(1 - r) = 1 - \Phi_M(r)$, odd–even doubling invariance $\Phi_{2k} = \Phi_{2k-1}$, exact derivative $\Phi_{2k+1}'(r) = \binom{2k+1}{k}(k+1)(r(1-r))^k$, strict monotonicity, strict convexity on $[0, 1/2]$ and strict concavity on $[1/2, 1]$ for $M \ge 3$, and pointwise limits as $M \to \infty$.
- **Saddle-node bifurcation & tipping thresholds** (`Section 3.3`, `Appendix C`, `Theorem C.1`): existence and uniqueness of the critical threshold $\mathcal{C_M}^* \in (0, 1/2)$, exact counts of fixed points and simplex ODE equilibria across subcritical, critical, and supercritical regimes, monotonicity and $C^1$ regularity of the fixed-point branches $r_-, r_+$ on $[0, \mathcal{C_M}^*)$, doubling $\mathcal{C_M}^*(2k) = \mathcal{C_M}^*(2k-1)$, exact $M = 3$ threshold $\mathcal{C_M}^*(3) = 1/9$, and convergence $\lim_{M \to \infty} \mathcal{C_M}^*(M) = 1/2$.

Empirical Monte Carlo simulation plots of the finite-agent Markov chain and numerical ODE trajectory plots (`Sections 3.1, 3.2.2–3.2.4`, `Figures 5–11`) are computational visualizations rather than mathematical theorems and are outside the formalization scope.

## Module Map

- `Papers/arxiv_2407_20451.lean`: Top-level umbrella re-exporting all formalization modules.
- `Papers/arxiv_2407_20451/Model.lean`: Memory-bank states, FIFO shift operator, group masses, speaking/listening rates, Lemma 2.1 (`rateB_eq_one_sub_rateA`), ODE and jump-rate vector fields, stationary product distribution, and opinion response functions `orfPhi` and `orfPsi`.
- `Papers/arxiv_2407_20451/EquilibriaAndCases.lean`: Theorem 2.1 (`ode_equilibrium_iff`), explicit $M = 1, 2, 3$ systems and closed-form $M = 1$ solution, and the modified $M = 2$ combined-undecided system (`modM2_equilibrium_iff`).
- `Papers/arxiv_2407_20451/ResponseFunctionProperties.lean`: Binomial sum formula, Lemma 3.1 (`orfPhi_symm`), Theorem 3.2 (`orfPhi_even_eq_pred`), Theorem 3.1 (`orfPhi_sigmoid`), and large-$M$ limits of $\Phi_M$ and $\Psi_{M, \mathcal{C_M}}$.
- `Papers/arxiv_2407_20451/SaddleNodeBifurcation.lean`: Theorem C.1 (`saddle_node_bifurcation`), global fixed-point and simplex equilibrium classifications, threshold doubling, large-$M$ limit $\mathcal{C_M}^*(M) \to 1/2$, and concrete $M = 3$ computations.
