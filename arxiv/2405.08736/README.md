# Polytropic Dynamical Systems with Time Singularity (`arXiv:2405.08736v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Oday Hazaimah,
*Polytropic Dynamical Systems with Time Singularity* (`arXiv:2405.08736v1`).

## Formalization Notes

The notes below record statement discrepancies and minor typographical points identified in the
compiled LaTeX source of Oday Hazaimah, *Polytropic Dynamical Systems with Time Singularity*
(`arXiv:2405.08736v1`, `Polytropic_Dynamical_Systems_with_Time_Singularity.tex`).

### 1. Sign Condition on $M_1$ in Lemma 4.2 (Section 4, label `mainlemma`, lines 557–563)

- **Compiled source statement (`arXiv:2405.08736v1`, Section 4, Lemma 4.2)**:
  For real numbers $M_1 \ge -1$ and $M_2 \ge 0$ and a sequence $\{a_n\}_{n=0}^N$ with $a_0 \ge 0$
  satisfying $a_{n+1} \le (1 + M_1) a_n + M_2$ for $n = 0, 1, \dots, N - 1$, the lemma states
  $$a_{n+1} \le e^{(N+1) M_1}\left(\frac{M_2}{M_1} + a_0\right) - \frac{M_2}{M_1}, \qquad
    \forall n = 0, 1, \dots, N - 1.$$
- **Mathematical note**:
  At $M_1 = 0$ the expression $M_2 / M_1$ divides by zero, and for $-1 \le M_1 < 0$ the bound
  need not hold because either $M_2 / M_1 + a_0 < 0$ (reversing the inequality when $(1 + M_1)^{n+1}$
  is bounded above by $e^{(n+1) M_1}$) or $e^{(N+1) M_1} < (1 + M_1)^{n+1}$ when $N > n$ and
  $M_1 < 0$. Two concrete counterexamples in `Papers/arxiv_2405_08736/Convergence.lean` verify this:
  1. `Papers.arxiv_2405_08736.mainlemma_counterexample_neg_M1`: $M_1 = -1$, $M_2 = 1$, $N = 1$,
     $a_0 = 0$, $a_1 = 1$, for which $a_1 = 1 > 1 - e^{-2}$.
  2. `Papers.arxiv_2405_08736.mainlemma_counterexample_zero_M2`: $M_1 = -1/2$, $M_2 = 0$, $N = 1$,
     $a_n = (1/2)^n$, for which $a_1 = 1/2 > e^{-1}$.
- **Resolution**:
  In its downstream application to the global convergence proof (Section 4, Theorem 4.3, label
  `mainthm`), $M_1$ is strictly positive. Replacing $M_1 \ge -1$ by $M_1 > 0$ makes the
  geometric-series proof and conclusion completely valid; this sharp version is proved as
  `Papers.arxiv_2405_08736.discrete_gronwall_geometric` in
  `Papers/arxiv_2405_08736/Convergence.lean`.

### 2. Typographical Slip in the Proof Formula of Corollary 3.2 (Section 3.1)

- **Compiled source proof (`arXiv:2405.08736v1`, Section 3.1, Corollary 3.2)**:
  The proof sketch writes the linear combination
  $\hat{x}(t) = x_1(t) + \frac{\alpha - x_1(b)}{x_2(b)} x_2(t)$ while referencing the mixed BVP
  ($x(a) = \alpha$, $x'(b) = \beta$), instead of $\frac{\beta - x_1'(b)}{x_2'(b)}$ for the mixed
  BVP or $\frac{\beta - x_1(b)}{x_2(b)}$ for the Dirichlet BVP ($x(a) = \alpha$, $x(b) = \beta$).
- **Resolution**:
  The statement of Corollary 3.2 itself holds in full for both boundary conditions and is proved
  via Theorems 3.1 and 2.2 as `Papers.arxiv_2405_08736.existsUnique_linearMixedBVP` and
  `Papers.arxiv_2405_08736.existsUnique_linearDirichletBVP` in
  `Papers/arxiv_2405_08736/BoundaryValue.lean`.

## Source & Attribution

- **Title**: Polytropic Dynamical Systems with Time Singularity
- **Author**: Oday Hazaimah (Northern Illinois University)
- **Copyright**: Copyright © 2024 Oday Hazaimah, retained under the license below
- **Source**: https://arxiv.org/abs/2405.08736 (`arXiv:2405.08736v1`; DOI: `10.34198/ejms.14324`,
  *European Journal of Mathematical Sciences*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2405_08736/`,
  `Papers/arxiv_2405_08736.lean`, and the accompanying `README.md` are an
  AI-generated formalization adapted from the source preprint by translating its mathematical
  definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the
  original author or copyright holder is implied.

## Mathematical Scope

This formalization covers all formal mathematical definitions, lemmas, theorems, corollaries, and
analytical examples in Sections 1–4 of `arXiv:2405.08736v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms:

1. **Classical and Generalized Singular Lane–Emden IVPs (§1)**:
   the classical polytropic Lane–Emden equation $x''(t) + \frac{2}{t} x'(t) + x(t)^n = 0$ with
   $x(0) = 1$, $x'(0) = 0$ (verified on Chandrasekhar's $n = 0$ polytrope $1 - t^2/6$), together
   with the Biles–Robinson–Sparker absolutely continuous solution framework and local existence and
   uniqueness theorem for $x''(t) + p(t) x'(t) + q(t, x(t)) = 0$, $x(0) = a$, $x'(0) = 0$ under
   $\int_0^1 s p(s)\,ds < \infty$ and Carathéodory–Lipschitz hypotheses on $q$ (verified on both
   the $n = 0$ polytrope and the nonlinear $n = 3$ polytrope $q(t, y) = y^3$).
2. **ODE Preliminaries and Nonlinear/Linear Boundary Value Problems (§2 & §3.1)**:
   Volterra integral equivalence, Picard–Lindelöf local existence and unconditional local
   uniqueness on open subsets of $\mathbb{R} \times \mathbb{R}^n$, existence and uniqueness for
   nonlinear Dirichlet BVPs $x'' = \hat{a}(t, x, x')$, $x(a) = \alpha$, $x(b) = \beta$
   (Theorem 2.2, together with the concrete Section 2 benchmark $x'' + \sin x' + e^{-tx} = 0$ on
   $[1, 2]$), existence and uniqueness for nonlinear mixed Dirichlet–Neumann BVPs
   $x'' = f(t, x, x')$, $x(a) = \alpha$, $x'(b) = \beta$ (Theorem 3.1), and linear two-point BVPs
   with $q(t) > 0$ (Corollary 3.2).
3. **Adaptive Forward Euler Discretization and Uniform Convergence (§3.2 & §4)**:
   the endpoint-singular equation $x''(t) = \frac{-a(t, x)}{1 - t} x'(t) + g(t, x)$ on $[0, 1)$,
   the variable step-size mesh $t_{n+1} = t_n + \hat{h}(1 - t_{n+1})$ ($1 - t_n = (1 + \hat{h})^{-n}$),
   forward Euler iterates $(y_n, y'_n)$, the discrete exponential and geometric Grönwall lemmas
   (Lemmas 4.1 and 4.2, with a note on $M_1 > 0$ in [Formalization Notes](#formalization-notes)),
   $O(\hat{h}^2)$ local truncation error bounds from 2D partial derivatives of
   $a, g \in C^1([0, 1) \times \mathbb{R})$, and the uniform $O(\hat{h})$ global pointwise
   convergence theorem on $t_n < 1 - \delta$ (Theorem 4.3, label `mainthm`), instantiated on both
   nonlinear time- and state-dependent and closed-form singular Lane–Emden equations.

Section 5 consists of numerical tables and MATLAB simulation figures (`ode45` / `EulerSolver`)
rather than formal theorem statements and is therefore not formalized.

## Section-to-Module Mapping

| Paper section | Lean module | Main results |
|:--- |:--- |:--- |
| §1 Introduction & §2 Preliminaries (IVPs) | `Papers/arxiv_2405_08736/Preliminaries.lean` | `Papers.arxiv_2405_08736.IsClassicalLaneEmdenSol`, `Papers.arxiv_2405_08736.IsBilesLaneEmdenSol`, `Papers.arxiv_2405_08736.exists_isBilesLaneEmdenSol`, `Papers.arxiv_2405_08736.eqOn_of_isBilesLaneEmdenSol`, `Papers.arxiv_2405_08736.exists_isBilesLaneEmdenSol_cubic_witness`, `Papers.arxiv_2405_08736.isIVPSolOn_iff_integral`, `Papers.arxiv_2405_08736.IsLocallyLipschitzInState`, `Papers.arxiv_2405_08736.exists_unique_local_ivp_sol_of_isLocallyLipschitzInState` |
| §2 Preliminaries (Dirichlet BVP) & §3.1 Shooting Method | `Papers/arxiv_2405_08736/BoundaryValue.lean` | `Papers.arxiv_2405_08736.IsSecondOrderDirichletBVPSol`, `Papers.arxiv_2405_08736.existsUnique_secondOrderDirichletBVP`, `Papers.arxiv_2405_08736.existsUnique_secondOrderDirichletBVP_unit`, `Papers.arxiv_2405_08736.existsUnique_section2_example`, `Papers.arxiv_2405_08736.IsSecondOrderMixedBVPSol`, `Papers.arxiv_2405_08736.existsUnique_secondOrderMixedBVP`, `Papers.arxiv_2405_08736.existsUnique_linearMixedBVP`, `Papers.arxiv_2405_08736.existsUnique_linearDirichletBVP` |
| §3.2 Euler's Method & §4 Discretization and Convergence Analysis | `Papers/arxiv_2405_08736/Convergence.lean` | `Papers.arxiv_2405_08736.singularDrift`, `Papers.arxiv_2405_08736.variableMesh`, `Papers.arxiv_2405_08736.variableStep`, `Papers.arxiv_2405_08736.forwardEulerPair`, `Papers.arxiv_2405_08736.rpow_one_add_le_exp`, `Papers.arxiv_2405_08736.discrete_gronwall_geometric`, `Papers.arxiv_2405_08736.abs_drift_sub_le`, `Papers.arxiv_2405_08736.abs_localTruncPos_le`, `Papers.arxiv_2405_08736.abs_localTruncVel_le`, `Papers.arxiv_2405_08736.eulerSingular_uniform_convergence`, `Papers.arxiv_2405_08736.eulerSingular_witness_nonlinear`, `Papers.arxiv_2405_08736.eulerSingular_witness_quad` |
| Paper umbrella | `Papers/arxiv_2405_08736.lean` | Re-exports all three modules |
