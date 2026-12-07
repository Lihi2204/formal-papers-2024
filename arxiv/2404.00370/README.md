# Inverse Optimal Cardano–Lyapunov Feedback for PDEs with Convection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Belhadjoudja, Krstić, Maghenem, and Witrant, *"Inverse Optimal Cardano-Lyapunov Feedback for PDEs with Convection"* (`arXiv:2404.00370v1`, `inverse_opt_V2.tex`).

## Formalization Notes

Formalized source: Belhadjoudja, Krstić, Maghenem, and Witrant, *"Inverse Optimal Cardano-Lyapunov Feedback for PDEs with Convection"*, `arXiv:2404.00370v1` (`inverse_opt_V2.tex`).

### 1. Section 1.3, Example 4 (eq. (403)–(404)): Factor of $m^2$ vs. $m$ in $R_q^{-1}$

#### Source Location
- `arXiv:2404.00370v1`, `inverse_opt_V2.tex`, Section 1.3 (*Examples*), Example 4, eq. (401)–(404), lines 399–405.

#### Discrepancy Description
In Theorem 1.2 (eq. (281)–(288), lines 281–288), for any control system admitting a CLF $V$ with quadratic derivative $\dot{V}(u) = \phi(u) + \beta(u) v - v^2$ and $m \ge 2$, the cost functional
$$\mathcal{J}_q := \int_0^\infty \left(L_q + R_q(\beta - v)^2 v^2\right) dt$$
is minimized by both $v = \kappa_q^*(u)$ and $v = \beta(u) - \kappa_q^*(u)$ with minimum value $\mathcal{J}_q^* = 2m V(u(0))$, where
$$L_q(u) := -2m\left(\phi - R_q^{-1}\right) + m(m - 2) R_q^{-1}, \qquad R_q(u)^{-1} := m\theta(u) = m(|\phi(u)| + \alpha(V(u))).$$

In Section 1.3, Example 4 (eq. (403)–(404), lines 403–404) for the linear convective PDE
$$u_t = \epsilon u_{xx} - u_x + \mathcal{R}(u), \qquad x \in (0, 1), \quad u(0) = v, \quad u(1) = 0,$$
with exponentially weighted $L^2$ CLF $V(u) := \int_0^1 e^{-\frac{2}{\epsilon}x} u^2\,dx$, the printed display writes
$$R_q^{-1} := m^2 \left[\left|\frac{2}{\epsilon} V + 2\int_0^1 e^{-\frac{2}{\epsilon}x} u\mathcal{R}(u)\,dx - 2\epsilon \int_0^1 e^{-\frac{2}{\epsilon}x} u_x^2\,dx\right| + \alpha(V)\right] = m^2(|\phi(u)| + \alpha(V(u))),$$
containing an extra factor of $m$ ($m^2$ instead of $m$) compared to Theorem 1.2's $R_q^{-1} = m\theta(u)$ in eq. (286).

#### Formal Counterexample and Amended Statement
In [`Papers/arxiv-2404.00370/LinearConvectionExample.lean`](Papers/arxiv_2404_00370/LinearConvectionExample.lean), theorem `Papers.arxiv_2404_00370.example_three_explicit_pde_solution_and_erratum` constructs an explicit classical PDE trajectory on `C1RightZero` satisfying all standing and local assumptions of Example 4 and Theorem 1.2:
- Parameters and operators: $\epsilon = 1$, $m = 2$, $c_V := \int_0^1 e^{-2x}(1 - x^2)^2\,dx > 0$, linear $\mathcal{K}_\infty$ function $\alpha(r) := \frac{1}{8 c_V} r$, and continuous linear operator
  $$\mathcal{R}(w)(x) := w(0)\left(-\frac{9}{16 c_V}(1 - x^2) + 2(1 - x)\right).$$
- Classical trajectory: $u(t)(x) := \exp\left(-\frac{9}{16 c_V}\max t 0\right)(1 - x^2) \in \mathrm{C1RightZero}$ with boundary input $v(t) := u(t)(0) = \kappa_q^*(u(t))$ solves $u_t = u_{xx} - u_x + \mathcal{R}(u)$ identically on $(0, \infty) \times (0, 1)$ with $V(u(0)) = c_V > 0$ and $V(u(t)) \to 0$.
- Cost comparison:
  - Under Theorem 1.2's definition $R_q^{-1} = m(|\phi| + \alpha(V))$ (amended statement `Papers.arxiv_2404_00370.example_three_linear_convection_clf`), the trajectory attains the exact minimum cost
    $$\mathcal{J}_q(u, v) = \mathrm{ENNReal.ofReal}(4 c_V) = 2m V(u(0)).$$
  - Under the printed formula $R_{q,\mathrm{print}}^{-1} = m^2(|\phi| + \alpha(V))$ from eq. (403)–(404), the cost functional evaluates to
    $$\mathcal{J}_{q,A}(u, v) = \mathrm{ENNReal.ofReal}\!\left(\frac{28}{9} c_V\right) \neq \mathrm{ENNReal.ofReal}(4 c_V)$$
    when retaining Theorem 1.2's $L_q$ (Reading A), and to
    $$\mathcal{J}_{q,B}(u, v) = \mathrm{ENNReal.ofReal}\!\left(\frac{44}{9} c_V\right) \neq \mathrm{ENNReal.ofReal}(4 c_V)$$
    when substituting $R_{q,\mathrm{print}}^{-1}$ consistently into eq. (401)–(402) as well (Reading B).

## Source & Attribution

- **Title**: *Inverse Optimal Cardano-Lyapunov Feedback for PDEs with Convection*
- **Author(s)**: Mohamed Camil Belhadjoudja, Miroslav Krstic, Mohamed Maghenem, Emmanuel Witrant
- **Copyright**: Copyright © 2024 Mohamed Camil Belhadjoudja, Miroslav Krstic, Mohamed Maghenem, Emmanuel Witrant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00370 (`arXiv:2404.00370v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled mathematical results in `arXiv:2404.00370v1` (stopping strictly at `\end{document}` and excluding `%`-commented draft blocks and `\begin{comment}...\end{comment}` blocks) are formalized **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Abstract CLF Inverse Optimality (Sections 1.1, 1.2, and 2)**:
  - Unscaled Cardano–Lyapunov and quadratic CLF stabilization laws ($\kappa_c$ and $\kappa_q$).
  - **Theorem 1.1**: Asymptotic stabilization, continuity, origin vanishing, and almost-everywhere unique inverse optimality of $\kappa_c^*(u) = m \kappa_c(\phi(u), \beta(u)/m^2, V(u))$ ($m \ge 2$) for depressed-cubic CLFs $\dot{V} = \phi(u) + \beta(u) v + v^3$, with minimum cost $\mathcal{J}_c^* = 2m V(u(0))$.
  - **Theorem 1.2**: Asymptotic stabilization, continuity, and inverse optimality of both quadratic roots $\kappa_q^*(u) = m \kappa_q(\phi(u), \beta(u)/m, V(u))$ and $\beta(u) - \kappa_q^*(u)$ ($m \ge 2$) for quadratic CLFs $\dot{V} = \phi(u) + \beta(u) v - v^2$, with common minimum cost $\mathcal{J}_q^* = 2m V(u(0))$ and complete almost-everywhere characterization of all minimizers.
  - **Remark 1 & Remark 2**: Origin degeneracy ($L_c(0) = L_q(0) = 0$, $R_c(0) = R_q(0) = +\infty$), off-origin positivity/finiteness, joint positive definiteness of the stage Lagrangians $\mathscr{L}_c, \mathscr{L}_q$, infinite control penalty at zero state, and asymptotic decay $R_c(u), R_q(u) \to 0$ as $V(u) \to +\infty$.
- **Minimum-Modulus Switching Control (Section 3)**:
  - Explicit square-root branch representations and rationalized closed-form formula for the switching feedback $\kappa_s^*(u)$.
  - Strict input-modulus reduction $|\kappa_s^*(u)| = \min\{|\kappa_q^*(u)|, |\beta(u) - \kappa_q^*(u)|\}$ off the switching surface $\{\beta = 0\}$.
  - Continuity away from $\{\beta = 0\}$, jump discontinuity along $\{\beta = 0\}$, and exact invariance of the stage control penalty, CLF dissipation, and minimum cost $\mathcal{J}_q^* = 2m V(u(0))$.
- **Dirichlet-Actuated Convective PDE Examples on $C^1([0, 1], \mathbb{R})$ (Sections 1.1 and 1.3)**:
  - Modeled on the Banach subspace `C1RightZero` of $C^1([0, 1], \mathbb{R})$ spatial profiles vanishing at $x = 1$, with global $C^1(\mathbb{R}, \mathbb{R})$ extensions, Leibniz differentiation under $\int_0^1$, and spatial integration by parts.
  - **Example 1**: Generalized Burgers' equation $u_t = \epsilon u_{xx} - (u^2)_x + \mathcal{R}(u)$ with $V(u) = \frac{3}{4}\int_0^1 u^2\,dx$ and an explicit closed-loop classical PDE trajectory witness attaining $\mathcal{J}_c(u, v) = \mathrm{ENNReal.ofReal}(9/10) = 2m V(u(0))$.
  - **Example 2**: Counter-convective PDE $u_t = \epsilon u_{xx} + u_x + \mathcal{R}(u)$ with $V(u) = \int_0^1 u^2\,dx$ and switching inverse optimality.
  - **Example 4**: Linear convective PDE $u_t = \epsilon u_{xx} - u_x + \mathcal{R}(u)$, proving that the unweighted $L^2$ norm fails the CLF property while the weighted $L^2$ norm $V(u) = \int_0^1 e^{-\frac{2}{\epsilon}x} u^2\,dx$ is a quadratic CLF under Theorem 1.2's repaired weight $R_q^{-1} = m(|\phi| + \alpha(V))$, together with an explicit classical PDE trajectory disproving the printed $R_q^{-1} = m^2(|\phi| + \alpha(V))$ weight in eq. (403)–(404) (see `## Formalization Notes`).

## Module Organization

| File | Description |
|:--- |:--- |
| [`Papers/arxiv-2404.00370.lean`](Papers/arxiv_2404_00370/) | Root export umbrella for the formalization |
| [`MainResults.lean`](Papers/arxiv_2404_00370/MainResults.lean) | Section 1.1 unscaled laws, Theorem 1.1, Theorem 1.2, Remark 1, and Remark 2 |
| [`SwitchingControl.lean`](Papers/arxiv_2404_00370/SwitchingControl.lean) | Section 3 switching controller $\kappa_s^*$, effort reduction, regularity, and cost invariance |
| [`SpatialCarrier.lean`](Papers/arxiv_2404_00370/SpatialCarrier.lean) | Banach state space `C1RightZero`, $C^1$ extensions, Leibniz rule, and integration by parts |
| [`PDEExamples.lean`](Papers/arxiv_2404_00370/PDEExamples.lean) | Examples 1 and 2 on `C1RightZero` plus explicit Burgers PDE trajectory witness |
| [`LinearConvectionExample.lean`](Papers/arxiv_2404_00370/LinearConvectionExample.lean) | Example 4 on `C1RightZero`, weighted $L^2$ CLF, and explicit PDE counterexample |
