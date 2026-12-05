# Dynamical Behaviors of the Special Fractional-Order Chen–Lee System

Lean 4 formalization of Mihai Ivan, *"Dynamical behaviors of the special fractional-order Chen-Lee system"* (`arXiv:2408.08140v1`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following two statement discrepancies were identified while formalizing Mihai Ivan, *"Dynamical behaviors of the special fractional-order Chen-Lee system"* (`arXiv:2408.08140v1`):

### 1. Theorem 4.2(ii) (Section 4.1, page 6)

- **Source location**: Section 4.1, Theorem 4.2(ii) and its proof (`arXiv:2408.08140v1`, lines 361 and 378 of the source `.tex` file).
- **Statement in source**: Under the assumptions $k < 0$, $\Delta = (a + c)^2 - \frac{4}{3}m^2 > 0$, $m \ne 0$, and $ac < 0$, Theorem 4.2(ii) states that $e_2^m = (0, m, 0)$ is unstable for all $m \in (-\sqrt{3ac}, \sqrt{3ac})$ and $q \in (0, 1)$, arguing in the proof that $\lambda_2 > 0$ and $\lambda_3 > 0$ for all $a, c \in \mathbb{R}^*$ with $ac < 0$.
- **Note**:
  1. When $ac < 0$, the quantity $3ac$ is negative and has no real square root; the $\Delta > 0$ condition with $m \ne 0$ is instead $0 < |m| < \frac{|a + c|\sqrt{3}}{2}$ (while $\lambda_2 \lambda_3 = \frac{1}{3}m^2 - ac > 0$ holds for all $m \in \mathbb{R}$).
  2. Even on the $\Delta > 0$ interval $0 < |m| < \frac{|a + c|\sqrt{3}}{2}$, the positive product $\lambda_2 \lambda_3 = \frac{1}{3}m^2 - ac > 0$ implies only that the real roots $\lambda_2$ and $\lambda_3$ share the same sign, namely the sign of $\lambda_2 + \lambda_3 = a - c$. When $a > c$ (so $a > 0 > c$), both $\lambda_2, \lambda_3 > 0$ and $e_2^m$ is indeed unstable; however, when $a < c$ (so $a < 0 < c$), both $\lambda_2, \lambda_3 < 0$, so all three eigenvalues $\lambda_1 = k < 0$, $\lambda_2 < 0$, and $\lambda_3 < 0$ are strictly negative and $e_2^m$ is asymptotically stable for all $q \in (0, 1)$.
- **Formalized counterexample**: `Papers.arxiv_2408_08140.theorem4_2_ii_counterexample` in `Papers/arxiv_2408_08140/ControlStability.lean` instantiates the standing hypotheses at $a = -2$, $c = 1$, $k = -1$, and $m = \frac{1}{2}$ (so $ac = -2 < 0$, $k < 0$, $m \ne 0$, and $\Delta = (-2 + 1)^2 - \frac{4}{3}(\frac{1}{4}) = \frac{2}{3} > 0$) and proves that $e_2^{1/2} = (0, \frac{1}{2}, 0)$ is Matignon asymptotically stable (and not unstable) for every $q \in (0, 1)$.
- **Amended formal statements**: For $k < 0$, $ac < 0$, and $0 < |m| < \frac{|a + c|\sqrt{3}}{2}$, `Papers.arxiv_2408_08140.theorem4_2_ii_repaired_unstable` proves Matignon instability when $a > c$, and `Papers.arxiv_2408_08140.theorem4_2_ii_repaired_asympStable` proves Matignon asymptotic stability when $a < c$, for all $q \in (0, 1)$.

### 2. Matrix Form in Equation `(13)` (Section 3.1, page 4)

- **Source location**: Section 3.1, Equation `(13)` (`arXiv:2408.08140v1`, lines 205–220 of the source `.tex` file).
- **Statement in source**: The special fractional-order Chen–Lee system `(12)` is written in matrix form as $D_t^q x(t) = x^1(t) A x(t) + B x(t)$ with
  $$A = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & \frac{1}{3} & 0 \end{pmatrix}, \qquad B = \begin{pmatrix} a & 0 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & -c \end{pmatrix}.$$
- **Note**: Expanding $x^1 A x + B x$ gives $(a x^1,\, x^1 x^3 + x^1,\, \frac{1}{3} x^1 x^2 - c x^3)^T$, which omits the quadratic term $-x^2 x^3$ in the first coordinate and adds an extraneous linear term $+x^1$ in the second coordinate (from the $(2, 1)$ entry $1$ in $B$).
- **Formalized counterexample**: `Papers.arxiv_2408_08140.specialChenLeeVec_ne_paper_matrix_form` in `Papers/arxiv_2408_08140/ChenLeeSystem.lean` evaluates both sides at $a = 1$, $c = 1$, and $x = (1, 1, 1)^T$, showing $x^1 A x + B x = (1, 2, -\frac{2}{3})^T \ne (0, 1, -\frac{2}{3})^T = f(x)$.
- **Amended formal statement**: `Papers.arxiv_2408_08140.specialChenLeeVec_eq_matrix_form` proves $f(x) = x^1 A x + x^3 A_3 x + B_0 x$ for all $a, c \in \mathbb{R}$ and $x \in \mathbb{R}^3$, where $A_3$ has $(1, 2)$ entry $-1$ (and $0$ elsewhere) and $B_0 = \mathrm{diag}(a, 0, -c)$.

## Source & Attribution

- **Title**: *Dynamical behaviors of the special fractional-order Chen-Lee system*
- **Author(s)**: Mihai Ivan
- **Copyright**: Copyright © 2024 Mihai Ivan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08140 (`arXiv:2408.08140v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The special fractional-order Chen–Lee system of fractional order $q \in (0, 1)$ with real parameters $a, c \in \mathbb{R}$ ($ac \ne 0$) is obtained from the fractional Chen–Lee system by setting the second linear damping parameter $b = 0$:

$$D_t^q x^1(t) = -x^2(t) x^3(t) + a x^1(t), \qquad D_t^q x^2(t) = x^1(t) x^3(t), \qquad D_t^q x^3(t) = \frac{1}{3} x^1(t) x^2(t) - c x^3(t).$$

This formalization covers the analytical foundations, well-posedness, equilibrium classification, Matignon spectral stability and feedback stabilization, and fractional Euler discretization across Sections 2–5 of the preprint:

1. **Fractional Calculus & Well-Posedness (Section 2)**: Left-sided Riemann–Liouville fractional integrals and Caputo fractional derivatives of order $q \in (0, 1)$, equivalence between classical Caputo solutions and Caputo–Volterra integral equations, local existence and uniqueness of nonlinear Caputo–Volterra solutions via Banach's contraction mapping theorem, uniqueness via weakly singular fractional Grönwall inequalities, and Matignon's spectral stability criteria together with real-eigenvalue stability and instability tests.
2. **The Special Fractional-Order Chen–Lee System (Section 3)**: Definition of the vector field on $\mathbb{R}^3$, repaired bilinear-plus-linear matrix decomposition, local existence and uniqueness of initial-value solutions on closed coordinate boxes around any $x_0 \in \mathbb{R}^3$, complete characterization of the equilibrium line $E_2 = \{e_2^m = (0, m, 0) \mid m \in \mathbb{R}\}$ for $ac \ne 0$, Jacobian characteristic polynomial computation, and Matignon instability of every $e_2^m \in E_2$ for all $q \in (0, 1)$.
3. **Feedback Stabilization (Section 4)**: Linear feedback control $k(x^2 - m)$ targeting $e_2^m$, full spectral stability and instability classification at $e_0 = (0, 0, 0)$ (Theorem 3) and at $e_2^m$ with $m \ne 0$ (Theorem 4, including the critical fractional order $q_2 = \frac{2}{\pi}\arctan(\sqrt{-\Delta}/(a - c))$ and the sign-corrected analysis when $ac < 0$), and formal verification of all parameter sets in Examples 1 and 2.
4. **Tempered Volterra Formulation & First Fractional Euler Scheme (Section 5)**: Weighted Riemann integrals with the exponentially tempered El-Nabulsi kernel $g_t^q(s) = \frac{1}{\Gamma(q)}(t - s)^{q - 1} e^{-\rho(t - s)}$, exact reduction to the Riemann–Liouville integral at $\rho = 0$, Caputo–Volterra equivalence on $[t_0, \tau]$ at $\rho = 0$, the first fractional Euler recurrence, and explicit initial-step evaluations for Example 3.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2408_08140.lean` | Re-exports all four paper modules |
| Section 2 (Preliminaries, Eq. `(1)`–`(10)`, Def. 1, Thm. 1, Prop. 1, Lem. 1) | `Papers/arxiv_2408_08140/Preliminaries.lean` | `IsCaputoVolterraSolOn`, `IsCaputoClassicalSolOn`, `IsCaputoClassicalSolOn.isCaputoVolterraSolOn`, `eqOn_of_isCaputoVolterraSolOn`, `exists_unique_caputoVolterraSolOn`, `IsEquilibriumPoint`, `jacobianMatrix`, `IsMatignonAsymptoticallyStable`, `IsMatignonLocallyStable`, `IsMatignonUnstable`, `isMatignonUnstable_of_nonneg_real_root`, `isMatignonAsymptoticallyStable_of_neg_real_roots` |
| Section 3 (Special Chen–Lee system, Eq. `(11)`–`(14)`, Thm. 2, Prop. 2–3) | `Papers/arxiv_2408_08140/ChenLeeSystem.lean` | `chenLeeVec`, `specialChenLeeVec`, `specialChenLeeMatA`, `specialChenLeeMatB`, `specialChenLeeVec_ne_paper_matrix_form`, `specialChenLeeVec_eq_matrix_form`, `closedBox3`, `exists_unique_specialChenLee_sol`, `specialChenLeeEquilibrium`, `isEquilibriumPoint_specialChenLeeVec_iff`, `specialChenLeeJacobian`, `charpoly_specialChenLeeJacobian_equilibrium`, `specialChenLee_equilibrium_unstable` |
| Section 4 (Stabilization & Examples 1–2, Eq. `(15)`, Thm. 3–4) | `Papers/arxiv_2408_08140/ControlStability.lean` | `controlledSpecialChenLeeVec`, `controlledSpecialChenLeeJacobian`, `theorem3_1_i`, `theorem3_1_ii`, `theorem3_2`, `chenLeeDiscriminant`, `chenLeeCriticalOrder`, `theorem4_1_i`, `theorem4_1_ii_a_asymp`, `theorem4_1_ii_a_stable`, `theorem4_1_ii_b`, `theorem4_2_i`, `theorem4_2_ii_repaired_unstable`, `theorem4_2_ii_repaired_asympStable`, `theorem4_2_ii_counterexample`, `theorem4_3`, `example1_1`, `example1_2`, `example2_1`, `example2_2`, `example2_3` |
| Section 5 (Numerical integration & Example 3, Eq. `(16)`–`(24)`, Rem. 2) | `Papers/arxiv_2408_08140/NumericalIntegration.lean` | `weightedRiemannIntegral`, `elNabulsiKernel`, `elNabulsiIntegral`, `elNabulsiIntegral_zero_eq_riemannLiouvilleIntegral`, `IsWeightedVolterraSolOn`, `IsShiftedCaputoClassicalSolOn`, `isShiftedCaputoClassicalSolOn_iff_isWeightedVolterraSolOn_zero`, `firstFractionalEulerStep`, `firstFractionalEulerIter`, `elNabulsiEulerIter`, `example3_step_zero`, `example3_step_one` |
