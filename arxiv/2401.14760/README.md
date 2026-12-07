# New Links Between Invariant Dynamical Structures and Uncertainty Quantification (`arXiv:2401.14760v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, dynamical-system properties, invariant-manifold characterizations, asymptotic expansions, and singular-feature alignment theorem in Guillermo García-Sánchez, Ana Maria Mancho, Makrina Agaoglou, and Stephen Wiggins, *New links between invariant dynamical structures and uncertainty quantification* (`arXiv:2401.14760v1`, `P25.tex`).

## Formalization Notes

The notes below record minor formula discrepancies and implicit boundary conditions encountered when formalizing Guillermo García-Sánchez, Ana Maria Mancho, Makrina Agaoglou, and Stephen Wiggins, *New links between invariant dynamical structures and uncertainty quantification* (`arXiv:2401.14760v1`, `P25.tex`).

### 1. Sign of Odd-Order Terms in the Taylor Expansion for $a > 0$ (Appendix, Line 436)

- **Source location**: `P25.tex`, Appendix, unnumbered display between Eqs. `\eqref{dominant abs unstable}` (line 436).
- **Statement in source**: For $a > 0$ and $\omega < a$, the source writes
  $$|\omega - a|^p = (-\omega + a)^p = a^p + p\omega a^{p-1} + \frac{1}{2}(p-1)p\omega^2 a^{p-2} + \frac{1}{6}(p-2)(p-1)p\omega^3 a^{p-3} + O(\omega^4).$$
- **Discrepancy and formalization note**: Expanding $(a - \omega)^p$ in powers of $+\omega$ around $\omega = 0$ produces minus signs on the odd-order terms:
  $$(a - \omega)^p = a^p - p\omega a^{p-1} + \frac{1}{2}(p-1)p\omega^2 a^{p-2} - \frac{1}{6}(p-2)(p-1)p\omega^3 a^{p-3} + O(\omega^4).$$
  The $O(\omega)$ remainder conclusion in the following line (`a^p + O(\omega)`) remains valid.
- **Lean counterexample**: `Papers.arxiv_2401_14760.erratum_taylor_pos_sign_counterexample` in `Papers/arxiv_2401_14760/AppendixAsymptotics.lean` verifies that at $a = 1$, $p = 1/2$, and $\omega = 1/4$, $|\omega - a|^p = \sqrt{3/4} < 1$, whereas $a^p + p\omega a^{p-1} = 9/8 > 1$.

### 2. Implicit Nonzero Target Coordinate $x^* \neq 0$ in the $O(e^{-\lambda\tau})$ First-Term Remainder (Appendix, Lines 422–450)

- **Source location**: `P25.tex`, Appendix, lines 422–450 (`a < 0` and `a > 0` cases for $a = x^*/x_1$).
- **Statement in source**: The case analysis divides into $a < 0$ and $a > 0$ and concludes $|x_1|^p |\omega - a|^p = |x^*|^p + O(|x_1|^p e^{-\lambda\tau})$ as $\tau \to +\infty$.
- **Discrepancy and formalization note**: The case $a = 0$ (i.e., $x^* = 0$) is omitted. When $x^* = 0$ and $0 < p < 1$, $|x_1 e^{-\lambda\tau} - x^*|^p - |x^*|^p = |x_1|^p e^{-\lambda p\tau}$, which decays at rate $e^{-\lambda p\tau}$ rather than $O(e^{-\lambda\tau})$, though it still converges to $0$ as $\tau \to +\infty$. In `Papers/arxiv_2401_14760/AppendixAsymptotics.lean`, `saddleBackwardUQ_firstTerm_isBigO` explicitly assumes `xStar ≠ 0`, while `tendsto_saddleBackwardUQ_sub_leading` handles both `xStar = 0` and `xStar ≠ 0`.
- **Lean counterexample**: `Papers.arxiv_2401_14760.erratum_zero_target_decay_counterexample` in `Papers/arxiv_2401_14760/AppendixAsymptotics.lean` proves that for $x_1 = 1$, $x^* = 0$, $\lambda = 1$, and $p = 1/2$, the ratio $(|x_1 e^{-\lambda\tau} - x^*|^p - |x^*|^p) / e^{-\lambda\tau} = e^{\tau/2}$ diverges to $+\infty$ as $\tau \to +\infty$.

### 3. Boundary Value on $y_1 = 0$ and Finite-$\tau$ Shift of the Singular Locus (Appendix, Lines 480–483)

- **Source location**: `P25.tex`, Appendix, Eq. `\eqref{luqapp1}` (line 480) and concluding discussion (line 483).
- **Statement in source**: Eq. `\eqref{luqapp1}` approximates $L_{BUQ}(\mathbf{X}_1, t_1, \tau, p) \approx |x^*|^p + |y_1|^p e^{\lambda\tau p}$ (derived under $y_1 \neq 0$), and line 483 identifies $y = 0$ as a singular feature of $L_{BUQ}$ for sufficiently large $\tau$.
- **Formalization note**: For $0 < p < 1$ and $y_1 \neq 0$, `tendsto_saddleBackwardUQ_sub_leading` proves that $L_{BUQ}((x_1, y_1), t_1, \tau, p) - (|x^*|^p + |y_1|^p e^{\lambda\tau p}) \to 0$ as $\tau \to +\infty$. At $y_1 = 0$, the exact value of $L_{BUQ}$ is $|x^*|^p + |y^*|^p$ rather than $|x^*|^p$. Furthermore, for finite $\tau > 0$, the exact locus where $y_1 \mapsto L_{BUQ}((x_1, y_1), t_1, \tau, p)$ fails to be differentiable is the shifted horizontal line $y_1 = y^* e^{-\lambda\tau}$ (`not_differentiableAt_saddleBackwardUQ_transversal_iff`), which coincides identically with $W^u(0,0) = \{y_1 = 0\}$ when $y^* = 0$ and converges exponentially to $y_1 = 0$ as $\tau \to +\infty$ (`tendsto_singularLocus_zero`) when $y^* \neq 0$.

### 4. Minor Typographic Omissions in Display Equations (Section 2 Eq. `\eqref{eq:BUQ}` and Section 3 Eq. `\eqref{eq:split}`)

- **Source location**: `P25.tex`, Section 2 Eq. `\eqref{eq:BUQ}` (line 159) and Section 3 Eq. `\eqref{eq:split}` (line 271).
- **Formalization note**: Eq. `\eqref{eq:BUQ}` prints `${\bf X}_0\in \mathbb{R}^n$` in the side condition for $L_{BUQ}({\bf X}_1, t_1, \tau, p)$ (corresponding to ${\bf X}_1 \in \mathbb{R}^n$ in Eq. `\eqref{eq:BUQ2}`), and Eq. `\eqref{eq:split}` omits the Euclidean norm bars `||\cdot||` around $\mathbf{v}(\mathbf{x}(\mathbf{x}_0, t), t)$ when decomposing Eq. `\eqref{eq:Mp_function}` into $M^{(b)} + M^{(f)}$. Both definitions in `Papers/arxiv_2401_14760/Defs.lean` follow the intended mathematical expressions.

## Source & Attribution

- **Title**: *New links between invariant dynamical structures and uncertainty quantification*
- **Author(s)**: Guillermo Garcia-Sanchez, Ana Maria Mancho, Makrina Agaoglou, Stephen Wiggins
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.14760 (`arXiv:2401.14760v1`); DOI: https://doi.org/10.1016/j.physd.2023.133826; Physica D: Nonlinear Phenomena, Volume 453, 2023, 133826
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` without any custom axioms or external axiomatized theorems.

- **Formalized mathematical content (`arXiv:2401.14760v1`, `P25.tex`)**:
  - Forward and backward Lagrangian uncertainty quantification $L_{UQ}$, $L_{BUQ}$, and $L_{BUQ}^{\mathrm{Eucl}}$ (Section 2 Eqs. (2)–(3) and Section 3 Eq. (4)), including non-negativity, vanishing at target states, identification of $L_{BUQ}^{\mathrm{Eucl}}$ with the Euclidean norm on `EuclideanSpace ℝ (Fin n)`, and exact time-reversal duality between $L_{BUQ}$ and $L_{UQ}$.
  - Spherical longitude–latitude ocean surface velocity field and trajectory ODE system (Section 3 Eq. (5)) and total, backward, and forward Lagrangian descriptors $M = M^{(b)} + M^{(f)}$ (Section 3 Eqs. (6)–(7)), including non-negativity and interval additivity.
  - Planar autonomous linear hyperbolic saddle system $\dot{x} = \lambda x$, $\dot{y} = -\lambda y$ ($\lambda > 0$), global existence and uniqueness of integral curves, unique equilibrium at $(0,0)$, flow invariance and asymptotic basin characterizations of the stable and unstable manifolds $W^s(0,0)$ and $W^u(0,0)$, large-$\tau$ convergence of $L_{UQ}$ along $W^s(0,0)$ and $L_{BUQ}$ along $W^u(0,0)$ (and divergence off them), and certified numerical bounds for the two benchmark targets in Section 2 / Figure 3.
  - Full analytical proof from the Appendix (Eqs. (8)–(14)): exact algebraic factorization of $L_{BUQ}$, existence of the backward-time threshold $t_L$, asymptotic remainder bounds for both coordinate terms, leading-order approximation $L_{BUQ} \approx |x^*|^p + |y_1|^p e^{\lambda\tau p}$ as $\tau \to +\infty$ for $0 < p < 1$, non-differentiability in the transversal direction $y_1$ at $y_1 = 0$ along $W^u(0,0)$ for $0 < p \le 1$, and exact characterization of the finite-$\tau$ singular locus $y_1 = y^* e^{-\lambda\tau}$ converging exponentially to $W^u(0,0)$.
- **Non-theorem empirical content**: Section 3 also evaluates $L_{BUQ}$ and $M^{(b)}$ numerically on two empirical oceanographic velocity datasets (CMEMS Global and Med-Currents) for the February 2021 Eastern Mediterranean oil spill (Table 1 and Figures 4–7); those numerical simulations and dataset comparisons are empirical rather than mathematical theorems.

## Module Map

- `Papers/arxiv_2401_14760.lean`: root barrel module re-exporting the formalization.
- `Papers/arxiv_2401_14760/Defs.lean`: definitions of $L_{UQ}$, $L_{BUQ}$, $L_{BUQ}^{\mathrm{Eucl}}$, the linear saddle vector field, flow, and manifolds $W^s(0,0), W^u(0,0)$, spherical surface velocity, and Lagrangian descriptors $M, M^{(b)}, M^{(f)}$.
- `Papers/arxiv_2401_14760/FlowAndUQ.lean`: general metric, time-reversal, spherical ODE, and Lagrangian descriptor decomposition theorems.
- `Papers/arxiv_2401_14760/SaddleManifolds.lean`: linear saddle ODE existence/uniqueness, invariant manifold characterizations, large-$\tau$ limits on/off $W^s(0,0)$ and $W^u(0,0)$, and Figure 3 numerical limit bounds.
- `Papers/arxiv_2401_14760/AppendixAsymptotics.lean`: Appendix algebraic factorization, threshold existence, asymptotic expansions, transversal non-differentiability along $W^u(0,0)$, exact singular locus characterization, and formalization notes/counterexamples.
- `## Formalization Notes`: statement discrepancies and formalization notes for `arXiv:2401.14760v1`.
