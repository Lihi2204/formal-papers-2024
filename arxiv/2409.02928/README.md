# A note on exact results for Burgers-like equations involving Laguerre derivatives

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giuseppe Dattoli, Riccardo Droghei, and Roberto Garra,
*A note on exact results for Burgers-like equations involving Laguerre derivatives*
(`arXiv:2409.02928v1`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Dispersion relation in Remark 2.2 (eqs. (2.16)–(2.17))**:
   - **Compiled source statement**: For the higher-power Laguerre Burgers-like equation (eq. (2.16))
     $$-{}_L\widehat{D}_t u + \left(\frac{2 u_x}{u}\right)^n u_x - u_{xx} = 0, \quad n \ge 2,$$
     the source states in eq. (2.17) that $u(x, t) = R e^{k x} C_0(r t)$ is a solution under the algebraic condition $r = 2 k^{n + 1} - k^2$.
   - **Note**: Because $u_x = k u$, one has $(2 u_x / u)^n u_x = (2 k)^n (k u) = 2^n k^{n + 1} u$, whereas $-{}_L\widehat{D}_t u = -r u$ and $-u_{xx} = -k^2 u$. Hence the PDE residual is $(-r + 2^n k^{n + 1} - k^2) u$, which vanishes if and only if $r = 2^n k^{n + 1} - k^2$ rather than $r = 2 k^{n + 1} - k^2$ (the two expressions agree only when $n = 1$).
   - **Counterexample and formalization**:
     - `Papers.arxiv_2409_02928.powerBurgers_printed_dispersion_counterexample` (`Papers/arxiv_2409_02928/BurgersLaguerre.lean`) evaluates the printed formula at $n = 2$, $k = 1$, $R = 1$, $x = 0$, $t = 0$, giving $r = 2(1)^3 - 1^2 = 1$ and $u(x, t) = e^x C_0(t)$, which produces a nonzero PDE residual equal to $2 \ne 0$.
     - `Papers.arxiv_2409_02928.powerBurgers_tricomi_solution` (`Papers/arxiv_2409_02928/BurgersLaguerre.lean`) proves that $u(x, t) = R e^{k x} C_0(r t)$ solves eq. (2.16) for all $n \in \mathbb{N}$ (and in particular all $n \ge 2$) under the amended condition $r = 2^n k^{n + 1} - k^2$.

2. **Parameter condition $\nu > \alpha - \beta$ in Example 2 (eqs. (2.11)–(2.13))**:
   - **Source omission**: In Example 2, `main.tex` states the eigenvalue identity eq. (2.11) and the hyper-Bessel Burgers solution eqs. (2.12)–(2.13) for $\alpha, \beta \in (0, 1)$ without specifying a domain condition on $\nu$.
   - **Note**: Evaluating the outer Caputo derivative ${}^C D_{0^+}^\beta$ on the lowest term $s^{\beta - \alpha + \nu}$ of $s^\nu {}^C D_{0^+}^\alpha \mathcal{W}_{\alpha,\beta,\nu}(w s^\beta)$ requires the exponent $\beta - \alpha + \nu > 0$, i.e., $\nu > \alpha - \beta$; when $\nu \le \alpha - \beta$ (which can occur even for $\nu > 0$), the eigenvalue identity fails.
   - **Formalization**: `Papers.arxiv_2409_02928.hyperBesselDeriv_hyperBesselW_mul_rpow` and `Papers.arxiv_2409_02928.hyperBesselBurgers_solution` (`Papers/arxiv_2409_02928/HyperBesselFractional.lean`) include the sharp hypothesis `hν : α - β < ν`.

3. **Positive-half-line domain and sign-factor repair in Section 4 (eqs. (4.1)–(4.5))**:
   - **Source formulation**: Section 4 presents formal open-problem lowering identities for fractional Laguerre monomials using $(-1)^\beta$ and $(-x)^n$ / $(-x)^{\beta n}$ under $\nu > 0$.
   - **Note**: On $\mathbb{R}$, non-integer powers $(-x)^{\beta n}$ and $(-1)^\beta$ are multi-valued or sign-inconsistent for $\beta \in (0, 1)$ (since $(-1)^\beta (-1)^n \ne (-1)^{n - \beta}$), and eq. (4.4) degenerates at $n = 1$ when $\beta + \nu \le \alpha$.
   - **Formalization**: `Papers.arxiv_2409_02928.fracLaguerreMonomial`, `Papers.arxiv_2409_02928.fracHyperLaguerreMonomial`, `Papers.arxiv_2409_02928.hyperBesselDeriv_fracLaguerreMonomial`, and `Papers.arxiv_2409_02928.hyperBesselDeriv_fracHyperLaguerreMonomial` (`Papers/arxiv_2409_02928/HyperBesselFractional.lean`) formalize the single-valued real lowering identities on the positive half-line $x > 0$ without the $(-1)^\beta$ and minus-sign factors, under the sharp conditions `hν : α - 1 < ν` for eq. (4.2) (covering all $\nu > 0$ when $\alpha < 1$, including the $\beta = \nu = \alpha$ specialization) and `hν : α - β < ν` for eq. (4.4).

## Source & Attribution

- **Title**: *A note on exact results for Burgers-like equations involving Laguerre derivatives*
- **Author(s)**: Giuseppe Dattoli, Riccardo Droghei, Roberto Garra
- **Copyright**: Copyright © 2024 Giuseppe Dattoli, Riccardo Droghei, Roberto Garra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02928 (`arXiv:2409.02928v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2409_02928/TricomiLaguerre.lean`](Papers/arxiv_2409_02928/TricomiLaguerre.lean): Section 1 operational calculus foundations — the Laguerre derivative ${}_L\widehat{D}_x = -\partial_x(x\partial_x)$ and its iterates ${}_L\widehat{D}_x^m = (-1)^m \partial_x^m(x^m \partial_x^m)$ (eq. (1.14)), the zeroth-order Tricomi function $C_0(x) = \sum_{r=0}^\infty (-1)^r x^r / (r!)^2$, its Bessel-$J_0$ identity $C_0(x) = J_0(2\sqrt{x})$ for $x \ge 0$ (eq. (1.3)), the eigenvalue equation ${}_L\widehat{D}_x C_0(\lambda x) = \lambda C_0(\lambda x)$ (eq. (1.4)), two-variable Laguerre polynomials $L_n(x, y)$ (eq. (1.2)), their exponential generating function $\sum_{n=0}^\infty \frac{t^n}{n!} L_n(x, y) = e^{yt} C_0(xt)$ (eq. (1.1)), operational expansion $L_n(x, y) = \sum_{k=0}^n \frac{y^k}{k!} {}_L\widehat{D}_x^k l_n(x)$ (eq. (1.9)), and lowering identities on $l_n(x) = (-x)^n / n!$ (eq. (1.13)).
- [`Papers/arxiv_2409_02928/BurgersLaguerre.lean`](Papers/arxiv_2409_02928/BurgersLaguerre.lean): Sections 2 and 3 exact separation-of-variables solutions — Wazwaz's classical Burgers-like equation ($r = k^2$, eqs. (2.2)–(2.3)), the Laguerre Burgers-like equation (eqs. (2.4)–(2.5)), Proposition 2.1 (eqs. (2.6)–(2.7)) for general scalar-homogeneous linear time operators $\widehat{O}_t$, the third-order generalized Burgers-like equation (eqs. (2.14)–(2.15)), Remark 2.2 (eqs. (2.16)–(2.17)) higher-power Burgers-like equation under the repaired dispersion relation $r = 2^n k^{n + 1} - k^2$ together with a counterexample to the printed formula $r = 2 k^{n + 1} - k^2$, Korteweg–de Vries-like equations under $r = k^3$ (eqs. (2.18)–(2.20)), and Section 3 variable-coefficient Burgers equations (eqs. (3.1)–(3.2) and Proposition 3.1, eqs. (3.3)–(3.4)).
- [`Papers/arxiv_2409_02928/FractionalLaguerre.lean`](Papers/arxiv_2409_02928/FractionalLaguerre.lean): Section 2 fractional examples and hyper-Bessel function — the Caputo fractional derivative eigenvalue identity ${}^C D_{0^+}^\alpha E_\alpha(w t^\alpha) = w E_\alpha(w t^\alpha)$ for $\alpha \in (0, 1)$ and $t > 0$, exact one-parameter Mittag-Leffler solutions $u(x, t) = R e^{kx} E_\alpha(-r t^\alpha)$ to the time-fractional Burgers-like equation (Example 1, eqs. (2.8)–(2.10), $r = k^2$) and time-fractional KdV-like equation (eq. (2.20), $r = k^3$), the 3-parameter hyper-Bessel operator ${}_t\hat{D}_{\alpha,\beta,\nu}$ and multi-index special function $\mathcal{W}_{\alpha,\beta,\nu}$ (Example 2, eqs. (2.11)–(2.13)), absolute convergence of its power series, and the reduction $\mathcal{W}_{1,1,1}(t) = C_0(-t)$.
- [`Papers/arxiv_2409_02928/HyperBesselFractional.lean`](Papers/arxiv_2409_02928/HyperBesselFractional.lean): Example 2 eigenvalue identity ${}_t\hat{D}_{\alpha,\beta,\nu} \mathcal{W}_{\alpha,\beta,\nu}(w t^\beta) = w \mathcal{W}_{\alpha,\beta,\nu}(w t^\beta)$ (eq. (2.11)) and exact hyper-Bessel Burgers solution $u(x, t) = R e^{kx} \mathcal{W}_{\alpha,\beta,\nu}(-r t^\beta)$ under $r = k^2$ (eqs. (2.12)–(2.13)), together with the Section 4 positive-half-line fractional Laguerre monomial lowering formulas (eqs. (4.2)–(4.5)).

## Scope & Formalization Notes

- Every definition, proposition, example, remark, and equation in Sections 1–4 of `arXiv:2409.02928v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- For rational nonlinearities involving division by $u$ or $u_{xx}$ (eqs. (2.2), (2.4), (2.6), (2.8), (2.12), (2.14), (2.16), (2.18), (2.20)), both the explicit nonvanishing hypotheses ($R \ne 0$, $f(-rt) \ne 0$, $k \ne 0$) and cleared-denominator polynomial forms (for eqs. (2.4) and (2.6)) are proved.
- In Section 4 (eqs. (4.2)–(4.5)), non-integer real powers $x^{\beta n}$ are formalized on the positive half-line $(0, \infty)$ where real fractional powers are single-valued.
- See `## Formalization Notes` for the algebraic dispersion-relation correction in Remark 2.2 (eqs. (2.16)–(2.17)), the sharp $\nu > \alpha - \beta$ parameter condition in Example 2 (eqs. (2.11)–(2.13)), and the positive-half-line repair with sharp parameter bounds in Section 4 (eqs. (4.1)–(4.5)).
