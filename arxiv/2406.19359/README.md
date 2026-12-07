# Lommel Functions, Padé Approximants, and Hypergeometric Functions (`arXiv:2406.19359v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Federico Zullo,
*Lommel functions, Padé approximants and hypergeometric functions* (`arXiv:2406.19359v1`,
`math.CA`, 2024-06-27), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

This note records minor discrepancies found in the compiled LaTeX source
(`Lommel_arx.tex`, `arXiv:2406.19359v1`, compiled equations
(1)–(66)) of Federico Zullo, *Lommel functions, Padé approximants and hypergeometric functions*,
together with verified Lean 4 counterexamples and sharp amended statements.

1. **Section 3, Eqs. (21)–(22) (`Lommel_arx.tex:303, 310`) — summation index typo `2k` for `2j`.**
   Inside both finite sums $\sum_{j=0}^{m-1} (\frac{z}{2})^{2j} \frac{(-1)^j}{\Gamma(\dots)}$,
   the denominators print `2k` instead of the summation index `2j`
   ($\Gamma(\frac{2k+n+4}{2})\Gamma(\frac{2k+3-n}{2})$ in Eq. (21) and
   $\Gamma(\frac{2k+n+5}{2})\Gamma(\frac{2k+4-n}{2})$ in Eq. (22)).
   - Amended identities: `Papers.arxiv_2406_19359.polyA_two_mul` and
     `Papers.arxiv_2406_19359.polyA_two_mul_add_one`.

2. **Section 3, Eq. (31) (`\label{sc}`, `Lommel_arx.tex:357`) — `$n = 0$` boundary case for
   $C_{0,2n}/A_{0,2n}$.**
   The displayed asymptotic relation
   $\frac{C_{0,2n}(z)}{A_{0,2n}(z)} = \sin(z) + O(z^{2n+3})$ holds for all $n \ge 1$
   (`Papers.arxiv_2406_19359.isBigO_polyC0Even_div_sub_sin`), but fails at $n = 0$: since
   $C_{0,0}(z) = 0$ and $A_{0,0}(z) = 1$, the remainder is $-\sin(z) = -z + O(z^3)$, which is
   $O(z)$ rather than $O(z^3)$.
   - Counterexample: `Papers.arxiv_2406_19359.not_isBigO_polyC0Even_zero_div_sub_sin`.
   - Repair: restrict to $n \ge 1$ (`Papers.arxiv_2406_19359.isBigO_polyC0Even_div_sub_sin`).

3. **Section 3, Eq. (36) (`Lommel_arx.tex:382`) — typo in the denominator factor.**
   The printed identity
   $${}_2F_1\!\left(-2n-1, 2n+2; 2; \frac{1-t}{2}\right)
     = -\frac{1}{2(n+1)(2n+2)} \left(\frac{1+t}{1-t}\right)^{1/2} P_{2n+1}^1(t)$$
   has denominator factor $2(n+1)(2n+2)$ instead of $2(n+1)(2n+1)$ (note that the correct factor
   $2(n+1)(2n+1)$ appears in the very next display, Eq. (37) at `Lommel_arx.tex:386`). At $n = 0$
   and $t = 0$, the left-hand side equals $1/2$, while the printed right-hand side evaluates to
   $1/4$.
   - Counterexample:
     `Papers.arxiv_2406_19359.ordinaryHypergeometric_odd_two_paper_denom_counterexample`.
   - Repair: `Papers.arxiv_2406_19359.ordinaryHypergeometric_odd_two_eq_assocLegendre`.

4. **Section 3, Eq. (37) (`Lommel_arx.tex:386`) — derivative order typo in Rodrigues form.**
   The display writes $\frac{d^{2n+2}}{dt^{2n+1}}(t^2-1)^{2n+1}$; the denominator `dt^{2n+1}` is a
   typographical slip for `dt^{2n+2}` (matching the numerator $d^{2n+2}$, i.e., one derivative of
   Rodrigues' formula for $P_{2n+1}$).
   - Formalized corrected identity:
     `Papers.arxiv_2406_19359.ordinaryHypergeometric_odd_two_eq_rodrigues`.

5. **Section 3, Eq. (39) (`\label{mu1}`, `Lommel_arx.tex:394`) — truncated summation limit and
   subscript typo.**
   Because $q_{2n+1}(t)$ has degree $2n + 2$, Eq. (18) yields upper limit
   $n + 1$, whereas Eq. (39) prints $\sum_{j=0}^{n}$ (omitting the $j = n + 1$ cosine term; note
   that Eq. (40) `\label{a12n1}` at `Lommel_arx.tex:399-400` correctly sums to $n + 1$) and prints
   $q_{2n}^{2j+1}(t)$ in place of $q_{2n+1}^{2j+1}(t)$. At $n = 0$ and $z = \pi$, evaluating the
   printed $j = 0$ antiderivative between $t = 0$ and $t = 1$ gives $\pi^2$, whereas
   $\pi^3 \int_0^1 \sin(\pi t)\, q_1(t)\,dt = \pi^2 + 4$.
   - Counterexample: `Papers.arxiv_2406_19359.not_eq39_printed_zero`.
   - Repair: `Papers.arxiv_2406_19359.polyABC1Odd_eq_pow_mul_integral` (via
     `Papers.arxiv_2406_19359.hasDerivAt_sinIntAntideriv` with degree $2n + 2$).

6. **Section 3, Eq. (41) (`\label{sc1}`, `Lommel_arx.tex:406`) — `$n = 0$` boundary case for
   $C_{1,2n+1}/A_{1,2n+1}$.**
   The displayed relation $\frac{C_{1,2n+1}(z)}{A_{1,2n+1}(z)} = \sin(z) + O(z^{2n+5})$ holds for
   all $n \ge 1$ (`Papers.arxiv_2406_19359.isBigO_polyC1Odd_div_sub_sin`), whereas for $n = 0$
   one has $\frac{C_{1,1}(z)}{A_{1,1}(z)} = \frac{2z}{2+z^2} = z - \frac{1}{2}z^3 + O(z^5)$, so
   $\frac{C_{1,1}(z)}{A_{1,1}(z)} - \sin(z) = -\frac{1}{3}z^3 + O(z^5)$, which is $O(z^3)$ rather
   than $O(z^5)$.
   - Counterexample:
     `Papers.arxiv_2406_19359.polyC1Odd_zero_div_polyA1Odd_zero_sub_sin_not_isBigO_five`.
   - Repair: `Papers.arxiv_2406_19359.isBigO_polyC1Odd_div_sub_sin` ($n \ge 1$) and
     `Papers.arxiv_2406_19359.polyC1Odd_zero_div_polyA1Odd_zero_sub_sin_isBigO_three` ($n = 0$).

7. **Section 3, Eq. (43) (`\label{sc1}`, `Lommel_arx.tex:418`) — general $(m, n)$ Padé orders.**
   While for non-resonant pairs $m, n \in \mathbb{N}$ satisfying $m + 2j + 1 \ne n$ for all
   $j \in \mathbb{N}$ (equivalently `(hypergeomKernelPoly m n).eval 0 ≠ 0`, as required in
   `Lommel_arx.tex:279`) the combined remainder satisfies
   $A_{m,n}(z) - B_{m,n}(z)\cos(z) - C_{m,n}(z)\sin(z) = O(z^{m+n+2})$
   (`Papers.arxiv_2406_19359.isBigO_polyABC_remainder`), the uncoupled estimates
   $\frac{B_{m,n}(z)}{A_{m,n}(z)} = \cos(z) + O(z^{m+n+2})$ and
   $\frac{C_{m,n}(z)}{A_{m,n}(z)} = \sin(z) + O(z^{m+n+3})$ do not hold for general non-resonant
   $(m, n)$. At $(m, n) = (2, 0)$ (where $m - n = 2$ and $m + n + 1 = 3$ satisfy all parameter
   restrictions), $f_{5/2,1/2}(t) = (1 - t)^2$ gives $A_{2,0}(z) = z^2 - 2$, $B_{2,0}(z) = -2$,
   $C_{2,0}(z) = 0$. Then $\frac{B_{2,0}(z)}{A_{2,0}(z)} - \cos(z) = z^2 + O(z^4) \neq O(z^4)$
   and $\frac{C_{2,0}(z)}{A_{2,0}(z)} - \sin(z) = -\sin(z) \neq O(z^5)$. Conversely, at resonant
   pairs $n = m + 2k + 1$ (e.g. $(m, n) = (0, 1)$),
   ${}_2F_1(-n, n+1; m+1; 1/2) = (\mathrm{hypergeomKernelPoly}\ m\ n).\mathrm{eval}\ 0 = 0$, so the
   kernel normalization has a pole (and in Lean, `normKernelPoly m n` collapses to `0` via
   `0⁻¹ = 0`, reducing `polyA`, `polyB`, `polyC` to `0`); hence `isBigO_polyABC_remainder`
   explicitly assumes `∀ j : ℕ, m + 2 * j + 1 ≠ n`.
   - Counterexamples: `Papers.arxiv_2406_19359.not_isBigO_polyB_two_zero_div_sub_cos` and
     `Papers.arxiv_2406_19359.not_isBigO_polyC_two_zero_div_sub_sin`.
   - Sharp general statement: `Papers.arxiv_2406_19359.isBigO_polyABC_remainder` (and uncoupled
     estimates for $(0, 2n)$ and $(1, 2n+1)$ in `isBigO_polyB0Even_div_sub_cos`,
     `isBigO_polyC0Even_div_sub_sin`, `isBigO_polyB1Odd_div_sub_cos`, and
     `isBigO_polyC1Odd_div_sub_sin`).

8. **Section 4, Eq. (49) (`Lommel_arx.tex:455`) — swapped coefficients in the three-term
   recurrence.**
   The display writes
   $A_{2n+1} = \frac{(2n+1)A_{0,2n} + 2z^2(n+1)A_{0,2n+2}}{4n+3}$ (also omitting the subscript
   `1,` on the left-hand side), swapping the factors $2(n+1)z^2$ and $(2n+1)$ between $A_{0,2n}$
   and $A_{0,2n+2}$. At $n = 0$ and $z = 0$, $A_{1,1}(0) = 2$ while the printed right-hand side
   gives $1/3$. The true identity is
   $$(4n + 3) A_{1,2n+1}(z) = 2(n + 1) z^2 A_{0,2n}(z) + (2n + 1) A_{0,2n+2}(z),$$
   and identically for $B_{1,2n+1}$ and $C_{1,2n+1}$.
   - Counterexample: `Papers.arxiv_2406_19359.polyA1Odd_paper_recurrence_counterexample`.
   - Repairs: `Papers.arxiv_2406_19359.polyA1Odd_eq_linear_combination`,
     `Papers.arxiv_2406_19359.polyB1Odd_eq_linear_combination`, and
     `Papers.arxiv_2406_19359.polyC1Odd_eq_linear_combination`.

9. **Section 4, Eq. (50) (`Lommel_arx.tex:459`) — prefactor and shifted factorial indices in
   $A_{1,2n+1}(z)$.**
   The printed formula
   $$A_{1,2n+1}(z) = \frac{4(2n+1)((n+1)!)^2}{(2n+2)!}
     \sum_{k=0}^{n+1} \frac{(2n+2k-1)!}{(n+k-1)!(n-k-1)!} z^{2n-2k+2}$$
   has a factor of $4$ instead of $2$ in the prefactor and shifted factorials
   $\frac{(2n+2k-1)!}{(n+k-1)!(n-k-1)!}$ (which also hit negative arguments at $k = n, n+1$)
   instead of $\frac{(2n+2k)!}{(n+k)!(n+1-k)!}$. Already for $n = 1$ at $k = 0$ (where all three
   factorial arguments are nonnegative), the printed formula produces $z^4$-coefficient $2$,
   whereas the true coefficient (matching Eq. (42) at `Lommel_arx.tex:411`,
   $A_{1,3}(z) = 120 + 12z^2 + z^4$) is $1$.
   - Counterexample: `Papers.arxiv_2406_19359.polyA1Odd_paper_formula_counterexample`.
   - Repair: `Papers.arxiv_2406_19359.polyA1Odd_eq_sum`.

## Source & Attribution

- **Title**: *Lommel functions, Padé approximants and hypergeometric functions*
- **Author(s)**: Federico Zullo
- **Copyright**: Copyright © 2024 Federico Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19359 (`arXiv:2406.19359v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, identity, differential equation, integral representation, recurrence,
explicit polynomial formula, and Padé order estimate established in Sections 1–5 of
`arXiv:2406.19359v1` is formalized under standard Lean axioms:

- **Section 1** (`Defs.lean`): convergent series definition of $s_{\mu,\nu}(z)$, equivalence with
  ${}_1F_2$, two-step and first-order differential recurrences, and the inhomogeneous Bessel ODE.
- **Section 2** (`IntegralZeros.lean`, `TrigonometricRep.lean`): trigonometric integral for
  $s_{0,\nu}(z)$, Bailey's half-argument summation formula for ${}_2F_1$, differential recurrence
  and monotonicity of the hypergeometric kernel $f_{\mu,\nu}(t)$, and the sine and cosine integral
  representations of $s_{\mu,\nu}(z)$. The zero-location and positivity summaries recalled from
  prior papers `[Z]` and `[Z1]` (`Lommel_arx.tex:212, 229–232`, including display Eq. (10)
  `\label{genint}`) are cited background remarks not proved in this paper and are not formalized
  here.
- **Section 3** (`AlgebraicKernels.lean`, `ExplicitFormulae.lean`): polynomial hypergeometric
  reduction for $\nu = n + 1/2$ (Gamma-series and product forms, $\nu = 1/2, 3/2, 5/2$),
  integration-by-parts operators and half-integer polynomials $A_{m,n}, B_{m,n}, C_{m,n}$, two-step
  difference equations and closed Gamma-ratio solutions, Legendre and associated-Legendre kernel
  identifications, Rodrigues derivative formula, small-$(m, n)$ rational Padé approximants, and
  Padé remainder / approximation order estimates.
- **Section 4** (`ExplicitFormulae.lean`): monomial and $t = 1$ expansions of $P_{2n}$, closed-form
  coefficient formulas for $A_{0,2n}, B_{0,2n}, C_{0,2n}, A_{1,2n+1}, B_{1,2n+1}, C_{1,2n+1}$,
  evenness and strict positivity (absence of real roots) of $A_{0,2n}$ and $A_{1,2n+1}$, and the
  repaired three-term linear recurrence. Numerical root-approximation tables (Tables 1–2) and
  complex-plane scatter plots (Figures 1–2) in Section 4 are empirical illustrations rather than
  formal theorems and are not formalized.
- **Section 5** (`TrigonometricRep.lean`, `IntegralZeros.lean`): trigonometric integral
  representations for $s_{0,\nu}(z)$, $s_{1,\nu}(z)$, and $s_{n,\nu}(z)$ ($n \ge 1$), the
  three-term recurrence, the second-order ODE and boundary conditions for $f_n(\nu, \theta)$, the
  closed trigonometric expansion of
  ${}_2F_1(1/2 + \nu, 1/2 - \nu; n + 1/2; \sin^2(\theta / 2))$ with its $n = 1, 2, 3$ examples, and
  the algebraic kernels for $\nu = \mu, \mu + 2, \mu + 4$.

Minor typographical and boundary-case discrepancies in the source preprint are documented with
verified counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_19359.lean` | Public umbrella exporting all submodules |
| `Papers/arxiv_2406_19359/Defs.lean` | Core definitions and Section 1 proofs |
| `Papers/arxiv_2406_19359/IntegralZeros.lean` | Section 2 integral representations, kernel recurrence/monotonicity, and Section 5 algebraic kernels |
| `Papers/arxiv_2406_19359/AlgebraicKernels/TrigHelpers.lean` | Section 3.2 polynomial-trigonometric antiderivatives and kernel degree bounds |
| `Papers/arxiv_2406_19359/AlgebraicKernels/HalfIntProd.lean` | Section 3.1 half-integer product-sum reductions (Eqs. (12), (14)) |
| `Papers/arxiv_2406_19359/AlgebraicKernels/GammaSeries.lean` | Section 3.1 half-integer Gamma-series and $\nu = 3/2, 5/2$ kernels (Eqs. (13), (15)–(16)) |
| `Papers/arxiv_2406_19359/AlgebraicKernels/HalfIntKernel.lean` | Section 3.2 half-integer algebraic kernel reduction (Eq. (17)) |
| `Papers/arxiv_2406_19359/AlgebraicKernels/DifferenceEqs.lean` | Section 3.3 two-step difference equations and closed Gamma-ratio forms (Eqs. (19)–(23), (34)) |
| `Papers/arxiv_2406_19359/AlgebraicKernels.lean` | Section 3.4 Padé remainder orders and counterexamples, plus public re-export of `AlgebraicKernels/*` |
| `Papers/arxiv_2406_19359/ExplicitFormulae.lean` | Sections 3–4 Legendre/Rodrigues identifications, explicit polynomial formulas, positivity, Padé tables & orders |
| `Papers/arxiv_2406_19359/TrigonometricRep.lean` | Section 2 Eq. (5) and Section 5 trigonometric representations and ${}_2F_1(\dots; \sin^2(\theta/2))$ formula |
