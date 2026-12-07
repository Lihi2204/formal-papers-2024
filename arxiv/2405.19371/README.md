# Formalization of `arXiv:2405.19371v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following typographical discrepancies appear in the compiled LaTeX source `neg_int_polylog_revision1.tex` (`arXiv:2405.19371v1`) and are documented with Lean-verified counterexamples and repairs:

1. **Section 5, Eq. (5.6) (`neg_int_polylog_revision1.tex:290`) — $\mathrm{arccosh}\, x$ instead of $\mathrm{arcsech}\, x$ on $0 < x \le 1$**:
   - **Printed statement**:
     $$\chi_{-n}\left(\sqrt{1 - x^2}\right) = \left(\left(x - \frac{1}{x}\right)\frac{d}{dx}\right)^{n+1} \mathrm{arccosh}\, x, \quad 0 < x \le 1.$$
   - **Note**: For $0 < x < 1$, real $\mathrm{arccosh}\, x$ is outside its domain $[1, \infty)$ (taking the constant value $0$ on $(0, 1]$ under the real principal branch $\log(x + \sqrt{\max(x^2 - 1, 0)}) = \log x$ on $(0, 1]$). At $n = 0$ and $x = 1/2$, $\chi_0(\sqrt{3}/2) = 2\sqrt{3} > 0$, whereas $\left.\left(x - x^{-1}\right)\frac{d}{dx}\mathrm{arccosh}\, x\right|_{x=1/2} = (-3/2)\cdot 2 = -3 < 0$.
   - **Counterexample and formalization**: Formalized in [`PolylogLadders.lean`](Papers/arxiv_2405_19371/PolylogLadders.lean) as `erratum_eq_5_6_counterexample` (disproof at $n = 0, x = 1/2$) and in [`InverseDerivatives.lean`](Papers/arxiv_2405_19371/InverseDerivatives.lean) as `legendreChi_neg_nat_sqrt_one_sub_sq_eq_iteratedWeightedDeriv_arcsech` (amended identity using $\mathrm{arcsech}\, x = \mathrm{arcosh}(x^{-1})$ on $0 < x < 1$).

2. **Section 6, Eq. (6.2) (`neg_int_polylog_revision1.tex:361`) — fixed order $\mathrm{Li}_{-n}(e^{2ix})$ instead of summation index $\mathrm{Li}_{-k}(e^{2ix})$**:
   - **Printed statement**:
     $$\left(\frac{d}{dx}\right)^n \csc x = 2 i^{n-1} e^{-ix} \sum_{k=0}^n \binom{n}{k} (-1)^{n-k} 2^k \mathrm{Li}_{-n}(e^{2ix}).$$
   - **Note**: Inside the sum over $k \in \{0, \dots, n\}$, the polylogarithm order is written as $\mathrm{Li}_{-n}(e^{2ix})$ rather than $\mathrm{Li}_{-k}(e^{2ix})$ (which immediately follows in Eq. (6.3) on line 367). At $n = 1$ and $x = \pi/4$, $\csc'(\pi/4) = -\sqrt{2}$, whereas $2 i^0 e^{-i\pi/4} \sum_{k=0}^1 \binom{1}{k}(-1)^{1-k} 2^k \mathrm{Li}_{-1}(i) = 2 e^{-i\pi/4} \mathrm{Li}_{-1}(i) = \sqrt{2}\, i \ne -\sqrt{2}$.
   - **Counterexample and formalization**: Formalized in [`PolylogLadders.lean`](Papers/arxiv_2405_19371/PolylogLadders.lean) as `erratum_eq_6_2_counterexample` (disproof at $n = 1, x = \pi/4$) and `iteratedDeriv_inv_sin_eq_ladder` (amended identity with $\mathrm{Li}_{-k}(e^{2ix})$).

3. **Section 4, Eqs. (4.1), (4.2), (4.5), and (4.6) (`neg_int_polylog_revision1.tex:230, 234, 246–247, 251–252`) — omitted $n \ge 1$ condition**:
   - **Printed statements**: Stated for all non-negative integers $n \ge 0$ without the $n \ge 1$ restriction required in the trigonometric counterparts Eqs. (1.3), (2.1), and (2.2).
   - **Note**: At $n = 0$, $\mathrm{Li}_0(e^x) = \frac{e^x}{1 - e^x} = -\frac{1}{2}\coth\frac{x}{2} - \frac{1}{2}$ (differing by $-1/2$ from $-\frac{1}{2}\coth\frac{x}{2}$), and $\mathrm{Li}_0(-e^x) = \frac{-e^x}{1 + e^x} = -\frac{1}{2}\tanh\frac{x}{2} - \frac{1}{2}$ (at $x = 0$, $\mathrm{Li}_0(-1) = -1/2 \ne 0 = -\frac{1}{2}\tanh 0$). Similarly, Eqs. (4.5) and (4.6) omit the additive $-1$ constant present at $n = 0$ ($\coth x$ vs. $1 + \coth x$ and $\tanh x$ vs. $1 + \tanh x$).
   - **Counterexample and formalization**: Formalized in [`PolylogLadders.lean`](Papers/arxiv_2405_19371/PolylogLadders.lean) as `erratum_eq_4_2_zero_counterexample` (disproof for Eq. (4.2) at $n = 0, x = 0$) and in [`HyperbolicDerivatives.lean`](Papers/arxiv_2405_19371/HyperbolicDerivatives.lean) with explicit `hn : 1 ≤ n` hypotheses in `polylog_neg_nat_exp_eq_iteratedDeriv_coth`, `polylog_neg_nat_neg_exp_eq_iteratedDeriv_tanh`, `iteratedDeriv_coth_eq_sum_stirlingSecond`, and `iteratedDeriv_tanh_eq_sum_stirlingSecond`.

4. **Section 1 (`neg_int_polylog_revision1.tex:119`) — sign typo in prose formula for $\mathrm{arctanh}\, x$**:
   - **Printed statement**: $\mathrm{Li}_{-n}(x) - \mathrm{Li}_{-n}(x) = 2 \left(x \frac{d}{dx}\right)^{n+1} \mathrm{arctanh}\, x$.
   - **Note**: The second term on the left-hand side is printed as $\mathrm{Li}_{-n}(x)$ instead of $\mathrm{Li}_{-n}(-x)$, making the left-hand side identically $0$, whereas at $n = 0$ and $x = 1/2$, $2\left.\left(x \frac{d}{dx}\right)\mathrm{arctanh}\,x\right|_{x=1/2} = 4/3 \ne 0$.
   - **Counterexample and formalization**: Formalized in [`PolylogLadders.lean`](Papers/arxiv_2405_19371/PolylogLadders.lean) as `erratum_line_119_counterexample` (disproof at $n = 0, x = 1/2$) and with the intended minus sign in [`PolylogStirling.lean`](Papers/arxiv_2405_19371/PolylogStirling.lean) as `polylog_neg_nat_sub_neg_eq_artanh`.

## Source & Attribution

- **Title**: *Unifying trigonometric and hyperbolic function derivatives via negative integer order polylogarithms*
- **Author(s)**: Andrew Ducharme
- **Copyright**: Copyright © 2024 Andrew Ducharme (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.19371 (`arXiv:2405.19371v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, equations, and mathematical claims in Sections 1–6 of `neg_int_polylog_revision1.tex` (`arXiv:2405.19371v1`), excluding only the background positive-order integral identity Eq. (6.5) quoted from Wolfram MathWorld for motivational analogy. Every theorem and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` for minor typographical discrepancies in `arXiv:2405.19371v1` and their verified repairs.

## Module Map

- [`Papers/arxiv-2405.19371.lean`](Papers/arxiv_2405_19371/) — Umbrella module re-exporting all submodules under `namespace Papers.arxiv_2405_19371`.
- [`PolylogStirling.lean`](Papers/arxiv_2405_19371/PolylogStirling.lean) — Section 1 (`neg_int_polylog_revision1.tex:82–124`): Euler differential operator `eulerOp`, exponential substitution formula, unit-disk power series for $\mathrm{Li}_{-n}(z)$, Stirling-number closed form Eq. (1.2), cotangent half-angle derivative expansion Eq. (1.3), and the real $\mathrm{arctanh}$ mirror identity.
- [`ChiTiEulerianB.lean`](Papers/arxiv_2405_19371/ChiTiEulerianB.lean) — Section 3 (`neg_int_polylog_revision1.tex:170–214`): Legendre chi function `legendreChi` ($\chi_s$), inverse tangent integral `inverseTangentIntegral` ($\mathrm{Ti}_s$), Eulerian numbers of type B `eulerianTypeB` ($S(n, k)$, OEIS A060187), closed forms Eqs. (3.4)–(3.5), and explicit rational forms for $n = 0, 1, 2, 3, 4$ (Table 1).
- [`TrigDerivatives.lean`](Papers/arxiv_2405_19371/TrigDerivatives.lean) — Section 2 and Eqs. (3.6)–(3.7) (`neg_int_polylog_revision1.tex:126–169, 215–224`): higher derivatives of $\tan$, $\cot$, $\csc$, and $\sec$ via negative-integer-order polylogarithms, Stirling polynomials, duplication formulas, and Eulerian numbers of type B (Eqs. (2.1)–(2.6) and (3.6)–(3.7)).
- [`HyperbolicDerivatives.lean`](Papers/arxiv_2405_19371/HyperbolicDerivatives.lean) — Section 4 (`neg_int_polylog_revision1.tex:225–262`): higher derivatives of $\coth$, $\tanh$, $\mathrm{csch}$, and $\mathrm{sech}$ via negative-integer-order polylogarithms, $\chi_{-n}$, $\mathrm{Ti}_{-n}$, Stirling numbers of the second kind, and Eulerian numbers of type B (Eqs. (4.1)–(4.8)).
- [`InverseDerivatives.lean`](Papers/arxiv_2405_19371/InverseDerivatives.lean) — Section 5 (`neg_int_polylog_revision1.tex:263–338`): iterated weighted differential operator `iteratedWeightedDeriv` applied to all twelve inverse trigonometric and inverse hyperbolic functions (Eqs. (5.1)–(5.12), with Eq. (5.6) repaired to $\mathrm{arcsech}$) and general $f/(1+f)$ substitution formulas (Eqs. (5.13)–(5.15)).
- [`PolylogLadders.lean`](Papers/arxiv_2405_19371/PolylogLadders.lean) — Section 6 (`neg_int_polylog_revision1.tex:341–426`): polylogarithmic ladder-like sums connecting $\mathrm{Li}_{-n}(z) - \mathrm{Li}_{-n}(-z)$, $\chi_{-n}(z)$, $\mathrm{Ti}_{-n}(z)$, and $(d/dx)^n \csc x$ to linear combinations of $\mathrm{Li}_{-k}(\pm z^2)$ ($0 \le k \le n$) (Eqs. (6.1)–(6.4) and (6.6)–(6.13), with Eq. (6.2) repaired to $\mathrm{Li}_{-k}$), together with Lean-verified counterexamples for formalization notes.
