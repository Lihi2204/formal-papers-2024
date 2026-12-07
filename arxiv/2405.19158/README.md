# Formalization of `arXiv:2405.19158` (`arXiv:2405.19158v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All numbered theorems, corollaries, and lemmas of Mikhail A. Komarov, *"On reverse Markov-Nikol'skii inequalities for polynomials with restricted zeros"* (`arXiv:2405.19158v1`) hold as stated without modification. Below we record one minor arithmetic discrepancy in an intermediate scalar comparison inside the closing remark on the endpoint case $q = 1$, which does not affect the validity of the remark's polynomial inequality itself.

### 1. Intermediate Scalar Comparison in the Closing $q = 1$ Remark (`main.tex` lines 266–272)

- **Source location**: `main.tex` (`arXiv:2405.19158v1`), closing unnumbered remark (lines 262–273).
- **Source text**: For $P \in \Pi_n(D^+)$ and $Q(x) := P(x)/\|P'\|_\infty$, line 266 states
  $$\|P'\|_\infty > (30 e)^{-1}\,\frac{n}{9 + \ln n}\,\|P\|_1, \quad P \in \Pi_n(D^+),$$
  derived in lines 271–272 via the chain
  $$n \int_{-1}^1 |Q(x)|\,dx < 2 + \int_1^{\sqrt{n}/A} \frac{70 e}{\delta}\,d\delta = 2 + 70 e \ln(\sqrt{n}/A) < 30 e (9 + \ln n),$$
  where $A = \frac{2}{3\sqrt{210 e}}$.
- **Note**: Expanding $\ln(\sqrt{n}/A) = \frac{1}{2}\ln n + \ln(1/A)$ gives
  $$2 + 70 e \ln(\sqrt{n}/A) = \bigl(2 + 70 e \ln(1/A)\bigr) + 35 e \ln n.$$
  Because the coefficient of $\ln n$ on the left-hand side is $\frac{70 e}{2} = 35 e > 30 e$, the final scalar comparison $2 + 70 e \ln(\sqrt{n}/A) < 30 e (9 + \ln n)$ reverses for sufficiently large $n$ (specifically once $n \ge 8742$, e.g. at $n = 32768 = 2^{15}$). Replacing $30 e$ by $35 e$ makes the scalar step valid for every $n \ge 1$ since $2 + 70 e \ln(1/A) \approx 251.27\,e < 315\,e = 35 e \cdot 9$.
- **Unconditional validity of the stated polynomial inequality**: Using the refined Govorov–Lapenko sublevel constant $15\pi < 70 e$ (`Polynomial.volume_Icc_norm_derivative_le_lt_fifteen_pi` in `PaperLib.Analysis.Polynomial.RestrictedZeros.HalfDisk`), one obtains
  $$n \int_{-1}^1 |Q(x)|\,dx < 2 + 15\pi \ln(\sqrt{n}/A) < 30 e (9 + \ln n)$$
  for all $n \ge 1$ (since $\frac{15\pi}{2} < 30 e$ and $2 + 15\pi \ln(1/A) < 270 e$). Consequently, the polynomial inequality $\|P'\|_\infty > (30 e)^{-1}\,\frac{n}{9 + \ln n}\,\|P\|_1$ stated at line 266 holds unconditionally as written for every $n \ge 1$ and every $P \in \Pi_n(D^+)$.
- **Lean declarations** (`Papers/arxiv-2405.19158/MainTheorems.lean`):
  - Unconditional line 266 polynomial bound: `Papers.arxiv_2405_19158.lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_one`
  - Line 271 integral bound: `Papers.arxiv_2405_19158.mul_integral_norm_lt_two_add_seventy_exp_mul_log`
  - Repaired $35 e$ scalar comparison for all $n \ge 1$: `Papers.arxiv_2405_19158.two_add_seventy_exp_mul_log_lt_thirtyFive_exp`
  - Counterexample at $n = 32768$ to the literal $30 e$ scalar comparison: `Papers.arxiv_2405_19158.not_two_add_seventy_exp_mul_log_lt_thirty_exp`

## Source & Attribution

- **Title**: *On reverse Markov-Nikol'skii inequalities for polynomials with restricted zeros*
- **Author(s)**: Mikhail A. Komarov
- **Copyright**: Copyright © 2024 Mikhail A. Komarov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.19158 (`arXiv:2405.19158`, `arXiv:2405.19158v1`); DOI: https://doi.org/10.1016/j.jat.2024.106097; *Journal of Approximation Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This directory formalizes Mikhail A. Komarov's paper *"On reverse Markov-Nikol'skii inequalities for polynomials with restricted zeros"* (`arXiv:2405.19158v1`) in Lean 4 inside `namespace Papers.arxiv_2405_19158` (exported via `Papers/arxiv-2405.19158.lean`).

Every theorem, lemma, corollary, remark, and order-sharpness construction in the paper — together with all cited prerequisite inequalities used in its proofs (Borwein's rational sublevel measure identity, Komarov's unit-interval weighted logarithmic-derivative sublevel bound, the Govorov–Lapenko half-disk logarithmic-derivative sublevel bound, Komarov's half-disk reverse Markov inequality, and the Babenko–Pichugov, Turán, and Tyrygin sharp weighted inequalities in `PaperLib.Analysis.Polynomial.RestrictedZeros.*`) — is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses.

All results are stated on canonical shared carriers:
- `Complex.closedUpperHalfDisk` ($D^+ = \{z \in \mathbb{C} : \|z\| \le 1,\ \mathrm{Im}\,z \ge 0\}$),
- `Polynomial.unitIntervalZeroClass n` ($\Pi_n$: complex polynomials of exact degree $n$ with all complex roots in $[-1, 1]$),
- `Polynomial.upperHalfDiskZeroClass n` ($\Pi_n(D^+)$: complex polynomials of exact degree $n$ with all complex roots in $D^+$), and
- `MeasureTheory.lpNorm` with respect to Lebesgue measure restricted to $[-1, 1]$ (`volume.restrict (Set.Icc (-1 : ℝ) 1)`).

Note that in the source paper $\mathbb{N} = \{1, 2, 3, \dots\}$ denotes positive integers, which is represented explicitly in Lean (where `0 : ℕ`) as `(hn : 1 ≤ n)` (and `(hn : 2 ≤ n)` for second-derivative results).

## Module Architecture & Main Results

| Module | Lines | Mathematical Content |
|:--- | ---: |:--- |
| `Papers/arxiv-2405.19158/Defs.lean` | 593 | Exponent constant `nikolskiiConst` ($c_q = 2^{-1/q}(1 - q^{-1})^{1/q}$), second-derivative constant `secondDerivConst` ($C_{p,q}(n)$) with $C_{1,\infty}(n) = A_\infty(n)$ and $C_{p,q}(n) = \Theta((\sqrt{n})^{2 - 1/p + 1/q})$, half-disk constant relations $70 e = 4/(27 A^2) < 1/(6 A^2)$, scaled superlevel set `superlevelSet` ($E(\delta)$), distribution `superlevelMeasure` ($h(\delta)$), and layer-cake integral representations. |
| `Papers/arxiv-2405.19158/NikolskiiLemma.lean` | 624 | Complete proof of Lemma 1 (eqs. (9)–(10) and (12)) via superlevel distribution bounds $h(\delta) \le 2/\delta$ on $\Pi_n$ and $h(\delta) < 15\pi/\delta < 70 e/\delta$ on $\Pi_n(D^+)$, together with the homogeneous rescaled inequalities (eq. (11) and its half-disk analogue). |
| `Papers/arxiv-2405.19158/MainTheorems.lean` | 809 | Theorem 1 (`lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass`), Theorem 2 (`weighted_lpNorm_derivative_prod_ge_of_mem_unitIntervalZeroClass`), Corollary 1 (`weighted_lpNorm_derivative_sqrt_top_gt_of_mem_unitIntervalZeroClass`), Corollary 2 (`weighted_lpNorm_second_derivative_ge_of_mem_unitIntervalZeroClass`) and its $p = 1, q = \infty$ specialization, the mixed-derivative quasi-Turán estimate (`quasi_turan_lpNorm_ge_of_mem_unitIntervalZeroClass`), the $q = 1$ logarithmic bound (`lpNorm_derivative_top_gt_of_mem_upperHalfDiskZeroClass_one`), and concrete non-vacuity witnesses on $(X - i)^n \in \Pi_n(D^+) \setminus \Pi_n$ and $(X + 1)^n \in \Pi_n$. |
| `Papers/arxiv-2405.19158/JacobiExtremal.lean` | 745 | Symmetric Jacobi extremal family $Q_n(x) = (1 - x^2)^n$ (`jacobiSymmetricPoly`, `jacobiSymmetricPolyComplex`), membership in $\Pi_{2n}$ and $\Pi_{2n}(D^+)$, first and second derivative formulas, pointwise split bounds on $[-1/\sqrt{2n-1}, 1/\sqrt{2n-1}]$, Euler beta integral identities, and strict display upper bound for $\int_{-1}^1 |Q_n''(x)|^p\,dx$. |
| `Papers/arxiv-2405.19158/OrderSharpness.lean` | 802 | Two-sided $\Theta$-asymptotics as $n \to \infty$ for $Q_n$, $Q_n'$, and $Q_n''$ across $L^q$, $L^p$, weighted $L^p$, $L^\infty$, and Chebyshev-weighted $L^\infty$ norms on $[-1, 1]$, establishing order-sharpness in $n$ of Theorems 1–2 and Corollaries 1–2 directly on `MeasureTheory.lpNorm`. |

See `## Formalization Notes` for a brief formalization note regarding an intermediate scalar comparison in the closing $q = 1$ remark (`main.tex` line 272).
