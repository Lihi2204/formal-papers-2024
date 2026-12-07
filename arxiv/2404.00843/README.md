# Formalization of *Landau's converse to Hölder's inequality* (`arXiv:2404.00843`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the five statement and proof discrepancies identified while formalizing
Melvyn B. Nathanson, *"Landau's converse to Hölder's inequality"* (`arXiv:2404.00843`, compiled
text up to `\end{document}` in `main.tex`, dated 2024-03-31).
Every item below is witnessed by a compiling Lean 4 counterexample on genuine sequence/vector
carriers in [Errata.lean](Papers/arxiv_2404_00843/Errata.lean).

### 1. Spurious outer sum in Section 1 Young-normalization display

* **Source location**: `arXiv:2404.00843`, Section 1, proof of Theorem 1, `main.tex` lines 254–256.
* **Note**: After dividing $x_i$ by $X = (\sum_{i=1}^n x_i^p)^{1/p}$ and $y_i$ by
  $Y = (\sum_{i=1}^n y_i^q)^{1/q}$ in the summed Young inequality, the displayed expression writes
  \[
    \frac{1}{XY} \sum_{i=1}^n x_i y_i
    \le \frac{1}{p} \frac{\sum_{i=1}^n x_i^p}{X^p}
      + \frac{1}{q} \sum_{i=1}^n \frac{\sum_{i=1}^n y_i^q}{Y^q}
    = \frac{1}{p} + \frac{1}{q} = 1.
  \]
  The second term carries a spurious outer $\sum_{i=1}^n$, multiplying $\frac{\sum_{i=1}^n y_i^q}{Y^q} = 1$ by $n$ and giving $\frac{1}{p} + \frac{n}{q}$ instead of $1$ whenever $n \neq 1$.
* **Counterexample**: `erratum_sec1_young_normalization_display` ([Errata.lean](Papers/arxiv_2404_00843/Errata.lean)) sets
  $n = 2$, $p = q = 2$, $x = (1, 1)$, and $y = (1, 1)$, proving that the displayed right-hand side
  evaluates to $3/2 \neq 1$.
* **Formalization**: Omitting the outer $\sum_{i=1}^n$ restores the exact normalization $\frac{1}{p} + \frac{1}{q} = 1$, and Theorem 1 itself holds unconditionally (`finite_holder_inequality` in [Holder.lean](Papers/arxiv_2404_00843/Holder.lean)).

### 2. Swapped exponent $1/q$ instead of $1/p$ in the proof of the finite Hölder converse

* **Source location**: `arXiv:2404.00843`, Section 3, proof of Theorem 6, `main.tex` line 492.
* **Note**: Dividing $\sum_{i=1}^n x_i^p \le C (\sum_{i=1}^n x_i^p)^{1/q}$ by
  $(\sum_{i=1}^n x_i^p)^{1/q}$ yields $(\sum_{i=1}^n x_i^p)^{1/p} \le C$ (using $1 - 1/q = 1/p$).
  Line 492 inadvertently writes
  \[
    \left(\sum_{i=1}^n x_i^p\right)^{1/q} = \left(\sum_{i=1}^n x_i^p\right)^{1 - 1/p} \le C,
  \]
  replacing the exponent $1/p$ with $1/q$.
* **Counterexample**: `erratum_thm6_exponent_typo` ([Errata.lean](Papers/arxiv_2404_00843/Errata.lean)) sets $n = 1$,
  $p = 3$, $q = 3/2$, $x = (2)$, and $C = 2$. Every hypothesis holds and $(2^3)^{1/3} = 2 \le C$,
  whereas $(2^3)^{1/q} = 8^{2/3} = 4 \not\le 2$.
* **Formalization**: Replacing the left-hand exponent $1/q$ with $1/p$ matches the statement and proof of
  Theorem 6 (`finite_holder_converse` in [Holder.lean](Papers/arxiv_2404_00843/Holder.lean)).

### 3. Strict inequality $1 - x^r < r(1 - x)$ fails at $r = 1$

* **Source location**: `arXiv:2404.00843`, Appendix A, proof of the Abel–Dini theorem, `main.tex` lines 534–536.
* **Note**: For all $r \in \mathbb{N}_+$ and $x \in (0, 1)$, the text claims strict inequality
  $1 - x^r = (1 - x)(1 + x + \cdots + x^{r-1}) < r(1 - x)$. At $r = 1$, both sides equal $1 - x$.
* **Counterexample**: `erratum_appendixA_poly_strict_ineq` ([Errata.lean](Papers/arxiv_2404_00843/Errata.lean)) exhibits
  $r = 1$ and $x = 1/2$, where $1 - x^1 = 1/2 = 1 \cdot (1 - x)$, together with the non-strict
  bound $1 - x^r \le r(1 - x)$ for all $r \in \mathbb{N}$ and $x \in (0, 1)$.
* **Formalization**: Either weakening `<` to `≤` or choosing $r \ge 2$ with $1/r < \delta$ suffices for the
  telescoping comparison in Appendix A (`Real.summable_div_sum_range_succ_rpow_of_one_lt` in
  `PaperLib.Analysis.SpecificLimits.AbelDini`).

### 4. Global Abel–Dini telescoping upper bound $(r + 1) / a_1^{1/r}$ requires a tail with $s_N \ge 1$

* **Source location**: `arXiv:2404.00843`, Appendix A, proof of the Abel–Dini theorem, `main.tex` lines 550–557.
* **Note**: Writing $s_n^\alpha = s_n s_n^\delta$ with $1/r < \delta$ and $r \in \mathbb{N}_+$,
  the display claims $\sum_{n=1}^\infty a_n / s_n^\alpha \le 1/a_1^{1/r} + \sum_{n=2}^\infty s_{n-1}^{-1/r} (a_n / s_n) = (r + 1)/a_1^{1/r}$. The same-index comparison $s_n^{\alpha - 1} \ge s_n^{1/r}$ (used to obtain $s_n^\delta \ge s_{n-1}^{1/r}$ via monotonicity of $s_k$, and at $n = 1$ to obtain $a_1 / s_1^\alpha = s_1^{-(\alpha - 1)} \le a_1^{-1/r}$) holds once $s_{n-1} \ge 1$ (resp. $s_1 \ge 1$), whereas $s_n^{\alpha - 1} < s_n^{1/r}$ when $0 < s_n < 1$. Thus, when $a_1 < 1$, both the initial bound $a_1 / s_1^\alpha \le 1/a_1^{1/r}$ and the global sum bound $(r + 1)/a_1^{1/r}$ can fail.
* **Counterexample**: `erratum_appendixA_telescoping_global_bound` ([Errata.lean](Papers/arxiv_2404_00843/Errata.lean))
  uses $a_n = 1/100$ for all $n \ge 1$, $\alpha = 2$ ($\delta = 1$), and $r = 2$ ($1/2 < 1$). Here
  $\sum_{n=1}^\infty a_n / s_n^2$ converges, yet its $n = 1$ term alone equals $100$, exceeding
  $(r + 1)/a_1^{1/r} = 30$.
* **Formalization**: Passing to an index $N$ such that $s_N \ge 1$ (which exists because $\sum a_n$ diverges
  and $a_n > 0$) yields the valid tail bound $\sum_{k=1}^\infty a_{N+k} / s_{N+k}^\alpha \le r / s_N^{1/r}$, establishing convergence of the full series (`abel_dini_converges` in [Landau.lean](Papers/arxiv_2404_00843/Landau.lean)).

### 5. Strict inequality in Hilbert's and Hardy–Hilbert's inequalities at zero sequences

* **Source location**: `arXiv:2404.00843`, Appendix B, Theorem 8 (`main.tex` lines 572–578) and
  Theorem 9 (`main.tex` lines 588–598).
* **Note**: Both theorems state strict `<` for all $\mathbf{a} \in \ell^p$ and
  $\mathbf{b} \in \ell^q$, without excluding $\mathbf{a} = 0$ or $\mathbf{b} = 0$, where both sides
  vanish and equality $0 = 0$ holds (even under nonnegative real sequences $a_m, b_n \ge 0$).
* **Counterexamples**: `erratum_appendixB_hardy_hilbert_strict_ineq_at_zero` and
  `erratum_appendixB_hilbert_strict_ineq_at_zero` ([Errata.lean](Papers/arxiv_2404_00843/Errata.lean)) verify that strict
  `<` fails at $\mathbf{a} = 0, \mathbf{b} = 0 \in \ell^p \times \ell^q$ for every conjugate pair
  $(p, q)$ (including $p = q = 2$ in Theorem 8).
* **Formalization**: Adding $\mathbf{a} \neq 0$ and $\mathbf{b} \neq 0$ restores strict inequality
  (`hilbert_inequality`, `hardy_hilbert_inequality`, and `hardy_hilbert_inequality_strict`), while
  the general case holds with `≤` (`hilbert_inequality_le` and `hardy_hilbert_inequality_le` in
  [Hilbert.lean](Papers/arxiv_2404_00843/Hilbert.lean)). (Following Section 1's norm definition and the positivity
  convention in Appendix B's proof, the formalization makes nonnegativity $a_m, b_n \ge 0$ explicit
  for the unbarred real power form `hardy_hilbert_inequality` and uses `‖·‖` over arbitrary
  `RCLike` scalars in `hardy_hilbert_inequality_strict` and the `*_le` bounds.)

## Source & Attribution

- **Title**: *Landau's converse to H\" older's inequality*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2024 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00843 (`arXiv:2404.00843v1`); arXiv math.CA (2024), staged
  TeX source dated 2024-03-31
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 proofs are checked under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero extra axioms. All formalizable results in the compiled
portion of `main.tex` (up to `\end{document}`) are covered.
Five minor statement and proof discrepancies in the source preprint are documented in
`## Formalization Notes` with compiling Lean counterexamples and amended statements. An open
question posed in prose at the end of Appendix B regarding a Landau-type converse for Hilbert's
inequality is also answered negatively (`hilbert_converse_counterexample` and
`hilbert_converse_false`) via a dyadic indicator sequence. Where Theorems 8 and 9 write unbarred
powers `a_m ^ 2`, `a_m ^ p`, and `b_n ^ q` in Appendix B, the formalization provides both the
nonnegative real formulation (`hardy_hilbert_inequality`) and the `RCLike`-valued norm formulation
(`hardy_hilbert_inequality_strict`, `hilbert_inequality_le`, `hardy_hilbert_inequality_le`).

## Source-to-Module Mapping

| Source Section / Result | `main.tex` lines | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 1: Young sum & Theorem 1 finite Hölder (`Landau:ineq-xypq`, `Landau:theorem:finite`) | 208–259 | [Holder.lean](Papers/arxiv_2404_00843/Holder.lean): `finite_young_sum_le`, `finite_holder_inequality` |
| Section 1: Theorem 2 infinite Hölder & equivalence (`Landau:theorem:infinite`) | 274–307 | [Holder.lean](Papers/arxiv_2404_00843/Holder.lean): `infinite_holder_of_finite_holder`, `infinite_holder_inequality`, `finite_holder_of_infinite_holder`, `finite_holder_iff_infinite_holder` |
| Section 2: Theorem 3 (Hellinger–Töplitz) | 319–323 | [Landau.lean](Papers/arxiv_2404_00843/Landau.lean): `hellinger_toeplitz`, `hellinger_toeplitz_two` |
| Section 2 & Appendix A: Theorems 4 & 7 (Abel–Dini, `Landau:theorem:Dini-1`, `Landau:Dini-2`) | 342–350, 506–560 | [Landau.lean](Papers/arxiv_2404_00843/Landau.lean): `abel_dini_diverges`, `abel_dini_converges`, `abel_dini`, `abel_dini_iff`, `abel_dini_of_nonneg`, `abel_dini_iff_of_nonneg` |
| Section 2: Theorem 5 (Landau's converse to Hölder) | 358–440 | [Landau.lean](Papers/arxiv_2404_00843/Landau.lean): `landau_holder_converse`, `landau_holder_converse_of_summable`, `landau_holder_converse_positive_witness` |
| Section 3: Theorem 6 (Finite Hölder converse, `Landau:theorem:finite-converse`) | 447–495 | [Holder.lean](Papers/arxiv_2404_00843/Holder.lean): `finite_holder_converse` |
| Appendix B: Kernel identity & Theorems 8–9 (Hilbert & Hardy–Hilbert inequalities and best constants) | 572–690 | [Hilbert.lean](Papers/arxiv_2404_00843/Hilbert.lean): `sin_pi_div_eq_sin_pi_div_conj`, `integral_one_div_one_add_mul_rpow`, `hardy_hilbert_summable`, `hardy_hilbert_inequality_le`, `norm_hardy_hilbert_inequality_le`, `hardy_hilbert_inequality`, `hardy_hilbert_inequality_strict`, `hardy_hilbert_constant_sharp`, `hilbert_inequality_le`, `norm_hilbert_inequality_le`, `hilbert_inequality`, `hilbert_constant_sharp` |
| Appendix B: Converse question for Hilbert's inequality | 693–699 | [Hilbert.lean](Papers/arxiv_2404_00843/Hilbert.lean): `hilbert_converse_counterexample`, `hilbert_converse_false` |
| Statement & proof discrepancies (compiling counterexamples) | 254–256, 492, 534–536, 551–557, 572–598 | [Errata.lean](Papers/arxiv_2404_00843/Errata.lean): `erratum_sec1_young_normalization_display`, `erratum_thm6_exponent_typo`, `erratum_appendixA_poly_strict_ineq`, `erratum_appendixA_telescoping_global_bound`, `erratum_appendixB_hardy_hilbert_strict_ineq_at_zero`, `erratum_appendixB_hilbert_strict_ineq_at_zero` |
| Non-vacuity witnesses | — | `holder_nonvacuity_witness` ([Holder.lean](Papers/arxiv_2404_00843/Holder.lean)), `landau_nonvacuity_witness` ([Landau.lean](Papers/arxiv_2404_00843/Landau.lean)), `hilbert_nonvacuity_witness` ([Hilbert.lean](Papers/arxiv_2404_00843/Hilbert.lean)) |
| Reusable supporting theory | — | `PaperLib.Analysis.SpecificLimits.AbelDini`, `PaperLib.Analysis.SequenceSpace.HolderConverse` |

## Verification

Re-exported by [../arxiv-2404.00843.lean](Papers/arxiv_2404_00843/) under `namespace Papers.arxiv_2404_00843`. Build and check the umbrella with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2404_00843'
```
