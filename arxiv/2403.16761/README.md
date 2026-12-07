# On the Continued Fraction Expansion of Almost All Real Numbers (`arXiv:2403.16761`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical results in Alex Jin, Shreyas
Singh, Zhuo Zhang, and AJ Hildebrand, *On the Continued Fraction Expansion of Almost All Real
Numbers* (`arXiv:2403.16761`; published in *Involve* 18 (2025), 583–600).

All proofs are checked under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with no external axioms and no `sorry`s.

## Source & Attribution

- **Title**: *On the Continued Fraction Expansion of Almost All Real Numbers*
- **Author(s)**: Alex Jin, Shreyas Singh, Zhuo Zhang, AJ Hildebrand
- **Copyright**: Copyright © 2024 Alex Jin, Shreyas Singh, Zhuo Zhang, AJ Hildebrand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16761 (`arXiv:2403.16761v1`); DOI: https://doi.org/10.2140/involve.2025.18.583; Involve 18 (2025), 583-600
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theoretical result in the compiled LaTeX source (`cf-paper-arxiv.tex`)
is formalized and proved under standard Lean axioms, including:

- **Section 2** — Lemma 2.1 (Gauss–Kuzmin theorem) and Lemma 2.2 (generalized Gauss–Kuzmin theorem
  for finite digit strings), proved from ergodicity of the Gauss map, Birkhoff's pointwise ergodic
  theorem, and exact Gauss measures of fundamental continued-fraction cylinders.
- **Section 3** — Proposition 3.1 (infinite-product formula for subset digit frequencies),
  Theorem 1 (shifted prime powers $\mathcal{P}_k = \{p^k - 1 : p \text{ prime}\}$ and the shifted
  prime specialization $\mathcal{P}_1$), and Theorem 2 (shifted squares
  $\mathcal{S} = \{n^2 - 1 : n > 1\}$).
- **Section 4** — Theorem 3 (runs of $k$ identical digits $a$, and the Fibonacci specialization
  $a = 1$), Corollary 4 (asymptotic expansion in powers of the golden ratio $\Phi$), Remark 4.1
  (explicit $O$-constant $1$ valid for all $k \ge 1$), the exact rational-logarithm entries of
  Table 1 for $k = 1, \dots, 5$, and the non-independence inequality $P((1, 1)) \neq P(1)^2$.
- **Section 6** — Both generalizations stated in the concluding remarks:
  - the closed-form frequency for shifted $k$-th powers $S_k = \{n^k - 1 : n > 1\}$ ($k \ge 2$) via
    roots of unity and Euler's sine product (Equation (6.1));
  - the two-digit block formula for $(a, b)^k$ (Equation (6.2)), together with a counterexample to
    the sign of the initial values $F^{(ab)}_1, G^{(ab)}_1$ stated in `cf-paper-arxiv.tex` and the
    sharp repaired theorem (see [Formalization Notes](#formalization-notes)).

Section 5 (*Statistical analysis of continued fraction digits of $\pi$*) describes empirical
goodness-of-fit tests (Kolmogorov–Smirnov, Anderson–Darling, and longest-run statistics) computed
in Python and Mathematica on the first 300 million continued-fraction digits of $\pi$, and contains
no mathematical theorems to formalize.

## Module Structure

All declarations live in `namespace Papers.arxiv_2403_16761` and are re-exported by
`Papers/arxiv_2403_16761.lean`:

| Module | Paper items | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2403_16761/GaussKuzmin.lean` | Definitions (1.4)–(1.7), Lemma 2.1, Lemma 2.2, Proposition 3.1 | `gaussKuzminProb`, `digitFreq`, `subsetFreq`, `stringFreq`, `stringProb`, `subsetProb`, `ae_cfPartQuotNat_eq_partialQuotient`, `gaussMeasure_real_closedCylinder_stringSeq`, `ae_tendsto_digitFreq`, `ae_tendsto_stringFreq`, `subsetProb_eq_neg_logb_tprod`, `ae_tendsto_subsetFreq` |
| `Papers/arxiv_2403_16761/SubsetFrequencies.lean` | Theorem 1, Theorem 2, Section 6, Equation (6.1) | `shiftedPrimePowers`, `shiftedSquares`, `shiftedPowers`, `subsetProb_shiftedPrimePowers`, `ae_tendsto_subsetFreq_shiftedPrimePowers`, `subsetProb_shiftedPrimes`, `ae_tendsto_subsetFreq_shiftedPrimes`, `subsetProb_shiftedSquares`, `ae_tendsto_subsetFreq_shiftedSquares`, `subsetProb_shiftedPowers`, `ae_tendsto_subsetFreq_shiftedPowers` |
| `Papers/arxiv_2403_16761/StringFrequencies.lean` | Theorem 3, Corollary 4, Remark 4.1, Table 1, Section 6, Equation (6.2) | `genFib`, `constString`, `stringProb_constString`, `ae_tendsto_stringFreq_constString`, `stringProb_constString_one`, `ae_tendsto_stringFreq_constString_one`, `abs_stringProb_constString_one_rel_err_le`, `stringProb_constString_one_isBigO`, `stringProb_constString_one_sub_isBigO`, `stringProb_constString_one_table`, `stringProb_constString_one_two_ne_sq`, `twoDigitBlock`, `twoDigitF`, `twoDigitG`, `stringProb_twoDigitBlock`, `ae_tendsto_stringFreq_twoDigitBlock`, `erratum_twoDigitBlock_counterexample` |

## Formalization Notes

Source: Alex Jin, Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, *On the Continued Fraction
Expansion of Almost All Real Numbers*, `arXiv:2403.16761` (`cf-paper-arxiv.tex`).

### 1. Initial values in the Section 6 two-digit block recurrence (Equation (6.2))

- **Location**: `cf-paper-arxiv.tex`, Section 6, Equation (6.2) (lines 1289–1303).
- **Stated formula**: For a two-digit block $A = (a, b)$ of positive integers repeated $k \ge 1$
  times, the frequency is stated as
  $$P(\underbrace{(a, b, \dots, a, b)}_{k}) = \left|\log_2\left(1 + \frac{1}{F^{(ab)}_{k+2} G^{(ab)}_{k+2}}\right)\right|,$$
  where the sequences $F^{(ab)}_n$ and $G^{(ab)}_n$ are defined by
  $$F^{(ab)}_1 = b - 1, \quad F^{(ab)}_2 = 1, \quad F^{(ab)}_n = (ab + 2) F^{(ab)}_{n-1} - F^{(ab)}_{n-2} \quad (n \ge 3),$$
  $$G^{(ab)}_1 = a - 1, \quad G^{(ab)}_2 = 1, \quad G^{(ab)}_n = (ab + 2) G^{(ab)}_{n-1} - G^{(ab)}_{n-2} \quad (n \ge 3).$$
- **Discrepancy**: For $k = 1$, the convergents of $[0; a, b]$ satisfy $p_2 = b$, $q_1 = a$, and
  $q_2 = ab + 1$, so the generalized Gauss–Kuzmin denominator factors are $p_2 + q_2 = ab + b + 1$
  and $q_2 + q_1 = ab + a + 1$. With the two-step recurrence $X_3 = (ab + 2) X_2 - X_1$ and
  $X_2 = 1$, matching $F^{(ab)}_3 = ab + b + 1$ and $G^{(ab)}_3 = ab + a + 1$ requires the negated
  initial values $F^{(ab)}_1 = 1 - b$ and $G^{(ab)}_1 = 1 - a$. With the stated initial values
  $b - 1$ and $a - 1$, one obtains $F^{(ab)}_3 = ab - b + 3$ and $G^{(ab)}_3 = ab - a + 3$, which
  disagree whenever $a > 1$ or $b > 1$.
- **Counterexample**: At $a = 1$, $b = 2$, $k = 1$ (satisfying all standing positivity
  assumptions $a, b, k \ge 1$), the exact frequency of the block $(1, 2)$ is $\log_2(21 / 20)$,
  whereas the stated initial values yield $F^{(1,2)}_3 = 3$, $G^{(1,2)}_3 = 4$, and
  $\log_2(13 / 12) \neq \log_2(21 / 20)$.
- **Formalized counterexample** (proved under standard Lean axioms):
  `Papers.arxiv_2403_16761.erratum_twoDigitBlock_counterexample` in
  `Papers/arxiv_2403_16761/StringFrequencies.lean`.
- **Repaired formalization** (proved under standard Lean axioms):
  `Papers.arxiv_2403_16761.twoDigitF`, `Papers.arxiv_2403_16761.twoDigitG`,
  `Papers.arxiv_2403_16761.stringProb_twoDigitBlock`, and
  `Papers.arxiv_2403_16761.ae_tendsto_stringFreq_twoDigitBlock` in
  `Papers/arxiv_2403_16761/StringFrequencies.lean` establish the sharp repaired identity for all
  positive integers $a, b$ and all $k \ge 0$ using $F^{(ab)}_1 = 1 - b$ and $G^{(ab)}_1 = 1 - a$.
