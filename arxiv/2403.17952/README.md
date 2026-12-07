# Formalization of `arXiv:2403.17952`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums*
- **Author(s)**: Ende Pan, Ce Xu
- **Copyright**: Copyright © 2024 Ende Pan, Ce Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17952 (`arXiv:2403.17952v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Domain Conventions

All proved theorems, propositions, lemmas, corollaries, and examples from Pan and Xu
(`arXiv:2403.17952`, Sections 1–3) are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with the `Prop`-predicate formulation
of Conjecture 4.1 (with unconditional $r = 0$, $r = 1$, and $r = 2, n = 2$ cases) and the
conditional proof of Remark 4.2 (Section 4), with no custom axioms.

- **Canonical shared carriers**: The formalization builds directly on `harmonic`
  (`Mathlib.NumberTheory.Harmonic.Defs`), `Nat.stirlingFirst`
  (`Mathlib.Combinatorics.Enumerative.Stirling`), `Nat.signedStirlingFirst`
  (`PaperLib.Combinatorics.Enumerative.Stirling`), `Harmonic.genHarmonic`
  (`PaperLib.NumberTheory.Harmonic.Defs`), `MultipleZeta.multipleHarmonic`,
  `MultipleZeta.multipleHarmonicStar`, `MultipleZeta.unsignedHarmonicStar`,
  `MultipleZeta.seqHarmonicSum`, `MultipleZeta.seqHarmonicStarSum`,
  `MultipleZeta.multipleZetaStar`, `MultipleZeta.mvHarmonicStarSum`,
  `MultipleZeta.mvPolylogStar`, `MultipleZeta.iteratedIntegral`
  (`PaperLib.NumberTheory.MultipleZeta.*`), `ordBellPoly`
  (`PaperLib.Combinatorics.Enumerative.BellPolynomial`), and `Combinatorics.expBellPoly`
  (`PaperLib.Combinatorics.Bisnomial.PolynomialConvention`).
- **Generalizations via polynomial identity extension**: Theorems 1.1–1.3 and Corollaries 3.6–3.7
  originally state $x / (x + y) \ge 0$ and $z \in (-\infty, 1]$ from intermediate logarithmic
  integrals. Because both sides of these finite identities are rational/polynomial in $x, y, z$,
  the Lean theorems extend them to arbitrary $z \in \mathbb{R}$ and $x + y \ne 0$ (with $y \ne 0$
  where $y$ appears in denominators, paired with cleared-denominator identities valid for all
  $x, y, z \in \mathbb{R}$). Similarly, Example 3.8(1)–(3) hold for all $x, y \in \mathbb{R}$,
  and Proposition 3.4 holds for all $a, z \in \mathbb{R}$ (`setIntegral_simplex_one_add_mul_sub_one_eq`
  for $0 < z$).
- **Explicit denominator and index guards**: Standard tacit mathematical domain conditions are
  made explicit: $x + y \ne 0$ in Theorems 1.1–1.3, Corollaries 3.6–3.7, Example 3.8(4), and
  Section 3.3 cubic harmonic sums; $y \ne 0$ in Theorems 1.2–1.3 and Corollaries 3.6–3.7;
  $1 \le m, j$ and $\alpha + 1 \ne 0$ in Proposition 3.5 (with `integral_one_add_mul_pow_eq`
  covering $m = 0$ and `integral_log_one_sub_pow_mul_one_add_mul_eq_cleared` covering $\alpha = -1$);
  $1 \le j \le n$ (`Icc 1 n`) in the $1/j$-weighted sums of equation `\label{equ-harmonic-123}`;
  and $1 \le r \lor 2 \le p_0$ (nonempty composition) together with $x + y \ne 0$ in Conjecture 4.1.
- **Conjecture 4.1 & Remark 4.2**: Conjecture 4.1 is stated as an explicit `Prop` predicate
  `mneimnehConjecture`, with unconditional proofs for $r = 0$ ($p_1 \ge 2$), $r = 1$, and an
  explicit symbolic $r = 2, n = 2$ verification (`mneimnehConjecture_two_witness`). Remark 4.2
  (`multipleZetaStar_conjectureComposition_eq_of_mneimnehConjecture`) is proved conditionally on
  `(hconj : mneimnehConjecture)` while unconditionally establishing absolute convergence of both
  multi-variable multiple polylogarithm star series for $y \in (0, 1)$.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella entry point | `Papers/arxiv_2403_17952.lean` | Public imports of all 11 modules |
| Sections 1 & 3.3 (definitions) | `Papers/arxiv_2403_17952/Defs.lean` | `unsignedHarmonic`, `mhtss`, `altGenHarmonic`, `unsignedHarmonicStar_eq_seqHarmonicStarSum` |
| Section 2.1 (Stirling numbers) | `Papers/arxiv_2403_17952/Stirling.lean` | `factorial_mul_X_mul_prod_one_add_div_eq_sum_stirlingFirst`, `stirlingFirst_eq_factorial_mul_unsignedHarmonic`, `log_pow_eq_stirlingFirst_tsum`, `tendsto_stirlingFirst_div_factorial_neg_one` |
| Section 2.2 (Bell polynomials) | `Papers/arxiv_2403_17952/Bell.lean` | `expPartialBellPoly`, `coeff_inv_factorial_mul_egf_pow`, `completeBellPoly`, `bellHarmonic`, `unsignedHarmonicStar_replicate_one_eq_bellHarmonic_div_factorial` |
| Section 3.1 (Lemmas 3.1–3.3) | `Papers/arxiv_2403_17952/LogIntegrals.lean` | `integral_pow_mul_log_one_sub_eq_mhtss`, `integral_pow_mul_log_one_sub_eq`, `shifted_harmonic_star_eq_sum`, `shifted_replicate_one_harmonic_star_eq` |
| Section 3.1 (Proposition 3.4) | `Papers/arxiv_2403_17952/IteratedIntegrals.lean` | `polyKernel`, `iteratedIntegral_one_add_mul_sub_one_eq`, `simplexSet`, `setIntegral_simplex_one_add_mul_sub_one_eq` |
| Section 3.1 (Proposition 3.5) | `Papers/arxiv_2403_17952/LogBinomialIntegrals.lean` | `integral_one_add_mul_pow_eq`, `integral_log_one_sub_pow_mul_one_add_mul_eq_cleared`, `integral_log_one_sub_pow_mul_one_add_mul_eq`, `integral_log_one_sub_pow_div_mul_one_add_mul_sub_one_eq` |
| Section 3.2 (Theorem 1.1) | `Papers/arxiv_2403_17952/BinomialSums.lean` | `mhtss_replicate_one_sub_eq_sum_integral`, `binomial_sum_mhtss_replicate_one_eq_diff`, `binomial_sum_unsignedHarmonicStar_replicate_one_eq`, `binomial_sum_mhtss_replicate_one_eq` |
| Section 3.2 (Theorems 1.2–1.3) | `Papers/arxiv_2403_17952/BinomialSumsHigher.lean` | `binomial_sum_mhtss_replicate_one_append_eq_antitone`, `binomial_sum_mhtss_replicate_one_append_eq`, `binomial_sum_unsignedHarmonicStar_two_block_eq` |
| Section 3.3 (Corollaries & Examples) | `Papers/arxiv_2403_17952/Corollaries.lean` | `binomial_sum_mhtss_replicate_one_two_eq`, `binomial_sum_mhtss_singleton_succ_eq`, `binomial_sum_altGenHarmonic_two_eq`, `binomial_sum_genHarmonic_three_eq`, `binomial_sum_unsignedHarmonicStar_one_two_eq`, `binomial_sum_unsignedHarmonicStar_two_one_eq`, `binomial_sum_harmonic_mul_genHarmonic_two_eq`, `binomial_sum_bellHarmonic_three_eq`, `binomial_sum_harmonic_cube_eq` |
| Section 3.4 (Lemma 3.9, Theorem 1.4) | `Papers/arxiv_2403_17952/ToeplitzPolylog.lean` | `toeplitz_tendsto_zero`, `tendsto_binomial_sum_of_tendsto`, `summable_antitone_y_diff`, `binomial_sum_unsignedHarmonicStar_one_sub_eq`, `multipleZetaStar_eq_mvPolylogStar_sub`, `multipleZetaStar_singleton_eq_mvPolylogStar_sub` |
| Section 4 (Conjecture 4.1, Remark 4.2) | `Papers/arxiv_2403_17952/Conjecture.lean` | `mneimnehConjecture`, `mneimnehConjecture_zero`, `mneimnehConjecture_one`, `mneimnehConjecture_two_witness`, `multipleZetaStar_conjectureComposition_eq_of_mneimnehConjecture` |
