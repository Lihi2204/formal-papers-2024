# On an Identity by Ercolani, Lega, and Tippings (`arXiv:2401.09562v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maxim L. Yattselev's proof of the Ercolani–Lega–Tippings hypergeometric
identity.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On an identity by Ercolani, Lega, and Tippings*
- **Author**: Maxim L. Yattselev (Department of Mathematical Sciences, Indiana University
  Indianapolis)
- **Copyright**: Copyright © 2024 Maxim L. Yattselev, retained under the source license below.
- **Source**: https://arxiv.org/abs/2401.09562 (`arXiv:2401.09562v1`, submitted 2024-01-17; MSC
  2020: `05C30`, `33C05`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of
  any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of
  the Creative Commons Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2401.09562.lean` and
  `Papers/arxiv-2401.09562/*.lean`) and companion documentation
  (`Papers/arxiv-2401.09562/README.md`) are an AI-generated
  formalization adapted from the `arXiv:2401.09562v1` LaTeX preprint by translating its
  definitions, lemmas, theorem statements, and proofs into machine-checked Lean 4 code. No
  endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope & Foundations

Every formalizable result in `arXiv:2401.09562v1` (`identity.tex`)
is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). No external megatheorems, conditional hypotheses, or open-conjecture assumptions are
used, and no sections of the paper are omitted.

For positive integers $N$ and $j$, Theorem 1 (Eq. (1)) establishes
$$j!\, 2^N \binom{N + j - 1}{j} \, {}_2F_1\!\left(\begin{matrix} -j, -2j \\ -N - j + 1 \end{matrix};
  -1\right) = \sum_{l=0}^N \binom{N}{l} \prod_{i=0}^{j-1} 2(2i + 1 + l),$$
which eliminates the Gauss hypergeometric function ${}_2F_1$ from the $\nu = 2$ quadrivalent
genus-$g$ map-enumeration formula of Ercolani, Lega, and Tippings.

All mathematical objects are modeled directly on their canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

- Gauss's ordinary hypergeometric function `ordinaryHypergeometric` (`₂F₁`) from
  `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`;
- rising and falling Pochhammer polynomials `ascPochhammer` and `descPochhammer` from
  `Mathlib.RingTheory.Polynomial.Pochhammer`;
- Stirling numbers of the second kind `Nat.stirlingSecond` from
  `Mathlib.Combinatorics.Enumerative.Stirling` and unsigned Lah numbers `Nat.lahNumber` from
  `PaperLib.Combinatorics.Enumerative.Stirling`;
- odd double factorials `Nat.doubleFactorial` (`‼`) from
  `Mathlib.Data.Nat.Factorial.DoubleFactorial` and `PaperLib.Data.Nat.DoubleFactorial`.

## Module Structure & Source Correspondence

| Paper item (`identity.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Theorem 1 / Eq. (1) (lines 83–89) | `Papers/arxiv-2401.09562/MainIdentity.lean` | `Papers.arxiv_2401_09562.yattselev_ercolaniLegaTippings_identity`, `Papers.arxiv_2401_09562.Real.ercolaniLegaTippings_identity`, `Papers.arxiv_2401_09562.Complex.ercolaniLegaTippings_identity`, `Papers.arxiv_2401_09562.yattselev_ercolaniLegaTippings_identity_of_pos_left` |
| Motivating $\nu = 2$ quadrivalent map summands (lines 77–82) | `Papers/arxiv-2401.09562/MainIdentity.lean` | `Real.ercolaniLegaTippings_quadrivalent_summand` |
| Lemma 2 & proof (lines 97–149): right-hand side $2^N R_j(N)$, recurrence & uniqueness of $R(i, j)$, odd-product coefficients $C_{k, j}$, Stirling expansion | `Papers/arxiv-2401.09562/RightHandSide.lean` | `Nat.oddProdCoeff`, `Nat.eq_oddProdCoeff_of_recurrence`, `Polynomial.prod_two_mul_add_one_add_X`, `Nat.yattselevR`, `Nat.yattselevR_succ_right`, `Nat.eq_yattselevR_of_recurrence`, `Nat.eq_yattselevR_of_recurrence_nat`, `Nat.yattselevR_eq_sum_oddProdCoeff_stirlingSecond`, `Polynomial.yattselevRPoly`, `sum_choose_mul_descPochhammer_eval`, `sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly`, `Real.sum_choose_prod_two_mul_odd_eq_two_pow_yattselevRPoly` |
| Lemma 3 & proof (lines 151–181): left-hand side $2^N L_j(N)$, coefficients $L(i, j)$, Lah rising-factorial expansion, rational & `₂F₁` truncation | `Papers/arxiv-2401.09562/LeftHandSide.lean` | `Nat.yattselevL`, `Nat.yattselevL_zero_eq_two_pow_mul_doubleFactorial`, `Nat.yattselevL_self`, `Nat.cast_yattselevL_zero`, `Nat.cast_yattselevL_of_pos`, `Polynomial.yattselevLPoly`, `Polynomial.yattselevLPoly_eq_sum_ascPochhammer`, `Polynomial.eval_yattselevLPoly_eq_ascPochhammer_mul_sum`, `ordinaryHypergeometric_neg_natCast_eq_sum`, `mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly`, `Real.mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly` |
| Lemma 4 & proof (lines 183–238): Pascal-shift recurrence for $L(i, j)$, $L(i, j) = R(i, j)$, $L_j = R_j$, and intended-domain / sharpness checks | `Papers/arxiv-2401.09562/MainIdentity.lean` | `Nat.yattselevL_succ_right`, `Nat.yattselevL_eq_yattselevR_of_le`, `Nat.yattselevL_eq_yattselevR`, `Polynomial.yattselevLPoly_eq_yattselevRPoly`, `Real.ercolaniLegaTippings_three_two`, `Real.ercolaniLegaTippings_zero_one_ne` |
| Paper umbrella | `Papers/arxiv-2401.09562.lean` | Re-exports `LeftHandSide`, `RightHandSide`, and `MainIdentity` |
