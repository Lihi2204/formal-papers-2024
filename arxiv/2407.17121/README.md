# Integer Powers Expressed as Nested Sums of Lower Powers modulo 2, 3 (`arXiv:2407.17121`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Nikita Gurin,
*Integer Powers Expressed as Nested Sums of Lower Powers modulo 2, 3* (`arXiv:2407.17121`, dated
`2025-06-30`). All results—including an unconditional proof of Section 3's **Conjecture 3.1**—are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All formalizable statements in
`Integer_Powers_Expressed_as_Nested_Sums_of_Lower_Powers_modulo_2,_3.tex`
(Nikita Gurin, *Integer Powers Expressed as Nested Sums of Lower Powers modulo 2, 3*,
`arXiv:2407.17121`, dated `2025-06-30`; no revision suffix `vN` is recorded locally in
the source archive) hold verbatim as stated, and **Conjecture 3.1** (`L273–286`)
is unconditionally true and proved in [`ModuloThree.lean`](Papers/arxiv_2407_17121/ModuloThree.lean).

### Minor Typographical Slips in Source Prose (Theorem Statements Unaffected)

The following minor typographical slips in the informal proof text do not affect any theorem
statement or overall proof validity:

- **Section 1 (`L82`)**: in the inline prose equality
  `$\sum_{k\,=\,2}{k^n-(k-1)^n-1}=\sum_{k\,=\,1}{k^n-(k-1)^n-1}$`, the upper summation limit
  `x` is omitted from both `\sum` subscripts/superscripts (`Basic.lean` proves Lemma 1.2 with
  the exact upper limit `x`).
- **Section 2 (`L120–124`, Identity `(4)`)**: in the informal `\dots` display of `(4)`, the
  trailing $j^0$ summands write $(n-\varepsilon-1)!1!$ in the denominator and fixed signs rather
  than the $\lambda = n - \varepsilon$ term
  $(-1)^{n-\varepsilon+1}\frac{(n-\varepsilon)!}{(n-\varepsilon)!0!}j^0 = (-1)^{n-\varepsilon+1}j^0$,
  which is immediately stated accurately in `L126` and in the general summand formula on `L128`
  (`EvenOdd.lean` formalizes the exact `L128` formula in `Papers.arxiv_2407_17121.pow_sub_eq_nested_sum_binomial`).
- **Section 2 (`L185–199`, Case 1)**: the inductive invariant $P(t)$ is stated for all $t \in \mathbb{Z}^+$,
  while the endpoint-peeling step (`L185`) operates on nonempty intervals $1 + t < 2s - t$ (i.e. $t < s$);
  once $t = s$, both sides equal $0$ and $P(t)$ continues to hold trivially as $0 = 0$ for all $t \ge s$
  (`EvenOdd.lean` handles both $t < s$ and $t \ge s$ explicitly in `Papers.arxiv_2407_17121.odd_alternating_factorial_sum_peel`).

## Source & Attribution

- **Title**: Integer Powers Expressed as Nested Sums of Lower Powers modulo 2, 3
- **Author**: Nikita Gurin
- **Copyright**: Copyright © 2025 Nikita Gurin (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2407.17121> (`arXiv:2407.17121v2`, dated `2025-06-30`; no `vN`
  revision suffix is recorded locally in the source archive)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv-2407.17121/`, `README.md`,
  `## Formalization Notes`, and `Papers/arxiv-2407.17121.lean`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating and formalizing the definitions, power-sum identities,
  Fermat's Little Theorem proof, alternating-factorial evaluations, numerical examples, and an
  unconditional proof of Conjecture 3.1 into Lean 4. No endorsement by or affiliation with the
  original author or copyright holder is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv-2407.17121.lean`](Papers/arxiv_2407_17121/)
  (`'Papers.arxiv_2407_17121'`, declarations in `namespace Papers.arxiv_2407_17121`).
- Every formalizable statement, lemma, theorem, numerical example, and conjecture in the compiled
  source
  (`Integer_Powers_Expressed_as_Nested_Sums_of_Lower_Powers_modulo_2,_3.tex`,
  lines `1–293`) is formalized unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

| Module | Source correspondence | Key Lean declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2407_17121/Basic.lean) | Section 1 (`L36–83`): sign extension, Identity `(1)` / Lemma 1.1, Theorem 1.1 (Fermat), Identity `(2)` / Lemma 1.2 | `sum_int_Icc_one_succ`, `sum_int_Icc_shift_one`, `two_dvd_pred_mul`, `neg_pow_eq_neg_abs_of_odd`, `neg_pow_eq_abs_of_even`, `base_identity_tail_eq`, `pow_eq_add_sum_succ_sub`, `pow_eq_add_sum_succ_sub_rat`, `pow_eq_add_sum_succ_sub_nat`, `factorial_mul_factorial_dvd_factorial_pred`, `succ_pow_sub_pow_sub_one_eq_prime_mul`, `fermat_little_theorem`, `fermat_little_theorem_nat`, `pow_eq_sum_sub_pred`, `pow_eq_sum_sub_pred_rat` |
| [`EvenOdd.lean`](Papers/arxiv_2407_17121/EvenOdd.lean) | Section 2 (`L84–264`): Theorem 2.1 / Identity `(3)`, Identities `(4)`–`(8)`, Cases 1–2, Example (`x = 5, n = 7`) | `evenOddUpperBound`, `evenOddUpperBound_def`, `evenOddUpperBound_eq_div_two`, `evenOddUpperBound_of_even`, `evenOddUpperBound_of_odd`, `succ_pow_sub_pow_sub_one_eq_sum`, `pow_sub_eq_nested_sum_binomial`, `pow_eq_add_sum_regrouped_rat`, `odd_alternating_factorial_sum_peel`, `odd_alternating_factorial_sum_eq_zero`, `even_alternating_factorial_sum_step_rhs`, `even_alternating_factorial_sum_bridge`, `even_alternating_factorial_sum_split`, `even_alternating_factorial_sum_eq`, `pow_eq_add_nested_sum_even_odd_rat`, `pow_eq_add_nested_sum_even_odd`, `pow_eq_add_nested_sum_even_odd_nat`, `example_five_pow_seven` |
| [`ModuloThree.lean`](Papers/arxiv_2407_17121/ModuloThree.lean) | Section 3 (`L265–286`): exploratory ansatz `(*)`, explicit `n = 5` and `n = 4` identities, unconditional proof of Conjecture 3.1 | `modThreeUpperBound`, `modThreeUpperBound_def`, `modThreeUpperBound_eq_div_three`, `modThreeTailPoly`, `modThreeTailPoly_def`, `modThreeTailPoly_mod_six_eq_{one,two,three,four,five,zero}`, `modThreeTailPoly_eq_of_modeq`, `modThreeTailInt`, `modThreeTailInt_cast`, `naive_mod_three_ansatz_ne_at_four`, `pow_five_eq_add_nested_triple_sum`, `pow_five_eq_add_nested_triple_sum_rat`, `pow_four_eq_add_nested_triple_sum`, `pow_four_eq_add_nested_triple_sum_rat`, `pow_eq_add_nested_triple_sum_mod_three`, `pow_eq_add_nested_triple_sum_mod_three_rat` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2407_17121'
```
