# Formalization of `arXiv:2408.04920`: Parameterized Squares in a String

This directory contains a standalone Lean 4 (`v4.36.0`) formalization of all mathematical
definitions, facts, lemmas, corollaries, theorems, the tight lower-bound construction, the
concrete Section 2.2 example, and the open conjecture from the staged LaTeX source
`main.tex` (*On the Number of Non-equivalent Parameterized Squares
in a String*, `arXiv:2408.04920`). Every proved result holds unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Tight bounds on the number of non-equivalent parameterized squares in a word*
- **Author(s)**: Rikuya Hamai, Kazushi Taketsugu, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Jakub Radoszewski
- **Copyright**: Copyright © 2024 Rikuya Hamai, Kazushi Taketsugu, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Jakub Radoszewski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04920 (`arXiv:2408.04920`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2408_04920.ParameterizedSquaresLinearConjecture` (the Section 4 open conjecture
  $\mathit{PS}(s) < |s|$ from `main.tex:472-474`, defined as a `Prop` and never assumed as an
  axiom; its unary case $|\Sigma_s| = 1$ is proved unconditionally).

## Module Structure

All declarations reside in `namespace Papers.arxiv_2408_04920` and are re-exported by
`Papers/arxiv_2408_04920.lean`:

- `Papers/arxiv_2408_04920/Defs.lean`: effective alphabet `alphabet` ($\Sigma_s$), primitive
  strings `IsPrimitive`, substrings `substrings`, parameterized equivalence `ParameterizedEquiv`
  ($\approx$), parameterized squares `IsParameterizedSquare` / `IsStrictParameterizedSquare`,
  non-equivalent square counts `numNonEquivParameterizedSquares` ($\mathit{PS}(s)$) and
  `numNonEquivStrictParameterizedSquares` ($\mathit{PS}'(s)$), parameterized periods
  `IsPPeriodBy` ($p \parallel_f s$), `IsPPeriod` ($p \parallel s$), smallest p-period `minPPeriod`
  ($\mathrm{p}(s)$), unique parameterized square prefixes `uniquePSquarePrefixes`, Fact 1
  (`fac:permutation`), Fact 2, and `ParameterizedSquaresLinearConjecture`.
- `Papers/arxiv_2408_04920/Periodicity.lean`: Lemmas 1–8 and Corollary 1 (commuting and
  non-commuting parameterized periodicity lemmas, alphabet-coverage lower bounds, permutation
  commutativity on $|\Sigma| - 2$ elements, overlapping p-periods, and p-period extension).
- `Papers/arxiv_2408_04920/UpperBound.lean`: Theorem 2 (`lem:prefix-squares`) and Theorem 1
  (`thm:upperbound`), including the $\mathit{PS}(s) \le \sigma (|s| - 1)$ bound, the strict
  $\mathit{PS}(s) < \sigma |s|$ and $\mathit{PS}'(s) < \sigma |s|$ bounds for non-empty strings,
  and the unary case of the linear conjecture.
- `Papers/arxiv_2408_04920/LowerBound.lean`: Lemma 9 (`lem:lowerbound`: explicit extremal string
  family `lowerBoundWord` achieving alphabet size $\sigma$ and exactly $\sigma$ unique
  parameterized square prefixes for every $\sigma \in \mathbb{N}$) and the Section 2.2 benchmark
  example (`example_aabbac_ps`, `example_aabbac_ps_strict`).

## Formalized Results

All declarations below are in `namespace Papers.arxiv_2408_04920`.

| Source item (`main.tex`) | Lean declaration | Summary |
| :--- | :--- | :--- |
| Section 2.2 (`L153–168`) | `example_aabbac_ps` | $\mathit{PS}(\mathtt{aabbac}) = 4$ |
| Section 2.2 (`L174–175`) | `strictParameterizedSquares_subset`, `numNonEquivStrictParameterizedSquares_le`, `example_aabbac_ps_strict` | $\mathsf{PS}'(s) \subseteq \mathsf{PS}(s)$, $\mathit{PS}'(s) \le \mathit{PS}(s)$, and $\mathit{PS}'(\mathtt{aabbac}) = 3$ |
| Fact 1 (`fac:permutation`, `L181–184`) | `perm_eq_prod_swaps`, `perm_prod_swaps_parity_unique` | Transposition factorization and unique parity |
| Fact 2 (`L195–198`) | `isPPeriodBy_getElem`, `isPPeriodBy_iff_getElem` | $p \parallel_f s \iff \forall i,\, f(s[i]) = s[i + p]$ |
| Lemma 1 (`lem:prev-p-perlem1`, `L202–205`) | `gcd_isPPeriod_of_comm` | Commuting bijections periodicity lemma (Apostolico–Giancarlo 2008) |
| Lemma 2 (`lem:prev-p-perlem2`, `L210–213`) | `gcd_isPPeriod_of_ideguchi_bound` | Periodicity lemma under $p + q + \min(p, q)(|\Sigma_s| - 1) \le |s|$ (Ideguchi et al. 2023) |
| Lemma 3 (`lem:prev-p-per2`, `L219–224`) | `substr_alphabet_card_ge_of_minPPeriod` | Substring alphabet bound from $\mathrm{p}(s)$ (Ideguchi et al. 2023) |
| Theorem 1 (`thm:upperbound`, `L233–236`) | `numNonEquivParameterizedSquares_le`, `numNonEquivParameterizedSquares_lt`, `numNonEquivStrictParameterizedSquares_lt` | $\mathit{PS}(s) \le \sigma (|s| - 1)$ and $\mathit{PS}'(s) \le \mathit{PS}(s) < \sigma |s|$ for non-empty $s$ |
| Theorem 2 (`lem:prefix-squares`, `L241–244`) | `card_uniquePSquarePrefixes_le` | At most $\sigma$ unique parameterized square prefixes |
| Lemma 4 (`lem:substr-character-occ`, `L250–255`) | `substr_alphabet_card_ge` | $|s'| \ge p(k - 2) + 1 \implies |\Sigma_{s'}| \ge k - 1$ |
| Corollary 1 (`coro:substr-character-occ`, `L282–287`) | `substr_alphabet_card_ge_pred` | $|s'| \ge p(|\Sigma_s| - 2) + 1 \implies |\Sigma_{s'}| \ge |\Sigma_s| - 1$ |
| Lemma 5 (`lem:permutation`, `L292–298`) | `perm_commute_of_agree_on_card_sub_two` | Permutations commuting on $|\Sigma| - 2$ elements commute everywhere |
| Lemma 6 (`lem:p-perlem`, `L312–315`) | `gcd_isPPeriod` | Tighter periodicity lemma under $p + q + \min(p, q)(|\Sigma_s| - 2) \le |s|$ |
| Lemma 7 (`lem:overlapping-period`, `L333–337`) | `overlapping_isPPeriod`, `overlapping_isPPeriod_of_isInfix` | Overlapping strings with common p-period $p$ |
| Lemma 8 (`lem:period-extension`, `L354–358`) | `period_extension`, `period_extension_of_full_alphabet`, `period_extension_exists` | Extending a p-period $p$ from prefix $s$ to $t$ when $q = k p$ |
| Conjecture (`L472–474`) | `ParameterizedSquaresLinearConjecture`, `numNonEquivParameterizedSquares_lt_length_of_alphabet_card_eq_one` | Open conjecture $\mathit{PS}(s) < |s|$ and its unary case |
| Lemma 9 (`lem:lowerbound`, `L478–490`) | `lowerBoundWord`, `exists_word_card_uniquePSquarePrefixes_eq` | Extremal string achieving alphabet size $\sigma$ and $\sigma$ unique parameterized square prefixes |

## Formalization Notes

1. **Ambient-alphabet invariance in Lemma 8 (`lem:period-extension`, `main.tex:354-358`, `arXiv:2408.04920`)**:
   In the proof of Lemma 8 (`main.tex:370`), the deduction $g = f^k$ from $|\Sigma_{s'}| \ge |\Sigma_t| - 1$ treats $f$ and $g$ as permutations of the effective alphabet $\Sigma_t$ (i.e., $\Sigma = \Sigma_t$). If the ambient alphabet $\Sigma$ strictly contains $\Sigma_t$ and $f$ does not preserve $\Sigma_t$, then the fixed-bijection conclusion $p \parallel_f t$ can fail even when all literal hypotheses hold, as verified under standard Lean axioms by `Papers.arxiv_2408_04920.period_extension_counterexample_ambient` ($\Sigma = \mathrm{Fin}\,4$, $t = 010201$, $s = 01020$, $p = q = 2$, $k = 1$, $g = (1\;2)$, $f = (1\;2\;3)$). Accordingly, we formalize both the sharp fixed-bijection version assuming $f$ and $g$ preserve $\Sigma_t$ (`period_extension`, together with the full-alphabet specialization `period_extension_of_full_alphabet`) and the unconditional existential version (`period_extension_exists`, concluding $p \parallel t$ over any ambient alphabet $\Sigma$), which is the exact form used in the proof of Theorem 2 (`lem:prefix-squares`).
2. **Staged source version**:
   The staged LaTeX file `main.tex` is the five-author version titled *On the Number of Non-equivalent Parameterized Squares in a String*, while `Papers/arxiv_2408_04920/formalization.yaml` records the updated arXiv metadata (*Tight bounds on the number of non-equivalent parameterized squares in a word*, including Jakub Radoszewski). Every definition, lemma, theorem, example, and conjecture compiled in `main.tex` is formalized.
