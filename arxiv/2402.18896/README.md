# On the Maximum Size of Variable-Length Non-Overlapping Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Geyang Wang, Qi Wang
- **Source**: `arXiv:2402.18896v1` (https://arxiv.org/abs/2402.18896)

## Scope

This directory contains a Lean 4 formalization of `arXiv:2402.18896v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations in `namespace Papers.arxiv_2402_18896`.

- **Section 2 (Preliminaries)**: Length-$k$ prefixes $\mathrm{Pre}(\boldsymbol{s}, k)$ (`wordPrefix`), suffixes $\mathrm{Suf}(\boldsymbol{s}, k)$ (`wordSuffix`), nontrivial prefix sets $\mathrm{Pre}(\boldsymbol{s})$ (`properPrefixes`), and suffix sets $\mathrm{Suf}(\boldsymbol{s})$ (`properSuffixes`) on `List α`; slice characterization of contiguous subwords (`isInfix_iff_exists_slice`); Definition 1 on the canonical `List.IsStrongNonOverlappingSet` carrier (`isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix`, `IsVarLenNonOverlapping`, `IsFixedLenNonOverlapping`, `isFixedLenNonOverlapping_iff_isNonOverlappingSet`, `isFixedLenNonOverlapping_iff_disjoint`), concrete binary examples ($1001$, $\{1100, 10\}$, $\{11000, 11010\}$), maximal and maximum non-overlapping codes, maximum fixed-length code size $C(n, q)$ (`maxFixedCodeSize`), the two-alphabet construction `prefixSuffixFixedCode` witnessing $C(m, q) \ge k(q - k)^{m - 1}$, and the classic fixed-length construction `classicFixedCode` of cardinality $(q - 1)^{m - 1}$; Definition 2 (`IsPaperPrefixCode`), equivalence with `InformationTheory.IsPrefixFree`, and the inclusion of non-overlapping codes into prefix codes (`isPaperPrefixCode_of_isStrongNonOverlappingSet`, `isPrefixFree_of_isStrongNonOverlappingSet`, `IsVarLenNonOverlapping.isPrefixFree`).
- **Section 3 (Upper bound on the size of variable-length non-overlapping codes)**: Construction 1 (`tildeWord`, `tildeCode`), Lemma 1 (`disjoint_tildeWord_of_ne`), Theorem 1 including the four-case overlap analysis of Figures 1 and 2 (`tildeCode_no_overlap_case1`–`tildeCode_no_overlap_case4`, `isFixedLenNonOverlapping_tildeCode`, `isStrongNonOverlappingSet_tildeCode`), and Theorem 2 including Eq. (3) (`card_tildeCode_eq_sum_codeLevel`), the repaired Eq. (4) chain on $S_n$ (`card_codeSuffixes_codeLevel_mono`, `card_codeSuffixes_codeLevel_one_le`, `card_le_card_codeLevel_add_sum_le_card_tildeCode`), $|\tilde{S}| \ge |S|$ (`card_le_card_tildeCode`), length monotonicity (`maxFixedCodeSize_mono`), main upper bound $|S| \le C(n, q)$ (`card_le_maxFixedCodeSize`), and equality of maximum variable-length and fixed-length code sizes (`isMaximumVarLenNonOverlapping_iff_card_eq`), together with the counterexample to the intermediate suffix-count monotonicity step in the proof of Theorem 2 (`counterexample_thm2_suffix_nonmono_and_eq4`, documented in `## Formalization Notes`).
- **Section 4 (The minimum average length of variable-length non-overlapping codes)**: Theorem 3 (`expectedCodeLength_eq_pmfEntropyBase_iff_of_isPrefixFreeCode`, `pmfEntropyBase_le_expectedCodeLength_of_isPaperPrefixCode`, `expectedCodeLength_eq_pmfEntropyBase_iff_of_isPaperPrefixCode`), Corollary 1 (`avgCodeLength`, sharp unrounded lower bound `logb_card_le_avgCodeLength`, equality characterization `avgCodeLength_eq_logb_card_iff`, ceiling inequality `ceil_logb_card_le_ceil_avgCodeLength`), Theorem 4 (`minAvgCodeLength`, `logb_card_le_minAvgCodeLength`, `minAvgCodeLength_le_n`, `ceil_logb_card_le_ceil_minAvgCodeLength`, `sub_two_mul_logb_lt_minAvgCodeLength`, `ceil_sub_two_mul_logb_eq`, `tendsto_sub_two_mul_logb`, joint non-vacuity `maxFixedCodeSize_pred_lt_maxFixedCodeSize`, and literal Eq. (6) bounds `sub_two_lt_minAvgCodeLength` and `eventually_minAvgCodeLength_bounds`), and counterexamples to the un-ceiled left-hand side $L \ge \lceil \log_q \tilde{C} \rceil$ and the "only if" equality claim of Corollary 1 (`counterexample_cor_L_low_strict_lt`, `counterexample_thm_L_strict_lt`, `counterexample_cor_L_low_eq_not_const`, documented in `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2402_18896/Basic.lean` | `wordPrefix`, `wordSuffix`, `properPrefixes`, `properSuffixes`, `isInfix_iff_exists_slice`, `isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix`, `IsVarLenNonOverlapping`, `IsFixedLenNonOverlapping`, `maxFixedCodeSize`, `prefixSuffixFixedCode`, `classicFixedCode`, `IsPaperPrefixCode`, `isPaperPrefixCode_of_isStrongNonOverlappingSet` |
| Section 3 | `Papers/arxiv_2402_18896/UpperBound.lean` | `tildeWord`, `tildeCode`, `disjoint_tildeWord_of_ne`, `tildeCode_no_overlap_case1`–`tildeCode_no_overlap_case4`, `isFixedLenNonOverlapping_tildeCode`, `isStrongNonOverlappingSet_tildeCode`, `card_tildeCode_eq_sum_codeLevel`, `card_le_card_codeLevel_add_sum_le_card_tildeCode`, `card_le_card_tildeCode`, `maxFixedCodeSize_mono`, `card_le_maxFixedCodeSize`, `isMaximumVarLenNonOverlapping_iff_card_eq` |
| Section 4 | `Papers/arxiv_2402_18896/AverageLength.lean` | `expectedCodeLength_eq_pmfEntropyBase_iff_of_isPrefixFreeCode`, `pmfEntropyBase_le_expectedCodeLength_of_isPaperPrefixCode`, `expectedCodeLength_eq_pmfEntropyBase_iff_of_isPaperPrefixCode`, `avgCodeLength`, `logb_card_le_avgCodeLength`, `avgCodeLength_eq_logb_card_iff`, `ceil_logb_card_le_ceil_avgCodeLength`, `minAvgCodeLength`, `logb_card_le_minAvgCodeLength`, `minAvgCodeLength_le_n`, `sub_two_mul_logb_lt_minAvgCodeLength`, `ceil_sub_two_mul_logb_eq`, `tendsto_sub_two_mul_logb`, `maxFixedCodeSize_pred_lt_maxFixedCodeSize`, `sub_two_lt_minAvgCodeLength`, `eventually_minAvgCodeLength_bounds` |
| Sections 3–4 formalization notes Counterexamples | `Papers/arxiv_2402_18896/Counterexamples.lean` | `cexSuffixCode`, `isVarLenNonOverlapping_cexSuffixCode`, `counterexample_thm2_suffix_nonmono_and_eq4`, `cexCode1`, `cexCode2`, `isVarLenNonOverlapping_cexCode1`, `isVarLenNonOverlapping_cexCode2`, `counterexample_cor_L_low_strict_lt`, `counterexample_thm_L_strict_lt`, `counterexample_cor_L_low_eq_not_const` |

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of Geyang Wang and Qi Wang, *On the maximum size of variable-length non-overlapping codes* (`arXiv:2402.18896v1`, `maxsize_arxiv.tex`), together with the counterexamples and amended statements formalized in `Papers/arxiv_2402_18896/UpperBound.lean`, `Papers/arxiv_2402_18896/AverageLength.lean`, and `Papers/arxiv_2402_18896/Counterexamples.lean`.

### 1. Proof of Theorem 2 (`\label{thm:variableltfix}`, line 299) and Eq. (4) (`\label{eqn-boundts}`, line 307)

- **Compiled source location (`arXiv:2402.18896v1`)**:
  - Section 3, proof of Theorem 2 (`maxsize_arxiv.tex` lines 299 and 306–308):
    > "Notice that $1 \le |\mathrm{Suf}(S, k)| \le |\mathrm{Suf}(S, k+1)|$ for $1 \le k \le n - 1$, because every suffix of length $k$ is a subword of a certain suffix of length $k+1$."
    > Eq. (4) (`\label{eqn-boundts}`, line 307): "$|\tilde{S}| \ge |S_n| + \sum_{i=m}^{n-1} |\mathrm{Suf}(S, 1)| |S_i| \ge \sum_{i=m}^n |S_i| = |S|$."
- **Mathematical analysis**:
  For a variable-length code $S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$, shorter codewords contribute to $\mathrm{Suf}(S, 1)$ (all length-$1$ suffixes of codewords $\boldsymbol{x} \in S$ with $|\boldsymbol{x}| > 1$) without contributing to $\mathrm{Suf}(S, k)$ for larger $k$ (where Construction 1, Eq. (1), requires $|\boldsymbol{x}| > k$). Consequently, $|\mathrm{Suf}(S, k)|$ need not be nondecreasing in $k$, and the intermediate lower bound in Eq. (4) using $|\mathrm{Suf}(S, 1)|$ can fail even when $S_n \ne \emptyset$:
  for $n = 4 > 1$, $q = 3 > 1$, the strictly variable-length non-overlapping code
  $$S = \{[0, 1], [0, 0, 0, 2]\} \subseteq \bigcup_{i=2}^4 \mathbb{Z}_3^i$$
  has nonempty top level $S_4 = \{[0, 0, 0, 2]\}$, yet
  $$|\mathrm{Suf}(S, 1)| = |\{[1], [2]\}| = 2 > 1 = |\{[0, 2]\}| = |\mathrm{Suf}(S, 2)|,$$
  and
  $$|\tilde{S}| = |\{[0, 1, 0, 2], [0, 0, 0, 2]\}| = 2 < 3 = 1 + 2 \cdot 1 = |S_4| + \sum_{i=2}^{3} |\mathrm{Suf}(S, 1)|\, |S_i|.$$
  Restricting the suffix count to the maximum-length level $S_n$ restores monotonicity ($|\mathrm{Suf}(S_n, k)| \le |\mathrm{Suf}(S_n, k + 1)|$ for $k + 1 < n$, and hence $1 \le |\mathrm{Suf}(S_n, 1)| \le |\mathrm{Suf}(S, k)|$ whenever $S_n \ne \emptyset$), yielding the repaired chain
  $$|S| \le |S_n| + \sum_{i=2}^{n-1} |\mathrm{Suf}(S_n, 1)|\, |S_i| \le |\tilde{S}|$$
  and leaving the outer bound $|\tilde{S}| \ge |S|$ and Theorem 2 ($|S| \le C(n, q)$) completely intact.
- **Lean counterexample**:
  - `Papers.arxiv_2402_18896.counterexample_thm2_suffix_nonmono_and_eq4` in `Papers/arxiv_2402_18896/Counterexamples.lean`
- **Amended statements formalized**:
  - `Papers.arxiv_2402_18896.card_codeSuffixes_codeLevel_mono`, `Papers.arxiv_2402_18896.card_codeSuffixes_codeLevel_one_le`, `Papers.arxiv_2402_18896.card_le_card_codeLevel_add_sum_le_card_tildeCode`, `Papers.arxiv_2402_18896.card_le_card_tildeCode`, and `Papers.arxiv_2402_18896.card_le_maxFixedCodeSize` in `Papers/arxiv_2402_18896/UpperBound.lean`

### 2. Corollary 1 (`\label{cor:L_low}`, lines 346–356) and Theorem 4, Eq. (5) (`\label{thm:L}`, line 361)

- **Compiled source location (`arXiv:2402.18896v1`)**:
  - Section 4, Corollary 1 (`\label{cor:L_low}`, `maxsize_arxiv.tex` lines 346–356):
    > "The average length $L$ of a $q$-ary non-overlapping codes with cardinality $\tilde{C}$ satisfies $L \ge \lceil \log_q \tilde{C} \rceil$, where the equality holds if and only if each codeword is of length $\lceil \log_q \tilde{C} \rceil$."
    > Proof: "By viewing the non-overlapping code as a prefix code for a uniform random variable $X$ that takes values on $\{1,\dots,\tilde{C}\}$, the proof is completed."
  - Section 4, Theorem 4, Eq. (5) (`\label{thm:L}`, `maxsize_arxiv.tex` lines 358–361 and 372):
    > "The minimal average length $L$ of a $q$-ary non-overlapping codes with cardinality $\tilde{C}$, $C(n-1,q) < \tilde{C} \le C(n,q)$ satisfies $\lceil \log_q \tilde{C} \rceil \le L \le n$..."
  - Note also a minor typographic omission on line 385 in the proof of Theorem 4, where $\lceil C(n-1, q) \rceil$ is written for $\lceil \log_q C(n-1, q) \rceil$.
- **Mathematical analysis**:
  For a $q$-ary non-overlapping code $S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$ of cardinality $\tilde{C} = |S| > 0$ viewed as a prefix code for a uniform random variable $X$ on $S$ ($p_i = 1 / \tilde{C}$), the $q$-ary Shannon entropy is $H_q(X) = \log_q \tilde{C}$ and the expected codeword length is the rational average $L(S) = \frac{1}{\tilde{C}} \sum_{\boldsymbol{s} \in S} |\boldsymbol{s}|$. Applying Theorem 3 directly gives the unrounded lower bound
  $$L(S) \ge \log_q \tilde{C},$$
  with equality $L(S) = \log_q \tilde{C}$ if and only if $q^{-|\boldsymbol{s}|} = 1 / \tilde{C}$ (i.e. $|\boldsymbol{s}| = \log_q \tilde{C}$) for all $\boldsymbol{s} \in S$, and taking ceilings on both sides gives $\lceil L(S) \rceil \ge \lceil \log_q \tilde{C} \rceil$.
  Because $L(S)$ is an average of integers rather than an integer itself, rounding the right-hand side up to $\lceil \log_q \tilde{C} \rceil$ without taking $\lceil L(S) \rceil$ on the left-hand side creates two discrepancies:
  1. The un-ceiled inequality $L(S) \ge \lceil \log_q \tilde{C} \rceil$ (and consequently $\lceil \log_q \tilde{C} \rceil \le L$ in Eq. (5) of Theorem 4) can fail when $\tilde{C} > q^{n-1}$ and $S$ mixes codewords of length $n$ with a shorter codeword: for $n = 3$, $q = 8$, partitioning $\mathbb{Z}_8$ into prefix symbols $A = \{0, 1, 2, 3, 4\}$ and suffix symbols $B = \{5, 6, 7\}$, the variable-length non-overlapping code
     $$S_1 = \{[0, 5]\} \cup \{[a_1, a_2, b] \in A \times A \times B : (a_2, b) \ne (0, 5)\} \subseteq \bigcup_{i=2}^3 \mathbb{Z}_8^i$$
     has cardinality $\tilde{C} = 1 + 70 = 71$ (satisfying $C(2, 8) \le 64 < 71 \le C(3, 8)$) and average length
     $$L(S_1) = \frac{2 \cdot 1 + 3 \cdot 70}{71} = \frac{212}{71} < 3 = \lceil \log_8 71 \rceil.$$
  2. Even when equality $L(S) = \lceil \log_q \tilde{C} \rceil$ holds, the codewords of $S$ need not all have length $\lceil \log_q \tilde{C} \rceil$: for $n = 4$, $q = 8$, the variable-length non-overlapping code
     $$S_2 = \{[0, 5], [0, 0, 0, 6]\} \cup \{[a_1, a_2, b] \in A \times A \times B : (a_2, b) \notin \{(0, 5), (0, 6)\}\} \subseteq \bigcup_{i=2}^4 \mathbb{Z}_8^i$$
     has cardinality $\tilde{C} = 1 + 1 + 65 = 67$ and average length
     $$L(S_2) = \frac{2 \cdot 1 + 4 \cdot 1 + 3 \cdot 65}{67} = \frac{201}{67} = 3 = \lceil \log_8 67 \rceil,$$
     while containing codewords of lengths $2 \ne 3$ and $4 \ne 3$.

  Despite the ceiling discrepancy in Eq. (5), Eq. (6) of Theorem 4 ($n - 2 \le L \le n$ as $q \to \infty$) holds literally without ceiling or slack: using the two-prefix fixed-length construction $C(n - 1, q) \ge 2 (q - 2)^{n - 2} \ge q^{n - 2}$ for $q \ge 4(n - 2)$, every cardinality $C(n - 1, q) < \tilde{C} \le C(n, q)$ satisfies $n - 2 < \log_q \tilde{C} \le L \le n$.
- **Lean counterexamples**:
  - `Papers.arxiv_2402_18896.counterexample_cor_L_low_strict_lt` and `Papers.arxiv_2402_18896.counterexample_thm_L_strict_lt` in `Papers/arxiv_2402_18896/Counterexamples.lean`
  - `Papers.arxiv_2402_18896.counterexample_cor_L_low_eq_not_const` in `Papers/arxiv_2402_18896/Counterexamples.lean`
- **Amended statements formalized**:
  - `Papers.arxiv_2402_18896.logb_card_le_avgCodeLength` ($L(S) \ge \log_q |S|$) and `Papers.arxiv_2402_18896.avgCodeLength_eq_logb_card_iff` ($L(S) = \log_q |S| \iff \forall \boldsymbol{s} \in S,\, |\boldsymbol{s}| = \log_q |S|$) in `Papers/arxiv_2402_18896/AverageLength.lean`
  - `Papers.arxiv_2402_18896.ceil_logb_card_le_ceil_avgCodeLength` ($\lceil L(S) \rceil \ge \lceil \log_q |S| \rceil$) and `Papers.arxiv_2402_18896.avgCodeLength_eq_ceil_logb_card_of_forall_length_eq` (sufficiency of constant length $\lceil \log_q |S| \rceil$) in `Papers/arxiv_2402_18896/AverageLength.lean`
  - `Papers.arxiv_2402_18896.logb_card_le_minAvgCodeLength`, `Papers.arxiv_2402_18896.minAvgCodeLength_le_n`, `Papers.arxiv_2402_18896.ceil_logb_card_le_ceil_minAvgCodeLength`, `Papers.arxiv_2402_18896.sub_two_mul_logb_lt_minAvgCodeLength`, `Papers.arxiv_2402_18896.sub_two_lt_minAvgCodeLength`, and `Papers.arxiv_2402_18896.eventually_minAvgCodeLength_bounds` in `Papers/arxiv_2402_18896/AverageLength.lean`

## Source & Attribution

- **Title**: *On the maximum size of variable-length non-overlapping codes*
- **Author(s)**: Geyang Wang, Qi Wang
- **Copyright**: Copyright © 2024 Geyang Wang, Qi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18896 (`arXiv:2402.18896v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
