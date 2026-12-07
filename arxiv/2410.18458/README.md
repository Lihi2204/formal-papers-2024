# Formalization of `arXiv:2410.18458v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted run-lengths"* by Lidija Stanovnik, Miha Moškon, and Miha Mraz (`arXiv:2410.18458v1`).

## Formalization Notes

The notes below record nine printed mathematical discrepancies identified while formalizing Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`, source file `main.tex`). Every entry below fails under the paper's standing assumptions ($n \ge 2$, $q \ge 2$, non-empty $\Sigma_P, \Sigma_N$, $0 \le \epsilon \le 0.5$, $[k] = \{1,\dots,k\}$) and is witnessed by a verified counterexample in `Papers/arxiv_2410_18458/ErrataCounterexamples.lean`, alongside the amended theorem in the corresponding main module.

### 1. Section 2.2 (L103–L104): Omitted `i = 0` term in the size summary for even-length Bilotta codes

- **Location**: `main.tex`, Section 2.2, lines 103–104 (summary display for Construction 1).
- **Issue**: The summary writes the summation index as $i \in [m/2] = \{1, \dots, \lfloor m/2 \rfloor\}$ for even $m$ (L103) and $i \in [(m+1)/2] = \{1, \dots, \lfloor (m+1)/2 \rfloor\}$ for odd $m$ (L104), whereas Construction 1 itself (L115, L119) correctly starts at $i = 0$ ($i \in [0, m/2]$ and $i \in [0, (m+1)/2]$). Omitting $i = 0$ drops $C_0 C_m$ codewords and gives $0$ at $m = 0$ and $m = 1$ (since $C_1 C_0 - C_0^2 = 0$), whereas $|D_2| = |D_4| = 1$.
- **Counterexample**: `erratum_bilottaEven_size_summary` (`ErrataCounterexamples.lean`) proves `|(bilottaEven 0)| = 1 ≠ 0` and `|(bilottaEven 1)| = 1 ≠ 0`.
- **Formalization**: Start the sums at $i = 0$, as proved in `card_bilottaEven_even` and `card_bilottaEven_odd` (`BilottaDyck.lean`).

### 2. Section 2.2 Proposition 1 (`\label{proposition:size_levy}`, L135 & L143): Unshifted binomial `r + i` and invalid upper limit `⌊(n/2 - 2k)/r⌋`

- **Location**: `main.tex`, Proposition 1, lines 135 and 143.
- **Issue**:
  1. Line 143 collapses $2\binom{n/2-3}{r-1} + \binom{n/2-3}{r} + \binom{n/2-3}{r-2}$ (L142) to $\sum_{i=-1}^1 (2 - |i|) \binom{n/2-3}{r+i}$ instead of $\binom{n/2-3}{r - 1 + i}$, shifting every binomial coefficient by one.
  2. Line 135 expands $c(n/2 - k, r, k - 1)$ with upper $j$-bound $\lfloor (n/2 - 2k)/r \rfloor$ rather than $\lfloor (n/2 - k - r)/(k - 1) \rfloor$ from Eq. `(1)`.
- **Counterexample**: `erratum_levyCode_prop1` (`ErrataCounterexamples.lean`, using `card_levyCode_eight_two` and `card_levyCode_eight_two_ne_unshifted`) shows that at $(n, k) = (8, 2)$, $|C(8, 2)| = 3$, whereas L143 evaluates to $1$, L135 evaluates to $4$, and even replacing $r + i$ by $r - 1 + i$ while retaining $\lfloor (n/2 - 2k)/r \rfloor$ evaluates to $6$.
- **Formalization**: Use $\binom{n/2 - 3}{r - 1 + i}$ and the exact bound $\lfloor (n/2 - k - r)/(k - 1) \rfloor$ (for $k \ge 2$), as proved in `card_levyCode_eq_sum_boundedCompCount` and `card_levyCode_repaired` (`LevyCodes.lean`).

### 3. Section 3 First Proposition (L176) & Proposition 5 (`\label{balanced:upper_bound}`, L206): Möbius argument `μ(d)` vs `μ(n / d)` and unscaled `m`-range

- **Location**: `main.tex`, Section 3 First Proposition (line 176) and Proposition 5 (`\label{balanced:upper_bound}`, line 206).
- **Issue**: In the inclusion-exclusion / Möbius inversion proof (L181–L200), $Q_d$ consists of words of period dividing $n$ with primitive block length $d$ (or period $n/d$), so summing over subperiods $d \mid n$ gives Möbius weight $\mu(n/d)$, not $\mu(d)$, and the $\epsilon$-balance condition applies to the full length-$n$ word $u^{n/d}$, requiring $\lceil (0.5 - \epsilon)n \rceil \le (n/d) m \le \lfloor (0.5 + \epsilon)n \rfloor$ rather than $(0.5 - \epsilon)d \le m \le (0.5 + \epsilon)d$.
- **Counterexample**: `erratum_section3_balanced_primitive_and_upperBound` (`ErrataCounterexamples.lean`) shows that for binary polarity-balanced words of length $n = 4$ ($\Sigma_P = \{\text{true}\}$, $\epsilon = 0$), the true primitive count is $4$, whereas the printed L176 sum evaluates to $-2$, and the printed L206 bound gives $-2 / 4 = -1/2 < 1 = |\{[0, 0, 1, 1]\}|$ for a valid $0$-balanced non-overlapping code.
- **Formalization**: Replace $\mu(d)$ by $\mu(n/d)$ and test the scaled positive count $(n/d)m$ against $[\lceil (0.5 - \epsilon)n \rceil, \lfloor (0.5 + \epsilon)n \rfloor]$, as proved in `card_epsBalancedPrimitiveWords_repaired` and `card_le_epsBalanced_upperBound_repaired` (`BalancedCodes.lean`).

### 4. Section 3 Proposition 9 (`\label{proposition:size}`, L326): Lower `j`-limit `⟨i - k⟩` vs `⟨k + i - n⟩`

- **Location**: `main.tex`, Proposition 9, line 326.
- **Issue**: Line 326 prints the lower limit of the inner sum over $j$ as $\langle i - k \rangle$ rather than $\langle k + i - n \rangle$ from Construction 4 (`\label{proposition:mqntobqn}`, L304). Whenever $k + i - n < j < i - k$, the printed sum omits valid non-empty blocks $L_i^j R_{n-i}^{k-j}$ from $|C|$.
- **Counterexample**: `erratum_prop9_epsBalancedCode_size` (`ErrataCounterexamples.lean`) exhibits an explicit `FimmelPartition Bool 4` with $\Sigma_P = \{\text{true}\}$ and $\epsilon = 0.25$ for which `|(P.epsBalancedCode {true} 0.25)| = 1` (from $(i, k, j) = (3, 1, 1)$), while the printed L326 formula skips $(3, 1, 1)$ and evaluates to $0$.
- **Formalization**: Use lower limit $\langle k + i - n \rangle$, as proved in `FimmelPartition.card_epsBalancedCode_repaired` (`BalancedCodes.lean`). *(Minor typographical note in the proof of Proposition 10: line 397 writes $j_0 = n/4$ instead of $j_0 = p/2$, matching line 374 of the statement.)*

### 5. Section 4 First Proposition (L406): Cyclic RLL word count formula

- **Location**: `main.tex`, Section 4 First Proposition (line 406) and proof (lines 413–424).
- **Issue**: Line 406 prints $\lvert L_{q,l}^n \rvert = \sum_{\sum i k_i = n} \binom{\sum k_i}{k_1,\dots,k_l}(q-1)(q^3-q^2-q)^{\sum k_i}$, arising from algebra errors in lines 413–414 (replacing $(z+1)(1-(q-1)z)$ by $q^{-1} - (q^2-q-1)z$ and introducing an incorrect overall power of $q$), forgetting cyclic-rotation weights per run composition, omitting monochromatic words of length $n \le l$, and writing $l-1$ in the exponent on L422.
- **Counterexample**: `erratum_prop11_cyclicRLL_formula` (`ErrataCounterexamples.lean`) shows at $(q, l, n) = (2, 2, 4)$ that the true set `cyclicRLLWords (Fin 2) 2 4` has size $6$, whereas the printed L406 sum evaluates to $44 > 16 = 2^4$.
- **Formalization**: Sum over cyclic Carlitz run-block counts $k \in [2, n]$ weighted by the number of $(n/k)$ cyclically aligned rotations via `dvd_mul_boundedCompCount`, plus $q$ monochromatic words when $n \le l$, as proved in `card_cyclicRLLWords_repaired` (`CyclicRunLength.lean`).

### 6. Section 4 Lemma (L431) & Corollary (L437): Primitive cyclic RLL count and upper bound

- **Location**: `main.tex`, Section 4 Lemma (line 431) and Corollary (line 437).
- **Issue**:
  1. As in Section 3, Möbius inversion over $d \mid n$ requires $\mu(n/d)$, not $\mu(d)$.
  2. Unlike the linear run-length property, a monochromatic word $a^d$ has cyclic run-length $d$ (not $n$): if $d \le l$ while $n > l$, $a^d \in L_{q,l}^d$ yet its $n$-extension $a^n$ fails to be cyclically $l$-RLL, so the $q$ monochromatic words with $d \le l$ must be removed before Möbius inversion.
- **Counterexample**: `erratum_section4_primitive_rll_lemma_and_corollary` (`ErrataCounterexamples.lean`) gives two witnesses:
  1. At $(q, l, n) = (2, 2, 4)$, `#(primitiveCyclicRLLWords (Fin 2) 2 4) = 4`, whereas L431 evaluates to $-2$ and L437 yields $-1/2 < 1 \le S_2(2, 4)$.
  2. At $(q, l, n) = (2, 1, 2)$, even replacing $\mu(d)$ by $\mu(n/d)$ without subtracting `if d ≤ l then q else 0` yields $0 \ne 2 = |\{\text{primitive words}\}|$ and $0 < 1 \le S_1(2, 2)$.
- **Formalization**: Apply Möbius inversion to $\lvert L_{q,l}^d \rvert - \mathbf{1}_{d \le l} q$ with $\mu(n/d)$ for $n \ge 2$, as proved in `card_primitiveCyclicRLLWords_of_two_le` and `maxRLLNonOverlappingCard_le_rll_upperBound_repaired` (`RunLengthCodes.lean`).

### 7. Section 4 Second Proposition (L452): Exponent `lm` vs `(l - 1)m` in the RLL lower bound

- **Location**: `main.tex`, Section 4 Second Proposition, line 452.
- **Issue**: The statement (L452) prints $(q-1)^{l m + 1 + r} (q-2)^m$, whereas the proof on line 461 correctly derives $(q-1)^{(l-1)m + 1 + r} (q-2)^m$ (an overcount by a factor of $(q-1)^m$).
- **Counterexample**: `erratum_prop12_rll_lowerBound` (`ErrataCounterexamples.lean`) shows at $(q, l, n) = (3, 1, 4)$ ($m = 2, r = 0$) that $S_1(3, 4) \le 3$, whereas L452 evaluates to $(3-1)^{1 \cdot 2 + 1 + 0} (3-2)^2 = 8 > 3$.
- **Formalization**: Replace $l m + 1 + r$ with $(l - 1) m + 1 + r$, as proved in `rll_lowerBound_repaired` (`RunLengthCodes.lean`).

### 8. Section 5 Proposition 15 (`\label{prop:d2n2}`, L578): Index shift in Donaghey's `|\mathcal{D}_{2n, 2}|` formula

- **Location**: `main.tex`, Proposition 15, line 578.
- **Issue**: The printed sum $\sum_{k=0}^{n-1} \frac{1}{n-k}\binom{n-k}{k+1}\binom{n-k}{k}$ actually evaluates $\lvert \mathcal{D}_{2(n-1), 2} \rvert$: it agrees with $\lvert \mathcal{D}_{2n, 2} \rvert$ only at $n = 1$ ($1 = 1$) and undercounts for every $n \ge 2$.
- **Counterexample**: `erratum_prop15_dyckRLL_two` (`ErrataCounterexamples.lean`) proves mismatch at $n = 2$ ($1 \ne 2$), $n = 3$ ($2 \ne 4$), and $n = 4$ ($4 \ne 8$).
- **Formalization**: Replace $n$ inside the summand with $n + 1$ (summing Narayana numbers $\sum_{k=0}^n \frac{1}{n+1-k}\binom{n+1-k}{k+1}\binom{n+1-k}{k}$), as proved in `card_dyckRLLWords_two_repaired` (`RestrictedDyck.lean`).

### 9. Section 5 Proposition 16 (L592) & expanded Levy–RLL description (L600): Missing Macaulay ramp and swapped boundary run

- **Location**: `main.tex`, Proposition 16 (line 592) and expanded sandwich paragraph (line 600).
- **Issue**:
  1. Line 592 prints $c(n/2 - 2, r, l - 1)$ instead of $c(n/2 - 2, \langle r + i \rangle, l - 1)$ for the composition of the $n/2 - 2$ ones inside $c$, miscounting when $r + i = 0$ (e.g. $i = -1, r = 1$) or $i \ne 0$.
  2. Line 600 describes words $0^k 1 c 1$ of an expanded code $C$ by requiring $c$ to start with a *zero* run of length at most $l - 1$ (and end with a one run of length at most $l - 1$). Because $c$ is immediately preceded by $1$ in $0^k 1 c 1$, the prefix constraint must restrict $c$'s leading *one* run to at most $l - 1$; restricting leading zero runs instead permits adjacent $1$-runs of length $l + 1$.
- **Counterexample**: `erratum_prop16_and_expanded_levyRLL` (`ErrataCounterexamples.lean`) verifies both failures:
  1. Omitting $\langle r + i \rangle$ disagrees with $|C(n, k, l)|$ at $(6, 2, 2)$ ($4 \ne 2$) and $(6, 3, 3)$ ($0 \ne 1$).
  2. At $(n, k, l) = (10, 3, 3)$, $c = [1, 1, 1, 0, 0]$ has length $5$, $3$ ones, max $0$-run $2 \le 2$, leading $0$-run $0 \le 2$, trailing $1$-run $0 \le 2$, and max $1$-run $3 \le 3$, yet $0^3 1 c 1 = 0001111001$ has a $1$-run of length $4 > 3$; likewise at $(n, k, l) = (14, 3, 4)$ ($l > k$), $c = [1, 1, 1, 1, 0, 0, 1, 0, 0]$ satisfies all L600 conditions yet $0^3 1 c 1$ has a $1$-run of length $5 > 4$.
- **Formalization**: Use $c(n/2 - 2, \langle r + i \rangle, l - 1)$ (`card_levyRLLCode_repaired`) and restrict the leading `1`-run of $c$ to at most $l - 1$ (`expandedLevyRLLCode`, `card_levyRLLCode_le_expanded`, `card_expanded_le_levyRLLCode_succ` in `LevyRLLCodes.lean`).

## Source & Attribution

- **Title**: *On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted run-lengths*
- **Author(s)**: Lidija Stanovnik, Miha Moškon, Miha Mraz
- **Copyright**: Copyright © 2024 Lidija Stanovnik, Miha Moškon, Miha Mraz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18458 (`arXiv:2410.18458v1`); DOI: https://doi.org/10.1007/s40314-024-03055-0; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematics**: Covers every mathematical definition, formula, construction, lemma, proposition, and corollary in Sections 1–7 of `arXiv:2410.18458v1` (Eq. `(1)`, Constructions `1–8`, Propositions `1–16`, the cyclic Carlitz generating function $F_q(z)$, Section 4 Lemma, Corollary, and pruning lower bound, Section 6 enumerative unranking and compact-storage existence, and Section 7 Hamming-distance additivity).
- **Amended source statements**: Nine printed expressions and statements in `arXiv:2410.18458v1` require adjustment under the paper's standing assumptions. Each literal formulation is accompanied by a counterexample in `ErrataCounterexamples.lean` (documented in `## Formalization Notes`), and the amended statement is proved in the corresponding main module. Minor typographical normalizations (such as exact divisibility `2 * i₀ = n ∧ 2 * j₀ = p` in Proposition `10`, the boundary guard `1 ≤ j` in Construction `6`, and variable-index alignments in Section `6`) are noted in the respective module headers.
- **Non-theorem boundaries**: Empirical computer-search benchmarks in Table `1` (`n ≤ 16`) and Table `2` (`n ≤ 30`) are computational search tables rather than mathematical theorems; exact small-parameter evaluations matching Table `2` (such as `(6, 2, 2)`, `(6, 3, 3)`, `(8, 2, 2)`, `(8, 2, 3)`, and `|D_{6,2}| = 2`) are verified formally. Open research questions mentioned in Section `7` (optimality of Construction `1` when $n/2 - 1$ is a prime power, existence of maximum $\epsilon$-balanced codes with $|L_i^j||R_i^j| = 0$ for $i > n/2$, and large Hamming-distance pairs across distinct splits $i \neq j$) are informal discussion remarks rather than proved results.

## Module Map

All modules export definitions and theorems inside `namespace Papers.arxiv_2410_18458` via the root module `Papers/arxiv_2410_18458.lean`.

| Module | Paper Coverage & Key Declarations |
| --- | --- |
| `Basic.lean` | Section 2.1 notation and preliminary definitions: Macaulay ramp `macaulayRamp`, bounded compositions `boundedPosCompositions` / `boundedCompCount` (`card_boundedPosCompositions`, Eq. `(1)`), `wordMul`, `IsNonOverlapping` (bridged to `List.IsNonOverlappingSet`), `maxNonOverlappingCard`, `IsEpsBalanced`, `IsPolarityBalanced`, `IsMaximalIn`, and `dyckBoolWords` (`DyckStep.toUpperBool`). |
| `FimmelPartition.lean` | Section 2.2 Construction `3` (`FimmelPartition`, `code`, `code_isNonOverlapping`), Proposition `2` (`allWords`, `no_proper_prefix_eq_proper_suffix`), Proposition `3` (`unique_levelSplit`, `unique_index`), and `card_code`. |
| `BalancedCodes.lean` | Section 3 First Proposition (`card_epsBalancedPrimitiveWords_repaired`), Proposition `5` (`card_le_epsBalanced_upperBound_repaired`, `card_le_epsBalanced_moebius_upperBound_repaired`, `card_le_epsBalanced_moebius_real_upperBound_repaired`), Proposition `6` (`max_polarityBalanced_length_two`), Propositions `7–8` (`leftBal`, `rightBal`, `code_eq_biUnion_bal`), Construction `4` (`epsBalancedCode`, `epsBalancedCode_eq_filter`, `epsBalancedCode_isNonOverlapping`, `epsBalancedCode_isEpsBalanced`), and Proposition `9` (`card_epsBalancedCode_repaired`). |
| `BilottaDyck.lean` | Section 2.2 Construction `1` (`bilottaOdd`, `bilottaEven`, `bilottaEvenSlice`, `bilottaEvenExcluded`): Catalan sizes (`card_bilottaOdd`, `card_bilottaEven_even`, `card_bilottaEven_odd`), balance, non-overlapping property, and maximality (`bilottaOdd_isMaximal`, `bilottaEven_isMaximal`). |
| `LevyCodes.lean` | Section 2.2 Construction `2` (`levyCode`) and Proposition `1` (`boundedRunCoreWords`, `card_boundedRunCoreWords`, `card_levyCode_eq_sum_boundedCompCount`, `card_levyCode_repaired`, `levyCode_nonempty`, `card_levyCode_eight_two`). |
| `CyclicRunLength.lean` | Section 2.1 Smirnov/cyclic Carlitz words (`smirnovWordsOfLen`, `cyclicCarlitzWords`, `card_cyclicCarlitzWords`) and Section 4 cyclic run-length preservation (`hasCyclicMaxRun_of_nonOverlapping`) and Proposition `11` (`cyclicRLLWords`, `card_cyclicRLLWords_repaired`, `card_cyclicRLLWords_l_eq_one`). |
| `RunLengthCodes.lean` | Section 4 Lemma (`card_primitiveCyclicRLLWords_repaired`, `card_primitiveCyclicRLLWords_of_two_le`), Corollary (`maxRLLNonOverlappingCard_le_rll_upperBound_repaired`), lower bounds (`rll_sub_two_lowerBound`, `rll_lowerBound_repaired`), and Construction `5` (`RLLPartition`, `FimmelPartition.toRLLPartition`, `rllPartitionBoolWitness_spec`). |
| `MaximalBalanced.lean` | Section 2.2 Levy–Yaakobi bound (`card_le_polarityBalanced_half_upperBound`, `card_le_polarityBalanced_real_upperBound`) and Section 3 Proposition `10` foundations (`MaximalLeftCond`, `MaximalRightCond`, `symm` reversal duality, block-bifix lemmas). |
| `MaximalBalancedSufficiency.lean` | Section 3 Proposition `10` sufficiency `(⇐)` (`FimmelPartition.maximal_epsBalancedCode_of_conds`) and shared block-flattening prefix/suffix lemmas. |
| `MaximalBalancedRightBranch.lean` | Section 3 Proposition `10` necessity `(⇒)` right-block branch `y ∈ R` (`FimmelPartition.maximal_epsBalancedCode_right_branch`). |
| `MaximalBalancedLeftChain.lean` | Section 3 Proposition `10` necessity `(⇒)` left-block non-constant chain contradiction (`FimmelPartition.leftChain_nonconst_contradiction`). |
| `MaximalBalancedCharacterization.lean` | Section 3 Proposition `10` full left-block branch, bidirectional characterization (`FimmelPartition.maximal_epsBalancedCode_iff`), and concrete non-degenerate witness (`exists_maximal_epsBalancedCode_witness`). |
| `RestrictedDyck.lean` | Section 5 restricted Dyck words (`dyckRLLWords`, `dyckRLLHatWords`), Construction `7` (`bilottaEvenRLL`), Proposition `13` (`card_bilottaEvenRLL_even`, `card_bilottaEvenRLL_odd`), Proposition `14` (`card_dyckRLLWords_one`, `card_dyckRLLHatWords_two`, `card_dyckRLLWords_sub_one`, `card_dyckRLLWords_le_hat_le`), and Proposition `15` (`card_dyckRLLWords_two_repaired` via Narayana numbers). |
| `BalancedRunLength.lean` | Section 5 Construction `6` (`BalancedRLLPartition`, `balRllLeftStep`, `balRllRightStep`, `code_eq_filter`, `code_isNonOverlapping`, `code_isEpsBalanced`, `code_hasMaxRun`, `FimmelPartition.toBalancedRLLPartition`, and witness `balancedRllBoolWitness_spec`). |
| `LevyRLLCodes.lean` | Section 5 Construction `8` (`levyRLLCode`), Proposition `16` (`card_levyRLLCode_eq_sum_boundedCompCount`, `card_levyRLLCode_repaired`, Table `2` small checks), and the expanded sandwich code (`expandedLevyRLLCode`, `card_levyRLLCode_le_expanded`, `card_expanded_le_levyRLLCode_succ`, `levyRLLCode_eight_two_two_card_lt_expanded`). |
| `EnumerativeEncoding.lean` | Section 2.1 ordinary generating function `cyclicCarlitzSeries` (`cyclicCarlitzSeries_mul_denom`), Section 6 enumerative unranking and compact-storage existence (`fimmelLevelUnrank_spec`, `fimmelCodeUnrank`, `fimmelCompactUnrank`, `exists_fimmelPartition_zero_prod_gt_half`, `epsBalancedUnrank_spec`, `rllCodeUnrank`, `rllBoundaryPowersUnrank`), and Section 7 Hamming additivity (`wordHammingDist_eq_hammingDist`, `wordHammingDist_append`, `wordHammingDist_codeSplit`). |
| `ErrataCounterexamples.lean` | Machine-checked counterexamples for all nine formalization notes in `arXiv:2410.18458v1` (`erratum_bilottaEven_size_summary` through `erratum_prop16_and_expanded_levyRLL`). |
