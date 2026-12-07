# More results on stack-sorting for set partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Samanyu Ganesh, Lanxuan Xia, and Bole Ying**, *"More results on stack-sorting for set partitions"* (`arXiv:2408.05377v1`, 2024).

## Formalization Notes

The notes below record factual statement and proof-step discrepancies encountered while formalizing **Samanyu Ganesh, Lanxuan Xia, and Bole Ying**, *"More results on stack-sorting for set partitions"* (`arXiv:2408.05377v1`, 2024), together with compiling counterexamples on standardized sock sequences and the corresponding amended statements proved under standard Lean axioms.

---

### 1. Proof Heuristic for Theorem 3.1 (`proofs1.tex:12-22`)

- **Source location (`arXiv:2408.05377v1`)**: Section 3, proof of Theorem 3.1 (`proofs1.tex:12-22`).
- **Note**: Theorem 3.1 states that membership in $\mathrm{img}(\phi_{\overline{aba}})$ is decidable in $O(n^3)$ time. The theorem statement holds, but the six-step greedy procedure described in `proofs1.tex:13-20` disagrees with $\mathrm{img}(\phi_{\overline{aba}})$ in both directions:
  1. **Step 1 (requiring the right-subsequence to be sorted) produces false negatives**: by Lemma 2.3, $\phi_{\overline{aba}}(p) = Q \, \mathrm{rev}(p')$ only requires $p'$ (and hence the right-subsequence $\mathrm{rev}(p')$) to avoid *consecutive* $aba$, not non-consecutive $aba$. On the length-4 standardized sequence $q = 0120 = abca$, $\phi_{\overline{aba}}(0210) = 0120$, yet $0120$ is unsorted at split $0$ and every split $\ge 1$ leaves a right-subsequence with no repeated socks, so the literal procedure rejects $q$.
  2. **Step 4 (greedy reverse consecutive-pair matching without left-neighbor premier-sandwich verification) produces false positives even when the right-subsequence is sorted**: inserting $\eta_t$ into a consecutive pair $(c, c)$ at gap $g$ of $p'$ creates an earlier sandwiched sock $c$ whenever $g > 0$, gap $g - 1$ was not used at step $t - 1$, and $p'[g - 1] = \eta_t$. On the length-8 standardized sequence $q = 01213330$, split $2$ gives left-subsequence $01$ and sorted right-subsequence $213330$ ($\mathrm{rev}(p')$ for $p' = 033312$), so the literal greedy scan matches $0$ and $1$ to the two $(3, 3)$ pairs and accepts $q$, whereas $q \notin \mathrm{img}(\phi_{\overline{aba}})$.
- **Counterexample and formalization**:
  - Compiling counterexamples: `literalConsAbaHeuristic_false_negative` and `literalConsAbaHeuristic_false_positive` in [`ImageAlgAba.lean`](Papers/arxiv_2408_05377/ImageAlgAba.lean).
  - Repaired $O(n^3)$ algorithm and Theorem 3.1 proof: `ValidSandwichGaps`, `mem_image_phiConsAba_iff`, `isInImageConsAba`, `isInImageConsAbaTimed`, `isInImageConsAbaSteps_le`, `isInImageConsAba_iff_exists_preimage`, and `isInImageConsAba_iff_mem_imageFinset` in [`ImageAlg.lean`](Papers/arxiv_2408_05377/ImageAlg.lean).

---

### 2. Proof Heuristic for Theorem 3.2 (`proofs1.tex:37-85`)

- **Source location (`arXiv:2408.05377v1`)**: Section 3, proof of Theorem 3.2 (`proofs1.tex:37-85`).
- **Note**: Theorem 3.2 states that membership in $\mathrm{img}(\phi_{aba})$ is decidable in $O(n^3)$ time. The theorem statement holds, whereas the greedy divider-merging $\gamma$-invariant procedure in `proofs1.tex:37-57` (while matching both worked examples in `proofs1.tex:61-74`) commits to initial greedy $aba$ dividers and merges them left-to-right without exploring alternative recursive block splits allowed by Lemma 2.1. On the length-9 standardized sequence $q = 010221033 = abaccbadd$, initial dividers produce $ab \mid accb \mid add$ (two dividers), the run $cc$ removes one divider ($abaccb \mid add$), the second $b$ triggers $k = -1$ and inserts a divider ($abacc \mid b \mid add$), and the trailing run $dd$ removes at most one divider, ending with $\gamma(q) = -1 < 0$. However, $q = (abacc)(ba)dd = \phi_{aba}(cacab)\,\phi_{aba}(ab)\,dd = \phi_{aba}(320201301)$ lies in $\mathrm{img}(\phi_{aba})$ (since $\phi_{aba}(20201) = 01022 = abacc$ and $\phi_{aba}(01) = 10 = ba$, with standardized preimage $012123023$).
- **Counterexample and formalization**:
  - Worked-table checks and compiling counterexample: `literalAbaDividerGamma_example_pos`, `literalAbaDividerGamma_example_neg`, and `literalAbaDividerGamma_counterexample` in [`ImageAlgAba.lean`](Papers/arxiv_2408_05377/ImageAlgAba.lean).
  - Repaired $O(n^3)$ dynamic-programming algorithm and Theorem 3.2 proof: `mem_image_phiAba_iff`, `mem_image_phiAba_of_trailingRun_iff`, `abaFactorTable`, `isInImageAba`, `isInImageAbaTimed`, `isInImageAbaSteps_le`, `isInImageAba_iff_exists_preimage`, and `isInImageAba_iff_mem_imageFinset` in [`ImageAlgAba.lean`](Papers/arxiv_2408_05377/ImageAlgAba.lean).

---

### 3. Intermediate Binomial Formula in Theorem 4.1 (`proofs2.tex:9-11`)

- **Source location (`arXiv:2408.05377v1`)**: Section 4, proof of Theorem 4.1 (`proofs2.tex:9-11`).
- **Note**: Theorem 4.1 states that the maximum number of preimages of a length-$n$ sequence under $\phi_{\overline{aba}}$ grows at least exponentially with $n$. In its proof, `proofs2.tex:11` states that $p^* = a_1 a_2 \cdots a_m a_{m+1}^k$ has $\binom{k+m-1}{k-1}$ preimages under $\phi_{\overline{aba}}$ by choosing arbitrary positions for the remaining $k - 1$ copies of $a_{m+1}$. Unlike $\phi_{aba}$, consecutive $aba$ avoidance only pops a singleton sock between two copies of $a_{m+1}$ when that gap contains *exactly one* sock; placing two or more socks in the same gap leaves them unsandwiched on the stack. For $m = 2, k = 2$ ($p^* = 0122$), $\phi_{\overline{aba}}(2012) = 2102 \neq 0122$, so $0122$ has $2$ standardized preimages ($\{2021, 2210\} \mapsto \{0102, 0012\}$ standardized) rather than $\binom{3}{1} = 3$.
- **Counterexample and formalization**:
  - Compiling counterexample: `card_preimage_consExpTarget_two_two` and `card_preimage_consExpTarget_two_two_ne_choose` in [`PreimagesFertility.lean`](Papers/arxiv_2408_05377/PreimagesFertility.lean).
  - Repaired lower bound and Theorem 4.1 proof: placing at most one singleton into each of the $k - 1$ gaps between adjacent copies of $a_{m+1}$ constructs $2^{k-1}$ distinct preimages whenever $k \ge 1$ and $k - 1 \le m$ (`two_pow_le_card_preimage_consExpTarget`), yielding $2^{\lfloor (n-1)/2 \rfloor} \le \mathrm{maxPreimages}(\phi_{\overline{aba}}, n)$ (`two_pow_le_maxPreimages_phiConsAba`, `exists_exp_lower_bound_maxPreimages_phiConsAba`).

---

### 4. Set vs. Fixed-Multiset Scope of $S(M)$ in Proposition 2.2 & Theorem 5.1 (`nutsandbolts.tex:5,23-25`, `proofs3.tex:5-13`)

- **Source location (`arXiv:2408.05377v1`)**: Section 2, Definition of $S(M)$ and Proposition 2.2 (`nutsandbolts.tex:5,23-25`), and Section 5, Theorem 5.1 (`proofs3.tex:5-13`).
- **Note**: Section 2 (`nutsandbolts.tex:5`) defines $S(M)$ for "a set (or multiset) of socks" with the variable-length alphabet example $a_1, a_1 a_2, a_1 a_1 a_2, \dots \in S(M)$, and Theorem 5.1 states "let $M$ be a set of socks" and constructs $p = a_1 a_2 a_1 a_3 \cdots a_1 a_m a_1$ with arbitrarily many distinct socks. Under the variable-length alphabet-set interpretation (`alphabetSeqs k n` over an alphabet of size $k \ge 2$), both Proposition 2.2 and Theorem 5.1 hold unconditionally (already at lengths $3$ and $4$ via $010$ or $0101$), and on variable-length sub-multisets (`submultisetSeqs M`, matching `nutsandbolts.tex:5`) they hold whenever every avoided pattern has at least $2$ distinct socks. Under the fixed-multiset permutation interpretation (`multisetSeqs M`), however (where Xia's `arXiv:2309.14644` Proposition 5.2 assumes $\sigma$ has at least $2$ distinct socks):
  1. For the monochromatic non-$a^i b a^j$ pattern $\sigma = aa$ ($00$) and $M = \{0, 0, 1\}$, `multisetSeqs M` contains unsorted $010$, yet every sequence in `multisetSeqs M` becomes sorted within $2$ passes (and the unique unsorted sequence $010$ in $1$ pass) under $\phi_{00}$.
  2. For the multi-pattern set $G = \{abac, abca\}$ ($[[0,1,0,2],[0,1,2,0]]$, where every pattern has $3$ distinct socks and avoids $a^i b a^j$) and $M = \{0, 0, 1, 1, 2\}$, `multisetSeqs M` contains unsorted sequences, yet every sequence in `multisetSeqs M` becomes sorted within $2$ passes under $\phi_G$ (and likewise under bottom-to-top $\phi^{\mathrm{BTT}}_{\{caba, abca\}}$).
- **Counterexample and formalization**:
  - Compiling fixed-multiset counterexamples: `multisetSeqs_counterexample_single_aa`, `multisetSeqs_counterexample_multi_four`, and `multisetSeqs_counterexample_multi_four_btt` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).
  - Unconditional alphabet-set theorems and sub-multiset theorems: `phiMultiPattern_aba_or_abab`, `exists_unsortable_alphabetSeqs_phiMultiPattern`, `exists_unsortable_alphabetSeqs_phiMultiPatternBTT`, `exists_unsortable_alphabetSeqs_phiPattern`, `exists_unsortable_alphabetSeqs_phiPatternBTT`, `submultisetSeqs_unsortable_phiMultiPattern`, and `submultisetSeqs_unsortable_phiPattern` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).

---

### 5. Stack Pattern Orientation in Theorems 5.2 & 5.4 (`introduction.tex:5,9`, `proofs3.tex:19-39`)

- **Source location (`arXiv:2408.05377v1`)**: Section 1 (`introduction.tex:5,9`) and Section 5, Theorems 5.2 and 5.4 (`proofs3.tex:19-39`).
- **Note**: Section 1 defines $\phi_S$ by testing patterns in $S$ read from *top to bottom* in the stack (`phiAbaAab`), whereas the proof of Theorem 5.2 (`proofs3.tex:24`) states that passing $x^{l_1} s_1 \cdots$ through $\phi_{\{aba, aab\}}$ causes the $aab$ avoidance to pop all but one copy of $x$ in $x^{l_1}$ before $s_1$ enters the stack. When $l_1 = 2$ and the first sock $y \neq x$ of $s_1$ arrives above $xx$ on the stack, the stack reads $yxx = baa$ from top to bottom and $xxy = aab$ from *bottom to top* (matching Xia's `arXiv:2309.14644` convention). Under literal top-to-bottom $\phi_{\{aba, aab\}}$ (`phiAbaAab`), $001$ pushes completely onto the stack as $100$ (top-to-bottom $baa$, avoiding $aab$) and outputs sorted $100$ (whereas `phiAbaBaa` maps $001$ to unsorted $010$), and all $5$ standardized sequences of length $3$ are $1$-stack-sortable under `phiAbaAab`, giving $s(3) = 5 \neq 2^{3-1} = 4$. Under bottom-to-top $\{aba, aab\}$ avoidance (`phiMultiPatternBTT [patAba, patAab]`, which equals top-to-bottom $\phi_{\{aba, baa\}}$ = `phiAbaBaa`), $s(n) = 2^{n-1}$ holds for every $n \ge 1$.
- **Counterexample and formalization**:
  - Orientation duality: `phiMultiPatternBTT_eq_phiMultiPattern_map_reverse` and `phiMultiPatternBTT_aba_aab` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).
  - Compiling top-to-bottom counterexample at $n = 3$: `card_sortableAbaAabSeqs_three` and `card_sortableAbaAabSeqs_three_ne` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).
  - Exact characterization and $2^{n-1}$ enumeration under bottom-to-top $\{aba, aab\}$ (`phiAbaBaa`): `isSortedSockSeq_phiAbaBaa_iff`, `card_sortableAbaBaaSeqs`, and `card_sortableMultiPatternBTT_aba_aab` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).

---

### 6. Binomial Upper Index in Theorem 5.4 (`proofs3.tex:33-39`)

- **Source location (`arXiv:2408.05377v1`)**: Section 5, Theorem 5.4 (`proofs3.tex:33-39`).
- **Note**: Theorem 5.4 prints $s(n, r) = \binom{n}{r-1}$ in its statement (`proofs3.tex:34`) and penultimate sentence (`proofs3.tex:38`), while the final two sentences of the same proof (`proofs3.tex:38`) note $\sum_{i=0}^{n-1} \binom{n-1}{i} = 2^{n-1}$ and state explicitly that the $s(n, r)$ entries form row $n - 1$ of Pascal's triangle, i.e., $s(n, r) = \binom{n-1}{r-1}$. Indeed, for $n = 2, r = 2$, Example 5.3 (`proofs3.tex:27-29`) lists the $1$-stack-sortable sequences of length $2$ as $aa$ ($r = 1$) and $ab$ ($r = 2$), so $s(2, 2) = 1 = \binom{1}{1} \neq \binom{2}{1} = 2$.
- **Counterexample and formalization**:
  - Compiling counterexample at $(n, r) = (2, 2)$: `card_sortableAbaBaaBySocks_two_two_ne_choose` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).
  - Repaired enumeration $s(n, r) = \binom{n-1}{r-1}$ for all $n, r \ge 1$: `card_sortableAbaBaaBySocks` and `card_sortableMultiPatternBTTBySocks_aba_aab` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).

---

### 7. Numerator Degree / Coefficient Index Shift in Conjecture 6.1 (`future_directions.tex:5-7`)

- **Source location (`arXiv:2408.05377v1`)**: Section 6, Conjecture 6.1 (`future_directions.tex:5-7`).
- **Note**: Conjecture 6.1 states that the maximum number of preimages under $\phi_{\overline{aba}}$ of a set partition of length $n$ is given by $F(x) = \frac{2x}{1 - 2x + \sqrt{1 - 4x^3}}$. Expanding $F(x) = x + x^2 + x^3 + 2x^4 + 3x^5 + 4x^6 + 7x^7 + \cdots \in \mathbb{Q}[[x]]$ under standard ordinary generating function indexing $[x^n] F(x)$ yields $[x^3] F(x) = 1 \neq 2 = \mathrm{maxPreimages}(\phi_{\overline{aba}}, 3)$, because the numerator carries an extra factor of $x$: the sequence $\mathrm{maxPreimages}(\phi_{\overline{aba}}, n)$ ($1, 1, 2, 3, 4, 7, 11, \dots$ for $n = 1, 2, 3, \dots$) equals $[x^{n+1}] F(x)$ (equivalently $[x^n] \frac{2}{1 - 2x + \sqrt{1 - 4x^3}}$).
- **Counterexample and formalization**:
  - Compiling counterexample at $n = 3$: `coeff_three_consAbaGF_ne_maxPreimages` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).
  - Index-aligned open conjecture `Prop` and verified initial coefficients: `MaxPreimagesConsAbaGFConjecture`, `exists_powerSeries_consAbaGF`, and `coeff_consAbaGF_small` in [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean).

---

### 8. Definition of $k$-Stack-Sortability (`introduction.tex:11`, `proofs3.tex:20-39`)

- **Source location (`arXiv:2408.05377v1`)**: Section 1 (`introduction.tex:11`) and Section 5, Theorem 5.2, Example 5.3, and Theorem 5.4 (`proofs3.tex:20-39`).
- **Note**: Section 1 (`introduction.tex:11`) informally describes a set partition as $k$-stack-sortable if it "first becomes sorted after $k$ passes through the stack", whereas Theorem 5.2, Example 5.3, and Theorem 5.4 (`proofs3.tex:20-39`) explicitly count already-sorted sequences ($aa$, $ab$, and the empty sequence) as $1$-stack-sortable ($s(2) = 2$). Matching Section 5, `IsKStackSortable φ k p` in [`StackSort.lean`](Papers/arxiv_2408_05377/StackSort.lean) is defined as `IsSortedSockSeq (φ^[k] p)`.

## Source & Attribution

- **Title**: *More results on stack-sorting for set partitions*
- **Author(s)**: Samanyu Ganesh, Lanxuan Xia, Bole Ying
- **Copyright**: Copyright © 2024 Samanyu Ganesh, Lanxuan Xia, Bole Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05377 (`arXiv:2408.05377v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All lemmas, propositions, theorems, worked examples, and benchmarks from Sections 1–5 of `arXiv:2408.05377v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms. The three open computational conjectures in Section 6 (Conjectures 6.1–6.3) are formalized as `Prop` definitions accompanied by proved small-length sanity checks. Statement and proof-step discrepancies identified during formalization are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 1–2: Sock sequences, standardization & set partitions | [`Defs.lean`](Papers/arxiv_2408_05377/Defs.lean) | Left-to-right standardization (`standardize`), equivalence (`SockEquiv`, `OrderIsoSock`), restricted growth functions (`IsStandardized`, `standardizedSeqs`), canonical bijection `standardizedSeqEquivFinpartition` onto `Finpartition (Finset.univ : Finset (Fin n))`, Bell-number count `card_standardizedSeqs`, sorted sequences (`IsSortedSockSeq`), and subsequence/consecutive pattern containment (`ContainsSockPattern`, `ContainsConsSockPattern`, `IsAbaPowerPattern`). |
| Sections 1–2: Stack-sorting maps, Lemma 2.1 & Lemma 2.3 | [`StackSort.lean`](Papers/arxiv_2408_05377/StackSort.lean) | Deterministic stack-sorting machines (`phiPattern`, `phiConsPattern`, `phiMultiPattern`, `phiAba`, `phiConsAba`, `phiAbaAab`, `phiAbaBaa`, `stdMap`), Figure 1 trace (`phiAba_figure1_example`), $k$-stack-sortability (`IsKStackSortable`, `IsEventuallySortable`), preimages and fertility numbers (`preimageFinset`, `imageFinset`, `maxPreimages`, `IsFertilityNumber`), Xia's recursive block-splitting Lemma 2.1 (`phiAba_blocks`, `phiAba_block_split`, `phiAba_block_split_tail`, `phiAba_single_block`), and the premier-sandwiched decomposition Lemma 2.3 (`sandwichRun`, `phiConsAba_eq_sandwich_append_reverse`). |
| Section 3: Image algorithm for $\phi_{\overline{aba}}$ (Theorem 3.1) | [`ImageAlg.lean`](Papers/arxiv_2408_05377/ImageAlg.lean) | Exact sandwich-gap characterization `mem_image_phiConsAba_iff` and $O(n^3)$ decision procedure `isInImageConsAba` with coupled step-counted runner `isInImageConsAbaTimed` (`isInImageConsAbaTimed_fst`, `isInImageConsAbaSteps_le`) and soundness/completeness (`isInImageConsAba_iff_exists_preimage`, `isInImageConsAba_iff_mem_imageFinset`). |
| Section 3: Image algorithm for $\phi_{aba}$ (Theorem 3.2) | [`ImageAlgAba.lean`](Papers/arxiv_2408_05377/ImageAlgAba.lean) | Exact trailing-run factor characterization (`mem_image_phiAba_iff`, `mem_image_phiAba_of_trailingRun_iff`), $O(n^3)$ bottom-up dynamic-programming decision procedure `isInImageAba` with coupled step-counted runner `isInImageAbaTimed` (`isInImageAbaTimed_fst`, `isInImageAbaSteps_le`) and soundness/completeness (`isInImageAba_iff_exists_preimage`, `isInImageAba_iff_mem_imageFinset`), plus counterexamples to the literal proof heuristics (`literalAbaDividerGamma_counterexample`, `literalConsAbaHeuristic_false_negative`, `literalConsAbaHeuristic_false_positive`). |
| Section 4: Preimage growth & fertility numbers (Theorems 4.1–4.4) | [`PreimagesFertility.lean`](Papers/arxiv_2408_05377/PreimagesFertility.lean) | Word-to-partition preimage counting bijections (`card_preimageFinset_stdMap_phiConsAba`, `card_preimageFinset_stdMap_phiAba`), exponential maximum-preimage growth for $\phi_{\overline{aba}}$ (`two_pow_le_maxPreimages_phiConsAba`, `exists_exp_lower_bound_maxPreimages_phiConsAba`) and $\phi_{aba}$ (`card_preimage_phiAba_consExpTarget`, `choose_le_maxPreimages_phiAba`, `exists_exp_lower_bound_maxPreimages_phiAba`), and universal positive fertility numbers for $\phi_{\overline{aba}}$ (`exists_card_preimage_phiConsAba_eq`, `isFertilityNumber_phiConsAba`) and $\phi_{aba}$ (`exists_card_preimage_phiAba_eq`, `isFertilityNumber_phiAba`). |
| Section 2 (Prop. 2.2), Section 5 (Theorems 5.1, 5.2, 5.4; Ex. 5.3) & Section 6 (Conjectures 6.1–6.3) | [`MultiplePatterns.lean`](Papers/arxiv_2408_05377/MultiplePatterns.lean) | Bottom-to-top orientation duality (`phiPatternBTT`, `phiMultiPatternBTT`), necessity of avoiding $aba$ (`exists_unsortable_alphabetSeqs_phiMultiPattern`, `exists_unsortable_alphabetSeqs_phiPattern`, `submultisetSeqs_unsortable_phiMultiPattern`), structural characterization and enumeration of $1$-stack-sortable set partitions under $\phi_{\{aba, aab\}}$ (`isSortedSockSeq_phiAbaBaa_iff`, `card_sortableAbaBaaSeqs`, `sortableAbaBaaSeqs_two`, `card_sortableAbaBaaBySocks`), and `Prop` definitions of Conjectures 6.1–6.3 (`MaxPreimagesConsAbaGFConjecture`, `coeff_consAbaGF_small`, `coeff_three_consAbaGF_ne_maxPreimages`, `MaxPreimagesAbaStaircaseConjecture`, `ImageConsAbaBellBoundConjecture`) with verified small-$n$ evaluations. |
