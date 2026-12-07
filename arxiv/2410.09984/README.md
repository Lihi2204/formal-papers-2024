# Asymptotically Optimal Representation of Palindromic Structure

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Itzhaki, *"Asymptotically Optimal Representation of Palindromic
Structure"* (`arXiv:2410.09984v3`, October 2024; TeX source title *"Palindromes Compression and
Retrieval"*). All theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Asymptotically Optimal Representation of Palindromic Structure* (TeX source title: *Palindromes Compression and Retrieval*)
- **Author(s)**: Michael Itzhaki
- **Year**: 2024
- **Copyright**: Copyright © 2024 Michael Itzhaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09984v3 (`arXiv:2410.09984v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on Mathlib (`List.Palindrome`, `Equiv.Perm`, `Nat.log`,
`Nat.clog`), `Cslib` (`Cslib.BitString.equivFin`,
`Cslib.DataStructure.Dictionary.KickTree.FourRussians.{rank1,select1}`), and `CslibFrontier`
(`Cslib.Algorithms.Lean.Palindrome.{IsPalRadius,radius,maxPalindrome,manacher}`,
`Nat.{twoTower,logStar}`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_09984/Defs.lean` | `PalMatch`, `IsPeriod`, `IsPeriodic`, `minPeriod`, Fine–Wilf periodicity lemma, Lemma 2.1 (`p:pal-per`), `IsPalDependent` (Def. 2.2), `IsPalZiminWord` (Def. 2.3), Observation 4.4 (`o:per-pal-struc`), Lemma 4.6 (`l:tomo-pal`). |
| `Papers/arxiv_2410_09984/Entropy.lean` | Lemma 3.1 (ternary uniqueness up to permutation + explicit reconstruction), quaternary counterexample, $\Omega(n)$-bit entropy lower bound, Lemma 3.4 & Algorithm 1 (`O(n)`-bit, `O(n)`-step Elias-gamma compression/decompression of Manacher arrays including bit-packing/unpacking). |
| `Papers/arxiv_2410_09984/Alphabet.lean` | Lexicographically minimal preimage `lexMinPreimage`, Observation 4.3 (`o:pal-set`) + disproof of literal wording, Lemma 4.5 (`l:expo`), Theorem 4.1 (`t:pal-struc`), Corollary 4.2 (`ipf`, `ipfWord`), Lemma 3.2 (`l:logalpha`), Corollary 3.3 (`O(n log log n)` encoding). |
| `Papers/arxiv_2410_09984/CFArray.lean` | Close-Free Arrays (`CFSeparated`, `CFArray`, Algorithms 2–3 `alg:fit`/`alg:find`), counterexample to literal difference constraint, log-sum bound, `find_eq`, `findSteps_le` (`≤ log*(A i) + 1`), `totalFitSteps_le`, `bitSize_le`, `bitSize_linear_le`. |
| `Papers/arxiv_2410_09984/RankSelect.lean` | Linear-space `O(1)`-time `RankSelect` (`rank1`, `select1`, `pred1`, Section 2, Jacobson 1989 / Clark 1996) using `FourRussians` bit-block lookups (`≤ 64 * m + 64` bits including headers and ragged-array offsets, `≤ 8` lookups for `pred1` including Four-Russians lookups). |
| `Papers/arxiv_2410_09984/PeriodicRuns.lean` | Reflection-composition periodicity, Lemma 5.1 (`nonPeriodic_manacher_cfArray`), `IsCentric` (Def. 5.2), Lemma 5.3, Corollary 5.4, maximal periodic runs (`IsMaximalRun`, exact `O(1)` length formula `periodic_maxPalindrome_length_eq`, Fine–Wilf overlap bound), global repaired Lemma 5.8 (`shortOrNonPeriodic_cfSeparated`, `periodArray_cfSeparated`), and Section 5 counterexample witnesses. |
| `Papers/arxiv_2410_09984/FastAccess.lean` | `ScaleTable`, `CompressedManacher`, exact `queryLength_eq`, `query_eq_radius`, `query_manacher_eq`, `querySteps_le` (`≤ 2 * log*(2n+1) + 12`), `bitSize_le` (`≤ 896 * n + 254` including scalar headers, level/scale pointers, and ragged-array offsets), `compressedManacher_main_theorem` (Corollary 5.9 & Main Theorem), and concrete non-vacuity witnesses. |

## Paper-to-Lean Inventory

All declarations reside in `namespace Papers.arxiv_2410_09984`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Fine–Wilf lemma (§2, `main.tex:208`) | `fineWilf_isPeriod`, `fineWilf_of_two_mul_le`, `minPeriod_dvd_of_two_mul_le` |
| Lemma 2.1 (`p:pal-per`, `main.tex:214-216`) | `palindrome_suffix_iff_isPeriod`, `palindrome_drop_iff_isPeriod`, `palindrome_take_sub_iff_isPeriod` |
| Definition 2.2 (`main.tex:218-220`) | `IsPalDependent`, `isPalDependent_iff_exists_pal_suffix` |
| Definition 2.3 (`main.tex:228-230`) | `IsPalZiminWord`, `IsPalZiminWord.palindrome`, `IsPalZiminWord.length_ge` |
| Rank/Select index (§2, `main.tex:232`) | `RankSelect`, `RankSelect.build`, `RankSelect.rank1_eq`, `RankSelect.select1_eq`, `RankSelect.pred1_eq`, `RankSelect.rank1Steps_le`, `RankSelect.select1Steps_le`, `RankSelect.pred1Steps_le`, `RankSelect.bitSize_le` |
| Lemma 3.1 (`main.tex:240-265`) & quaternary note (`main.tex:267-269`) | `ternary_palMatch_exists_perm`, `reconstructTernary`, `reconstructTernary_perm`, `quaternary_palMatch_not_perm`, `card_manacher_ternary_lower_bound`, `encoding_length_lower_bound` |
| Lemma 3.2 (`l:logalpha`, `main.tex:272-274`) | `exists_palMatch_alphabet_le_log`, `lexMinPreimage_mem_lt_log_add_two` |
| Corollary 3.3 (`main.tex:278-280`) | `encodeViaLogAlphabet`, `decodeViaLogAlphabet`, `decodeViaLogAlphabet_encodeViaLogAlphabet`, `length_encodeViaLogAlphabet`, `corollary_loglog_small_n_witness` |
| Lemma 3.4 & Algorithm 1 (`l:compact-man`, `alg:man-dec`, `main.tex:286-352`) | `encodeManacherDiffs`, `decodeManacherDiffs`, `encodeManacherSteps_le`, `decodeManacherSteps_le`, `length_and_sum_encodeManacherDiffs`, `decodeManacherDiffs_encodeManacherDiffs`, `encodeManacherBits`, `decodeManacherBits`, `decodeManacherBits_encodeManacherBits`, `length_encodeManacherBits_le`, `encodeManacherBitsSteps_le`, `decodeManacherBitsSteps_le` |
| Theorem 4.1 (`t:pal-struc`, `main.tex:365-373`) | `lexMinPreimage`, `palMatch_lexMinPreimage`, `lexMinPreimage_le_lex`, `lexMinPreimage_indep_preceded_by_zimin`, `lexMinPreimage_minimal_alphabet`, `pal_struc` |
| Corollary 4.2 (`main.tex:378-389`) | `ipf`, `ipf_le_length_of_minAlphabet_ge`, `ziminCanonical`, `ipfWord`, `length_ipfWord`, `exists_word_length_ipf_minAlphabet` |
| Observation 4.3 (`o:pal-set`, `main.tex:393-395`) | `lexMinPreimage_exists_pal_suffix`, `obs_pal_set_literal_disproof` |
| Observation 4.4 (`o:per-pal-struc`, `main.tex:399-401`) | `repeatWord`, `periodic_palindrome_decomp` |
| Lemma 4.5 (`l:expo`, `main.tex:406-432`) | `IsMinPalBefore`, `minimal_pal_suffix_doubling` |
| Lemma 4.6 (`l:tomo-pal`, `main.tex:436-444`) | `palMatch_eq_of_pal_suffix` |
| CF-Array & Algorithms 2–3 (`alg:fit`, `alg:find`, `main.tex:467-534`) | `CFSeparated`, `cf_diff_constraint_counterexample`, `sum_log_le_of_cfSeparated`, `CFArray`, `CFArray.build`, `CFArray.find_eq`, `CFArray.findSteps_le`, `CFArray.totalFitSteps_le`, `CFArray.bitSize_le`, `CFArray.bitSize_linear_le` |
| Lemma 5.1 (`main.tex:536-541`) | `nonPeriodic_manacher_cfSeparated`, `nonPeriodic_manacher_cfArray` |
| Centric Palindrome (Def. 5.2), Lemma 5.3, Corollary 5.4 (`main.tex:546-560`) | `IsCentric`, `nonCentric_subpalindrome_length_lt`, `centric_of_two_mul_period_le`, `corollary_centric_not_contained_counterexample` |
| PPD (Def. 5.5), Observation 5.6, Lemma 5.7, Algorithm 4 (`alg:find-ppd`, `main.tex:562-616`) | `IsMaximalRun`, `isMaximalRun_maximalRunLeft_right`, `distinct_maximalRuns_overlap_lt`, `periodic_maxPalindrome_length_eq`, `ScaleTable`, `alg_find_ppd_counterexample_endpoint`, `alg_find_ppd_counterexample_midpoint`, `ppd_single_cf_counterexample` |
| Lemma 5.8 (`main.tex:618-623`) | `shortOrNonPeriodic_cfSeparated`, `periodArray_cfSeparated`, `nonCentric_single_P_counterexample` |
| Corollary 5.9 & Main Theorem (`main.tex:533, 625-637`) | `CompressedManacher`, `CompressedManacher.build`, `CompressedManacher.queryLength_eq`, `CompressedManacher.query_eq_radius`, `CompressedManacher.query_manacher_eq`, `CompressedManacher.querySteps_le`, `CompressedManacher.bitSize_le`, `compressedManacher_main_theorem` |

## Formalization Notes

All headline results of `arXiv:2410.09984v3` (the $\Theta(n)$-bit entropy bound, the exact
$IPF(k) = 2^{k-2} + 1$ ($k \ge 2$; $IPF(1) = 1$) alphabet characterization, and the `O(n)`-bit /
`O(log* n)`-access Manacher representation) hold unconditionally. During formalization, seven local
statements in `main.tex` required small clarifications or structural refinements; each discrepancy is
accompanied by a compiling witness under standard Lean axioms together with its sharp repair:

1. **Corollary 3.3 small-$n$ constant (`main.tex:278-280`, `arXiv:2410.09984v3`)**:
   The printed bound $n \log\log n$ omits an asymptotic constant / additive offset at small $n$
   (e.g., at $n = 2$, $\log_2 \log_2 2 = 0$ whereas two distinct Manacher arrays exist). We record
   this in `Papers.arxiv_2410_09984.corollary_loglog_small_n_witness` and prove the exact
   fixed-width bit-length formula `n * Nat.clog 2 (Nat.log 2 n + 2)` in
   `Papers.arxiv_2410_09984.length_encodeViaLogAlphabet`.

2. **Corollary 4.2 wording (`main.tex:378-389`, `arXiv:2410.09984v3`)**:
   The statement prose describes $IPF(k)$ as the minimal length of a *Manacher array* requiring $k$
   distinct characters, whereas the formula $1, 2, 3, 5, 9, \dots$ ($2^{k-2} + 1$ for $k \ge 2$,
   $1$ for $k = 1$) gives the minimal **string** length $n$ (whose Manacher array has length
   $2n + 1$, or $2n - 1$ excluding outer boundaries). Both directions are formalized for string
   length $n$ in `Papers.arxiv_2410_09984.ipf_le_length_of_minAlphabet_ge` and
   `Papers.arxiv_2410_09984.exists_word_length_ipf_minAlphabet`.

3. **Observation 4.3 (`o:pal-set`, `main.tex:393-395`, `arXiv:2410.09984v3`)**:
   For the lexicographically minimal preimage $S$ at a palindromically independent index $m$ with
   character $a_i$, the printed statement says that for every $j < i$ there exists a *palindromic
   suffix* of $S[..m]$ of the form $a_j P a_i$. Literally, $a_j P a_i$ cannot be a palindrome when
   $a_j \ne a_i$, and the intended property (which is what Lemma 4.5 uses) is that $S[..m]$ has a
   suffix $a_j P a_i$ whose interior $P$ is a palindrome (so replacing $a_i$ by $a_j$ would create
   a new palindromic suffix $a_j P a_j$). We witness the literal discrepancy in
   `Papers.arxiv_2410_09984.obs_pal_set_literal_disproof` and prove the intended statement in
   `Papers.arxiv_2410_09984.lexMinPreimage_exists_pal_suffix`.

4. **CF-Array separation condition (`main.tex:471` vs. `main.tex:473`, `arXiv:2410.09984v3`)**:
   The informal constraint $|i - j| = \Omega(|A[i] - A[j]|)$ at `main.tex:471` holds trivially on
   constant arrays $A[i] = 2^{K+1}$ of length $n = 2^{K+1}$ (satisfying $0 < n$ and
   $A[i] \le n$), whose bit-sum $\sum \log_2 A[i] = (K+1)n$ exceeds $K n$ for
   every constant $K$ (`Papers.arxiv_2410_09984.cf_diff_constraint_counterexample`). The
   operational separation condition stated two lines later at `main.tex:473`,
   $\min(A[i], A[j]) \le C |i - j|$ (`Papers.arxiv_2410_09984.CFSeparated`), is sound and yields
   both the log-sum bound (`Papers.arxiv_2410_09984.sum_log_le_of_cfSeparated`) and the full
   CF-Array space and query guarantees in `CFArray.lean`.

5. **Corollary 5.4 containment scope (`main.tex:558-560`, `arXiv:2410.09984v3`)**:
   Without Lemma 5.3's hypothesis that the sub-palindrome is *fully contained* in $P$, a maximal
   palindrome centered inside $P$ can extend past an endpoint of $P$ and be non-centric while having
   length $\ge 2p$. This is witnessed by
   `Papers.arxiv_2410_09984.corollary_centric_not_contained_counterexample`, and the corollary with
   containment is proved in `Papers.arxiv_2410_09984.centric_of_two_mul_period_le`.

6. **PPD (Def. 5.5), Lemma 5.7, Algorithm 4, and start-indexed PPD storage (`main.tex:562-616`, `arXiv:2410.09984v3`)**:
   Three literal details of the PPD formulation break on concrete strings:
   - Storing a single endpoint palindrome radius $e_l$ at $i$ (`main.tex:568, 608-610`) does not
     determine the length of off-endpoint centric palindromes
     (`Papers.arxiv_2410_09984.alg_find_ppd_counterexample_endpoint`).
   - At the midpoint of $P = w[i..j)$, the maximal palindrome can extend symmetrically past $i$ and
     $j$ even when both endpoint radii $e_l = e_r = 0$
     (`Papers.arxiv_2410_09984.alg_find_ppd_counterexample_midpoint`).
   - Distinct maximal periodic palindromes can share the exact same starting index $i = 0$ and the
     same dyadic length bucket (witnessed on `fibWord 8` in
     `Papers.arxiv_2410_09984.ppd_single_cf_counterexample`), preventing storage of all PPDs in a
     single start-indexed CF-Array (`main.tex:586-595`).

   We repair all three cleanly via maximal $d$-periodic runs `[L, R)` (`IsMaximalRun`), proving
   the unconditional exact formula `maxPalLen w c = min (c - 2 * L) (2 * R - c)`
   (`Papers.arxiv_2410_09984.periodic_maxPalindrome_length_eq`), the Fine–Wilf overlap separation
   between distinct maximal runs (`Papers.arxiv_2410_09984.distinct_maximalRuns_overlap_lt`), and
   dyadic scale indexing (`ScaleTable` / `CompressedManacher` in `FastAccess.lean`).

7. **Lemma 5.8 fixed-$P$ scope (`main.tex:618-623`, `arXiv:2410.09984v3`)**:
   For a single fixed periodic palindrome $P = 0^{2C+4} 1 0^{2C+4} 1 0^{2C+4}$, two adjacent
   non-centric centers inside $0^{2C+4}$ are themselves periodic (of period $1$) and violate
   `CFSeparated C` for every constant $C$
   (`Papers.arxiv_2410_09984.nonCentric_single_P_counterexample`). Classifying every center
   globally by whether `maxPalLen w c < 16 * minPeriod (maxPalindrome w c)` resolves this
   completely: short/non-periodic centers satisfy `CFSeparated 16`
   (`Papers.arxiv_2410_09984.shortOrNonPeriodic_cfSeparated`), while long periodic centers have
   their minimal periods in a `CFSeparated 1` array
   (`Papers.arxiv_2410_09984.periodArray_cfSeparated`), yielding the full Main Theorem in
   `Papers.arxiv_2410_09984.compressedManacher_main_theorem`.
