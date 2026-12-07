# Closed Repeats (`arXiv:2410.00209v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Dmitry Kosolobov, *"Closed Repeats"* (`arXiv:2410.00209v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all compiled sections (Sections 2–5, Theorems 1–3, Lemmas 1–2, Figure 1, and all three Section 5 query data structures), including self-contained proofs of every cited algorithmic primitive.

## Source & Attribution

- **Title**: *Closed Repeats*
- **Author(s)**: Dmitry Kosolobov
- **Copyright**: Copyright © 2024 Dmitry Kosolobov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00209 (`arXiv:2410.00209v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Lemma 1 (`main.tex:206-208`, `arXiv:2410.00209v1`) — left closed repeats starting at a fixed position.**
   Lemma 1 states that if $s[i..i+t_1), \ldots, s[i..i+t_k)$ are all *(right/left) closed repeats* starting at a fixed position $i$ with $t_1 \le \cdots \le t_k$, then their next occurrences satisfy $q_1 < \cdots < q_k$. This strict inequality holds for right closed repeats (`Papers.arxiv_2410_00209.rightClosedRepeat_nextOcc_strictMono`, `Papers.arxiv_2410_00209.rightClosedRepeats_list_strictMono`) and closed repeats (`Papers.arxiv_2410_00209.closedRepeats_list_strictMono`), which are the only cases used downstream in Lemma 2 and Section 5. For *left* closed repeats starting at a fixed position $i$, however, strict monotonicity fails: in `bananaWord` (`"banana"`, $i = 1$), both `"a"` ($t_1 = 1$) and `"ana"` ($t_2 = 3$) are left closed repeats starting at $i = 1$ with the same next occurrence $q_1 = q_2 = 3$. We prove this counterexample under standard Lean axioms in `Papers.arxiv_2410_00209.not_leftClosedRepeat_nextOcc_strictMono`, together with both sharp repairs: weak monotonicity $q_1 \le q_2$ for left closed repeats starting at a fixed position (`Papers.arxiv_2410_00209.leftClosedRepeat_nextOcc_mono`) and strict monotonicity of next-occurrence ending positions for left closed repeats ending at a fixed position by reversal duality (`Papers.arxiv_2410_00209.leftClosedRepeat_end_nextOcc_strictMono`).

2. **Section 5, Application 2 (*Longest Substring Repeat*, `main.tex:347`, sentence 3, `arXiv:2410.00209v1`) — right closed vs. closed repeats in Case 1.**
   Sentence 2 of `main.tex:347` correctly observes that if a longest repeat $s[p..p+t)$ in $s[i..i+\ell)$ has its second occurrence $s[q..q+t)$ satisfying $q + t < i + \ell$, then $s[p..p+t)$ is a *right closed repeat* in $s$. Sentence 3 then writes "for each closed repeat $s[p..p+t)$ in $s$ and its next occurrence $s[q..q+t)$, we form a 2D point $(p, q + t)$ with weight $t$". Indexing only *closed repeats* in Case 1 misses longest repeats that are right closed but not left closed: in `xabxabyWord` (`"xabxaby"`), the substring $s[1..7) = \text{"abxaby"}$ has unique longest repeat `"ab"` of length $2$ ($p = 1$, $q = 4$), which is right closed ($s[3] = \text{'x'} \ne \text{'y'} = s[6]$) but not left closed ($s[0] = \text{'x'} = s[3]$), and neither Case 2 nor Case 3 produces a candidate. We prove this counterexample under standard Lean axioms in `Papers.arxiv_2410_00209.xabxaby_closedRepeats_insufficient`. Indexing all *right closed repeats* in Case 1 (matching sentence 2, still at most $2n \log_2 n$ points by Theorem 1) makes the three-case construction exact and complete (`Papers.arxiv_2410_00209.LongestRepeatIndex.query_build_spec`, `wordSpace_build_le`, `query_time_le`, `query_time_le_rpow`).

3. **Indexing convention, manuscript version & unconditional primitives.**
   This formalization targets the 2024 v1 preprint (`arXiv:2410.00209v1`, `main.tex`). Strings are represented as `List α` with 0-based half-open substrings `substring s i t = s[i .. i + t)` (corresponding to 1-based closed substrings `s[i+1 .. i+t]` in `main.tex`). Every external result invoked in Sections 4–5—Ellert's Alphabet Set Testing comparison lower bound, Carter–Wegman 2-universal hashing and FKS static dictionaries, Willard's static Y-fast tries, and linear-space 2D dominance maxima via offline persistent predecessor—is proved from first principles in this package under standard Lean axioms. Sections inside `\iffalse ... \fi` (`main.tex:373-441`) are excluded from the compiled LaTeX source, and Section 6 (`main.tex:443-455`) states open problems.

## Theorem & Module Index

All declarations live in `namespace Papers.arxiv_2410_00209` across the modules under `Papers/arxiv_2410_00209/`.

| Source Item (`main.tex`) | Module | Main Lean Declaration(s) |
| :--- | :--- | :--- |
| §2 Main definition (`main.tex:140-142`) | `Defs.lean` | `IsNextOcc`, `IsRightClosedRepeat`, `IsLeftClosedRepeat`, `IsClosedRepeat`, `rightClosedRepeats`, `leftClosedRepeats`, `closedRepeats` |
| §2 Examples & extensions (`main.tex:146-151`) | `Defs.lean` | `exists_rightClosedRepeat_of_nextOcc`, `exists_leftClosedRepeat_of_nextOcc`, `exists_closedRepeat_of_nextOcc`, `leftClosedRepeatsEquivReverse`, `banana_closedRepeats`, `abcababc_rightClosedRepeats` |
| §2 Maximal repeats (`main.tex:156`) | `Structures.lean` | `IsMaximalRepeat`, `IsClosedRepeat.isMaximalRepeat`, `IsMaximalRepeat.exists_rightClosedRepeat`, `IsMaximalRepeat.exists_leftClosedRepeat`, `bacacab_maximalRepeat_not_closed` |
| §2 Runs (`main.tex:159`) | `Structures.lean` | `IsRun`, `IsRun.isClosedRepeat_and_nextOcc` |
| §2 Maximal closed substrings (`main.tex:162`) | `Structures.lean` | `IsMaximalClosedSubstring`, `closedRepeatsEquivMaximalClosedSubstrings` |
| §2 Maximal $\alpha$-gapped repeats (`main.tex:164`) | `Structures.lean` | `IsMaximalAlphaGappedRepeat`, `IsClosedRepeat.isMaximalAlphaGappedRepeat`, `abaa_alphaGapped_not_closed` |
| §3 Theorem 1 (`main.tex:172-184`) | `Combinatorics.lean` | `card_rightClosedRepeats_le`, `card_leftClosedRepeats_le`, `card_closedRepeats_le` |
| §3 Theorem 2 (`main.tex:188-202`) | `Combinatorics.lean` | `expectedClosedRepeats`, `prob_closedRepeat_gt_one_eighth`, `expectedClosedRepeats_ge`, `expectedClosedRepeats_omega` |
| §3 Lemma 1 (`main.tex:206-208`) | `Combinatorics.lean` | `rightClosedRepeat_nextOcc_strictMono`, `rightClosedRepeats_list_strictMono`, `closedRepeats_list_strictMono`, `not_leftClosedRepeat_nextOcc_strictMono`, `leftClosedRepeat_nextOcc_mono`, `leftClosedRepeat_end_nextOcc_strictMono` |
| §3 Lemma 2 (`main.tex:212-217`) | `Combinatorics.lean` | `rightClosedRepeat_nextOcc_gap`, `rightClosedRepeats_list_gap` |
| §4 Ellert's Alphabet Set Testing & Theorem 3 (`main.tex:231-249`) | `LowerBound.lean` | `IsAlphabetSetTestingAlg`, `alphabetSetTesting_lowerBound`, `IsClosedRepeatsAlg`, `hardString`, `card_closedRepeats_hardString_lt`, `closedRepeats_lowerBound_exact`, `thm_lower_bound_alphabet` |
| §5 Application 1: 2-Period Queries & Fig. 1 (`main.tex:262-329`) | `PeriodQueries.lean` | `cyclicRotation_of_interior_border_occ`, `exists_rightClosedRepeat_of_minPeriod_two_mul_le`, `TwoPeriodIndex.build`, `TwoPeriodIndex.query`, `TwoPeriodIndex.wordSpace_build_le`, `TwoPeriodIndex.query_time_le`, `TwoPeriodIndex.query_ret_eq`, `TwoPeriodIndex.query_isSome_iff`, `banana_twoPeriod_witness` |
| §5 Application 2: Longest Substring Repeat (`main.tex:339-354`) | `LongestRepeat.lean` | `IsSubstringRepeat`, `max_repeat_case1`, `max_repeat_case2`, `max_repeat_case3`, `xabxaby_closedRepeats_insufficient`, `LongestRepeatIndex.build`, `LongestRepeatIndex.query`, `LongestRepeatIndex.wordSpace_build_le`, `LongestRepeatIndex.query_build_spec`, `LongestRepeatIndex.query_time_le`, `LongestRepeatIndex.query_time_le_rpow`, `xabxaby_longestRepeat_witness`, `banana_longestRepeat_witness`, `abca_border_longestRepeat_witness` |
| §5 Application 3: Substring Compression / Rightmost LZ77 (`main.tex:357-370`) | `LZ77.lean`, `SubstringLZ77.lean` | `LZ77Phrase`, `decodeLZ77`, `rightmostLZ77`, `decodeLZ77_rightmostLZ77`, `rightClosedRepeatsWithNext`, `SubstringLZ77Index.build`, `SubstringLZ77Index.query`, `SubstringLZ77Index.wordSpace_build_le`, `SubstringLZ77Index.query_ret_eq_rightmostLZ77`, `SubstringLZ77Index.query_time_le`, `banana_substringLZ77_witness` |
| Internal algorithmic primitives (FKS, Y-fast, persistent predecessor, 2D dominance max) | `StaticDict.lean`, `StaticYFast.lean`, `BucketSweep.lean`, `BucketSweepAux.lean`, `BucketSweepProof.lean`, `EpochBucket.lean`, `PersistentPredAux.lean`, `PersistentPred.lean`, `PersistentPredSpec.lean`, `DominanceMax.lean` | `StaticDict`, `StaticYFast`, `PersistentPred`, `DominanceMax2D`, `polyloglog_le_rpow_log` |

## Upstream Libraries Reused

* **`Cslib`**: `Cslib.Algorithms.Lean.TimeM`, `Cslib.Algorithms.Lean.lowerBound` / `lowerBound_spec`, `Cslib.Foundations.Data.BitString`, `Cslib.Probability.PMF` (`PMF.uniformOfFintype`), `Cslib.Probability.IsTwoUniversal`, `Cslib.Algorithms.Lean.Query.FreeM` (`FreeM`, `FreeM.exists_countQueries_ge_clog`), `Cslib.Algorithms.Lean.Query.Sort.LEQuery`.
* **`CslibFrontier`**: `CslibFrontier.Algorithms.Lean.KMP.Basic` (period / border primitives), `CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle`, `CslibFrontier.Probability.HashFamily.Collisions`.
* **`Mathlib`**: finite sets, list permutations/sorting, `Nat.log`, `Real.logb`, `Real.rpow`, `isLittleO_log_rpow_atTop`, `Real.exp_one_lt_d9`.
