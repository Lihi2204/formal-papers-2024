# Mining Sequential Patterns in Uncertain Databases Using Hierarchical Index Structure

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mining Sequential Patterns in Uncertain Databases Using Hierarchical Index Structure*
- **Author(s)**: Kashob Kumar Roy, Md Hasibul Haque Moon, Md Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung
- **Copyright**: Copyright © 2024 Kashob Kumar Roy, Md Hasibul Haque Moon, Md Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01347 (`arXiv:2404.01347v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes in Lean 4 the mathematical framework, upper-bound lemmas, `USeq-Trie`
hierarchical index structure, `SupCalc` exact support algorithm, `FUSP` static sequential pattern
miner, `InUSP` incremental miner, and Tables 1–2 worked examples from Roy et al.
(`arXiv:2404.01347v1`).

All declarations live in `namespace Papers.arxiv_2404_01347` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
Where the literal supersequence wording of Lemmas 3 and 4 admits counterexamples for non-prefix
supersequences, we commit compiling counterexamples alongside the sharp prefix-extension
formulations used by `FUSP` (see `## Formalization Notes` below).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2404_01347.lean` | Public umbrella exporting all submodules |
| `Papers/arxiv_2404_01347/Defs.lean` | Sequential patterns, `s-extension`/`i-extension`, subsequence order, canonical step lists, prefix-extension order |
| `Papers/arxiv_2404_01347/Database.lean` | Uncertain events and sequences, embeddings, `maxPr_S`, `maxPrEndingAt`, `support`, `expSup`, `sWeight`, `WES`, `WAM`, `minWES` |
| `Papers/arxiv_2404_01347/Projection.lean` | PrefixSpan earliest-match projections, `P̂`, `maxPr` (Eq. 1), `expSup^{cap}` (Eq. 2), `expSupport^{top}`, `mxW_s`, `mxW_{DB}`, `wgt^{cap}` (Eq. 3), `wExpSup^{cap}` (Eq. 4), and threshold-filtered variants |
| `Papers/arxiv_2404_01347/UpperBounds.lean` | Lemmas 1–4, counterexamples and prefix-extension repairs for Lemmas 3–4, threshold-filtered pruning, unweighted specialization, sharpness & false-positive witnesses |
| `Papers/arxiv_2404_01347/SupCalc.lean` | `O(\|S\|)` per-node `SupCalc` DP recurrence and exactness (`supCalcDP = maxPrEndingAt`, maximum `= maxPrSeq`) |
| `Papers/arxiv_2404_01347/USeqTrie.lean` | `USeq-Trie` structure, depth-first `SupCalc` database update, `O(N)` frequent-pattern extraction & dead-branch pruning, and exact `O(N * \|S\|)`, `O(\|DB\| * N * k)`, `O(N)` work bounds |
| `Papers/arxiv_2404_01347/Algorithms.lean` | Section 3.2 suffix-maximum preprocessing and `FUSP` soundness/completeness; Section 3.3 `InUSP` invariants, zero false positives, `FS`/`SFS`/`PFS` partition, dominance over `SFS`-only mining, and emerging-pattern witness |
| `Papers/arxiv_2404_01347/Examples.lean` | Tables 1–2 concrete construction, worked examples (`⟨(a)(b)⟩`, `⟨(a, c)⟩`, `⟨(c)(a)⟩`), and unconditional joint non-vacuity witness |

## Formalized Results

All identifiers below are under `namespace Papers.arxiv_2404_01347`.

| Paper Reference (`main.tex`) | Lean Declaration(s) | Status / Notes |
| :--- | :--- | :--- |
| §2 Preliminaries (`main.tex:191-208`) | `Pattern`, `ExtKind`, `ExtStep`, `Pattern.extend`, `Pattern.IsSubsequence`, `UncertainEvent`, `UncertainSeq`, `UncertainDB`, `support`, `expSup`, `sWeight` | Exact formalization using Mathlib `Finset`, `Finsupp`, and `List.SublistForall₂` |
| §3 Eq. (1)–(2) (`main.tex:216-228`) | `projSeq`, `pHat`, `maxPr`, `maxPr_antitone_prefixExt`, `expSupCap` | Earliest-match PrefixSpan projections and exact Eq. (1)–(2) |
| §3 Lemma 1 (`main.tex:240-245`) | `expSup_antitone`, `expSup_le_expSupCap`, `expSup_le_expSupCap_of_subseq`, `lemma_es01` | Exact proof for all supersequences `α ⊆ α'` |
| §3 Lemma 2 (`main.tex:246-249`) | `expSupCap_le_expSupportTopProj`, `expSupportTopProj_le_expSupportTopGlobal`, `lemma_capLessTop`, `expSupCap_strictly_tighter_exists` | Both projected-database and global-database `expSupport^{top}` bounds plus strict separation witness |
| §3 `WES`, `WAM`, `minWES`, unweighted (`main.tex:253-266`) | `WES`, `WAM`, `minWES`, `wes_not_antitone`, `unweighted_specialization` | Exact definitions, non-anti-monotonicity of `WES`, and `w ≡ 1` reduction |
| §3 Eq. (3) & Lemma 3 (`main.tex:267-287`) | `mxWSeq`, `mxWDB`, `wgtCap`, `wgtCap_le_maxDBWeight`, `wgtCap_antitone_prefixExt`, `lemma_mw`, `lemma_mw_literal_false_superseq`, `lemma_mw_literal_false_nonoccurring_prefix` | Sharp prefix-extension formulation for occurring `α'` plus counterexamples to literal supersequence wording (see Formalization Notes) |
| §3 Eq. (4) & Lemma 4 (`main.tex:296-322`) | `wExpSupCap`, `wes_le_wExpSupCap`, `wes_le_wExpSupCap_of_prefixExt`, `lemma_pruning`, `lemma_pruning_literal_false_superseq`, `lemma_pruning_freqFiltered`, `wExpSupCap_false_positive_exists` | Sharp prefix-extension repair (and threshold-filtered variant), counterexample to literal supersequence wording, and false-positive existence |
| §3.1 `USeq-Trie` & `SupCalc` (`main.tex:326-380`) | `USeqTrie`, `prefixMaxRec`, `supCalcStep`, `supCalcDP`, `supCalcDP_eq_maxPrEndingAt`, `supCalcDP_max_eq_maxPrSeq`, `USeqTrie.supCalcSeq_lookup`, `USeqTrie.supCalcDB_lookup_of_allZero`, `USeqTrie.supCalcDB_unweighted_lookup`, `USeqTrie.mem_extractFrequent_supCalcDB_iff`, `USeqTrie.extractFrequent_pruneDead` | Exact DP correctness (`supCalcDP = maxPrEndingAt`), exact weighted and unweighted trie updates, and exact false-positive removal |
| §3.1 `SupCalc` complexity (`main.tex:381-385`) | `USeqTrie.supCalcSeqWork_eq`, `USeqTrie.supCalcDBWork_le`, `USeqTrie.extractFrequentWork_eq` | Exact `N * \|S\|` (`O(N * \|S\|)`), `≤ \|DB\| * N * k` (`O(\|DB\| * N * k)`), and `1 + N` (`O(N)`) operation bounds |
| §3.2 `FUSP` (`main.tex:387-400`) | `preprocessSeq`, `preprocessSeq_items_eq`, `preprocessSeq_first_eq_suffixMax`, `fusp`, `fuspCandidates_props`, `fusp_sound_and_complete`, `fusp_minWES_sound_and_complete` | Preprocessing soundness and end-to-end `FUSP` soundness (zero false positives) and completeness (zero false negatives) |
| §3.3 `InUSP` (`main.tex:403-425, 585`) | `semiMinWES`, `localMinWES`, `InUSPState`, `inUSPInit`, `inUSPStep`, `sfsOnlyStep`, `inUSPInit_exact`, `inUSPStep_valid`, `inUSPStep_exact_survivor`, `inUSPStep_partition`, `inUSPStep_dominates_sfsOnly`, `inUSP_strictly_captures_emerging_pattern` | Validity, zero false positives, exact survivor tracking, disjoint `FS`/`SFS`/`PFS` partition, dominance over `SFS`-only incremental mining, and strict emerging-pattern capture witness |
| Tables 1–2 & §2–3 examples (`main.tex:145-176, 201-207, 224, 257`) | `table1DB`, `table2Weight`, `table1_example_ab`, `table1_example_maxPr`, `joint_nonvacuity_table1` | Exact numerical verification of `⟨(a)(b)⟩`, `⟨(a, c)⟩`, `⟨(c)(a)⟩`, and unconditional non-degenerate joint non-vacuity witness |

## Formalization Notes

During formalization of `arXiv:2404.01347v1`, we identified three localized discrepancies in the
compiled statements and inline arithmetic of Section 3. All three are strictly localized and do
not affect the soundness or completeness of `FUSP`, `SupCalc`, or `InUSP`.

1. **Prefix-extension scoping in Lemma 3 (§3, `main.tex:282-287`, `arXiv:2404.01347v1`)**:
   Lemma 3 states that `wgt^{cap}(α) ≥ wgt^{cap}(α')` and `wgt^{cap}(α) ≥ sWeight(α')` hold for
   all supersequences `α' ⊇ α`. As stated for arbitrary supersequences, this fails in two ways,
   both realized with strictly positive weights in `(0, 1]`:
   - *Non-prefix supersequences* (`lemma_mw_literal_false_superseq`): on the single-sequence
     database `DB = [⟨(0 : 1), (1 : 1)⟩]` with weights `w(0) = 1`, `w(1) = 1/5`, the pattern
     `α = ⟨(1)⟩` is a subsequence of `α' = ⟨(0)(1)⟩` (which occurs in `DB` with probability `1`),
     yet the projected database `DB | α` is empty, so `wgt^{cap}(α) = 1/5 < 3/5 = sWeight(α')`
     and `wgt^{cap}(α) = 1/5 < 1 = wgt^{cap}(α')`.
   - *Non-occurring prefix extensions* (`lemma_mw_literal_false_nonoccurring_prefix`): on
     `DB = [⟨(0 : 1)⟩]` with `w(0) = 1/5`, `w(1) = 1`, the pattern `α' = ⟨(0)(1)⟩` is a prefix
     extension of `α = ⟨(0)⟩` that does not occur in `DB`, and `wgt^{cap}(α) = 1/5 < 3/5 =
     sWeight(α')`.

   In `PrefixSpan`-style pattern growth (`FUSP`), pruning at `α` only discards **prefix
   extensions** `α ≼_pref α'` (`Pattern.IsPrefixExt α α'`). Under `α.IsPrefixExt α'` and
   `∃ S ∈ DB, S.OccursIn α'`, both inequalities of Lemma 3 hold unconditionally (`lemma_mw`,
   `wgtCap_antitone_prefixExt`). Note also that `wgtCap` / `mxWDB` in `lemma_mw` takes the
   maximum weight over all items appearing in the projected database `DB | α`, whereas
   `main.tex:271` mentions "frequent items in the `α`-projected database"; the corresponding
   threshold-filtered reading (`mxWDBFreq`) is separately formalized and proved sound for
   prefix-extension pruning in `lemma_pruning_freqFiltered`.

2. **Prefix-extension scoping in Lemma 4 (§3, `main.tex:307-314`, `arXiv:2404.01347v1`)**:
   Lemma 4 states that `wExpSup^{cap}(α) ≥ WES(α')` and `wExpSup^{cap}(α) < minWES →
   WES(α') < minWES` for all supersequences `α' ⊇ α`. On the same counterexample
   `DB = [⟨(0 : 1), (1 : 1)⟩]` with `w(0) = 1`, `w(1) = 1/5`, `α = ⟨(1)⟩`, `α' = ⟨(0)(1)⟩`,
   and `minWES = 1/2`, we have `α ⊆ α'` and `wExpSup^{cap}(α) ≤ 1/5 < 1/2`, while
   `WES(α') = 3/5 ≥ 1/2` (`lemma_pruning_literal_false_superseq`).

   Restricting to prefix extensions `α.IsPrefixExt α'` yields the sharp theorem `lemma_pruning`
   (`wes_le_wExpSupCap_of_prefixExt`), requiring no occurrence hypothesis on `α'` (since
   non-occurring patterns have `WES = 0`). The same prefix-extension pruning soundness also holds
   under the frequent-item-filtered reading of `mxW_{DB}(DB | α)` from `main.tex:271`
   (`lemma_pruning_freqFiltered`), ensuring zero false negatives in `FUSP`
   (`fusp_sound_and_complete`).

3. **Arithmetic slip in the Section 3 `maxPr` example (`main.tex:224`, `arXiv:2404.01347v1`)**:
   Line 224 reports `maxPr(<(c)(a)>) = 0.6 × 0.7 = 0.54` alongside `maxPr(<(ac)>) = 0.9 × 0.6 =
   0.54`. The product `0.6 × 0.7` equals `0.42` rather than `0.54`. In `table1_example_maxPr`,
   we formally verify on Table 1 that `maxPr table1DB patAC = 54/100` (`0.54`) and
   `maxPr table1DB patCA = 42/100` (`0.42`).
