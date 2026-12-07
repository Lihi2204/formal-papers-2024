# On the Piecewise Complexity of Words (`arXiv:2412.16560`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Philippe Schnoebelen and Isa Vialard,
*On the piecewise complexity of words* (`arXiv:2412.16560`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.

## Source & Attribution

- **Title**: *On the piecewise complexity of words*
- **Author(s)**: Philippe Schnoebelen, Isa Vialard
- **Copyright**: Copyright © 2024 Philippe Schnoebelen, Isa Vialard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16560 (`arXiv:2412.16560v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- **`Mathlib.Computability.Language`**: formal languages (`Language A`) for `IsPiecewiseTestable`
  and `langPiecewiseComplexity`.
- **`Cslib.Computability.Languages.Congruences.Basic`**: `Language.Congruence A` packaging Simon's
  congruence `~_k` (`simonCongruence`).
- **`Cslib.Algorithms.Lean.TimeM`**: exact bit-step complexity monad `TimeM ℕ` for the arbitrary-
  precision binary-word algorithms (`rhoBitFast`, `hBitFast`).
- **`CslibFrontier.Computability.WordRAM.*`**: standard transdichotomous word-RAM model
  (`Cslib.WordRAM`, `UniformComputableInTimeLogWord`, `ComputesListInTime`, `CountingLoop`,
  `SymbolicExec.Call`) for the `O(|A| · |u|)` algorithm for `h(u)` and the `O(|A| + |u|)`
  algorithms for the `r`-vector and `ρ(u)`.

## Module Overview

All declarations live in `namespace Papers.arxiv_2412_16560` across the modules below:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2412_16560/Defs.lean` | Core definitions (`SimonEquiv`, `simonCongruence`, `subwordDist`, `rightDist`, `leftDist`, `piecewiseComplexity`, `IsReduced`, `minimalityIndex`, `IsShuffle`, `rTable`, `lTable`, `rVector`, `lVector`) |
| `Papers/arxiv_2412_16560/SimonCongruence.lean` | Section 2: Lemma `lem-useful` (parts 1–7) and Lemma `lem-uv-uav` |
| `Papers/arxiv_2412_16560/SideDistance.lean` | Sections 3.1–3.3: characterizations of `h` and `ρ`, Remark 3.5, `(R1)`–`(R4)` & mirrors, monotonicity, insertion bound, and Eq. `eq-algo-ri` |
| `Papers/arxiv_2412_16560/ComplexityBounds.lean` | Sections 3.4–3.6: `h(u) ≥ 1 + ρ(u)`, convexity, monotonicity, and shuffle bounds |
| `Papers/arxiv_2412_16560/BinaryWords.lean` | Section 5.1 & Appendices A.1–A.2: binary `h = ρ + 1`, `r`/`ℓ`-vectors of alternating blocks, isolated-pair cancellation |
| `Papers/arxiv_2412_16560/BinaryMaxLength.lean` | Appendix A.3 & Section 5.2: interior isolated-letter elimination and tight maximum length of binary words |
| `Papers/arxiv_2412_16560/Algorithms/HTable.lean` | Section 4.1 (`coro-algo-h`): verified `O(|A| · |u|)` standard word-RAM algorithm for `h(u)` |
| `Papers/arxiv_2412_16560/Algorithms/RVector.lean` | Section 4.2 (`fig-algo-rvector`, `coro-algo-rho`): verified `O(|A| + |u|)` standard word-RAM algorithms for `rVector u` and `ρ(u)` |
| `Papers/arxiv_2412_16560/Algorithms/BinaryReduction.lean` | Pure exponential-notation binary-word reduction (`mergeRuns`, `cancelPairs`, `elimInteriorOnes`, `evalReducedRho`, `rhoFast`, `hFast`) |
| `Papers/arxiv_2412_16560/Algorithms/BinaryFast.lean` | Section 5.3 Theorem: verified arbitrary-precision LSB-first `TimeM ℕ` algorithms computing `ρ(u)` and `h(u)` in `O(∑ (1 + ⌊log₂ nᵢ⌋))` bit-steps |
| `Papers/arxiv_2412_16560/Examples.lean` | Verified computable DP evaluator, all concrete paper examples & counterexamples, and non-degenerate witnesses |

## Formalized Results

Every compiled definition, lemma, proposition, theorem, corollary, algorithm, remark, and concrete
example in `main.tex` is formalized 1:1 below (all names inside
`namespace Papers.arxiv_2412_16560`):

### Section 2: Words, Subwords, and Simon's Congruence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Simon's congruence `~_k`, `≲_k`, finite index (L349–360) | `SimonEquiv`, `SimonSubword`, `simonCongruence`, `finite_quotient_simonEquiv` |
| Lemma `lem-useful` (1) convexity (`it-convex`, L368–371) | `simonEquiv_convex` |
| Lemma `lem-useful` (2) factorization (`it-carac-richn`, L373–378) | `simonEquiv_append_iff_factorization` |
| Lemma `lem-useful` (3) distinct letters (`it-diff-let`, L380–383) | `simonEquiv_diff_letter` |
| Lemma `lem-useful` (4) upper bound (`it-upperbound`, L385–388) | `simonEquiv_exists_upperbound` |
| Lemma `lem-useful` (5) shorter subword (`it-shorter`, L390–393) | `simonEquiv_exists_shorter_subword` |
| Lemma `lem-useful` (6) pumping (`it-pumping`, L395–398) | `simonEquiv_pumping` |
| Lemma `lem-useful` (7) singleton or infinite (`it-sing-inf`, L400–402) | `simonEquiv_class_subsingleton_or_infinite` |
| Subword & side distances `δ`, `r`, `ℓ` (`eq-delta-distinguisher`–`eq-def-l`, L437–457) | `subwordDist`, `rightDist`, `leftDist`, `rightDistLetter`, `leftDistLetter`, `subwordDist_eq_pred_of_shortest_distinguisher` |
| Lemma `lem-uv-uav` (`eq-uv-uav`, L463–471) | `subwordDist_append_insert`, `toNat_subwordDist_append_insert` |

### Section 3: The Piecewise Complexity of Words

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Piecewise complexity `h(L)`, `h(u)` (L487–495) | `IsPiecewiseTestable`, `langPiecewiseComplexity`, `piecewiseComplexity`, `langPiecewiseComplexity_singleton`, `piecewiseComplexity_replicate` |
| Proposition `prop-hu-delta-u-u1au2` (`eq-hu-delta-u-u1au2`, `(H)`, L499–512) | `piecewiseComplexity_eq_sup_subwordDist`, `piecewiseComplexity_eq_sup_sideDist`, `piecewiseComplexity_eq_sup_take_drop` |
| Definition `m`-reduced & minimality index `ρ(u)` (L538–552) | `IsReduced`, `minimalityIndex`, `minimalityIndex_nil`, `minimalityIndex_replicate` |
| Lemma `lem-reduced` (L554–558) | `isReduced_iff_forall_split` |
| Proposition `prop-rho-charac` (`(P)`, `eq-m-via-r&l`, L568–576) | `exists_split_minimalityIndex`, `minimalityIndex_eq_sup_rVector_lVector` |
| Remark 3.5 alphabet dependence (L591–605) | `piecewiseComplexity_nil_of_isEmpty`, `piecewiseComplexity_nil`, `minimalityIndex_map_injective`, `piecewiseComplexity_map_injective` |
| Lemma `lem-sld-comp` (`(R1)`, `(R2)`, `(R3)`, L624–641) | `rightDist_eq_iInf_letter`, `leftDist_eq_iInf_letter`, `rightDistLetter_eq_zero_of_not_mem`, `leftDistLetter_eq_zero_of_not_mem`, `rightDist_last_occ`, `leftDist_first_occ` |
| Corollary `coro-monot-subalphabet` / `coro-dr-a-notin-v` (L688–706) | `rightDist_antitone_alphabet`, `leftDist_antitone_alphabet`, `rightDistLetter_append_le_of_not_mem`, `leftDistLetter_prepend_le_of_not_mem` |
| Lemma `lem-new-r-rule*` (`(R4)` & mirror `(L4)`, L736–753) | `rightDistLetter_nil`, `rightDistLetter_concat`, `leftDistLetter_nil`, `leftDistLetter_cons` |
| Lemma `lem-sld-mono` (`eq-sld-mono`, L790–801) | `rightDist_le_prepend`, `leftDist_le_append` |
| Lemma `eq-mono-insert-1a` (L842–851) | `rightDistLetter_insert_le`, `leftDistLetter_insert_le` |
| Theorem `thm-h-m` (`h(u) ≥ 1 + ρ(u)`, L887–890) | `minimalityIndex_add_one_le_piecewiseComplexity` |
| Theorem `thm-add-h-rho` (Convexity) & Eq. `eq-add-h` (L923–941) | `minimalityIndex_append_le`, `piecewiseComplexity_append_le`, `piecewiseComplexity_append_le_add_sub_one` |
| Lemma `eq-r-leq-rho` (L945–951) | `rightDistLetter_le_minimalityIndex`, `leftDistLetter_le_minimalityIndex` |
| Lemma `eq-sld-extend3` (L970–980) | `rightDist_append_le`, `leftDist_append_le` |
| Theorem `thm-mono-h` (Monotonicity, L1056–1074) | `piecewiseComplexity_le_append_right`, `piecewiseComplexity_le_append_left`, `minimalityIndex_le_append_right`, `minimalityIndex_le_append_left` |
| Shuffle bounds `eq-from-HS-ipl2019`, `eq-hu-leq-1+max-ua` (L1113–1122) | `IsShuffle`, `piecewiseComplexity_le_one_add_sup_count_shuffle`, `piecewiseComplexity_le_one_add_sup_count` |
| Proposition `prop-h-mono-shuffle` (`eq-h-mono-shuffle`, L1125–1132) | `piecewiseComplexity_le_of_isShuffle` |
| Remark 3.17 shuffle counterexample (L1166–1175) | `remark_shuffle_counterexample` |

### Section 4: Computing `h(u)` and `ρ(u)`

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| `r`-table & Example 4.1 (`ex-w1`, L1186–1240) | `rTable`, `lTable`, `example_w1_rTable` |
| Corollary `coro-algo-h` (`O(|A| · |u|)` / fixed-`|A|` linear time, L1242–1246) | `HTable.program`, `HTable.exec`, `piecewiseComplexity_uniformComputableInTimeLogWord`, `piecewiseComplexity_fixedAlphabet_linearTime` |
| Definition `def-r-l-vectors`, Eq. `eq-rho-by-rl`, Example 4.4 (L1258–1288) | `rVector`, `lVector`, `minimalityIndex_eq_sup_rVector_lVector`, `example_w1_vectors_and_rho` |
| Eq. `eq-algo-ri` (L1303–1311) | `getElem_rVector_eq_zero_of_first_occ`, `getElem_rVector_eq_succ_inf`, `getElem_lVector_eq_succ_inf` |
| Figure 1 (`fig-algo-rvector`, L1326–1349) | `RVector.coreCode`, `RVector.listProgram`, `rVector_computesListInTime` |
| Corollary `coro-algo-rho` (`O(|A| + |u|)` time for `ρ(u)`, L1351–1354) | `RVector.rhoProgram`, `RVector.rhoCode_exec`, `minimalityIndex_uniformComputableInTimeLogWord` |

### Section 5 & Appendix A: Piecewise Complexity of Binary Words

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem `thm-h-m-2letter` (`|A| = 2 ⇒ h(u) = ρ(u) + 1`, L1365–1368) | `piecewiseComplexity_eq_minimalityIndex_add_one_of_card_eq_two`, `piecewiseComplexity_eq_minimalityIndex_add_one_of_card_le_two`, `piecewiseComplexity_bool` |
| Remark 5.2 (`rem-h-rho-gap`, L1421–1430) | `remark_h_rho_gap` |
| Lemma `lem-h-binary-ni>=2` (`eq-rho-altab`, L1452–1464) & Appendix A.1 Lemma `eq-rix`/`eq-lix` (L1628–1677) | `getElem_rVector_altBlocks`, `getElem_lVector_altBlocks`, `minimalityIndex_altBlocks` |
| Lemma `lem-h-binary-u11v` (L1475–1480) & Appendix A.2 Lemma (L1715–1716) | `getElem_rVector_u11v_shift`, `minimalityIndex_insert_ab_bool`, `minimalityIndex_insert_ab` |
| Lemma `lem-h-binary-un1mv` (L1484–1489) & Appendix A.3 Lemma (L1808–1811) | `getElem_rVector_un1mv_shift`, `minimalityIndex_aabaa_bool`, `minimalityIndex_aabaa` |
| Section 5.3 Theorem (linear bit-complexity in exponential notation, L1492–1497) | `rhoFast_eq_minimalityIndex`, `hFast_eq_piecewiseComplexity`, `bitsToNat_rhoBitFast`, `bitsToNat_hBitFast`, `time_rhoBitFast_le`, `time_hBitFast_le` |
| Theorem `thm-maxlenu-binary` (`eq-maxlenu-binary` & tightness, L1516–1524) | `length_le_piecewiseComplexity_binary`, `length_le_piecewiseComplexity_bool`, `exists_binary_word_attaining_maxlen`, `exists_bool_word_attaining_maxlen` |
| Introduction & Section 5 concrete examples (L183–219, L1465–1532) | `example_ABBA`, `example_ABBA_constraints`, `example_ABRACADABRA`, `example_binary_A34_B23_A18_B`, `example_binary_reduction_worked`, `example_binary_maxlen_tight` |
