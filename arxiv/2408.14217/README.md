# Probabilistic Analysis and Empirical Validation of Patricia Tries in Ethereum State Management (`arXiv:2408.14217`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Probabilistic Analysis and Empirical Validation of Patricia Tries in Ethereum State Management*
- **Author(s)**: Oleksandr Kuznetsov, Anton Yezhov, Kateryna Kuznetsova, Oleksandr Domin
- **Copyright**: Copyright © 2024 Oleksandr Kuznetsov, Anton Yezhov, Kateryna Kuznetsova, Oleksandr Domin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14217v1 (`arXiv:2408.14217v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, deterministic Patricia trie structural bounds, uniform address probability model, path-length distribution derivations, and logarithmic asymptotic scaling theorems of `arXiv:2408.14217` (Sections 3–6, together with the theoretical structural predictions discussed in Sections 8–9) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing `Mathlib`, `Cslib`, and `CslibFrontier` probability abstractions (`PMF`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.iid`, and `Cslib.Probability.PMF.collisionProbability`).

- **In scope (proved under standard Lean axioms):** All mathematical structures, probability formulas, structural inequalities, tail bounds, and asymptotic limits in Sections 3, 4, 5, and 6, together with formal refutations and sharp repairs for every verified statement discrepancy in the source preprint (documented in `## Formalization Notes` below).
- **Out of theorem scope:** Sections 7–9 report empirical Python/Google Colab simulations (Tables 1–6), chi-square goodness-of-fit test statistics on simulated samples, and engineering discussion of Ethereum client optimizations, which are empirical experiments rather than mathematical theorems. The qualitative mathematical conclusions highlighted in Sections 5.3.3 and 8.2 (monotone growth in `N`, logarithmic scaling, concentration, and right-skewed tail asymmetry) are formally proved.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2408_14217.Defs` | Hexadecimal nibbles (`Nibble`), fixed-length keys (`HexKey`), 40-nibble Ethereum addresses (`EthAddress`), `sharesPrefix`, `listLcp`, `lcpPair`, `lcpInSet`, `lcpInFamily`, `hasPrefixMatch`, four-node Ethereum MPT (`PatriciaTrie`, `IsValidMPT`), `lookup`, `keys`, `pathNodes`, `pathLength`, `branchCount`, `extensionCount`, uniform i.i.d. `PMF`s, and Section 5–6 PMF/CDF/expectation formulas. |
| `Papers.arxiv_2408_14217.AddressModel` | Section 4 address-space cardinality (`2^160 ≈ 1.46 × 10^48`), i.i.d. uniform nibble law (`1/16`), sequence probabilities (`(1/16)^k`, `"a7b"` = `1/4096`), shared-prefix probability (`(1/16)^k`), and exact/bounded birthday collision probabilities. |
| `Papers.arxiv_2408_14217.PatriciaTrie` | Sections 3 and 5.1 structural theory: lookup/key-set/Merkle-path identities, `PL_min = 2` (for `N ≥ 2`), `PL_max ≤ 41` with sharpness attainment, `PL(k, T) ≤ LCP(k, T) + 2` with equality characterization when no extension nodes occur, deterministic 16-ary Kraft inequality and Jensen lower bound `avg PL(T) ≥ log_16(|T|) + 1`, and a non-degenerate `IsValidMPT 40` witness. |
| `Papers.arxiv_2408_14217.PatriciaBuild` | Canonical bottom-up Ethereum MPT constructor (`buildMPTAux`, `buildKeyTrie`, `buildMPT`) with automatic extension compression, validity/lookup correctness, and exact 2-key compression theorem (`PL ∈ {2, 3}`). |
| `Papers.arxiv_2408_14217.PathLengthProb` | Sections 5.2, 5.3, and 6.1 event decomposition (`P(A ∩ B) = P(E_{k-1}) - P(E_k)`), exact i.i.d. prefix-match and `LCP` laws, compressed MPT upper tail bound, formal refutations of literal Section 5.2.4, 5.2.5, and 6.1 formulas, repaired monotone CDFs, stochastic dominance in `N`, and asymmetric tail bounds. |
| `Papers.arxiv_2408_14217.Asymptotics` | Sections 6.2 and 6.3 refutation of fixed-length `E_fin[PL] / log_16(N) → 1`, sharp `O(1)` additive bounds around `log_16(N)`, logarithmic scaling `lim_{N → ∞} E[PL] / log_16(N) = 1` for unbounded-key `paperInfiniteExpectedPL`, exact `LCP + 1` / `LCP + 2`, and the actual compressed Ethereum MPT `buildKeyTrie`, plus verification of the `N = 100` summation-index offset. |
| `Papers.arxiv_2408_14217` | Top-level re-export module for the full package. |

## Formalized Results

| Source section | Mathematical statement | Lean declaration(s) in `Papers.arxiv_2408_14217` |
| :--- | :--- | :--- |
| §3.1.1 | Four-node Ethereum MPT (`null`, `leaf`, `extension`, 17-slot `branch`) and canonical validity | `PatriciaTrie`, `IsValidMPT`, `buildMPTAux`, `buildKeyTrie`, `buildMPT`, `buildKeyTrie_isValid`, `lookup_buildKeyTrie`, `buildMPT_isValid`, `keys_buildMPT`, `lookup_buildMPT`, `exists_nondegenerate_eth_mpt` |
| §3.2.1, §4.1.1 | Ethereum address space has size `16^40 = 2^160 ∈ (1.46 × 10^48, 1.47 × 10^48)` | `card_ethAddress_hex`, `card_ethAddress`, `ethAddress_card_approx` |
| §3.2.3, §5.1.1 | Path nodes `Path(root_T, leaf_k)` from root to leaf and `PL(k, T) = \|Path\|` | `PatriciaTrie.pathNodes`, `PatriciaTrie.pathLength`, `pathNodes_head`, `pathNodes_getLast_isLeaf`, `pathLength_eq_branchCount_add_extensionCount_add_one` |
| §4.1.4 | Birthday collision probability: exact product, exponential lower bound, union upper bound, and `< 10^{-29}` for `N ≤ 10^9` | `prob_noCollision_eq`, `prob_hasCollision_eq`, `prob_hasCollision_lower_exp`, `prob_hasCollision_le`, `prob_hasCollision_le_sq`, `eth_collision_exact`, `eth_collision_lower_exp`, `eth_collision_upper`, `eth_collision_negligible_billion` |
| §4.2.2 | i.i.d. uniform hexadecimal nibbles: `P(char = x) = 1/16` | `addrPMF_eq_iid`, `addrPMF_map_coord`, `prob_nibble_eq`, `prob_eth_nibble_eq` |
| §4.2.3 | Specific length-`k` sequence probability `(1/16)^k`; `"a7b"` has probability `1/4096` | `addrPMF_map_embedding`, `prob_specific_sequence`, `prob_contiguous_sequence`, `prob_eth_sequence_a7b` |
| §4.2.4 | Two random addresses share a `k`-nibble prefix with probability `(1/16)^k` | `addrPMF_map_prefix`, `collisionProbability_prefix`, `prob_sharedPrefix`, `prob_eth_sharedPrefix` |
| §5.1.2 | Minimum path length `PL_min(T) = 2` (for `N ≥ 2` keys; `PL = 1` for `N = 1`) | `two_le_pathLength`, `pathLength_eq_two_of_root_divergence`, `pathLength_singleton` |
| §5.1.2 | Maximum path length `PL_max(T) ≤ 41` for 40-nibble Ethereum addresses (sharp) | `pathLength_le_keyLength_add_one`, `eth_pathLength_le_41`, `exists_eth_pathLength_eq_41` |
| §5.1.2 | Prefix bound `PL(k, T) ≤ LCP(k, T) + 2`, equality without extension compression, strict compression on 2-key MPTs | `pathLength_le_listLcp_add_two`, `pathLength_ofFn_le_lcpInSet_add_two`, `pathLength_eq_listLcp_add_two_of_no_extension`, `buildMPTAux_pair_pathLength`, `buildKeyTrie_pair_pathLength_le_three` |
| §5.2.2–5.2.3 | Event decomposition `{LCP = k - 1} = E_{k-1} \ E_k` and `P(LCP = k - 1) = P(E_{k-1}) - P(E_k)` | `eventE_antitone`, `event_lcp_eq_sdiff`, `prob_lcp_eq_sub` |
| §5.2.4–5.2.5 | Exact i.i.d. prefix-match and `LCP` laws (repair) and refutation of literal Section 5.2.4 / 5.2.5 formulas | `prob_no_prefixMatch_eq`, `prob_prefixMatch_eq`, `prob_lcp_plus_one_eq`, `prob_lcp_add_two_eq`, `prob_patricia_pathLength_gt_le`, `disproof_sec524_no_match_formula`, `disproof_sec525_mpt_pmf` |
| §5.3.1–5.3.3, §8.2 | Positivity, total mass, stochastic dominance in `N`, geometric right tail, and double-exponential left tail (right-skewed asymmetry) | `paperPMF_pos`, `sum_paperPMF_Icc_one`, `sum_paperPMF_Icc_two`, `hasSum_paperPMF`, `hasSum_exactLcpPlusOnePMF`, `paperCDF_strictMono_N`, `paperCDF_le_mul_geom`, `repairedPaperCDF_le_exp`, `exactLcpSurvival_le_mul_geom`, `exactLcpCDF_le_exp` |
| §6.1 | Refutation of literal `F(k)` formula (it is the survival function `P(PL > k)`) and repaired monotone CDF | `disproof_sec61_paperCDF_strictAnti`, `disproof_sec61_paperCDF_tendsto_zero`, `disproof_sec61_paperCDF_diff_neg_pmf`, `paperCDF_eq_tsum_tail`, `repairedPaperCDF_strictMono`, `tendsto_repairedPaperCDF_one`, `repairedPaperCDF_sub_eq_paperPMF` |
| §6.2 | `k = 1` term `paperPMF 100 1 ∈ (0.002385, 0.002387)` explaining the `k = 1..41` vs `k = 2..41` offset at `N = 100` | `sec62_n100_summation_offset` |
| §6.3 | Deterministic Kraft/Jensen lower bound `avg PL ≥ log_16(|T|) + 1`, refutation of fixed-length finite-sum limit, and repaired `lim_{N → ∞} E[PL] / log_16(N) = 1` for unbounded-key series, exact `LCP + 1`/`LCP + 2`, and compressed `buildKeyTrie` | `kraft_branchCount_le_one`, `log16_le_avg_branchCount`, `log16_add_one_le_avg_pathLength`, `disproof_sec63_finite_asymptotic_tendsto_zero`, `disproof_sec63_finite_asymptotic`, `disproof_sec63_bounded_asymptotic`, `paperInfiniteExpectedPL_bounds`, `paperInfiniteExpectedPL_strictMono`, `tendsto_paperInfiniteExpectedPL_div_log16`, `tendsto_exactExpectedLcpPlusOne_div_log16`, `tendsto_exactExpectedLcpPlusTwo_div_log16`, `mptExpectedAvgPathLength`, `mptExpectedAvgPathLength_val`, `tendsto_mpt_expected_avg_pathLength_div_log16` |

## Formalization Notes

During formalization of `arXiv:2408.14217v1`, six concrete statement discrepancies and boundary conventions in the source preprint were identified, verified by compiling refutation theorems under standard Lean axioms, and paired with sharp repaired theorems:

1. **Prefix-match complement formula in Section 5.2.4:**
   - *Source statement:* For a trie of `N` i.i.d. uniform Ethereum addresses, Section 5.2.4 writes `P(no match in first k symbols) = (1 - (1/16)^k * (15/16))^N` and `P(E_k) = 1 - (1 - (1/16)^k * (15/16))^N`.
   - *Clarification & refutation:* Under the paper's i.i.d. uniform model (Section 4.2.4), two independent keys match on their first `k` nibbles with probability `(1/16)^k` (the extra factor `15/16` corresponds to matching the first `k` nibbles *and* differing at position `k + 1`), and there are `N - 1` other keys rather than `N`. At `N = 2, k = 1`, the true probability is `15/16` whereas `(1 - (1/16) * (15/16))^2 = (241/256)^2 ≠ 15/16`. Formally refuted by `Papers.arxiv_2408_14217.disproof_sec524_no_match_formula`.
   - *Sharp repair:* `Papers.arxiv_2408_14217.prob_no_prefixMatch_eq` and `Papers.arxiv_2408_14217.prob_prefixMatch_eq` prove the exact formulas `P(E_k^c) = (1 - (1/16)^k)^(N - 1)` and `P(E_k) = 1 - (1 - (1/16)^k)^(N - 1)` for all `1 ≤ N` and `k ≤ L`.

2. **Compressed MPT path length vs. Section 5.2.5 / 5.3.1 PMF:**
   - *Source statement:* Section 5.2.2–5.2.5 equates `P(PL(k, T) = k)` with `P(A ∩ B) = P(E_{k-1}) - P(E_k)` and evaluates it as `paperPMF N k`.
   - *Clarification & refutation:* First, the event `A ∩ B = E_{k-1} \ E_k` characterizes `LCP + 1 = k` (matching the edge-depth convention used in Tables 1–4), whereas Section 5.1.1 defines `PL(k, T)` inclusively of both root and leaf, giving `PL = LCP + 2` in an uncompressed 16-ary trie. Second, in a compressed Ethereum MPT with extension nodes, path compression collapses multi-nibble shared prefixes into a single extension node. For `N = 2` distinct keys, `buildKeyTrie_pair_pathLength_le_three` proves `PL ∈ {2, 3}` always (never `≥ 4`), so `P(distinct ∧ PL = 4) = 0` while `paperPMF 2 4 > 0`. Formally refuted by `Papers.arxiv_2408_14217.disproof_sec525_mpt_pmf`.
   - *Sharp repair:* `Papers.arxiv_2408_14217.prob_lcp_plus_one_eq` and `Papers.arxiv_2408_14217.prob_lcp_add_two_eq` give the exact PMFs of `LCP + 1` and uncompressed trie path length `LCP + 2`, while `Papers.arxiv_2408_14217.prob_patricia_pathLength_gt_le` proves the exact probabilistic upper tail bound for the compressed MPT `buildKeyTrie`.

3. **Inverted CDF formula in Section 6.1:**
   - *Source statement:* Section 6.1 writes `F(k) = P(PL ≤ k) = 1 - (1 - (1/16)^k * (15/16))^N`.
   - *Clarification & refutation:* For every `N ≥ 1`, this expression is strictly decreasing in `k` (`Papers.arxiv_2408_14217.disproof_sec61_paperCDF_strictAnti`), converges to `0` rather than `1` as `k → ∞` (`disproof_sec61_paperCDF_tendsto_zero`), and has forward difference `-paperPMF N k` (`disproof_sec61_paperCDF_diff_neg_pmf`). It is in fact the **survival function** `P(PL > k) = ∑_{j > k} paperPMF N j` (`paperCDF_eq_tsum_tail`).
   - *Sharp repair:* `repairedPaperCDF N k = (1 - (1/16)^k * (15/16))^N` is strictly increasing (`repairedPaperCDF_strictMono`), converges to `1` (`tendsto_repairedPaperCDF_one`), and telescopes cleanly with `paperPMF` (`repairedPaperCDF_sub_eq_paperPMF`, `sum_paperPMF_Icc_one`, `hasSum_paperPMF`, noting that `paperPMF` sums over `k ≥ 1` to `1 - (1/16)^N` with a residual atom `(1/16)^N` at `k = 0`, whereas `exactLcpPlusOnePMF` sums to exactly `1` over `k ≥ 1` for all `N ≥ 2` by `hasSum_exactLcpPlusOnePMF`).

4. **Summation lower index in Section 6.1 vs. Section 6.2:**
   - *Source statement:* Section 6.1 defines `E[PL] = ∑_{k=2}^{41} k · paperPMF N k`, whereas Section 6.2 reports `E[PL] ≈ 2.328879` for `N = 100` (which includes the `k = 1` term `paperPMF 100 1 ≈ 0.002386` listed in Section 5.3.2; summing from `k = 2` gives `≈ 2.326493`).
   - *Verification:* `Papers.arxiv_2408_14217.sec62_n100_summation_offset` proves the exact identity `(∑_{k=1}^{41} k · paperPMF 100 k) - paperFiniteExpectedPL 100 = paperPMF 100 1` and bounds `0.002385 < paperPMF 100 1 < 0.002387`.

5. **Fixed-length vs. unbounded-key asymptotics in Section 6.3:**
   - *Source statement:* Immediately after defining `E[PL]` as the finite sum over `2 ≤ k ≤ 41` (Section 6.1), Section 6.3 states `lim_{N → ∞} E[PL] / log_{16}(N) = 1`.
   - *Clarification & refutation:* For the fixed-length finite sum `paperFiniteExpectedPL`, every summand vanishes as `N → ∞`, so `paperFiniteExpectedPL N → 0` and `paperFiniteExpectedPL N / log_{16}(N) → 0 ≠ 1` (`Papers.arxiv_2408_14217.disproof_sec63_finite_asymptotic_tendsto_zero`, `disproof_sec63_finite_asymptotic`). More generally, for any bounded key length (`PL ≤ 41`), `E[PL] / log_{16}(N) → 0` (`disproof_sec63_bounded_asymptotic`).
   - *Sharp repair:* For unbounded key lengths (infinite series or growing key length avoiding collisions), the logarithmic scaling limit `lim_{N → ∞} E[PL] / log_{16}(N) = 1` holds rigorously: proved for the paper's PMF series (`tendsto_paperInfiniteExpectedPL_div_log16`), for exact i.i.d. `LCP + 1` and `LCP + 2` (`tendsto_exactExpectedLcpPlusOne_div_log16`, `tendsto_exactExpectedLcpPlusTwo_div_log16`), and end-to-end for the **actual compressed Ethereum MPT** `buildKeyTrie` under key length `L(N) = 3 * Nat.log 16 N + 4` (`tendsto_mpt_expected_avg_pathLength_div_log16`), sandwiched between the deterministic Kraft/Jensen lower bound `log_16(N) + 1` (`log16_add_one_le_avg_pathLength`) and the probabilistic `LCP + 2` upper bound.

6. **Minimum path length boundary at `N = 1` (Section 5.1.2):**
   - *Clarification:* Section 5.1.2 states `PL_min(T) = 2`. For a trie with a single stored key (`N = 1`), the root itself is a leaf node so `PL = 1` (`pathLength_singleton`). For every valid MPT storing `N ≥ 2` keys, `PL(k, T) ≥ 2` (`two_le_pathLength`), with equality `2` attained when a key diverges at a root branch node (`pathLength_eq_two_of_root_divergence`).
