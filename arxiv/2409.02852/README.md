# Key Compression Limits for $k$-Minimum Value Sketches (`arXiv:2409.02852v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, entropy approximations, tail bounds, and Shannon source coding compression limits in *Key Compression Limits for $k$-Minimum Value Sketches* (`arXiv:2409.02852v1`).

## Source & Attribution

- **Title**: *Key Compression Limits for $k$-Minimum Value Sketches*
- **Author(s)**: Charlie Dickens, Eric Bax, Alexander Saydakov
- **Copyright**: Copyright © 2024 Charlie Dickens, Eric Bax, Alexander Saydakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02852 (`arXiv:2409.02852v1`); arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are formalized inside `namespace Papers.arxiv_2409_02852`, proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using shared canonical carriers (`InformationTheory.pmfShannonEntropyReal`, `InformationTheory.shannonEntropyReal`, `InformationTheory.pmfEntropyBase`, `InformationTheory.IsPrefixFreeCode`, `InformationTheory.IsUniquelyDecodableCode`, `PMF.uniformFintype`, `ProbabilityTheory.betaMeasure`, `TauCeti.Probability.uniformMeasure`, `TauCeti.orderStatistic`, `ProbabilityTheory.uniformSpacing`, `ProbabilityTheory.maxUniformSpacing`, `Finset.powersetCard`, and `BitVec`).

- Every deductive mathematical theorem (`hbs_thm`, `hbs_err_thm`, `hkn_thm`, `hkn_err_thm`), combinatorial/empirical-entropy identity, leading-zero tail bound, and lossless compression algorithm claim in `arXiv:2409.02852v1` is formally proved.
- Standard non-degenerate domain bounds are stated explicitly in theorem hypotheses: `2 ≤ n` in the `O(n ln n / s)` error bound (`hbs_err_thm`, with `n = 1` proved as an exact identity `entropyBetaDiscretized_one`), and `2 ≤ k ≤ n ≤ s` in the `O(max(n ln n / s, ln k / k))` error bound (`hkn_err_thm`, matching the paper's `k - 1` amortization and positive `ln k`, with `k = 1` covered separately by `entropyOneLeast_sub_target_bound`).
- Sections 3.2–3.5 and Appendix B plot/benchmark tables (synthetic Fibonacci hashing experiments, Apache DataSketches C++/Python timings, and Kasandr dataset measurements) are empirical evaluations rather than deductive mathematical theorems; their underlying size formulas (`32792` bytes, `pack8`), unbiased empirical-entropy expectation formula (`expectation_neg_log_prod_eq_entropyKLeast`), and asymptotic parameter regimes are verified formally.

## Module Map

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2409_02852.Compression` | §3.1, Fig. `fig:compression_example`, `32792`-byte size | `diffSeq`, `diffOr`, `leadingZeroCount_diffOr`, `datasketches_leadingZeroCount_bounds`, `compressKmv`, `decompressKmv`, `decompressKmv_compressKmv`, `pack8`, `unpack8_pack8`, `datasketches_uncompressed_bytes`, `exampleSketch_nonvacuity` |
| `Papers.arxiv_2409_02852.BetaDiscretization` | §2 mean, §4 (`hu`, `hbs_thm`, `hbs_err_thm`), App. A.1 | `uniformEntropy_eq_log`, `integral_orderStatistic_pi_uniformMeasure`, `betaOneEntropy_eq`, `discretizeUnit`, `betaDiscretizedPMF`, `map_discretizeUnit_betaMeasure`, `entropyBetaDiscretized`, `entropyBetaDiscretized_one`, `log_sub_betaOneEntropy_le_entropyBetaDiscretized`, `entropyBetaDiscretized_sub_approx_le`, `entropyBetaDiscretized_error_isBigO_atTop`, `betaDiscretization_nonvacuity` |
| `Papers.arxiv_2409_02852.LeadingZeros` | §5 (`leading_zero_sec`) | `measureReal_orderStatistic_zero_gt_div_pred_le_exp_of_iid`, `measureReal_maxUniformSpacing_ge_two_mul_div_of_iid`, `measureReal_maxUniformSpacing_ge_four_log_div_lt_14000_of_iid`, `measureReal_initial_or_diff_gt_four_log_div_lt_14000_of_iid`, `leading_zeros_saving_ge_logb`, `discretized_hash_diff_lt_bound`, `leading_zeros_two_pow_twenty_witness`, `leading_zeros_one_million_witness`, `leading_zeros_iid_nonvacuity_witness` |
| `Papers.arxiv_2409_02852.SubsetEntropy` | §6 (`pj_def`, `pk_def`, `hkn_one_term`, `two_terms`), App. B (`emp_mean_sec`) | `NSubset`, `leastKSubset`, `subsetKLeastPMF`, `entropyKLeast`, `entropyKLeastBits`, `kthLeastProb`, `condSubsetProb`, `entropyKLeast_eq_one_term`, `entropyKLeast_eq_two_terms`, `entropyKLeast_eq_log_choose_sub`, `expectation_neg_log_prod_eq_entropyKLeast`, `neg_log_prod_eq_sum_logs`, `entropyKLeast_succ`, `entropyKLeast_eq_sum_chain` |
| `Papers.arxiv_2409_02852.SubsetAsymptotics` | §6 (`hkn_thm`, `hkn_err_thm`), App. A.3, Shannon coding converse | `harmonicNum`, `sum_choose_mul_harmonic`, `expectation_kthLeast_harmonic_rem`, `entropyOneLeast_err_bound`, `entropyKLeast_div_sub_approx_le_sharp`, `entropyKLeast_div_sub_approx_le`, `entropyKLeastBits_div_sub_approx_le`, `hkn_err_exists_bits`, `entropyKLeast_error_isBigO_atTop`, `shannon_lower_bound_uniquelyDecodable`, `shannon_lower_bound_prefixFree`, `compression_savings_le_uniquelyDecodable`, `subsetAsymptotics_nonvacuity` |
| `Papers.arxiv_2409_02852` | Umbrella export | Public re-export of all five modules above |
