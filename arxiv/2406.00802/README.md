# Weight Equalization Algorithm for Tree Parity Machines

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical model, equations, three-phase weight equalization algorithm, and analytical properties from Miłosz Stypiński and Marcin Niemiec, *Weight Equalization Algorithm for Tree Parity Machines* (`arXiv:2406.00802`).

## Source & Attribution

- **Title**: *Weight Equalization Algorithm for Tree Parity Machines*
- **Author(s)**: Miłosz Stypiński, Marcin Niemiec
- **Copyright**: Copyright © 2024 Miłosz Stypiński, Marcin Niemiec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00802 (`arXiv:2406.00802v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, equations (Equations (1)–(5)), pseudocode algorithms (`algorithm_1` and `algorithm_2`), and the block-hash substitution phase of `arXiv:2406.00802` inside `namespace Papers.arxiv_2406_00802`, and proves their exact combinatorial, distributional, information-theoretic, and protocol-consistency properties under standard Lean axioms. Empirical Monte Carlo synchronization runs (`main.tex:195`) and NIST SP 800-22 simulation `P`-value tables (`table_results`, `main.tex:242-310`) are experimental outputs outside formal proof scope, while the exact post-equalization deviation reported for `(K, L, N) = (3, 8, 60)` (`main.tex:236`) is proved analytically (`eval_benchmark_K3_L8_N60`).

### Upstream Library Reuse

- `Cslib.Probability.PMF` (`uniformOfFintype`) — empirical weight distribution construction (`empiricalPMF`).
- `Cslib.Probability.StatisticalDistance` (`PMF.instMetricSpace`, `PMF.dist_eq`, `PMF.StatisticallyClose`) — exact closed-form total variation distance and statistical closeness to uniform after Phase 1.
- `CslibFrontier.Probability.Entropy` (`PMF.entropy`, `PMF.entropy_uniform`, `PMF.entropy_le_log_card`) — base-2 Shannon entropy `E(W)` and theoretical secret length (`eq_key_length`).
- `CslibFrontier.Probability.MinEntropy` (`PMF.minEntropy`, `PMF.le_minEntropy_iff`) — global min-entropy optimality of Phase 1.
- `CslibFrontier.Crypto.Primitives.ByteString` & `CslibFrontier.Crypto.Primitives.Hash.SHA2` (`Byte`, `FixedBytes`, `SHA2.sha256Bytes`) — FIPS 180-4 SHA-256 instantiation of Phase 3 substitution (`main.tex:195`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2406_00802/Defs.lean` | NBTPM/TPM architecture (`WeightVal`, `InputVal`, `TreeParityMachine`), altered signum, Equations (1)–(5), row-major flattening, `empiricalPMF`, Algorithm 1 (`equalizeList`, `equalizeTPM`), Algorithm 2 (`dropoutList`, `dropoutTPM`), and Phase 3 SHA-256 block substitution (`substituteBlocks`, `sha256Substitution`, `fullWeightEqualization`). |
| `Papers/arxiv_2406_00802/TreeParityMachine.lean` | Binary `{-1, 1}` output guarantees, NBTPM domain monotonicity, Hebbian / Anti-Hebbian / random-walk identities and local-field reinforcement, synchronization invariance (and the opposite-signum zero-local-field edge case), and Equation (5) Shannon entropy bounds. |
| `Papers/arxiv_2406_00802/Equalization.lean` | Cache soundness and balance invariant (`max F - min F ≤ 1`), exact quotient-remainder count spectrum, exact closed-form total variation distance `r(|α| - r) / (|α| · T) ≤ |α| / (4T)`, global Shannon entropy and min-entropy optimality, strict idempotence, deterministic `-L` tie-breaking, and exact `(3, 8, 60)` benchmark verification. |
| `Papers/arxiv_2406_00802/DropoutAndSubstitution.lean` | Exact ceiling formula `⌈K · N · E(W) / log₂(2L + 1)⌉₊` and tight tracking sandwich bounds for Algorithm 2, boundary and monotonicity theorems, Phase 3 block-length, trailing-omission, injectivity, and SHA-256 theorems, end-to-end synchronized key determinism, and an unconditional `(3, 8, 60)` non-vacuity witness. |
| `Papers/arxiv_2406_00802.lean` | Public re-export umbrella for `Papers.arxiv_2406_00802`. |

## Source-to-Lean Correspondence (`arXiv:2406.00802`)

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2406_00802`) |
| :--- | :--- |
| NBTPM/TPM model `(K, L, M, N)` (`main.tex:72`) | `WeightVal`, `InputVal`, `TreeParityMachine`, `card_weightVal`, `card_inputVal`, `neg_one_and_one_mem_inputVal`, `inputVal_subset_mono` |
| Altered signum & Eq. (1) `neuron_output` (`main.tex:74-78`) | `alteredSignum`, `localField`, `neuronOutput`, `alteredSignum_eq_one_or_neg_one`, `neuronOutput_eq_one_or_neg_one` |
| TPM parity output `O = ∏ y_k` (`main.tex:80`) | `tpmOutput`, `tpmOutput_eq_one_or_neg_one`, `tpmOutput_sq`, `tpmOutput_eq_of_localField_ne_zero` |
| Mutual learning & Eqs. (2)–(4) (`main.tex:94-118`) | `LearningRule`, `theta`, `rawLearningDelta`, `rawWeightUpdate`, `clipWeight`, `applyLearningRule`, `mutualLearningStep`, `mutualLearningRun`, `hebbian_localField_reinforcement`, `mutualLearningRun_sync_same_signum`, `mutualLearningStep_sync_of_localField_ne_zero`, `opposite_signum_zero_localField_breaks_sync` |
| Uniform limit & Eq. (5) `eq_key_length` (`main.tex:120-124`) | `empiricalPMF`, `weightEntropy`, `secretLength`, `secretLength_eq_neg_sum_logb`, `secretLength_le_uniform`, `secretLength_eq_uniform_of_balanced_counts`, `secretLength_const_eq_zero` |
| Algorithm 1 `algorithm_1` — Equalization phase (`main.tex:135-157`) | `IsArgmax`, `IsArgmin`, `minArgmin`, `equalizeStep`, `equalizeList`, `equalizeTPM`, `equalizeList_counts_balanced`, `equalizeList_count_bounds`, `equalizeList_count_eq_div_of_dvd`, `equalizeList_dist_uniform_eq`, `equalizeList_statisticallyClose_uniform`, `entropy_le_entropy_equalizeList`, `entropy_lt_entropy_equalizeList_of_unbalanced`, `minEntropy_le_minEntropy_equalizeList`, `equalizeTPM_idempotent`, `equalizeList_getElem_mul_card` |
| Algorithm 2 `algorithm_2` — Dropout phase (`main.tex:162-186`) | `dropoutAux`, `dropoutList`, `dropoutTrackedLength`, `dropoutTPM`, `equalizeAndDropout`, `dropoutList_length`, `equalizeAndDropout_length`, `dropoutTrackedLength_bounds`, `equalizeAndDropout_ratio_bounds`, `dropoutList_sublist`, `dropoutList_eq_self_of_uniform`, `dropoutList_eq_nil_of_zero`, `dropoutList_length_mono` |
| Substitution phase & SHA-256 (`main.tex:188-195, 238`) | `splitFullBlocks`, `substituteBlocks`, `sha256Substitution`, `encodeWeightsLE`, `fullWeightEqualization`, `substituteBlocks_length`, `substituteBlocks_append_trailing`, `substituteBlocks_injective_of_injective`, `sha256Substitution_length`, `sha256Substitution_append_trailing` |
| Deterministic synchronized key agreement (`main.tex:190`) | `fullWeightEqualization_deterministic_sync`, `mutualLearningRun_then_fullWeightEqualization_eq` |
| `(K, L, N) = (3, 8, 60)` deviation analysis (`main.tex:195, 236`) | `eval_benchmark_K3_L8_N60`, `benchmarkExtremaTPM`, `nonvacuity_benchmark_tpm_K3_L8_N60` |

## Formalization Notes

1. **Weight-range clipping in mutual learning (`main.tex:72, 101-114`):** Section 2 constrains TPM weights to `[-L, L]` (`main.tex:72`), while Equations (2)–(4) write unclipped arithmetic increments. We formalize both the verbatim unclipped updates (`rawWeightUpdate`) and the clipped transition (`applyLearningRule` using `clipWeight`) so that weight bounds are preserved across iterations.
2. **Altered signum tie-breaking and synchronization invariance (`main.tex:74, 98`):** When both parties share the same tie-breaking convention at `0`, synchronization (`tpmA = tpmB`) is unconditionally preserved across any sequence of mutual-learning iterations (`mutualLearningRun_sync_same_signum`). If sender and recipient use opposite tie-breaking conventions at `0` (`zeroPosA ≠ zeroPosB`), synchronization is preserved whenever all hidden local fields are nonzero (`mutualLearningStep_sync_of_localField_ne_zero`); however, an even nonzero number of simultaneously zero local fields produces identical parity outputs `O^A = O^B = 1` with opposite hidden outputs `y_k^A = 1 ≠ -1 = y_k^B`, which causes one party to update while the other does not (`opposite_signum_zero_localField_breaks_sync`).
3. **Algorithm 2 pre-increment length check (`main.tex:160, 176-178`):** Algorithm 2 tests `len_current < ((k-1)N + n) * E(W)` before adding `log₂(2L + 1)` to `len_current`. Consequently, for `0 < L` and `0 ≤ E(W) ≤ log₂(2L + 1)`, the exact number of retained weights is `⌈K · N · E(W) / log₂(2L + 1)⌉₊` (`equalizeAndDropout_length`), and the final tracked length satisfies `len_secret ≤ len_current < len_secret + log₂(2L + 1)` (`dropoutTrackedLength_bounds`), matching the entropy limit up to strictly less than one weight's bit-width.
4. **Deterministic `-L` tie-breaking and the `(3, 8, 60)` benchmark (`main.tex:148, 236`):** Because Algorithm 1 resolves ties via `min(argmin F)`, at every block boundary `i = m · (2L + 1)` the cache `F` is constant and Algorithm 1 deterministically outputs `-L` (`equalizeList_getElem_mul_card`). Whenever `(2L + 1) ∤ K · N`, `-L` always receives the upper count `⌊K · N / (2L + 1)⌋ + 1` (`equalizeList_min_count_of_mod_pos`). For `(K, L, N) = (3, 8, 60)` (`T = 180`, `2L + 1 = 17`), this yields exact frequency `11 / 180` for `-8` in every run, whose deviation from `1 / 17` is `7 / 3060 ≈ 0.002288` (`7 / 180 ≈ 3.889%` of `1 / 17`), analytically matching the reported `0.0023` (`3.89%`) in `main.tex:236` (`eval_benchmark_K3_L8_N60`).
