# Theoretical Limitations of Multi-Layer Transformer (`arXiv:2412.02975`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Theoretical limitations of multi-layer Transformer* by Lijie Chen, Binghui Peng, and Hongxun Wu (`arXiv:2412.02975`). Every definition, lemma, claim, theorem, corollary, and appendix construction from the paper is formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Theoretical limitations of multi-layer Transformer*
- **Author(s)**: Lijie Chen, Binghui Peng, Hongxun Wu
- **Copyright**: Copyright © 2024 Lijie Chen, Binghui Peng, Hongxun Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.02975 (`arXiv:2412.02975v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Results

The formalization establishes unconditional expressivity limitations of constant-depth decoder-only Transformers via the multi-party forgetful **autoregressive communication model** and the **$L$-sequential function composition** task (`L-FuncComp`), together with all three architectural separation corollaries and the Appendix B reduction from constant-depth symmetric Boolean circuits to encoder-only Transformers:

1. **Multi-layer decoder lower bound (Theorem 1.1)**: For any `L ≥ 1` and sufficiently large `n` (`2 ^ (32 * L^2 * 8^L) ≤ n`), there exists an `L`-sequential function composition task of prompt length at most `n` that no `L`-layer (even position-dependent / non-uniform) decoder-only Transformer with `(H * d * p) ^ (2 ^ (4 * L)) ≤ n` can solve (`thm_main`, `thm_main_uniform_task`, `thm_main_all_L`, `thm_main_real`).
2. **Reduction to autoregressive communication (Lemma 3.1, Claim 3.2)**: Any `L`-layer decoder-only Transformer solving `L-FuncComp` with `H` heads, head dimension `d`, and precision `p` induces a deterministic `L`-epoch `(H * d * p)`-bit autoregressive communication protocol (`lem_reduction`, `claim_reduction_hypothesis`).
3. **Autoregressive communication lower bound (Theorem 4.1, Lemmas 4.3–4.16)**: For every `L`-epoch `B`-bit autoregressive protocol on the canonical parameter schedule, an indistinguishable decomposition exists (`lemma_id_exists` via `lem_main`), preventing the protocol from computing `L-FuncComp` (`thm_main_cc`, `thm_main_cc_one`).
4. **Depth-size tradeoff (Corollary 1.2)**: The same task is solved by an `(L + 1)`-layer uniform decoder-only Transformer with `H = 1`, `d = O(log n)`, and `p = O(log n)` (`depth_plus_one_decoder_solves`, `cor_depth_size`).
5. **Encoder-vs-decoder separation (Corollary 1.3)**: The same task is solved by an `(⌈log₂(L + 1)⌉ + 2)`-layer uniform encoder-only Transformer via pointer doubling (`log_depth_encoder_solves`, `cor_encoder`).
6. **Provable benefits of chain of thought (Corollary 1.4)**: The same task is solved by a `1`-layer uniform decoder-only Transformer using `L` steps of chain of thought (`one_layer_cot_solves`, `cor_cot`).
7. **Encoder simulation of constant-depth symmetric circuits (Appendix B)**: Any depth-`L`, `s`-wire layered symmetric Boolean circuit on `n ≥ 2` inputs is simulated by a `(6 * L)`-layer non-uniform encoder-only Transformer with `H = 5 * s / n + 1` heads, head dimension `d = 2 * ⌈log₂(n + s + 2)⌉ + H + 4`, and precision `p = ⌈log₂(n + s + 2)⌉ + 3` (`encoder_simulates_symmetric_circuit`, `encoder_lb_implies_sym_circuit_lb`).

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2412_02975.lean` | Top-level public re-export of all 12 submodules |
| `Papers/arxiv_2412_02975/Defs.lean` | Parameter schedules, `SeqCompParams`, `AutoregressiveProtocol`, finite-precision `Transformer` / `NonUniformTransformer`, decoder/encoder/CoT semantics, `SeqCompEncoding` |
| `Papers/arxiv_2412_02975/Params.lean` | Divisibility, geometric-sum, exponent, counting, and prompt-length bounds |
| `Papers/arxiv_2412_02975/Reduction.lean` | Block partition and Transformer-to-autoregressive-communication reduction (Lemma 3.1, Claim 3.2) |
| `Papers/arxiv_2412_02975/Combinatorics.lean` | Counting and greedy-slicing lemmas (Lemmas 4.6, 4.7, 4.14, 4.15) |
| `Papers/arxiv_2412_02975/IndistDecomp.lean` | Indistinguishable decompositions (Definition 4.2), sufficiency (Lemma 4.3), and transcript-fixing steps (Lemmas 4.8–4.13, 4.16) |
| `Papers/arxiv_2412_02975/LowerBound.lean` | Main inductive lemma (Lemma 4.5), decomposition existence (Lemma 4.4), communication lower bound (Theorem 4.1), and decoder lower bound (Theorem 1.1) |
| `Papers/arxiv_2412_02975/Retrieval.lean` | Fixed-point unique-key retrieval and multi-key averaging attention heads |
| `Papers/arxiv_2412_02975/Applications.lean` | `(L + 1)`-layer decoder and `1`-layer `L`-step CoT upper bounds (Corollaries 1.2 & 1.4) |
| `Papers/arxiv_2412_02975/EncoderUpperBound.lean` | `O(log L)`-layer pointer-doubling encoder upper bound (Corollary 1.3) |
| `Papers/arxiv_2412_02975/SymmetricCircuitsDefs.lean` | `LayeredSymCircuit`, greedy bin packing, `LayerSchedule`, `piecewiseIndicator_eq`, `mkConstKeyHead` (Appendix B) |
| `Papers/arxiv_2412_02975/SymmetricCircuits.lean` | `6L`-layer encoder simulation and lower-bound transfer (Appendix B) |
| `Papers/arxiv_2412_02975/NonVacuity.lean` | Concrete non-degenerate joint non-vacuity witnesses for Theorem 1.1, Corollaries 1.2–1.4, and Appendix B |

## Theorem & Definition Map

All declarations live in `namespace Papers.arxiv_2412_02975`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (Lower bound for multi-layer Transformer) | `thm_main`, `thm_main_uniform_task`, `thm_main_all_L`, `thm_main_real` | `LowerBound.lean` |
| Corollary 1.2 (Depth-size tradeoff) | `depth_plus_one_decoder_solves`, `cor_depth_size` | `Applications.lean` |
| Corollary 1.3 (Separation between encoder and decoder) | `log_depth_encoder_solves`, `cor_encoder` | `EncoderUpperBound.lean` |
| Corollary 1.4 (Provable benefits of CoT) | `one_layer_cot_solves`, `cor_cot` | `Applications.lean` |
| Section 2.1 (Finite-precision Transformer) | `toFixed`, `fromFixed`, `Transformer`, `NonUniformTransformer`, `evalDecoder`, `evalEncoder`, `evalCoT` | `Defs.lean` |
| Definition 2.1 (`L`-sequential function composition) | `SeqCompParams`, `SeqCompParams.partialComp`, `SeqCompParams.seqComp`, `SeqCompEncoding` | `Defs.lean` |
| Section 3 (Autoregressive communication model) | `ARState`, `AutoregressiveProtocol`, `AutoregressiveProtocol.state`, `AutoregressiveProtocol.eval`, `AutoregressiveProtocol.Solves` | `Defs.lean` |
| Lemma 3.1 (Reduction to autoregressive communication) | `transformerProtocol`, `lem_reduction` | `Reduction.lean` |
| Claim 3.2 (Inductive player-state invariant) | `recoverBlockEmbed`, `claim_reduction_hypothesis` | `Reduction.lean` |
| Theorem 4.1 (Autoregressive communication lower bound) | `thm_main_cc`, `thm_main_cc_one` | `LowerBound.lean` |
| Definition 4.2 (Indistinguishable decomposition) | `IsIndistinguishableDecomp` | `IndistDecomp.lean` |
| Lemma 4.3 (Sufficiency of indistinguishable decomposition) | `lemma_id_suffices` | `IndistDecomp.lean` |
| Lemma 4.4 (Existence of indistinguishable decomposition) | `lemma_id_exists` | `LowerBound.lean` |
| Lemma 4.5 (Main inductive lemma) | `lem_main` | `LowerBound.lean` |
| Lemma 4.6 (Initial subset selection) | `lem_initial` | `Combinatorics.lean` |
| Lemma 4.7 (Joint subset selection) | `lem_joint_set` | `Combinatorics.lean` |
| Lemma 4.8 (Consistency after fixing first `ℓ` epochs) | `lem_step1` | `IndistDecomp.lean` |
| Lemma 4.9 (Partition by epoch-`ℓ+1` transcript tables) | `lem_key_observation` | `IndistDecomp.lean` |
| Lemmas 4.10–4.11 (Size bound & consistency at step 2.2) | `lem_size1_and_step2` | `IndistDecomp.lean` |
| Lemmas 4.12–4.13 (Size bound & consistency at step 2.3) | `lem_size2_and_step3` | `IndistDecomp.lean` |
| Lemma 4.14 (Greedy sequence construction) | `lem_sequence` | `Combinatorics.lean` |
| Lemma 4.15 (Small bad-set bound) | `lem_size_c` | `Combinatorics.lean` |
| Lemma 4.16 (Counting possible transcript tables `Φ`) | `lem_count1` | `IndistDecomp.lean` |
| Appendix A (Upper-bound constructions) | `evalHead_retrieval_unique`, `evalHead_retrieval_avg`, `depth_plus_one_decoder_solves`, `log_depth_encoder_solves`, `one_layer_cot_solves` | `Retrieval.lean`, `Applications.lean`, `EncoderUpperBound.lean` |
| Appendix B (Encoder simulation of symmetric circuits) | `LayeredSymCircuit`, `buildLayerSchedule`, `encoder_simulates_symmetric_circuit`, `encoder_lb_implies_sym_circuit_lb` | `SymmetricCircuitsDefs.lean`, `SymmetricCircuits.lean` |
| Non-vacuity witnesses | `nonvacuity_thm_main`, `nonvacuity_corollaries`, `nonvacuity_sym_circuit` | `NonVacuity.lean` |

## Formalization Notes

- **Finite-precision attention semantics**: Following Section 2.1, attention outputs are quantized coordinate-wise to `p`-bit fixed-point values (`ZMod (2 ^ p)` via `toFixed` and `fromFixed` with `f` fractional bits) while intermediate dot-product scores and softmax weights are evaluated over `ℝ`. The lower bound (`thm_main`, `thm_main_uniform_task`) applies even to arbitrary position-dependent (`NonUniformTransformer`) layers and arbitrary fractional-bit shift `f`, whereas the constructive upper bounds (`Applications.lean`, `EncoderUpperBound.lean`) produce uniform (`Transformer`) architectures with `f = 0`.
- **Uniform `L = 1` and `L ≥ 2` coverage**: Section 4's indistinguishable-decomposition induction (`thm_main_cc`) is stated for `L ≥ 2`. The formalization additionally proves the `L = 1` communication lower bound (`thm_main_cc_one`) directly and unifies all `L ≥ 1` in `thm_main_all_L`, `thm_main_uniform_task`, `thm_main`, and `thm_main_real` under the explicit threshold `2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n` (corresponding to `32 L^2 8^L ≤ log₂ n`).
- **Explicit logarithmic precision and dimension in Appendix B**: In Appendix B's simulation of a depth-`L`, `s`-wire layered symmetric Boolean circuit on `n ≥ 2` inputs (`encoder_simulates_symmetric_circuit`), binary-key retrieval and multi-chunk averaging over at most `n` positions and wire counts up to `s` require `B = ⌈log₂(n + s + 2)⌉` key bits. The formalization states the resulting explicit dimensions `H = 5 * s / n + 1`, `d = 2 * B + H + 4`, and `p = B + 3`, matching the paper's `O(s / n)` heads, `O(s / n + log(n + s))` head dimension, and `O(log(n + s))` precision.
