# Quantum Communication Advantage in TFNP

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantum Communication Advantage in TFNP* by Mika Göös, Tom Gur, Siddhartha Jain, and Jiawei Li (`arXiv:2411.03296`), proving an unconditional exponential separation between pure-state quantum simultaneous message passing (QSMP, without shared randomness or entanglement) and classical two-way randomized communication complexity for a total, classically verifiable (TFNP) two-party search problem.

## Source & Attribution

- **Title**: *Quantum Communication Advantage in TFNP*
- **Author(s)**: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei Li
- **Copyright**: Copyright © 2024 Mika Göös, Tom Gur, Siddhartha Jain, Jiawei Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03296 (`arXiv:2411.03296v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **Mathlib**: finite fields (`GaloisField`), multivariate polynomials (`MvPolynomial`), Hilbert spaces and linear isometries (`EuclideanSpace`, `LinearIsometryEquiv`), `PMF`, linear algebra.
- **TauCeti**: `TauCeti.reedSolomonCode`, `TauCeti.grsCode`, `TauCeti.euclideanDual_reedSolomonCode`.
- **Cslib / CslibFrontier**:
  - `CslibFrontier.Computability.Communication.Randomized` (`Protocol`, `PublicCoin`, `Protocol.depth`, `Protocol.comap`)
  - `CslibFrontier.Foundations.Quantum.Bipartite` (`ket`, `prodState`, `measure`, `measureProb`)
  - `CslibFrontier.Foundations.Data.Code.GuruswamiSudan` (GRS list-decoding)
  - `CslibFrontier.Algorithms.Lean.Huffman.TwoQueue` (`CodeTree`, `huffman`, `huffman_spec`, binary Kraft theorem)
  - `CslibFrontier.Probability.{Product,MinEntropy,Chernoff,Divergence,MutualInformation,StatisticalDistance,Uniform,KWiseIndependent.Polynomial}` and `CslibFrontier.Probability.PMF.*`
- **PaperLib**: `PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic` (`frsCode`, `natCard_frsCode`) and `PaperLib.InformationTheory.Coding.ListRecovery` (`IsListRecoverableCode`).

## Module Layout

All declarations live in `namespace Papers.arxiv_2411_03296` and are re-exported by `Papers/arxiv_2411_03296.lean`.

| Module | Role |
| --- | --- |
| `Defs.lean` | `QSMPProtocol`, distributional/public-coin classical success, folded linear codes, duals, `CodeParams`, `NullCodewordRel`, `BipartiteNullCodewordRel`, `pBiasedBipartiteOracle` |
| `QuantumFourier.lean` | Additive character QFT over `GF(2^{2t})^m`, Parseval, convolution, `unitaryAdd`, `unitaryDecode`, and Lemma 5.1 (`yz_main_technical_lemma`) |
| `FoldedRSListRecovery.lean` | Complete multivariate interpolation and multiplicity proof of Guruswami–Rudra folded Reed–Solomon list-recoverability (`frs_list_recoverable`) |
| `DualCodeDecoding.lean` | GRS list-decoding wrapper, dual error distribution, Chernoff tail bound, unique dual decodability (`code_dual_unique_decodable`), and code instantiation (`code_list_recoverable`) |
| `BiNCQuantumEasiness.lean` | Appendix Claims 6.6 and 6.4, quantum SMP protocol (`bincQSMPProtocol`), correctness (`binc_smp_correctness`), and Theorem `thm_quantum_easiness` |
| `SubcubeTrees.lean` | Subcubes, `γ`-density, `γ`-subcube-like rectangles, variable-length Kraft protocols, `SubcubeLikeTree`, and cleanup Lemma (`subcubeLike_cleanup`) |
| `SubcubeLowerBound.lean` | `k`-bit AND expansion (`andKOracle`), dangerous codewords, `γ_k`-dense lower bound (`subcubeLike_andK_binc_success_le`) |
| `DensityRestoring.lean` | Shannon entropy, Huffman coding bound (`huffman_expected_length_le`), greedy density-restoring partition (`exists_density_restoring_partition`, `density_restoring_partition_expected_codim`) |
| `ProtocolPreprocessing.lean` | Protocol preprocessing into `γ`-subcube-like trees (`exists_subcubeLikeTree_of_protocol`, `protocol_preprocessing`) |
| `BiNCClassicalLB.lean` | Bias monotonicity (`maxSuccessProb_binc_antitone_p`) and full classical two-way lower bound for `BiNC` (`thm_binc_lb_explicit`, `thm_binc_lb`, `thm_binc_lb_codeParams`) |
| `DirectProductKL.lean` | Base-2 KL divergence (`klBits`), chain rule, conditional distributions, product distributions, and `ProtocolLeaf` |
| `DirectProductSim.lean` | Conditional mutual information, simulated transcripts (`simTranscript`), `simKL`, `internalKL`, and `pathKL` |
| `DirectProductPotential.lean` | BRWY potential function (`brwyPotential`) and telescoping sum bound (`sum_simKL_le_brwyPotential`) |
| `DirectProductInfo.lean` | Good-coordinate extraction (`brwy_extract_good_coord`) |
| `DirectProductCompress.lean` | Step-clipping (`clipBit`, `simClip`) and cumulative-KL truncation (`simTrunc`, `dist_simTrunc_simClip_le`) |
| `DirectProductNodes.lean` | Protocol tree nodes (`ProtocolNode`) and node-indexed truncated simulator (`ProtocolNode.simTruncNode`) |
| `DirectProductBlockDefs.lean` | Dyadic steep-bit bucketing, `BlockState`, `pathBitsFrom`, `walkState`, and `finalState` |
| `DirectProductBlock.lean` | Block transition law (`blockDist`) and likelihood-ratio invariants (`blockDist_invariants`) |
| `DirectProduct.lean` | Finite-index message helpers and expected-blocks potential bound (`expectedBlocks_le`) |
| `DirectProductWalk.lean` | Coin-driven protocol walk, first-stop time, and path probability ratios |
| `DirectProductAttemptBranches.lean` | Branch-by-branch attempt law identities (`attempt_branch_none_eq`, `attempt_branch_steepA_eq`, `attempt_branch_steepB_eq`) |
| `DirectProductAttemptLaw.lean` | Exact convex-combination attempt kernel (`attemptKernel_eq_convex`) |
| `DirectProductTheorem.lean` | Martingale tail bound, compressed public-coin protocol (`compressPublicCoin`), and the communication direct product theorem (`thm_direct_product`) |
| `ZhandryHash.lean` | 6-bit oracle expansion (`and6`, `xorOracle`), `n^2`-wise independent polynomial hash (`hashEval`), Zhandry's `2q`-wise lemma (`zhandry_2q_wise_expect_eq`), Householder disentangling unitary (`vU0`) |
| `TotalQuantumSetup.lean` | `TotalBiNCRel`, multi-copy/multi-block quantum registers, `tbincQSMPProtocol`, qubit cost bound, and per-block failure reduction (`tbinc_fail_le_sum_expect_block`) |
| `TotalQuantumEasiness.lean` | Uniform-average block failure bound via Zhandry's lemma, worst-case QSMP easiness (`lem_quantum_easiness_tbinc`), and totality (`totalBiNCRel_total`) |
| `TotalSeparation.lean` | Average-case classical two-way lower bound (`lem_classical_lb_tbinc`), symmetric bit-string TFNP encoding (`tbincBitRel`, `totalBiNCVerify`), main theorem (`thm_main`), and non-vacuity witness (`thm_main_nonvacuous_witness`) |

## Paper-to-Lean Correspondence

| Source (`main.tex`) | Lean declaration (`Papers.arxiv_2411_03296.*`) |
| --- | --- |
| Theorem `thm:main` (`main.tex:210-218`) | `thm_main`, `thm_main_nonvacuous_witness` |
| Definition: QSMP (`main.tex:357-359`) | `QSMPProtocol`, `QSMPProtocol.cost`, `QSMPProtocol.successProb`, `QSMPProtocol.Solves` |
| Definition: Two-way randomized (`main.tex:361-363`) | `Cslib.Communication.PublicCoin`, `pubCoinDistributionalSuccess`, `maxSuccessProb` |
| Definition: Linear & dual code (`main.tex:377-380`) | `foldedLinearCode`, `dualFoldedCode`, `foldedLinearCode_euclideanDual` |
| Definition: GRS code (`main.tex:382-388`) | `TauCeti.reedSolomonCode`, `TauCeti.grsCode`, `CodeParams.unfoldedRS` |
| Lemma `lem: GRS list-decode` (`main.tex:394-396`) | `grsListDecode`, `mem_grsListDecode_iff` |
| Definition: Folded linear codes (`main.tex:398-401`) | `foldWord`, `unfoldWord`, `foldedLinearCode`, `foldedReedSolomon_eq_frsCode` |
| Definition: List-recoverability (`main.tex:304-309, 405-408`) | `IsListRecoverableCode`, `isListRecoverable_paperLib_of_code` |
| Lemma `lem: list recover of FRS` (`main.tex:412-420`) | `frs_list_recoverable` |
| Definition `def:YZ` (`main.tex:442-449`) | `NullCodewordRel` |
| Definition `defn:binc` (`main.tex:460-469`) | `BipartiteNullCodewordRel` |
| Definition `defn: biased oracle` (`main.tex:474-477`) | `pBiasedBit`, `pBiasedSingleOracle`, `pBiasedOracle`, `pBiasedBipartiteOracle` |
| Definition `def: code parameters` (`main.tex:485-496`) | `CodeParams` |
| Lemma `lem:code`, Claims `lem: good error`, `lem: unique decodability` (`main.tex:501-567`) | `code_list_recoverable`, `good_error_dist_gt`, `dualDecode_eq_of_mem_goodErrors`, `prob_not_goodErrors_le`, `code_dual_unique_decodable` |
| Theorem `thm: quantum easiness` & Algorithm 1 `alg:smp_protocol` (`main.tex:574-623`) | `bincQSMPProtocol`, `bincQSMPProtocol_cost_le`, `thm_quantum_easiness` |
| Theorem `thm:binc lb` (`main.tex:653-656`) | `thm_binc_lb_explicit`, `thm_binc_lb`, `thm_binc_lb_codeParams` |
| Definitions: Subcubes, min-entropy, `γ`-dense, `defn:struc rec` (`main.tex:665-672, 755-774`) | `IsSubcube`, `IsFixedOn`, `IsGammaDense`, `isGammaDense_iff_minEntropy`, `IsGammaSubcubeLike` |
| Lemmas `lem:wlog`, `lem:wlog-like` (`main.tex:681-701, 778-780`) | `SubcubeLikeTree.truncateCodim`, `subcubeLike_cleanup` |
| Claim `lem:subcube bound` & Section 5.4 `sec:any-p` (`main.tex:722-739, 877-888`) | `subcubeLike_andK_newSuccess_le`, `subcubeLike_andK_binc_success_le`, `maxSuccessProb_binc_antitone_p` |
| Theorem `cor:preproc`, Lemma `lem: fixed equal cc`, Algorithm 2 `alg:main` (`main.tex:793-860`) | `exists_subcubeLikeTree_of_protocol`, `protocol_preprocessing` |
| Fact `lem:huffman` (`main.tex:809-812`) | `huffman_expected_length_le` |
| Lemma `lem:density-restoring-partition` (`main.tex:816-829`) | `exists_density_restoring_partition`, `density_restoring_partition_expected_codim` |
| Definition `defn:tbinc` (`main.tex:909-918`) | `TotalBiNCRel`, `tbincBitRel`, `totalBiNCVerify`, `totalBiNCVerify_eq_true_iff`, `totalBiNCRel_total` |
| Lemma `lem: quantum easiness of TBNC` & Algorithm 3 `alg:smp_protocol for TbNC` (`main.tex:929-1005`) | `zhandry_2q_wise_expect_eq`, `tbincQSMPProtocol`, `tbincQSMPProtocol_cost_le`, `lem_quantum_easiness_tbinc` |
| Theorem `thm: direct product` (`main.tex:1011-1016`) | `thm_direct_product` |
| Classical lower bound for `T-BiNC` (`main.tex:1031-1042`) | `lem_classical_lb_tbinc` |
| Appendix Lemma `lem: correctness of SMP protocol` (`main.tex:1064-1066`) | `binc_smp_correctness` |
| Appendix Lemma `lem: main technical` (`main.tex:1080-1115`) | `yz_main_technical_lemma` |
| Appendix Claims `claim 6.4`, `claim: 6.6 first`, `claim: 6.6 second` (`main.tex:1139-1215`) | `claim_6_4_expected_bounds`, `claim_6_6_first`, `claim_6_6_second`, `expect_norm_sq_qft_le_dualErrorDist` |

## Formalization Notes

During formalization of `arXiv:2411.03296`, six minor technical discrepancies in the preprint were identified, witnessed with compiling counterexamples under standard Lean axioms, and cleanly repaired so that all downstream results — including the main exponential separation (`thm_main`) — hold verbatim:

1. **Reed–Solomon initial evaluation point (`main.tex:384`, `arXiv:2411.03296`)**: The definition of `RS_{𝔽_q, γ, k}` writes `(f(0), f(γ), …, f(γ^{N-1}))` rather than `(f(γ^0), f(γ), …, f(γ^{N-1})) = (f(1), f(γ), …, f(γ^{N-1}))`. Because `0 ≠ 1 = γ^0` in any field (`Papers.arxiv_2411_03296.rs_zero_eval_ne_pow_zero`), evaluating at `0` breaks the `γ`-shift invariance required for folded Reed–Solomon list-recovery. Using the standard evaluation points `(γ^0, γ^1, …, γ^{N-1})` repairs both folded list-recoverability (`frs_list_recoverable`) and dual GRS decoding (`code_dual_unique_decodable`).
2. **Folded alphabet size scaling (`main.tex:495`, `arXiv:2411.03296`)**: Definition `def: code parameters` states `|Σ| = 2^{Θ(n)}`, whereas for `q = 2^{2t}`, `n = 2^t - 1`, and `m = 2^t + 1` the exact alphabet size is `|Σ| = q^m = 2^{2tm} = 2^{Θ(n log n)}` (`Papers.arxiv_2411_03296.CodeParams.card_alphabet`). Since `λ = ⌈log₂ N⌉ ≤ 4 n t ≤ n^{1.1}` for sufficiently large `t`, all polynomial-vs-exponential bounds in `thm_main` hold cleanly (`poly(λ)` qubits versus `2^{λ^{0.7}}` classical bits).
3. **Subcube cleanup abort-leaf merging (`main.tex:698-700, 779, 873`, `arXiv:2411.03296`)**: The proof sketches for `lem:wlog` and `lem:wlog-like` describe merging all truncated abort (`⊥`) leaves into a single leaf, which does not preserve the subcube or subcube-like property (`Papers.arxiv_2411_03296.merged_bot_leaf_not_subcube`). Keeping distinct `abort` leaves in `SubcubeLikeTree.truncateCodim` and `SubcubeLikeTree.truncateCost` preserves all rectangle invariants, Kraft bounds, and downstream lower bounds (`subcubeLike_cleanup`, `protocol_preprocessing`).
4. **`1 / (1 - γ)` factor in density-restoring partition (`main.tex:827`, `arXiv:2411.03296`)**: Lemma `lem:density-restoring-partition` states an expected codimension upper bound `N - H_∞(X) + O(1)` without the `(1 - γ)⁻¹` factor. On the `m`-fold parity subspace `X ⊆ ({0, 1}²)^m` (`N = 2m`, `H_∞(X) = m`), every nonempty `0.6`-dense fixed subset must fix all `2m` coordinates (`Papers.arxiv_2411_03296.density_restoring_codim_requires_inv_one_sub_gamma`). The sharp bound `(N - H_∞(X) + 1 / ln 2) / (1 - γ)` (`density_restoring_partition_expected_codim`) suffices for `protocol_preprocessing` and `thm_binc_lb`.
5. **Bias-dependent density parameter in Section 5.4 (`main.tex:885-886`, `arXiv:2411.03296`)**: Section 5.4 retains fixed density `γ = 0.8` when generalizing to `p = 2^{-k}`. For `k = 6`, the complement `S = {0, 1}^6 \ {1^6}` is `0.8`-dense yet satisfies `AND_6(x) = 0` identically on `S` (`Papers.arxiv_2411_03296.dense_point_eight_counterexample_k6`). Setting `γ_k = 1 - 1 / (2 k 2^k)` (`gammaK`) restores the exact exponential success decay (`subcubeLike_andK_binc_success_le`) and yields `thm_binc_lb` for every `p ∈ (0, 1]`.
6. **6-bit masking order in `T-BiNC` (`main.tex:917, 951, 991-993, 1038`) and strict inequality in Appendix Claim 6.4 (`main.tex:1210`, `arXiv:2411.03296`)**:
   - Writing `AND_6(H) ⊕ AND_6(h_k)` instead of `AND_6(H ⊕ h_k)` in `defn:tbinc` and Algorithm 3 gives `Pr[false] = 1 / 64` rather than `63 / 64` when `H = 1^6` (`Papers.arxiv_2411_03296.and6_xor_and6_not_one_sixtyfourth`). Applying bitwise XOR before `AND_6` (`and6Oracle (xorOracle H h_k)`) preserves the exact `1 / 64`-biased distribution needed for both worst-case quantum easiness (`lem_quantum_easiness_tbinc`) and the classical lower bound (`lem_classical_lb_tbinc`).
   - At `main.tex:1210`, for `p > 0` and `e ≠ 0`, `𝔼[|Ŵ_i(e)|²]` is strictly smaller than `D_1(e)` by `p^{|Σ|} / (|Σ| - 1)` because the all-ones oracle `H_i ≡ 1` has zero normalized amplitude (`Papers.arxiv_2411_03296.expect_norm_sq_qftSingle_lt_dualSingleErrorDist`). Pointwise dominance `𝔼[|Ŵ(e)|²] ≤ D_n(e)` (`expect_norm_sq_qft_le_dualErrorDist`) holds with equality up to this exponentially small deficit and proves Claim 6.4 (`claim_6_4_expected_bounds`) directly.
