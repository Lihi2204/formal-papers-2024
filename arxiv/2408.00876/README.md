# On the Relationship Between Monotone and Squared Probabilistic Circuits

Lean 4 (`v4.36.0`) formalization of Benjie Wang and Guy Van den Broeck, *"On the Relationship Between Monotone and Squared Probabilistic Circuits"* (`arXiv:2408.00876`).

## Source & Attribution

- **Title**: *On the Relationship Between Monotone and Squared Probabilistic Circuits*
- **Author(s)**: Benjie Wang, Guy Van den Broeck
- **Copyright**: Copyright © 2024 Benjie Wang, Guy Van den Broeck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00876 (`arXiv:2408.00876`); arXiv:2408.00876
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2408_00876` and are exported via [Papers/arxiv_2408_00876.lean](Papers/arxiv_2408_00876/).

| Paper Reference (`main.tex`) | Mathematical Statement | Lean Declaration | Module |
| :--- | :--- | :--- | :--- |
| Definition 1 (`main.tex:146-156`) | Probabilistic circuit (PC), scope, evaluation, size, partition function | `NodeKind`, `ProbabilisticCircuit`, `ProbabilisticCircuit.scopeNode`, `ProbabilisticCircuit.eval`, `ProbabilisticCircuit.size`, `ProbabilisticCircuit.partitionFunc`, `ProbabilisticCircuit.evalPartitionNode_eq_sum` | `Defs.lean` |
| Definition 2 (`main.tex:161-163`) | Smoothness and decomposability | `ProbabilisticCircuit.IsSmooth`, `ProbabilisticCircuit.IsDecomposable` | `Defs.lean` |
| Definition 3 (`main.tex:167-169`) | Structured decomposability | `ProbabilisticCircuit.IsStructuredDecomposable` | `Defs.lean` |
| Definition 4 (`main.tex:176-178`) | Monotonicity (`f_n ≥ 0`, `θ ≥ 0`) | `ProbabilisticCircuit.IsMonotone`, `ProbabilisticCircuit.eval_nonneg_of_isMonotone` | `Defs.lean` |
| Section 3 (`main.tex:180, 201-203`) | Monotone (`p_1`), squared real (`p_2`), and squared complex (`p_2`) distributions | `monotoneProb`, `squaredRealProb`, `squaredComplexProb`, `monotoneProb_nonneg_and_sum`, `squaredComplexProb_spec` | `ComplexProduct.lean` |
| Theorem 1 (`thm:sq_succinct`, `main.tex:185-187`) | Squared PCs can be exponentially more succinct than monotone PCs | `squared_exponentially_more_succinct_than_monotone` | `SquaredSuccinctness.lean` |
| Theorem 2 (`thm:monotone_succinct`, `main.tex:191-193`) | Monotone PCs can be exponentially more succinct than squared PCs | `monotone_exponentially_more_succinct_than_squared` | `MonotoneSuccinctness.lean` |
| Proposition 1 (`prop:conjugation`, `main.tex:206-208`) | Complex conjugate PC `C̄` (linear size) and squared complex PC `C²` (quadratic size) | `conjCircuit`, `squareComplexCircuit`, `prop_conjugation` | `ComplexProduct.lean` |
| Definition 5 (`main.tex:322-328`) | Augmented PC `C_aug` with latent variables `(U_S, W_S)` | `SumScope`, `AugVar`, `AugDom`, `augAssign`, `augmentedCircuit`, `augmentedCircuit_isDecomposable`, `augmentedCircuit_isSmooth`, `augmentedCircuit_isStructuredDecomposable` | `AugmentedPC.lean` |
| Section 4 (`main.tex:331-334`) | InceptionPC unnormalized value and probability distribution `p_Inception` | `inceptionUnnorm`, `inceptionProb`, `inceptionProb_nonneg_and_sum` | `AugmentedPC.lean` |
| Theorem 3 (`thm:tract_model`, `main.tex:338-344`) | Quadratic-size smooth structured-decomposable circuit `C_Inception` computing `∑_u \|∑_w f_{C_aug}(x,u,w)\|^2` | `inceptionCircuit`, `inceptionCircuit_eval`, `inceptionCircuit_scope`, `inceptionCircuit_isStructuredDecomposable`, `inceptionCircuit_size_le`, `thm_tract_model` | `InceptionPC.lean` |
| Section 4 Special Cases (`main.tex:346`) | `K_W = 1` recovers linear-size monotone PC (`sqNormMonotoneCircuit`); `K_U = 1` recovers squared complex PC (`‖C.eval x‖^2`) | `sqNormMonotoneCircuit`, `sqNormMonotoneCircuit_size`, `sqNormMonotoneCircuit_isMonotone`, `sqNormMonotoneCircuit_isStructuredDecomposable`, `inception_monotone_recovery`, `inception_squared_recovery` | `InceptionPC.lean` |
| Appendix A Definition (`main.tex:497-502`) | Binary value matrix `M_{F(X,Y)}` over variable partition `(X, Y)` | `binaryNat`, `natToBinary`, `valueMatrix`, `binaryValueMatrix` | `Defs.lean` |
| Appendix A Lemma 1 (`main.tex:489-495`) | Balanced variable partition and `N < \|C\|` sum-of-products factorization (preserving non-negativity for monotone PCs) | `exists_balanced_factorization`, `exists_balanced_nonneg_factorization` | `Factorization.lean` |
| Appendix A Lemma 2 (`main.tex:503-505`) | Rank and non-negative rank upper bounds from sum-of-products factorizations | `rank_valueMatrix_le_of_factorization`, `rank_binaryValueMatrix_le_of_factorization`, `nonnegRank_valueMatrix_le_of_nonneg_factorization` | `Factorization.lean` |
| Appendix A Lemma 3 (`lem:rowcol`, `main.tex:521-547`) | Prime-pair submatrix of size `≥ 2^{(1/4 - ε) d}` for `p_d(v) = n(v) + 1` | `binarySuccFunc`, `subsetBinaryNat`, `exists_prime_pair_submatrix` | `PrimeRank.lean` |
| Appendix A Lemma 4 (`main.tex:551-566`) | Full rank of the square-root prime-pair submatrix | `sqrtPrimeField`, `sqrt_notMem_sqrtPrimeField`, `rank_prime_sqrt_submatrix_eq` | `PrimeRank.lean` |
| Appendix B (`apx:logsumexp_complex`, `main.tex:575-580`) | Numerically stabilized complex log-sum-exp modulus and principal argument | `complexLogSumExpMod`, `complexLogSumExpArg`, `complexLogSumExpArg_mem_Ioc`, `complexLogSumExp_spec` | `ComplexProduct.lean` |
| Non-vacuity witnesses | Concrete 9-node complex PC on `Fin 2 → Bool` (`eval (true, true) = 19 - 4i`) and `1 + 2i` log-sum-exp witness | `witnessComplexPC`, `witnessComplexPC_eval_true`, `witness_prop_conjugation`, `witness_augmented_and_thm_tract_model`, `witness_inception_monotone_recovery`, `witness_inception_squared_recovery`, `witness_complexLogSumExp` | `Witnesses.lean` |

## Upstream Declarations Reused

- **Mathlib**: `Chebyshev.pi_ge_of_four_le` (`Mathlib.NumberTheory.Chebyshev`), `Matrix.rank_submatrix`, `Matrix.rank_submatrix_le`, `Matrix.rank_of_det_ne_zero`, `Matrix.rank_transpose` (`Mathlib.LinearAlgebra.Matrix.Rank`), `Complex.norm_mul_exp_arg_mul_I`, `Complex.arg_le_pi`, `Complex.neg_pi_lt_arg`, `IntermediateField.adjoin`.
- **TauCeti**: `Matrix.rank_le_iff_exists_eq_mul` (`TauCeti.LinearAlgebra.Matrix.Rank`).
- **CslibFrontier**: `Matrix.HasNonnegFactorization`, `Matrix.nonnegRank`, `Matrix.HasNonnegFactorization.nonnegRank_le` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank`).

## Scope and Modeling Notes

- **Circuit conventions (Section 2)**: Following the standard probabilistic-circuit conventions stated in Section 2 and Section 4 of `main.tex`, internal product nodes have fan-in `≥ 2`, internal sum nodes have fan-in `≥ 1` (`HasProperInternalNodes`), input nodes have singleton scopes (`HasUnivariateInputs`), and sum/product layers alternate (`IsAlternating`).
- **Theorem 1 proof**: Rather than relying on an external axiom for Loconte et al. (ICLR 2024), `ExpanderRank.lean` and `SquaredSuccinctness.lean` prove Theorem 1 unconditionally from first principles using the Kaibel–Weltge (2015) non-negative rank lower bound for the squared unique-disjointness kernel `(1 - ∑_i x_i y_i)^2` together with a probabilistic construction of 4-permutation bounded-degree expanding graphs.
- **Smoothness of `C_aug` and special cases**: Theorem 3 (`thm_tract_model`) holds directly for any smooth, structured-decomposable, alternating complex PC with proper internal nodes, univariate inputs, and uniform sum out-degree `K_U * K_W` (with `inceptionCircuit` explicitly accounting for mixed sum/input node pairs). Smoothness and structured decomposability of the intermediate augmented circuit `C_aug` (`augmentedCircuit_isSmooth`, `augmentedCircuit_isStructuredDecomposable`) and exact recovery at `K_W = 1` / `K_U = 1` (`inception_monotone_recovery`, `inception_squared_recovery`) additionally include `HasSumConsistentProdChildren` (no reachable product node has an input child sharing a scope with a reachable sum node), ensuring every branch of `C_aug` mentions the exact same set of latent variables `(U_S, W_S)`.
- **Empirical evaluation**: Section 5 (`main.tex:352-442`) reports empirical MNIST/FashionMNIST training benchmarks, which lie outside the scope of mathematical proof formalization.
