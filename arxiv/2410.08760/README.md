# Unlocking FedNL: Self-Contained Compute-Optimized Implementation (`arXiv:2410.08760v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unlocking FedNL: Self-Contained Compute-Optimized Implementation*
- **Author(s)**: Konstantin Burlachenko, Peter Richtárik
- **Copyright**: Copyright © 2024 Konstantin Burlachenko, Peter Richtárik
- **Source**: https://arxiv.org/abs/2410.08760 (`arXiv:2410.08760v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

This directory formalizes the mathematical setup, assumptions, algorithm specifications, logistic regression oracle identities, and compressor theory of Konstantin Burlachenko and Peter Richtárik, *"Unlocking FedNL: Self-Contained Compute-Optimized Implementation"* (`arXiv:2410.08760v2`), strictly inside `namespace Papers.arxiv_2410_08760`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Specifically, the formalization covers all mathematical components of the paper:
- **Sections 1–2 & Appendix A**: finite-sum optimization objective (Eq. (1), `finiteSumObj`), Assumptions 1.1–1.2 (Assumption 1.1 via `StrongConvexOn`, Assumption 1.2 via `Matrix.l2OpNorm`, Frobenius `Matrix.Norms.Frobenius`, and `Matrix.entryMaxNorm`), spectral clamping `[H]_μ`, Option 2(b) regularization, and algorithms `FedNL` (Algorithm 1), `FedNL-LS` (Algorithm 2), and `FedNL-PP` (Algorithm 3), including step-existence theorems, Armijo line-search termination, inductive server aggregate invariants, and uniform `H^k + l^k I ≻ 0` invertibility.
- **Section 3, Section 5.7, & Section 5.12**: $L_2$-regularized binary logistic regression objective (built on `logisticLoss`), gradient and Hessian formulas (Eqs. (2)–(5)), `Real.sigmoid` identities (Section 5.7), label absorption into the design matrix (Section 5.12), Hessian Frobenius Lipschitz bounds (`1 / (6√3)`), gradient Lipschitz smoothness, verification of Assumptions 1.1–1.2 with tight client-max `LF`, and a concrete non-degenerate ($n = 2$, $d = 2$) federated joint-satisfiability witness.
- **Section 8 & Appendix C**: `RandK` marginal inclusion probability, symmetric Frobenius basis orthogonality, independence-free marginal-only unbiasedness and exact variance `δ⁻¹ - 1` on symmetric matrices and Euclidean vectors (Observations 1–2), and the cache-aware cyclic `RandSeqK` compressor with contractive scaling and sharpness bounds.
- **Section 8 & Appendix D**: Top-$K$ nonzero scalar homogeneity, exact characterization of the minimum contraction locus `|x_i| = |x_j|`, the adaptive `TopLEK` compressor (Eq. (6) and Algorithm 4, over `unitIntervalProb`) with measurability and exact expected contraction `(1 - k / d) ‖u‖²`, the Frobenius-norm matrix class $\mathcal{C}(\delta)$ with `matrixEntryTopLEK` (via `NeuralNetwork.matrixFrobeniusEquiv`), and positive/sharpness witnesses.

Sections 4–7, 9, and Appendices B, E–O of the preprint concern C++ systems engineering, CPU/GPU microarchitecture, network protocols, software packaging, and empirical timing/plot comparisons containing no mathematical theorems to formalize beyond the logistic regression parameters in Appendix B. Three local statement discrepancies in the compiled source text (and their verifying counterexamples and repaired definitions) are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2410_08760.*`) |
| :--- | :--- | :--- |
| [`FedNLSetup.lean`](Papers/arxiv_2410_08760/FedNLSetup.lean) | §§1–2 (Eq. (1), Assumptions 1.1–1.2, Algorithm 1), App. A (Algorithms 2–3) | `finiteSumObj`, `hasGradientAt_finiteSumObj`, `strongConvexOn_iff_hessian_sub_posSemidef`, `HasHessianLipschitzConstants`, `symmEigenClamp`, `posDef_hessShift_add_frobErr`, `FedNLIterate`, `FedNLStep`, `fedNLStep_exists`, `fedNLStep_preserves_HServer`, `fedNLLSDir`, `FedNLLSStep`, `armijo_backtrack_terminates`, `fedNLLSStep_exists`, `alg_FedNL_LS_unnegated_dir_fails`, `FedNLPPIterate`, `FedNLPPTransition`, `fedNLPPTransition_sound`, `fedNLPPSeq_init_hasServerInvariants`, `fedNLPPSeq_posDef_hessShift` |
| [`LogisticRegression.lean`](Papers/arxiv_2410_08760/LogisticRegression.lean) | §3 (Eqs. (2)–(5)), §5.7, §5.12, App. B | `sigmoid_eq_exp_div`, `sigmoid_mul_sigmoid_neg`, `hasDerivAt_log_one_add_exp_neg`, `hasDerivAt_log_one_add_exp_neg_deriv`, `sigmoid_mul_neg_lipschitz_sharp`, `logisticLoss`, `logRegObj`, `logRegDesignMatrix`, `logRegGrad`, `logRegHessWeights`, `logRegHessian`, `hasGradientAt_logRegObj`, `euclidHessian_logRegObj`, `logReg_col1_typo_discrepancy`, `strongConvexOn_logRegObj`, `hessianLipschitz_logRegObj_sharp`, `strongConvexOn_finiteSumObj_logReg`, `hasHessianLipschitzConstants_logReg`, `fedNLPPSeq_logReg_posDef`, `exists_nontrivial_fedNL_logReg_witness` |
| [`RandSeqK.lean`](Papers/arxiv_2410_08760/RandSeqK.lean) | §8, App. C (Observations 1–2) | `randK_mem_prob_upperTriangle`, `SymMat`, `symMat_norm_sq_eq_diag_add_offDiag`, `symmMaskApply`, `isUnbiasedCompressor_symmMaskApply`, `vectorMaskApply`, `isUnbiasedCompressor_vectorMaskApply`, `randSeqKWindow`, `randSeqKMeasure`, `randSeqK_marginal_prob`, `randSeqKApply`, `isUnbiasedCompressor_randSeqKApply`, `randSeqKSymm`, `isUnbiasedCompressor_randSeqKSymm`, `exists_nontrivial_randSeqK_witness`, `not_isUnbiasedCompressor_randSeqKSymm_of_lt` |
| [`TopLEK.lean`](Papers/arxiv_2410_08760/TopLEK.lean) | §8, App. D (Eq. (6), Algorithm 4) | `unitIntervalProb`, `topKApply_smul`, `topK_contraction_scale_equiv`, `topK_alpha_eq_div_iff_abs_eq`, `sign_flipped_topK_sharpness`, `topKAlpha`, `topLEKUpperK`, `topLEKLowerK`, `topLEKProb`, `topLEKApply`, `integral_norm_topLEKApply_sub_sq_eq`, `isContractiveCompressor_topLEKApply`, `IsMatrixContractiveCompressor`, `matrixEntryTopLEK`, `isMatrixContractiveCompressor_matrixEntryTopLEK`, `exists_strictly_fewer_coords_topLEK_witness`, `not_isContractiveCompressor_topLEK_of_gt` |
| [`../arxiv_2410_08760.lean`](Papers/arxiv_2410_08760/) | Root umbrella module | Re-exports all four modules above |

## Formalization Notes

All notes below concern the compiled LaTeX source in `fednl-in-practice.tex` (`arXiv:2410.08760v2`). Every item is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2410_08760`.

1. **Missing sign in the `FedNL-LS` search direction (Algorithm 2, Appendix A, `arXiv:2410.08760v2`)**
   - **Source text**: Line 11 of Algorithm 2 (`FedNL-LS`) defines the line-search direction as $d^k = [\mathbf{H}^k]_\mu^{-1}\nabla f(x^k)$ without a leading minus sign, which makes $d^k$ an ascent direction rather than a descent direction whenever $\nabla f(x^k) \neq 0$.
   - **Verified counterexample**: `Papers.arxiv_2410_08760.alg_FedNL_LS_unnegated_dir_fails` (`FedNLSetup.lean`) constructs the strongly convex quadratic `f(y) = (1/2)‖y‖²` on `EuclideanSpace ℝ (Fin 1)` at `x = 1` with `H = 1` and `μ = 1`, and proves that Armijo backtracking along `d = +[H]_1⁻¹ ∇f(x)` fails for every `s : ℕ` whenever `c ∈ (0, 1/2]` and `γ ∈ (0, 1)`.
   - **Repair**: `Papers.arxiv_2410_08760.fedNLLSDir` and `Papers.arxiv_2410_08760.FedNLLSStep` use the negated Newton direction $-[\mathbf{H}^k]_\mu^{-1}\nabla f(x^k)$, for which `Papers.arxiv_2410_08760.armijo_backtrack_terminates` proves finite termination of Armijo backtracking.

2. **Top-$K$ worst-case contraction locus and Algorithm 4 boundary guards (Appendix D and Algorithm 4, `arXiv:2410.08760v2`)**
   - **Source text**: Appendix D states that the minimum Top-$K$ contraction factor $\alpha_{\mathrm{opt}} = k/d$ is attained only on the diagonal $\forall i, j,\; x_i = x_j$.
   - **Verified counterexample & sharp characterization**: `Papers.arxiv_2410_08760.sign_flipped_topK_sharpness` (`TopLEK.lean`) exhibits `u = (1, -1, 1, -1) ∈ ℝ⁴` with `k = 2`, which attains `‖TopK₂(u)‖² / ‖u‖² = 2/4` while failing `∀ i j, u i = u j`. `Papers.arxiv_2410_08760.topK_alpha_eq_div_iff_abs_eq` proves that for `1 ≤ k < d` and `u ≠ 0`, the ratio equals `k / d` if and only if `∀ j₁ j₂, |u j₁| = |u j₂|`.
   - **Algorithm 4 guards**: At `x = 0`, the normalized ratio `‖TopK(x) - x‖² / ‖x‖²` is `0/0`, and choosing adjacent indices `(i, j = i - 1)` without requiring strict threshold crossing could yield `α_j - α_i = 0` on tied coordinates. `Papers.arxiv_2410_08760.topLEKUpperK` selects the minimal index `m₂ ≥ 1` with `k / d ≤ α_{m₂}(u)` (`topKAlpha_topLEKUpperK_sub_topKAlpha_topLEKLowerK_pos` proves `α_{m₂}(u) - α_{m₂ - 1}(u) > 0` for `u ≠ 0`), and `topLEKApply` guards `u = 0` explicitly (`topLEKApply_zero_vec`).

3. **Typographical and indexing slips in the logistic regression oracle displays (Section 3, Eqs. (3)–(5), `arXiv:2410.08760v2`)**
   - **Source text**: Eq. (5) displays the second column of the client design matrix $A_i$ as $b_{i,2} \cdot a_{i,1}$ instead of $b_{i,2} \cdot a_{i,2}$; Eqs. (3) and (4) write unindexed $A$ and $A^{\top}$ in place of client-indexed $A_i$ and $A_i^{\top}$; and Eq. (5) writes $h_k$ on the left-hand side while the right-hand side is indexed by $j$ ($b_{ij} a_{ij}$).
   - **Verified counterexample**: `Papers.arxiv_2410_08760.logReg_col1_typo_discrepancy` (`LogisticRegression.lean`) proves on `m = 2`, `d = 2` with `a = ![e₀, e₁]`, `b = ![1, 1]`, `lam = 1`, `x = 0` that using `b 1 • a 0` for column `1` disagrees with both `gradient (logRegObj a b lam) x` and `euclidHessian (logRegObj a b lam) x`.
   - **Repair**: `Papers.arxiv_2410_08760.logRegDesignMatrix` sets column `j` to `b_j • a_j` and `Papers.arxiv_2410_08760.logRegHessWeights` indexes `h_j` consistently by `j`, proved exact by `hasGradientAt_logRegObj` and `euclidHessian_logRegObj`.

*(Minor notational note: Appendix C writes `k / n` where the upper-triangular dimension was previously renamed from `n` to `w = d(d+1)/2`; `RandSeqK.lean` uses `Fintype.card (TauCeti.upperTriangle d)` consistently.)*
