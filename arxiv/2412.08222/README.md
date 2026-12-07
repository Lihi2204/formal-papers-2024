# Structured IB: Improving Information Bottleneck with Structured Feature Learning (`arXiv:2412.08222v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hanzhe Yang, Youlong Wu, Dingzhu Wen, Yong Zhou, and Yuanming Shi, *"Structured IB: Improving Information Bottleneck with Structured Feature Learning"* (`arXiv:2412.08222v2`, AAAI 2025, Vol. 39, No. 20, pp. 21955–21963, DOI: `10.1609/aaai.v39i20.35499`).

All declarations live inside `namespace Papers.arxiv_2412_08222` and are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [Papers/arxiv-2412.08222.lean](Papers/arxiv_2412_08222/) — Root umbrella importing and re-exporting all formalization modules.
- [Papers/arxiv-2412.08222/Defs.lean](Papers/arxiv_2412_08222/Defs.lean) — Information Bottleneck (IB) and Square IB Lagrangians (`ibLagrangian`, `sqIBLagrangian`), SIB weighted feature aggregation (`sibAggregate`, `sibEncoderFeature`), sequential partial feature sums (`sibPartialFeature`), active-subset encoder dropout (`sibDropoutFeature`), decoder prediction (`sibPrediction`), linear decoder (`linearDecoder`), and deterministic one-hot argmax readout (`oneHotArgmax`).
- [Papers/arxiv-2412.08222/Architecture.lean](Papers/arxiv_2412_08222/Architecture.lean) — Algebraic aggregation and dropout identities, Borel measurability, Data Processing Inequalities (`mutualInfoRV_sibEncoderFeature_le_input`, `mutualInfoRV_sibPrediction_le`), IB Lagrangian lower bound (`ibLagrangian_ge_neg_mutualInfoRV`), Stage-2 independence characterization (`auxIndependenceObjective_eq_zero_iff`), and adversarial density-ratio discriminator optimality and minimax equilibrium bound (`bceDiscriminatorPointwise_le_optimal`, `bceDiscriminatorFiniteSum_optimal_ge_neg_two_log_two`).
- [Papers/arxiv-2412.08222/GaussianEntropy.lean](Papers/arxiv_2412_08222/GaussianEntropy.lean) — Joint block covariance matrix (`jointSumCovMatrix`), positive definiteness, determinant factorization $\det(\Sigma'') = \det(\Sigma_1)\det(\Sigma_2)$, Schur complement identity, Gaussian sum and joint laws (`hasLaw_add_of_indepFun_multivariateGaussian`, `hasLaw_jointSum_of_indepFun_multivariateGaussian`), closed-form multivariate Gaussian differential entropy (`relDiffEntropy_multivariateGaussian`), and the differential entropy gain criterion $h(Z + Z', Z) \ge h(Z) \iff \det(\Sigma') \ge (2\pi e)^{-D}$ (`gaussianJointDiffEntropy_ge_iff`).
- [Papers/arxiv-2412.08222/MainTheorem.lean](Papers/arxiv_2412_08222/MainTheorem.lean) — Discrete-target Shannon upper bound (`mutualInfoRV_le_ofReal_shannonEntropyRVReal`), Theorem 1 (`theorem1_ennreal`, `theorem1`, `theorem1_with_gaussian_entropy`), sequential SIB augmentation corollary (`sibPartialFeature_mutualInfoRV_succ_le`, `sibAggregate_mutualInfoRV_ge`), Algorithm 1 three-stage batch objectives, 2D non-vacuity witness (`exists_sib_nonvacuous_witness`), and 1D formal counterexample to Appendix A's intermediate step (`exists_appendixA_counterexample`).
- `## Formalization Notes` — Mathematical discrepancies identified in Appendix A (`eqs. (15)–(16)` and preceding text), formal counterexample, and repaired proof.

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2412.08222v2`) | Paper Statement / Object | Lean Declaration (`Papers.arxiv_2412_08222`) |
|:--- |:--- |:--- |
| Section 1, `eq. (2)` | IB Lagrangian $-I(Z, Y) + \beta I(X, Z)$ | `ibLagrangian`, `ibLagrangian_ge_neg_mutualInfoRV` |
| Section 2 | Square IB Lagrangian $-I(Z, Y) + \beta I(X, Z)^2$ | `sqIBLagrangian`, `sqIBLagrangian_zero_right` |
| Section 3.1, `eq. (6)` | SIB weighted sum $\hat{Z} = w_0 Z + \sum_{i=1}^K w_i Z_i$ and $\hat{Y} = D(\hat{Z})$ | `sibAggregate`, `sibEncoderFeature`, `sibPrediction`, `sibAggregate_zero_weights` |
| Section 3.2, `eqs. (7)–(11)` | Three-stage objectives, DPI bounds, Stage-2 independence, and density-ratio discriminator | `mutualInfoRV_sibEncoderFeature_le_input`, `mutualInfoRV_sibPrediction_le`, `auxIndependenceObjective_eq_zero_iff`, `bceDiscriminatorPointwise_le_optimal`, `bceDiscriminatorFiniteSum_optimal_ge_neg_two_log_two` |
| Section 3.3, Theorem 1 (`eqs. (12)–(14)`) | $I(Z' + Z, Y) \ge I(Z, Y)$ when $I(h(Y'), Y) = H(Y)$ and $\det(\Sigma') \ge (2\pi e)^{-D}$ | `theorem1_ennreal`, `theorem1`, `theorem1_with_gaussian_entropy` |
| Section 3.3 | Sequential augmentation along $w_0 Z + \sum_{j=1}^m w_j Z_j$ | `sibPartialFeature`, `sibPartialFeature_mutualInfoRV_succ_le`, `sibAggregate_mutualInfoRV_ge` |
| Section 4.5 | Encoder dropout active subsets | `sibDropoutFeature`, `sibDropoutFeature_univ`, `sibDropoutFeature_empty` |
| Algorithm 1 | Three-stage mini-batch training objectives | `sibStage1BatchObjective`, `sibStage2EncoderBatchObjective`, `sibStage2DiscriminatorBatchObjective`, `sibStage3WeightBatchObjective`, `sibStage3WeightPopulation_at_unit_main` |
| Appendix A, `eqs. (15)–(28)` | Multivariate Gaussian differential entropy calculus (`eqs. (17)–(28)`) and formalization note on `eqs. (15)–(16)` and preceding text | `jointSumCovMatrix`, `det_jointSumCovMatrix`, `schurComplement_jointSumCovMatrix`, `relDiffEntropy_multivariateGaussian`, `gaussianJointDiffEntropy_sub_eq`, `gaussianJointDiffEntropy_ge_iff`, `exists_appendixA_counterexample` |

## Scope & Verification Notes

- All mathematical definitions, lemmas, and theorems in Sections 1–3, Section 4.5, Algorithm 1, and Appendix A are formalized and machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Experimental benchmark evaluations and empirical plots on MNIST and CIFAR-10 in Section 4 and Appendices B–C report numerical training runs rather than mathematical theorems and are outside the theorem scope.
- Theorem 1's conclusion $I(Z' + Z, Y) \ge I(Z, Y)$ is valid and unconditionally proved in `theorem1` and `theorem1_with_gaussian_entropy`; two invalid intermediate steps in Appendix A (`eqs. (15)–(16)` and preceding text) are documented with a formal counterexample and repair in `## Formalization Notes`.

## Formalization Notes

Mathematical discrepancies identified in the compiled LaTeX source (`Formatting-Instructions-LaTeX-2025.tex`, `arXiv:2412.08222v2`) during formalization:

### 1. Bijection and Mutual Information Identity in Appendix A (preceding `eq. (15)`)

- **Compiled Location**: Appendix A (paragraph preceding `eq. (15)`).
- **Compiled Claim**: From $I(h(Y'), Y) = H(Y)$, the proof deduces $I(Y', Y) = H(Y)$ and concludes that *"Thus, $Y$ can be regarded as a bijective and deterministic function of $Y'$. Assume this function is denoted as $f()$. With the Markov chain $Z \to (Z+Z') \leftrightarrow Y' \leftrightarrow Y \xrightarrow{a} Y'$, where the arrow $a$ is because we can further add a node $Y'$ into this chain by $Y' = f^{-1}(Y)$. Thus $I(Z, Y) = I(Z, Y')$."*
- **Mathematical Issue**: Under Theorem 1's hypotheses, $Y' = W(Z + Z') \in \mathbb{R}^D$ has a non-degenerate continuous Gaussian distribution $\mathcal{N}(W(\mu + \mu'), W(\Sigma + \Sigma')W^\top)$ because $W \in \mathbb{R}^{D \times D}$ has full rank and $\Sigma, \Sigma' \succ 0$, whereas $Y$ is a discrete target label taking at most $D$ values with finite Shannon entropy $H(Y) \le \log D$. The condition $I(h(Y'), Y) = H(Y)$ implies only that $Y$ is a deterministic function of the discrete quantized readout $h(Y')$, **not** that $Y$ is in bijection with the continuous vector $Y' \in \mathbb{R}^D$ or that $I(Z, Y) = I(Z, Y')$.
- **Formal Counterexample (`Papers.arxiv_2412_08222.exists_appendixA_counterexample`)**: Take $D = 1$, $\mu = \mu' = 0$, $\Sigma = \Sigma' = I_1$, independent $Z, Z' \sim \mathcal{N}(0, I_1)$, $W = I_1$ (invertible), and $Y = h(W(Z + Z')) \in \mathrm{Fin}\,1$. All hypotheses of Theorem 1 hold ($\det(\Sigma') = 1 \ge (2\pi e)^{-1}$ and $I(h(Y'), Y) = H(Y) = 0$). Because $Y$ takes values in the singleton $\mathrm{Fin}\,1$, $Z$ and $Y$ are independent and $I(Z, Y) = 0$. In contrast, $Y' = Z + Z'$ has $\mathrm{Cov}(Z, Y') = \mathrm{Var}(Z) = 1 \ne 0$, so $Z$ and $Y'$ are dependent and $I(Z, Y') \ne 0$. Hence $I(Z, Y) \ne I(Z, Y')$.

### 2. Conflation of Discrete Mutual Information with Differential Entropy (`eqs. (15)–(16)`)

- **Compiled Location**: Appendix A (`eqs. (15)–(16)`).
- **Compiled Claim**: For the invertible linear map $Y' = W(Z + Z')$ on $\mathbb{R}^D$, the proof writes
  $$I(Z' + Z, Y') - I(Z, Y') = H(Z' + Z) - I(Z, Z + Z') = H(Z' + Z) - H(Z),$$
  citing $I(X, Y) = H(X) + H(Y) - H(X, Y)$.
- **Mathematical Issue**: For a continuous non-degenerate Gaussian vector $Z + Z' \in \mathbb{R}^D$ and bijective $Y' = W(Z + Z')$, the mutual information $I(Z' + Z, Y') = +\infty$, whereas the differential entropy $h(Z' + Z) \in \mathbb{R}$ is finite. Moreover, for independent non-degenerate Gaussians $Z, Z'$, $I(Z, Z + Z') = h(Z + Z') - h(Z + Z' \mid Z) = h(Z + Z') - h(Z')$, which does not equal $h(Z)$ in general.

### 3. Valid Proof Repair (`Papers.arxiv_2412_08222.theorem1`)

- **Statement Validity**: The conclusion of Theorem 1 (`eq. (12)`), $I(Z' + Z, Y) \ge I(Z, Y)$, is **true** under the stated hypotheses.
- **Amended Proof**: Because $h \circ d : \mathbb{R}^D \to \mathrm{Fin}\,D$ is Borel measurable (`measurable_oneHotArgmax.comp (measurable_linearDecoder W)`), the Data Processing Inequality (`mutualInfoRV_comp_le`) yields
  $$H(Y) = I(h(d(Z + Z')), Y) \le I(Z' + Z, Y).$$
  For any discrete target $Y$ taking values in $\mathrm{Fin}\,D$, mutual information is bounded above by Shannon entropy (`mutualInfoRV_le_ofReal_shannonEntropyRVReal`):
  $$I(Z, Y) \le H(Y).$$
  Combining the two inequalities gives $I(Z, Y) \le H(Y) \le I(Z' + Z, Y)$, formalized in `Papers.arxiv_2412_08222.theorem1_ennreal`, `Papers.arxiv_2412_08222.theorem1`, and `Papers.arxiv_2412_08222.theorem1_with_gaussian_entropy`.
- **Preserved Differential Entropy Analysis**: Appendix A's multivariate Gaussian differential entropy derivation (`eqs. (17)–(28)`) validly proves $h(Z + Z', Z) - h(Z) = \frac{D}{2}\log(2\pi e) + \frac{1}{2}\log\det(\Sigma') \ge 0 \iff \det(\Sigma') \ge (2\pi e)^{-D}$, formalized in `Papers.arxiv_2412_08222.gaussianJointDiffEntropy_sub_eq` and `Papers.arxiv_2412_08222.gaussianJointDiffEntropy_ge_iff`.

## Source & Attribution

- **Title**: *"Structured IB: Improving Information Bottleneck with Structured Feature Learning"*
- **Authors**: Hanzhe Yang, Youlong Wu, Dingzhu Wen, Yong Zhou, Yuanming Shi
- **Source & Identifiers**: `arXiv:2412.08222v2` (<https://arxiv.org/abs/2412.08222>), published in *Proceedings of the AAAI Conference on Artificial Intelligence*, Vol. 39, No. 20 (2025), pp. 21955–21963, DOI: <https://doi.org/10.1609/aaai.v39i20.35499>
- **Copyright**: Copyright © 2025 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided "as-is" without warranties of any kind (see `CC BY 4.0` Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation translated from the source paper's mathematical definitions, theorems, and proofs, including a repaired proof of Theorem 1 documented in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by the original authors or AAAI is implied.
