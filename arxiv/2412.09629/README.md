# Online Adaptive Real-Time Beamforming Design for Dynamic Environments in Cell-Free Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Guanghui Chen, Zheng Wang, Hongxin Lin, Pengguang Du, and Yongming Huang, *Online Adaptive Real-Time Beamforming Design for Dynamic Environments in Cell-Free Systems* (`arXiv:2412.09629v1`).

## Formalization Notes

### 1. Misprinted Discrepancy Argument in Section III-E, Proposition 3

- **Source location**: `Manuscript.tex`, Section III-E, Proposition 3 (unnumbered display and following discussion) in `arXiv:2412.09629v1`.
- **Note**: In the display of Proposition 3 (Section III-E), the second term on the right-hand side of the generalization risk upper bound is printed as
  $$d_{\text{G-MMD}}\!\left(\hat{\overline{\mathcal{T}_{\text{in}}}}, \overline{\mathcal{T}_{\text{in}}}\right),$$
  where $\overline{\mathcal{T}_{\text{in}}} = \sum_{t=1}^T \kappa_t \mathcal{S}_{\text{tr}}^t$ is the convex mixture of source channel distributions and $\hat{\overline{\mathcal{T}_{\text{in}}}}$ is its empirical sample of size $D$. Under distribution shift between the source mixture $\overline{\mathcal{T}_{\text{in}}}$ and the target domain $\mathcal{T}_{\text{in}}$, $d_{\text{G-MMD}}(\hat{\overline{\mathcal{T}_{\text{in}}}}, \overline{\mathcal{T}_{\text{in}}})$ converges to $0$ as $D \to \infty$ regardless of how far $\mathcal{T}_{\text{in}}$ lies from $\overline{\mathcal{T}_{\text{in}}}$, whereas the target risk $R_{\mathcal{T}_{\text{in}}}[\mathcal{G}]$ can remain strictly positive while all other right-hand side terms vanish or become arbitrarily small.
  In Appendix A of the same manuscript, the proof of Proposition 3 first bounds $R_{\mathcal{T}_{\text{in}}}[\mathcal{G}]$ using $d_{\text{G-MMD}}(\overline{\mathcal{T}_{\text{in}}}, \mathcal{T}_{\text{in}})$ (via Lemma 1), and Appendix A, Lemma 2 then bounds $d_{\text{G-MMD}}(\overline{\mathcal{T}_{\text{in}}}, \mathcal{T}_{\text{in}})$ in terms of the empirical discrepancy between the empirical source mixture and the empirical target sample,
  $$d_{\text{G-MMD}}\!\left(\hat{\overline{\mathcal{T}_{\text{in}}}}, \hat{\mathcal{T}_{\text{in}}}\right),$$
  so substituting Appendix A, Lemma 2 into that risk transfer bound yields $d_{\text{G-MMD}}(\hat{\overline{\mathcal{T}_{\text{in}}}}, \hat{\mathcal{T}_{\text{in}}})$ rather than $d_{\text{G-MMD}}(\hat{\overline{\mathcal{T}_{\text{in}}}}, \overline{\mathcal{T}_{\text{in}}})$.
- **Formal counterexample**: `Papers.arxiv_2412_09629.literal_prop3_erratum_counterexample` in [GeneralizationBound.lean](Papers/arxiv_2412_09629/GeneralizationBound.lean) constructs a positive-semidefinite Gaussian kernel $k(x, y) = \frac{1}{2}\exp(-\|x - y\|^2)$ (satisfying $k(x, x) = \frac{1}{2}$), two source distributions $\mathcal{S}_{\text{tr}}^0 = \mathcal{S}_{\text{tr}}^1 = \delta_2$ with weights $\kappa_0 = \kappa_1 = \frac{1}{2}$ (so $\overline{\mathcal{T}_{\text{in}}} = \delta_2$), a shifted target distribution $\mathcal{T}_{\text{in}} = \delta_0$, sample size $D = 800$, confidence parameter $\delta = \frac{1}{3}$, and unit-ball RKHS loss $\ell(a, b) = |a - b|$, and proves that the literal Section III-E Proposition 3 inequality holds with probability $0 < 1 - \delta = \frac{2}{3}$.
- **Amended formalization**: `Papers.arxiv_2412_09629.hgnet_generalization_risk_bound` and `Papers.arxiv_2412_09629.hgnet_generalization_risk_bound_half` in [GeneralizationBound.lean](Papers/arxiv_2412_09629/GeneralizationBound.lean) formalize Proposition 3 with the Appendix A term $d_{\text{G-MMD}}(\hat{\overline{\mathcal{T}_{\text{in}}}}, \hat{\mathcal{T}_{\text{in}}})$ (`empiricalMixtureGmmdDist hk π κ (unflattenSource ω) (unflattenTarget ω)`).

## Source & Attribution

- **Title**: *Online Adaptive Real-Time Beamforming Design for Dynamic Environments in Cell-Free Systems*
- **Author(s)**: Guanghui Chen, Zheng Wang, Hongxin Lin, Pengguang Du, Yongming Huang
- **Copyright**: Copyright © 2024 Guanghui Chen, Zheng Wang, Hongxin Lin, Pengguang Du, Yongming Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09629 (`arXiv:2412.09629v1`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, architectural propositions, domain-adaptation discrepancy bounds, finite-sample concentration inequalities, and generalization risk bounds in `arXiv:2412.09629v1` are formalized and proved inside `namespace Papers.arxiv_2412_09629` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section II (System Model & Sum-Rate Maximization)**: Received signal vector, signal and interference-plus-noise covariance matrices, log-determinant achievable rate and sum rate, per-AP transmit power constraint, and non-vacuity on a nontrivial multi-AP/multi-user cell-free channel (`SystemModel.lean`).
- **Section III-A–D (HGNet Architecture & Power Projection)**: Convolutional spatial-dimension preservation under unit stride (**Proposition 1**) and general stride (**Proposition 2**), multi-layer architecture conditions (**Remark 4**), and radial per-AP power projection (`SystemModel.lean`).
- **Section III-E & Appendix A (G-MMD Generalization Error Analysis)**: Population and empirical RKHS Maximum Mean Discrepancy (**Definition 1**), channel-averaged Group-MMD (**Definition 2**), metric axioms and mixture convexity bound (`Discrepancy.lean`), single-source risk transfer (**Lemma 1**, `Discrepancy.lean`), Hilbert-space Rademacher symmetrization (`Symmetrization.lean`), McDiarmid finite-sample concentration (**Lemma 2**, `Concentration.lean`), and the multi-source generalization risk bound (**Proposition 3**, `GeneralizationBound.lean`).
- **Section IV (Online Adaptive Updating)**: Batch normalization statistics and affine transformation, and information-entropy adaptation objective (`SystemModel.lean`).
- **Section V (Experimental Results)**: Empirical PyTorch simulation benchmarks comparing WMMSE, Edge-GNN, SUNet, and HGNet with OAU; contains no mathematical theorems.

### Upfront Formalization Note Disclosure

In Section III-E of `arXiv:2412.09629v1`, the second right-hand side term of **Proposition 3** is misprinted as $d_{\text{G-MMD}}(\hat{\overline{\mathcal{T}_{\text{in}}}}, \overline{\mathcal{T}_{\text{in}}})$ (comparing the empirical source mixture to its own population expectation) rather than $d_{\text{G-MMD}}(\hat{\overline{\mathcal{T}_{\text{in}}}}, \hat{\mathcal{T}_{\text{in}}})$ (comparing the empirical source mixture to the empirical target sample), which is the expression actually derived in Appendix A (Lemma 2 and its concluding substitution into the mixture risk transfer bound). Both the amended theorem (`hgnet_generalization_risk_bound` / `hgnet_generalization_risk_bound_half`) and a compiling counterexample to the literal Section III-E Proposition 3 formula (`literal_prop3_erratum_counterexample`) are included in `GeneralizationBound.lean`; see `## Formalization Notes`.

## Module Map

| Source section | Lean module | Key declarations (`Papers.arxiv_2412_09629.*`) |
|:--- |:--- |:--- |
| Root umbrella | [Papers/arxiv_2412_09629.lean](Papers/arxiv_2412_09629/) | Re-exports all five modules below |
| Sections II, III-A–D, IV | [SystemModel.lean](Papers/arxiv_2412_09629/SystemModel.lean) | `receivedSignal`, `achievableRate`, `sumRate`, `SatisfiesPowerConstraint`, `powerProject`, `convOutDim_unit_stride` (**Proposition 1**), `convOutDim_general_stride` (**Proposition 2**), `hgnetOutDim_eq_of_unit_stride` (**Remark 4**), `batchNorm`, `infoEntropyLoss`, `nonvacuity_beamforming_system` |
| Section III-E (Definitions 1 & 2), Appendix A (Lemma 1) | [Discrepancy.lean](Papers/arxiv_2412_09629/Discrepancy.lean) | `mmdDist`, `empiricalMmdDist` (**Definition 1**), `gmmdDist`, `empiricalGmmdDist` (**Definition 2**), `mixtureMeasure`, `gmmdDist_le_sup_pairwise`, `pairRisk`, `risk_transfer_le_gmmd` (**Lemma 1**) |
| Appendix A (Lemma 2 symmetrization) | [Symmetrization.lean](Papers/arxiv_2412_09629/Symmetrization.lean) | `expect_norm_rademacher_sum_le`, `integral_norm_kernelMeanEmbedding_sub_empirical_le`, `integral_empiricalErr_le` |
| Appendix A (**Lemma 2**) | [Concentration.lean](Papers/arxiv_2412_09629/Concentration.lean) | `empiricalMixtureGmmdDist`, `expectedSqrtKernelTrace`, `jointSampleMeasure`, `gmmdDist_concentration_bound`, `gmmdDist_concentration_bound_half` (**Lemma 2**) |
| Section III-E (**Proposition 3**), Appendix A (proof of Proposition 3) | [GeneralizationBound.lean](Papers/arxiv_2412_09629/GeneralizationBound.lean) | `risk`, `risk_transfer_via_mixture_source`, `hgnet_generalization_risk_bound`, `hgnet_generalization_risk_bound_half` (**Proposition 3**), `literal_prop3_erratum_counterexample`, `nonvacuity_prop3_gaussian_multisource` |
