# Minimum Description Length and Generalization Guarantees for Representation Learning (`arXiv:2402.03254v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milad Sefidgaran, Abdellatif Zaidi, and Piotr Krasnowski, *Minimum
Description Length and Generalization Guarantees for Representation Learning*
([`arXiv:2402.03254v1`](https://arxiv.org/abs/2402.03254), original paper in English).

All formal definitions, lemmas, propositions, theorems, and corollaries compiled from
`main.tex` (together with repaired statements and genuine
finite-carrier counterexamples for the five statement discrepancies documented under
[Formalization Notes](#formalization-notes)) are formalized in `namespace Papers.arxiv_2402_03254`
and proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiomatized megatheorems and no conditional conjecture axioms.

## Source & Attribution

- **Title**: Minimum Description Length and Generalization Guarantees for Representation Learning
- **Author(s)**: Milad Sefidgaran, Abdellatif Zaidi, Piotr Krasnowski
- **Copyright**: Copyright © 2024 Milad Sefidgaran, Abdellatif Zaidi, Piotr Krasnowski (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03254 (`arXiv:2402.03254v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: AI-generated formalization adapted from the source
  preprint; no endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Module and Source Map

- [`Papers.arxiv_2402_03254`](Papers/arxiv_2402_03254/): root umbrella module re-exporting all
  twelve submodules.
- [`Defs.lean`](Papers/arxiv_2402_03254/Defs.lean): Type-I, Type-II, and Type-III symmetric conditional priors
  (`IsTypeISymmetric`, `IsTypeIISymmetric`, `IsTypeIIISymmetric`, Definition 1), supervised
  $0$-$1$ loss and risks (`predLoss`, `empiricalRisk`, `populationRisk`, `genError`, Eq. (1)),
  rearrangement kernels and conditional mutual informations `condMutualInfoJ` and
  `condMutualInfoT`, two-step representation-learning composition (`twoStepPred`, `encVecKernel`,
  `decVecKernel`, `predVecKernel_twoStepPred`), and fixed-size lossless/lossy block-coding
  achievable rates (`IsLosslessAchievableRate`, `IsLossyAchievableRate`, Section 2.1 and
  Appendix C.1).
- [`TypeIBounds.lean`](Papers/arxiv_2402_03254/TypeIBounds.lean): Type-I in-expectation and high-probability
  predicted-label generalization bounds (`label_gen_bound_typeI`, `label_gen_bound_typeI_iInf`,
  `label_tail_bound_typeI`, `label_tail_bound_typeI_real`, Theorem 1, Parts i–ii).
- [`TypeIApplications.lean`](Papers/arxiv_2402_03254/TypeIApplications.lean): data-dependent KL relaxation
  (`condMutualInfoJ_le_integral_data_klDiv`, Eq. (3)), product-prior and empirical
  mutual information bounds (`integral_klDiv_constPiPrior_eq_add`,
  `lintegral_empirical_klDiv_eq_mul_mutualInfo`, `mul_mutualInfo_empiricalFeaturePredMeasure_le`,
  Eq. (4)), Sauer–Shelah VC-dimension bound (`condMutualInfoJ_le_vcDim_bound`,
  `label_gen_bound_of_hasVCDimLe`, `measurableSet_mem_tupleTrace_of_countable`), and 1D threshold
  classifier example showing $\mathcal{O}(\sqrt{\log(n)/n})$ Type-I decay versus non-vanishing
  mutual information $I(X; Y) = H(Y) = h_{\mathrm{bin}}(\tau^*) > 0$ (`thresholdPredKernel`,
  `hasVCDimLe_range_thresholdHypothesis`, `mutualInfo_thresholdDataMeasure_eq_binEntropy`,
  `mutualInfo_thresholdDataMeasure`, `label_gen_bound_thresholdPredKernel`, Section 2.2).
- [`TypeILossyBounds.lean`](Papers/arxiv_2402_03254/TypeILossyBounds.lean): lossy Type-I in-expectation and
  high-probability generalization bounds (`label_gen_bound_lossy_typeI`,
  `label_gen_bound_lossy_typeI_condMutualInfoJ`, `label_gen_bound_lossy_typeI_iInf`,
  `label_tail_bound_lossy_typeI`, `label_tail_bound_lossy_typeI_iInf`, Theorems 2 and 5),
  finite-carrier counterexample refuting both the single-algorithm and full double-infimum
  unscaled `1 / n` radical of Theorem 2
  (`label_gen_bound_lossy_typeI_unscaled_counterexample`), and a non-degenerate joint witness for
  `IsLosslessAchievableRate`, `IsLossyAchievableRate`, and `label_tail_bound_lossy_typeI`
  (`exists_lossless_and_lossy_achievable_rate`).
- [`BinaryDivergence.lean`](Papers/arxiv_2402_03254/BinaryDivergence.lean): binary Jensen–Shannon divergence `hD` /
  `hDNats` (using `InformationTheory.binEntropy2`) and its one-sided convex variant `hDNatsPos`
  (Eq. (5)), proving all four parts of Lemma 1 (`sq_sub_le_hD`, `le_hD_zero_right`,
  `monotoneOn_hD_left`, `convexOn_hD`, and natural-log analogues).
- [`HypergeometricMoments.lean`](Papers/arxiv_2402_03254/HypergeometricMoments.lean): Robbins Stirling bounds
  (`robbins_log_stirlingSeq_bounds`), repaired Gallager binomial coefficient lemma
  (`gallager_choose_binEntropy_bounds`, `gallager_choose_binEntropy2_rpow_bounds`, Lemma 2)
  with base-mismatch counterexample (`gallager_exp_binEntropy2_counterexample`),
  and hypergeometric exponential moments (`hypergeomExpHDNats`, `hypergeomExpHDNatsPos`,
  `permAvg_exp_hDNats_eq_hypergeomExpHDNats`).
- [`HypergeometricBounds.lean`](Papers/arxiv_2402_03254/HypergeometricBounds.lean): sharp upper bounds on the
  hypergeometric exponential moment across all sample-size regimes (`hypergeomExpHDNatsPos_le_nat`
  for $n \ge 7$, `hypergeomExpHDNats_le_two_mul_add_two` for $n \ge 1$,
  `hypergeomExpHDNats_le_two_mul` for $n \ge 6$, `hypergeomExpHDNats_le_two_mul_sub_one` for
  $n \ge 7$, `hypergeomExpHDNats_le_nat` for $n \ge 33$, repairing the hypergeometric exponential
  moment bound in Appendix E.4) and the counterexample at $n = V = 10$ showing the boundary
  summands exceed $10$ (`gt_ten_hypergeomExpHDNats_ten`).
- [`TypeIIBounds.lean`](Papers/arxiv_2402_03254/TypeIIBounds.lean): Type-II in-expectation and high-probability
  generalization bounds (`label_gen_bound_typeII`, `label_gen_bound_typeII_ge_seven`,
  `label_gen_bound_typeII_iInf`, `abs_integral_genError_le_typeII`,
  `populationRisk_le_typeII_of_empiricalRisk_zero`, `label_tail_bound_hD_all`,
  `label_tail_bound_hD_ge_six`, `label_tail_bound_hD_ge_thirtythree`,
  `label_tail_bound_hDNatsPos`, `label_tail_bound_realizable`, Theorems 3 and 6 with realizable
  $\mathcal{O}(1/n)$ and $\log(n/\delta)$ corollaries) together with finite-KL counterexamples
  for the bit-to-nat $\log 2$ factor and the $n = 1$ tail penalty
  (`label_gen_bound_typeII_unscaled_counterexample`, `label_tail_bound_hD_unscaled_counterexample`,
  `label_tail_bound_hDNats_n_eq_one_counterexample`).
- [`EmpiricalL1.lean`](Papers/arxiv_2402_03254/EmpiricalL1.lean): discrete label-matching bijection over permutations
  (`exists_label_matching_perms`), exponential moment of the empirical label $L^1$ discrepancy
  (`integral_exp_empiricalLabelL1_le`, `log_integral_exp_empiricalLabelL1_le`, Lemma 3),
  and Rademacher exponential quadratic sum bounds (`rademacher_exp_sq_sum_le_sqrt_two_mul`).
- [`RepresentationBounds.lean`](Papers/arxiv_2402_03254/RepresentationBounds.lean): Type-III latent-induced label prior
  (`latentInducedLabelPrior`, `IsTypeIIISymmetric.latentInducedLabelPrior`), two-step
  generalization decomposition (`twoStepGenError_expectation_le`), main Type-III representation
  learning in-expectation bound (`representation_gen_bound_exp`,
  `representation_gen_bound_exp_real`, Theorem 4), and two-part high-probability representation
  learning tail bounds (`representation_tail_bound_part_i`, `representation_tail_bound_part_ii`
  and `_real` forms, Theorem 7).
- [`GeometricCDVIB.lean`](Papers/arxiv_2402_03254/GeometricCDVIB.lean): geometric compression continuous-alphabet
  example (`geomEncoder`, `geomQuantized`, `mutualInfoRV_geomEncoder_id_eq_top`,
  `integral_abs_geomEncoder_sub_geomQuantized`, `mutualInfoRV_geomQuantized_id`, Appendix C.3),
  lossy CDVIB Gaussian convolution KL inequality (Appendix D.3) and two-channel
  diagonal-Gaussian regularizer KL closed form (`klDiv_conv_le`, `klDiv_lossyCDVIB_le`,
  `klDiv_lossyCDVIB_closed_form`), static $M = 1$ category-dependent Gaussian prior construction
  and Type-III symmetry (`cdvibPrior`, `isTypeIIISymmetric_cdvibPrior`,
  `expectedLatentKL_cdvibPrior_lt_top`, `main.tex:705`, prior-symmetry footnote), and
  continuous-encoder generalization/tail instantiation
  (`exists_continuous_cdvib_gen_and_tail_bounds`).
- [`BlumLangfordPACMDL.lean`](Papers/arxiv_2402_03254/BlumLangfordPACMDL.lean): combinatorial hypergeometric bucket
  `blumBucket` and cutoff `blumBMax`, exact permutation average identity, Blum–Langford PAC-MDL
  bound (`blum_langford_pac_mdl`, Theorem 8, recalling Theorem 6 of Blum–Langford 2003 in
  Appendix B.1), its realizable Kraft-inequality corollary (`blum_langford_pac_mdl_realizable`,
  Corollary 3), and a non-degenerate joint-hypothesis witness
  (`exists_blum_langford_pac_mdl_witness`).

## Formalization Notes

During formalization of `arXiv:2402.03254v1` (`main.tex`), five
repairable statement discrepancies were identified and verified with explicit finite-carrier
counterexamples under standard Lean axioms, alongside sharp repaired theorems proving all
downstream claims:

1. **Missing factor `2` in the lossy Type-I in-expectation bound (Theorem 2,
   `main.tex:226-231`, `arXiv:2402.03254v1`)**: The stated bound
   writes $\sqrt{\frac{1}{n} \mathbb{E}[D_{\mathrm{KL}}(\dots)]} + \epsilon$, omitting the factor
   of `2` inside the square root from Theorem 1 (`main.tex:189-192`), even though the
   proof sketch at `main.tex:232` applies Theorem 1 to $\hat{W}$ and adds $\epsilon$.
   - *Counterexample*: `Papers.arxiv_2402_03254.label_gen_bound_lossy_typeI_unscaled_counterexample`
     in [`TypeILossyBounds.lean`](Papers/arxiv_2402_03254/TypeILossyBounds.lean) ($n = 1$, $K = 8$, $\mathcal{X} = \mathrm{Unit}$,
     uniform labels, $\epsilon = 0$) proves that both $\sqrt{I(\mathbf{J}; \hat{Y}^{2n} \mid Y^{2n}) / 1}$
     and the full double infimum over eligible $P_{\hat{W}|S}$ and $\mathbf{Q} \in \mathcal{Q}_i$
     are strictly less than $\mathbb{E}[\mathrm{gen}(S, W)] = 7 / 8$.
   - *Repaired bounds*: `Papers.arxiv_2402_03254.label_gen_bound_lossy_typeI`,
     `Papers.arxiv_2402_03254.label_gen_bound_lossy_typeI_condMutualInfoJ`, and
     `Papers.arxiv_2402_03254.label_gen_bound_lossy_typeI_iInf` prove the bound with factor
     $2 / n$ inside the square root.

2. **Logarithm-base mismatch in Gallager's binomial lemma (Lemma 2,
   `main.tex:1025-1029`, `arXiv:2402.03254v1`)**: Section 2.3
   (`main.tex:241`) defines binary entropy in base $2$, $h_b(x) = -x\log_2 x - (1-x)\log_2(1-x)$,
   whereas Lemma 2 writes $\binom{n}{j} e^{-n h_b(j/n)}$, mixing base-$e$
   exponentiation with base-$2$ entropy.
   - *Counterexample*: `Papers.arxiv_2402_03254.gallager_exp_binEntropy2_counterexample` in
     [`HypergeometricMoments.lean`](Papers/arxiv_2402_03254/HypergeometricMoments.lean) ($n = 2, j = 1$:
     $\binom{2}{1} e^{-2 h_b(1/2)} = 2 e^{-2} < 1/2 = \sqrt{2 / (8 \cdot 1 \cdot 1)}$).
   - *Repaired bounds*: `Papers.arxiv_2402_03254.gallager_choose_binEntropy_bounds` (base-$e$,
     `Real.binEntropy`) and `Papers.arxiv_2402_03254.gallager_choose_binEntropy2_rpow_bounds`
     (base-$2$, $2^{-n h_b(j/n)}$).

3. **Bit-to-nat conversion factor ($\log 2$) in Type-II bounds (Theorem 3, Theorem 6,
   and realizable corollary,
   `main.tex:238-241, 249-255, 434-442, 1009-1021, 1219-1235`,
   `arXiv:2402.03254v1`)**: Since $h_D$ is defined using base-$2$ entropy $h_b$ while
   Donsker–Varadhan yields natural-logarithm $D_{\mathrm{KL}}$ and $\log n$, comparing $n h_D$
   directly against natural-log KL without multiplying by $\log 2$ (equivalently, using
   $h_{D,\mathrm{nats}} = (\log 2)\,h_D$) fails in both expectation and tail forms.
   - *Counterexamples*: `Papers.arxiv_2402_03254.label_gen_bound_typeII_unscaled_counterexample`
     ($n = 10, K = 2$) and `Papers.arxiv_2402_03254.label_tail_bound_hD_unscaled_counterexample`
     ($n = 100, K = 2, \delta = 1/2$, with pointwise finite KL everywhere and almost-surely zero
     training error) in [`TypeIIBounds.lean`](Papers/arxiv_2402_03254/TypeIIBounds.lean).
   - *Repaired bounds*: `Papers.arxiv_2402_03254.label_gen_bound_typeII` ($n \ge 10$),
     `label_gen_bound_typeII_ge_seven` ($n \ge 7$), `label_gen_bound_typeII_hDNats`,
     `label_gen_bound_typeII_iInf`, `abs_integral_genError_le_typeII`,
     `populationRisk_le_typeII_of_empiricalRisk_zero`, `label_tail_bound_hD_all`,
     `label_tail_bound_hD_ge_six`, `label_tail_bound_hD_ge_thirtythree`,
     `label_tail_bound_hDNatsPos`, and `label_tail_bound_realizable`.

4. **Boundary summands $j = 0, V$ in the hypergeometric exponential moment (Appendix E.4,
   proof of Theorem 3, `main.tex:1018-1061`, `arXiv:2402.03254v1`)**: In Appendix E.4
   Case i ($V \in [1, n]$, `main.tex:1035`), the $j = 0$ and $j = V$ boundary terms are replaced
   by $2 / \binom{2n}{V}$, omitting the strictly positive factor $e^{n h_{D,\mathrm{nats}}(V/n, 0)}$.
   - *Counterexample*: `Papers.arxiv_2402_03254.gt_ten_hypergeomExpHDNats_ten` in
     [`HypergeometricBounds.lean`](Papers/arxiv_2402_03254/HypergeometricBounds.lean) proves `10 < hypergeomExpHDNats 10 10`
     (the boundary terms alone equal $2 \cdot 4^{10} / \binom{20}{10} > 10$).
   - *Repaired bounds*: For the one-sided convex truncation `hDNatsPos` (sufficient for all
     one-sided generalization and realizable bounds),
     `Papers.arxiv_2402_03254.hypergeomExpHDNatsPos_le_nat` proves `hypergeomExpHDNatsPos n V ≤ n`
     for all $n \ge 7$. For the full two-sided moment `hypergeomExpHDNats`,
     `hypergeomExpHDNats_le_two_mul_add_two` ($\le 2n + 2$ for $n \ge 1$),
     `hypergeomExpHDNats_le_two_mul` ($\le 2n$ for $n \ge 6$),
     `hypergeomExpHDNats_le_two_mul_sub_one` ($\le 2n - 1$ for $n \ge 7$), and
     `hypergeomExpHDNats_le_nat` ($\le n$ for $n \ge 33$) cover every sample-size regime.

5. **Missing sample-size condition in the Type-II tail bound (Theorem 6,
   `main.tex:434-438, 1231-1235`, `arXiv:2402.03254v1`)**: The tail
   statement uses penalty $\log(n/\delta)$ for arbitrary $n$ without the $n \ge 10$ hypothesis of
   Theorem 3, while its proof invokes the hypergeometric exponential moment bound from
   Appendix E.4.
   - *Counterexample*: `Papers.arxiv_2402_03254.label_tail_bound_hDNats_n_eq_one_counterexample` in
     [`TypeIIBounds.lean`](Papers/arxiv_2402_03254/TypeIIBounds.lean) ($n = 1, K = 2, \delta = 2/5$, $D_{\mathrm{KL}} = 0$
     everywhere) shows that even in nats the $\log(1/\delta)$ tail bound holds with probability
     $1/2 < 1 - \delta = 3/5$.
   - *Repaired bounds*: `Papers.arxiv_2402_03254.label_tail_bound_hD_all` ($n \ge 1$,
     $\log((2n + 2)/\delta)$), `label_tail_bound_hD_ge_six` ($n \ge 6$, $\log(2n/\delta)$),
     `label_tail_bound_hD_ge_thirtythree` ($n \ge 33$, $\log(n/\delta)$), and the one-sided and
     realizable $\log(n/\delta)$ bounds `label_tail_bound_hDNatsPos` and
     `label_tail_bound_realizable` for $n \ge 7$ (with `_real` finite-KL specializations).

## Notes on Empirical and Expository Sections

- **Empirical CIFAR-10 Experiments** (Section 4 and Appendix D):
  the training curves, confidence intervals, architecture table (Figure 2 in Section 4 and the
  figures and architecture table in Appendix D), and full empirical mini-batch training
  objectives (the VIB, Lossless CDVIB, and Lossy CDVIB objectives in Appendix D.1–D.3,
  with expected decoder cross-entropy, $M > 1$ $\arg\min$ cluster selection, moving-average
  updates, and per-sample variances) belong to the empirical CIFAR-10 experiment setup.
  [`GeometricCDVIB.lean`](Papers/arxiv_2402_03254/GeometricCDVIB.lean) formalizes the lossy CDVIB regularizer KL upper
  bound (Appendix D.3), the two-channel diagonal-Gaussian regularizer KL closed form appearing in
  Lossy CDVIB, the Type-III symmetry of the static $M = 1$ category-mean prior (`main.tex:705`,
  prior-symmetry footnote), and a continuous CDVIB Type-III witness.
- **Expository Commentary**: Appendix B.2 (informal discussion of Kawaguchi et al., ICML
  2023), Appendix C.2 (informal large-block Stirling intuition connecting `blumBucket` to
  $h_D$, subject to the bit/nat scaling note in [Formalization Notes](#formalization-notes)), and
  Appendix C.4 contain heuristic remarks rather than proved statements.
