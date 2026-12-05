# Is Algorithmic Stability Testable? A Unified Framework under Computational Constraints (`arXiv:2405.15107v1`)

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source of Yuetian Luo and Rina Foygel Barber, *Is Algorithmic Stability Testable? A Unified Framework under Computational Constraints* (`arXiv:2405.15107v1`, `alg_stability_comp.tex`). Each item is verified by a compiling counterexample under all standing paper assumptions in [`Counterexamples.lean`](Papers/arxiv_2405_15107/Counterexamples.lean), alongside its repaired formalization.

### 1. Domain Guard `δ + 1 / n < 1` in Theorem 2 (Computational Bound)

- **Source location**: Section 3 (Theorem 2, Equation (10), lines 339–348) and Appendix E ("Proof of Theorem 2", line 840) of `alg_stability_comp.tex` (`arXiv:2405.15107v1`).
- **Issue**: The theorem states the computational power upper bound
  $$(\alpha + C / n) \left(\frac{1 - \delta^*_\epsilon}{1 - \delta - 1/n}\right)^{B_{\mathrm{train}}/n}$$
  without assuming $\delta + 1 / n < 1$. In Appendix E (line 840), the proof sets $\rho = (\delta - \delta^*_\epsilon + 1/n) / (1 - \delta^*_\epsilon)$, which requires $\rho < 1$ (equivalently $\delta + 1/n < 1$) for $1 - \rho = (1 - \delta - 1/n)/(1 - \delta^*_\epsilon)$ to be positive. When $\delta + 1/n \ge 1$ and $B_{\mathrm{train}} / n$ is an odd integer, the unguarded right-hand side is nonpositive (and in fact negative whenever $\alpha + C/n > 0$ and $\delta^*_\epsilon < 1$ with $\delta + 1/n > 1$), whereas any valid test can reject with positive probability $\alpha > 0$.
- **Counterexample**: [`errata_thm_deter_comp_when_delta_add_inv_n_ge_one`](Papers/arxiv_2405_15107/Counterexamples.lean#L491-L524) exhibits at $n = 2$, $\epsilon = 0$, $\delta = 3/4$ (so $\delta + 1/n = 5/4 > 1$), $B_{\mathrm{train}} = 2$, $\alpha = 1/2$, $N_\ell = N_u = 2$, the symmetric deterministic constant algorithm `zeroAlg` on the atomless product uniform measure `P_cont` on $[0, 1]^2$ together with the assumption-free valid test `binomBlackBoxTest`, achieving `testPower = 1 / 2` strictly above $(\alpha + C/2) \cdot (-4)^1$ for every $C > 0$.
- **Formalization**: [`thm_limits_evaluate_deter_comp_of_atom_le`](Papers/arxiv_2405_15107/DeterministicBounds.lean#L179-L395), [`thm_limits_evaluate_deter_comp`](Papers/arxiv_2405_15107/DeterministicBounds.lean#L399-L417), and [`thm_limits_evaluate_deter`](Papers/arxiv_2405_15107/DeterministicBounds.lean#L665-L696) add the explicit hypothesis `δ + 1 / (n : ℝ) < 1` to the computational bound (mirroring the bounded-denominator regime $\widetilde{\delta} < 1$ already needed in the $\mathcal{X}$-space bound).

### 2. Effective Fold Count in the Sample-Splitting Binomial Test

- **Source location**: Section 2.2 (Equation (5), lines 297–313), Section 3 (Proposition 1, lines 403–408), and Appendix F ("Proof of Proposition 1", lines 861–883) of `alg_stability_comp.tex` (`arXiv:2405.15107v1`).
- **Issue**: Equation (5) defines
  $$\kappa = \min\left\{\frac{B_{\mathrm{train}}}{n}, \frac{N_\ell}{n}, \frac{N_\ell + N_u}{n}\right\}$$
  and constructs $\lfloor \kappa \rfloor$ folds, each making two training queries of sizes $n$ and $n - 1$ (totaling $2n - 1$ training points per fold) and testing on the $( \lfloor \kappa \rfloor n + k )$-th feature for $k = 1, \dots, \lfloor \kappa \rfloor$ (requiring $\lfloor \kappa \rfloor (n + 1) \le N_\ell + N_u$). Thus $\lfloor \kappa \rfloor$ can exceed the training budget $B_{\mathrm{train}}$ and reference out-of-bounds test features beyond $N_\ell + N_u$; moreover, for black-box tests with transparent or black-box models, running $\lfloor \kappa \rfloor$ folds would violate the universal evaluation bound with exponent $(N_\ell + N_u)/(n + 1)$. Proposition 1 also requires $1 \le K$ (where $K$ is the fold count) for $\alpha^{1/K}$ to constrain $\delta$.
- **Counterexample**: [`errata_kappa_exceeds_budget_and_pool`](Papers/arxiv_2405_15107/Counterexamples.lean#L542-L553) verifies for `paperKappa` that (1) at $n = 2, B_{\mathrm{train}} = 2, N_\ell = 10, N_u = 10$, $\lfloor \kappa \rfloor = 1$ requires $1 \cdot (2 \cdot 2 - 1) = 3 > 2$ training points; (2) at $n = 2, B_{\mathrm{train}} = 10, N_\ell = 2, N_u = 0$, $\lfloor \kappa \rfloor = 1$ indexes test feature $\lfloor \kappa \rfloor n + 1 = 3 > 2$; and (3) the power formula with exponent $\lfloor \kappa \rfloor = 1$ strictly exceeds the universal evaluation upper bound with exponent $(N_\ell + N_u)/(n + 1) = 2/3$.
- **Formalization**: [`kappaEff`](Papers/arxiv_2405_15107/BinomialCalibration.lean#L68-L70) and [`splitCount`](Papers/arxiv_2405_15107/BinomialCalibration.lean#L77-L78) replace $\kappa$ by
  $$\kappa_{\mathrm{eff}} = \min\left\{\frac{B_{\mathrm{train}}}{2n - 1}, \frac{N_\ell}{n}, \frac{N_\ell + N_u}{n + 1}\right\}, \quad K = \lfloor \kappa_{\mathrm{eff}} \rfloor_+,$$
  which strictly obeys $K(2n - 1) \le B_{\mathrm{train}}$, $K n \le N_\ell$, and $K(n + 1) \le N_\ell + N_u$ (`splitCount_mul_train_le`, `splitCount_mul_le_labeled`, `splitCount_mul_add_one_le_total`). [`prop_test_power`](Papers/arxiv_2405_15107/BinomialPower.lean#L699-L714) uses `splitCount` with explicit guard `1 ≤ splitCount n B_train N_ℓ N_u`.

### 3. Seedwise Symmetry vs. Coupling Symmetry in Lemma 3

- **Source location**: Section 2 (lines 193–196), Definition 1 (lines 201–209), and Appendix D ("Proof of Lemma 3", lines 738–770) of `alg_stability_comp.tex` (`arXiv:2405.15107v1`).
- **Issue**: In Section 2 (lines 195–196), symmetry of a randomized algorithm $\mathcal{A}$ is formulated as invariance up to a self-coupling $(\xi, \xi')$ of $\mathrm{Unif}[0, 1]$ (`Algorithm.IsCouplingSymmetric`), whereas Appendix D ("Proof of Lemma 3", lines 750–752) overrides $\mathcal{A}$ on $\{|\mathcal{D}| = n,\, \xi \in R\}$ by $\mathcal{A}_1$ (taking the maximum over permutations of $\mathcal{D}$ at the *same* seed $\xi$). If $\mathcal{A}$ is only coupling-symmetric rather than seedwise symmetric (`Algorithm.IsSymmetric`), the perturbed algorithm `seedRegionAlg` need not remain coupling-symmetric, so validity of $\hat{T}$ under coupling symmetry alone cannot be invoked on $\mathcal{A}'$.
- **Counterexample**: [`orderSeedAlg`](Papers/arxiv_2405_15107/Counterexamples.lean#L557-L581) on $\mathbb{R} \times \mathbb{R}$ (which compares $(D_0)_1, (D_1)_1$ and flips its threshold on $\xi \in [0, 1]$ at $1/2$ when $D_0, D_1$ are transposed) is proved coupling-symmetric via $\xi \mapsto 1 - \xi$ in [`orderSeedAlg_isCouplingSymmetric`](Papers/arxiv_2405_15107/Counterexamples.lean#L635-L659), while [`errata_seedRegionAlg_not_couplingSymmetric`](Papers/arxiv_2405_15107/Counterexamples.lean#L664-L717) proves that `seedRegionAlg orderSeedAlg 0 2` on $R = \{\xi \in [0, 1] \mid \xi \le 1/2\}$ violates `Algorithm.IsCouplingSymmetric`.
- **Formalization**: [`IsAlgStable`](Papers/arxiv_2405_15107/Defs.lean#L392-L393), [`IsAssumpFreeValid`](Papers/arxiv_2405_15107/Defs.lean#L713-L716), and [`lem_Btrain`](Papers/arxiv_2405_15107/ModelPerturbation.lean#L145-L229) (as well as [`lem_X_eval`](Papers/arxiv_2405_15107/ModelPerturbation.lean#L289-L504) and the black-box tests) quantify over seedwise symmetric algorithms (`Algorithm.IsSymmetric`), while [`Algorithm.IsSymmetric.isCouplingSymmetric`](Papers/arxiv_2405_15107/Defs.lean#L245-L268) verifies that seedwise symmetry implies coupling symmetry.

### 4. Intermediate Induction Step in the Proof of Lemma 6

- **Source location**: Appendix H (Lemma 6, line 998) of `alg_stability_comp.tex` (`arXiv:2405.15107v1`).
- **Issue**: The statement of Lemma 6 is true as written, and is proved in full generality in [`exists_multinomialMeasure_real_singleton_le_sqrt_prod`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/MultinomialPointMass.lean#L679-L694) and [`lem_multinom`](Papers/arxiv_2405_15107/PartitionMultinomial.lean#L94-L102). However, the intermediate inequality displayed in the inductive proof at line 998 writes
  $$p_{i_{M-1}+i_M, \mathbf{q}''}((i_{M-1}, i_M)) \le \frac{C_2}{\sqrt{n \cdot \left(\frac{q_{M-1}}{q_{M-1}+q_M}\right) \cdot \left(\frac{q_M}{q_{M-1}+q_M}\right)}}$$
  with $n$ in place of $i_{M-1} + i_M$ inside the denominator square root (for $C_2 = 1.12$). When $i_{M-1} + i_M$ is small compared to $n$, this intermediate inequality fails.
- **Counterexample**: [`errata_multinom_induction_step`](Papers/arxiv_2405_15107/Counterexamples.lean#L722-L733) proves at $n = 25$, $i_{M-1} + i_M = 1$, $i_{M-1} = 1$, $q'' = (1/2, 1/2)$ that $\mathrm{Bin}(1, 1/2)\{1\} = 1/2 = 0.5 > 1.12 / \sqrt{25 \cdot (1/2) \cdot (1/2)} = 0.448$.
- **Formalization**: [`multinomialMeasure_real_singleton_le_sqrt_prod`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/MultinomialPointMass.lean#L665-L677) establishes Lemma 6 unconditionally by pairing explicit factorial/Stirling bounds on binomial point masses with a case split on whether the merged bin count $i_{M-1} + i_M$ is at least $n(q_{M-1} + q_M)/2$ (using a binomial tail/moment bound on the outer factor otherwise).

## Source & Attribution

- **Title**: *Is Algorithmic Stability Testable? A Unified Framework under Computational Constraints*
- **Author(s)**: Yuetian Luo, Rina Foygel Barber
- **Copyright**: Copyright © 2025 Yuetian Luo, Rina Foygel Barber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15107 (`arXiv:2405.15107v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, adaptive black-box testing protocols (transparent-model and black-box-model settings), perturbation lemmas, sample-splitting binomial test calibration and power calculations, computational and statistical power upper bounds for both randomized and deterministic algorithms, multinomial and bounded-atom partition lemmas, and intended-domain non-vacuity witnesses in `arXiv:2405.15107v1` (`alg_stability_comp.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without extra axioms or open-conjecture hypotheses.

Supporting paper-independent probability and measure-theory prerequisites live in `PaperLib/`:
- `PaperLib/Probability/Distributions/MultinomialPointMass.lean`: inverse-square-root upper bound on multinomial singleton point masses via Stirling and inductive binomial splitting.
- `PaperLib/MeasureTheory/Measure/BoundedAtomPartition.lean`: bounded-atom measurable set selection and balanced finite measurable partitions on countably separated probability spaces.
- `PaperLib/MeasureTheory/Integral/EqualIntegralPartition.lean`: measurable partitions of `[0, 1]` with equal Lebesgue measure and equal set integrals.

Four mathematical discrepancies encountered in the compiled `arXiv:2405.15107v1` source text are documented with compiling counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

| Module | Contents & Corresponding Source Items |
|:--- |:--- |
| [`Papers/arxiv_2405_15107.lean`](Papers/arxiv_2405_15107/) | Root export importing all modules below |
| [`Defs.lean`](Papers/arxiv_2405_15107/Defs.lean) | `unitUniform`, `Algorithm`, `.IsDeterministic`, `.IsSymmetric`, `.IsCouplingSymmetric`, `predDiff`, `instabilityProb`, `condInstabilityProb`, `IsAlgStable` (Definition 1); `LabeledDataset`, `UnlabeledDataset`, `TestSample`, `QueryLog`, `stepTrace`, `BlackBoxTest`, `testMeasure`, `testPower`, `IsAssumpFreeValid`, `IsAssumpFreeValidDeter` (Definition 2, Fig. 1); `cardRatio`, `ennrealDivOrTop`, `eventAvoidY`, `eventAvoidX`, `eventAvoidSeed` |
| [`BlackBoxModels.lean`](Papers/arxiv_2405_15107/BlackBoxModels.lean) | `ModelQueryLog`, `modelStepTrace`, `BlackBoxModelTest`, `.toBlackBoxTest`, `modelTestPower`, `IsModelAssumpFreeValid`, `eventAvoidXEval` (Definition 3, Fig. 2, Appendix A & G) |
| [`MixtureCoupling.lean`](Papers/arxiv_2405_15107/MixtureCoupling.lean) | `adversarialBaseAlg`, `overrideAlg`, `mixtureMeasure`, `coupledMixtureMeasure`, and product-measure likelihood-ratio bounds on `testPower` (Appendices B–D & G) |
| [`PerturbationLemmas.lean`](Papers/arxiv_2405_15107/PerturbationLemmas.lean) | `lem_Y`, `lem_Y_deter` (Lemma 1, Sec. 5.1 & Appendix B); `lem_X`, `lem_X_deter`, `lem_X_at_zero_samples`, `lem_X_at_zero_samples_deter` (Lemma 2, Sec. 5.2 & Appendix C) |
| [`ModelPerturbation.lean`](Papers/arxiv_2405_15107/ModelPerturbation.lean) | `seedRegionAlg`, `lem_Btrain`, `lem_Btrain_cond` (Lemma 3, Sec. 5.3 & Appendix D); `lem_X_eval` (Lemma 5, Appendix G) |
| [`BinomialCalibration.lean`](Papers/arxiv_2405_15107/BinomialCalibration.lean) | `kappaEff`, `splitCount` (Equation (5)), `binomThresholdPred`, `existsUnique_binomThreshold`, `binomCutoffK`, `binomCutoffA`, `binomCutoff_eq_zero_of_lt` (Equation (11)) |
| [`BinomialTest.lean`](Papers/arxiv_2405_15107/BinomialTest.lean) | `pooledFeature`, `blockSample`, `blockPredDiff`, `blockExceed`, `binomCount`, `binomBlackBoxTest`, `binomBlackBoxTest_output_eq`, `binomBlackBoxTest_output_eq_true` (Sec. 2.2 & Sec. 3) |
| [`BinomialPower.lean`](Papers/arxiv_2405_15107/BinomialPower.lean) | `hasLaw_binomCount`, `binomBlackBoxTest_testPower_eq`, `binomBlackBoxTest_isAssumpFreeValid`, `prop_test_power` (Proposition 1, Appendix F) |
| [`RandomizedBounds.lean`](Papers/arxiv_2405_15107/RandomizedBounds.lean) | `thm_limits_evaluate_random_comp`, `thm_limits_evaluate_random_stat_Y`, `thm_limits_evaluate_random_stat_X`, `thm_limits_evaluate_random`, `thm_limits_evaluate_random_infinite_Y`, `thm_limits_evaluate_random_infinite_X` (Theorem 1, Sec. 3 & Sec. 5) |
| [`PartitionMultinomial.lean`](Papers/arxiv_2405_15107/PartitionMultinomial.lean) | `lem_partition_2` (Lemma 8), `lem_partition` (Lemma 7), `lem_multinom` (Lemma 6, Appendix H); `dataCountVec`, `lem_data_counts` (Lemma 4, Appendix E); `HistIndex`, `histIndexOf`, `histOverrideAlg`, `one_sub_instabilityProb_histOverrideAlg`, `measureReal_pi_bernoulli_false`, `hoeffding_bernoulli_weighted_sum`, `exp_neg_two_div_sq_mul_le` (Appendix E) |
| [`DeterministicBounds.lean`](Papers/arxiv_2405_15107/DeterministicBounds.lean) | `thm_limits_evaluate_deter_comp_of_atom_le`, `thm_limits_evaluate_deter_comp`, `thm_limits_evaluate_deter_stat_Y`, `thm_limits_evaluate_deter_stat_X`, `thm_limits_evaluate_deter_stat`, `thm_limits_evaluate_deter` (Theorem 2, Sec. 3 & Appendix E) |
| [`ModelEvalBounds.lean`](Papers/arxiv_2405_15107/ModelEvalBounds.lean) | `thm_limits_evaluate_black_box_model_eval`, `thm_limits_evaluate_black_box_model`, `thm_limits_evaluate_black_box_model_infinite` (Theorem 3, Appendix A & G); `binomModelBudget`, `binomBlackBoxModelTest`, `binomBlackBoxModelTest_isModelAssumpFreeValid`, `binomBlackBoxModelTest_power` |
| [`Counterexamples.lean`](Papers/arxiv_2405_15107/Counterexamples.lean) | `sampleMeanAlg`, `exists_continuous_stability_test_witness`, `finSampleMeanAlg`, `exists_finite_stability_test_witness`; `errata_thm_deter_comp_when_delta_add_inv_n_ge_one`, `paperKappa`, `errata_kappa_exceeds_budget_and_pool`, `orderSeedAlg`, `errata_seedRegionAlg_not_couplingSymmetric`, `errata_multinom_induction_step` |
