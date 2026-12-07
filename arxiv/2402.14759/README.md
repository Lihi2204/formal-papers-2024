# Generalising Realisability in Statistical Learning Theory under Epistemic Uncertainty

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fabio Cuzzolin, *Generalising realisability in statistical learning theory under epistemic uncertainty* (`arXiv:2402.14759v1`).

## Scope

All definitions, propositions, lemmas, theorems, counterexamples, and non-vacuity witnesses from Sections 1–5 of `arXiv:2402.14759v1` are formalized inside `namespace Papers.arxiv_2402_14759` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or unproved hypotheses. Section 5's Theorem 2 requires strengthened hypotheses beyond existential credal realisability, as analyzed by the author in Section 5's proof and documented with two compiling counterexamples and repaired bounds under `## Formalization Notes` below.

## Canonical Carriers

Every result is stated on shared `MeasureTheory.Measure` and `ProbabilityTheory` carriers:

- `MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure`, and `MeasureTheory.Measure.pi` for data-generating distributions and i.i.d. product sample measures $P^{\otimes n}$;
- `ProbabilityTheory.empiricalExpectation`, `ProbabilityTheory.empiricalSupExcess`, `ProbabilityTheory.empiricalSupDiscrepancy`, and `ProbabilityTheory.HasCountablePointwiseDense` (`PaperLib/Probability/EmpiricalProcess/Basic.lean`, `PaperLib/Probability/EmpiricalProcess/Generalization.lean`) for empirical risk, uniform convergence, and pointwise-separable (including uncountable) infinite hypothesis classes;
- `ProbabilityTheory.empiricalRademacherComplexity` and `ProbabilityTheory.populationRademacherComplexity` (`PaperLib/Probability/EmpiricalProcess/Symmetrization.lean`) for empirical and population Rademacher complexity;
- `ProbabilityTheory.HasBoundedDifferences` (`PaperLib/Probability/Concentration/BoundedDifferences.lean`) for McDiarmid's bounded-differences inequality;
- `ProbabilityTheory.upperProb`, `ProbabilityTheory.lowerProb`, `ProbabilityTheory.upperExpectation`, and `ProbabilityTheory.lowerExpectationMeasure` (`PaperLib/Probability/SublinearExpectation/Capacity.lean`) for worst-case and best-case credal expected risks and probabilities.

## Section-to-Module Mapping

| Paper section (`arXiv:2402.14759v1`) | Lean module | Key formalized results |
| :--- | :--- | :--- |
| Section 1, Eqs. (1)–(5) | `Papers/arxiv_2402_14759/Basic.lean` | `zeroOneLoss`, `expectedRisk` (Eq. (1)), `IsExpectedRiskMinimizer` (Eq. (2)), `empiricalRisk` (Eq. (3)), `IsEmpiricalRiskMinimizer`, `finsetERM` (Eq. (4)), `excessRisk` (Eq. (5)), `lossClass` |
| Section 2, Definition 1 | `Papers/arxiv_2402_14759/Basic.lean` | `IsPACBound`, `isPACBound_iff` |
| Section 3.1, Eqs. (6)–(9) | `Papers/arxiv_2402_14759/Basic.lean` | `IsRealisable` (Eq. (6)), `measureReal_biUnion_finset_le` (Eq. (7)), `excessRisk_le_two_mul_empiricalSupDiscrepancy`, `measureReal_excessRisk_ge_le_uniform_convergence` (Eq. (8)), `measureReal_ge_le_integral_div` (Markov), `measureReal_mean_ge_mean_integral_add_le_hoeffding` (Hoeffding, Eq. (9)) |
| Section 3.2 (PAC bounds for finite model spaces) | `Papers/arxiv_2402_14759/Basic.lean` | `finiteNonRealisablePACEpsilon`, `measureReal_excessRisk_ge_le_finite_nonrealisable`, `measureReal_excessRisk_ge_finiteNonRealisablePACEpsilon_le`, `isPACBound_finite_nonrealisable`, `measureReal_excessRisk_le_finite_nonrealisable_ge_one_sub_delta`, `exists_nonrealisable_finite_pac_witness` |
| Section 3.3, Eqs. (10)–(12) | `Papers/arxiv_2402_14759/RademacherPAC.lean` | `measureReal_sub_integral_ge_le_mcdiarmid` (Eqs. (10)–(11)), `generalizationSupExcess` ($G_n$), `hasBoundedDifferences_generalizationSupExcess`, `measureReal_generalizationSupExcess_ge_integral_add_le` (Eq. (12)), `integral_generalizationSupExcess_le_ghost_symmetrization`, `integral_generalizationSupExcess_le_rademacher_ghost_symmetrization`, `integral_generalizationSupExcess_le_two_mul_rademacher`, `populationRademacherComplexity_eq_integral_empirical`, `rademacherPACEpsilon`, `measureReal_excessRisk_ge_rademacher_pac_le`, `isPACBound_rademacher`, `measureReal_excessRisk_le_rademacher_pac_ge_one_sub_delta`, `exists_uncountable_rademacher_pac_witness` |
| Section 4, Theorem 1, Eqs. (13)–(15) | `Papers/arxiv_2402_14759/RealisablePAC.lean` | `errorEvent`, `correctEvent`, `expectedRisk_zeroOneLoss_eq_measureReal_errorEvent`, `measureReal_empiricalRisk_zeroOneLoss_eq_zero`, `badHypotheses`, `measureReal_expectedRisk_gt_eq_mem_badHypotheses` (Eq. (14)), `measureReal_mem_badHypotheses_le_exists_empiricalRisk_eq_zero` (Eq. (15)), `measureReal_empiricalRisk_eq_zero_le_exp_of_mem_badHypotheses`, `measureReal_exists_badHypotheses_empiricalRisk_eq_zero_le`, `measureReal_expectedRisk_erm_gt_le_card_mul_exp`, `realisablePACEpsilon` (Eq. (13)), `measureReal_expectedRisk_erm_gt_realisablePACEpsilon_le`, `isPACBound_realisable`, `measureReal_expectedRisk_erm_le_realisablePACEpsilon_ge`, `measureReal_expectedRisk_erm_gt_le_of_sample_complexity`, `measureReal_expectedRisk_erm_le_ge_of_sample_complexity`, `exists_realisable_finite_pac_witness` |
| Section 5, Theorem 2, Eqs. (16)–(18) | `Papers/arxiv_2402_14759/CredalRealisability.lean` | `IsCredalSet`, `credalSegment`, `upperCredalRisk`, `lowerCredalRisk`, `IsCredalRealisable` (Eq. (16)), `IsUniformlyCredalRealisable` (Eq. (18)), `credalBadHypotheses`, `measureReal_upperCredalRisk_gt_eq_mem_credalBadHypotheses`, `lowerCredalRisk_eq_zero_of_expectedRisk_eq_zero`, `measureReal_mem_credalBadHypotheses_le_of_aligned_training`, `measureReal_mem_credalBadHypotheses_le_of_isUniformlyCredalRealisable`, `credalRiskSpread`, `credalPACEpsilon`, `measureReal_upperCredalRisk_erm_gt_credalPACEpsilon_le`, `measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge`, `measureReal_upperCredalRisk_erm_gt_credalPACEpsilon_le_of_aligned_training`, `measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge_of_aligned_training`, `measureReal_expectedRisk_erm_gt_le_of_isUniformlyCredalRealisable`, `measureReal_upperCredalRisk_erm_gt_le_of_oscillation`, `measureReal_upperCredalRisk_erm_le_oscillation_add_ge`, `measureReal_upperCredalRisk_erm_gt_le_of_dominance` |
| Section 5 counterexamples and witnesses | `Papers/arxiv_2402_14759/CredalWitnesses.lean` | `exists_credalRealisable_not_empiricalRisk_eq_zero_counterexample`, `exists_uniformlyCredalRealisable_upperCredalRisk_eq_one_counterexample`, `exists_uniformlyCredalRealisable_nontrivial_pac_witness` |

## Formalization Notes

### Section 3.1, Eq. (9) (Hoeffding's inequality)

In Section 3.1, Eq. (9) of `arXiv:2402.14759v1`, the denominator of the exponent in Hoeffding's inequality is printed as $\sum_{i=1}^n (b_i - c_i)^2$, whereas the accompanying text specifies $a_i \le x_i \le b_i$. In `Papers/arxiv_2402_14759/Basic.lean`, `Papers.arxiv_2402_14759.measureReal_mean_ge_mean_integral_add_le_hoeffding` uses the intended interval widths $\sum_{i=1}^n (b_i - a_i)^2$.

### Section 5, Theorem 2 (`arXiv:2402.14759v1`)

In the statement of Theorem 2 (Section 5 of `arXiv:2402.14759v1`), Eq. (16) assumes existential credal realisability,
$$\exists h^* \in \mathcal{H},\, p^* \in \mathcal{P} : \mathbb{E}_{p^*}[l] = L_{p^*}(h^*) = 0,$$
while the training sample $\mathcal{D} = \{(x_i, y_i)\}_{i=1}^n$ is drawn from a distribution $\hat{p} \in \mathcal{P}$ in the credal set. Two distinct obstructions arise when bounding the worst-case credal risk $\sup_{p \in \mathcal{P}} L_p(\hat{h})$ (Eq. (17)):

1. **Failure of Eq. (15) under existential credal realisability when $\hat{p} \ne p^*$**: As discussed in the paper's own proof analysis in Section 5, when the training distribution $\hat{p} \in \mathcal{P}$ differs from the realisable distribution $p^* \in \mathcal{P}$, existential credal realisability only yields $L_{\hat{p}}(h^*) \ge \min_{p \in \mathcal{P}} L_p(h^*) = 0$, so the empirical risk $\hat{L}(\hat{h})$ of the empirical risk minimiser $\hat{h}$ need not vanish and Eq. (15) ($\mathbb{P}(\hat{h} \in B) \le \mathbb{P}(\exists h \in B : \hat{L}(h) = 0)$) does not hold under Eq. (16) alone. In Section 5, the paper introduces two strengthened conditions to restore $\hat{L}(\hat{h}) = 0$ and Eq. (15):
   - **Option 1 (aligned training distribution)**: $\hat{p} = p^* = \arg\min_{p \in \mathcal{P}} L_p(h^*)$; or
   - **Option 2 (uniform credal realisability, Eq. (18))**: $\forall p \in \mathcal{P},\, \exists h_p^* \in \mathcal{H} : L_p(h_p^*) = 0$.
2. **Irreducibility of the credal risk spread even under uniform credal realisability**: Even when strong uniform credal realisability holds ($\exists h^* \in \mathcal{H},\, \forall p \in \mathcal{P},\, L_p(h^*) = 0$, satisfying both Option 1 and Option 2), another hypothesis $h \in \mathcal{H}$ can have $L_{\hat{p}}(h) = 0$ under the training distribution $\hat{p} \in \mathcal{P}$ while having $L_p(h) = 1$ under another distribution $p \in \mathcal{P}$. Thus no $n$-vanishing upper bound on $\sup_{p \in \mathcal{P}} L_p(\hat{h})$ can hold without accounting for risk variation across $\mathcal{P}$ (for example via the credal risk spread $\Delta(\mathcal{H}, \mathcal{P}) = \sup_{h \in \mathcal{H}} (\sup_{p \in \mathcal{P}} L_p(h) - \inf_{p \in \mathcal{P}} L_p(h))$, an additive variation bound $L_p(h) - L_{\hat{p}}(h) \le \Delta$, or a multiplicative dominance bound $L_p(h) \le c L_{\hat{p}}(h)$).

**Formalized counterexamples** (`Papers/arxiv_2402_14759/CredalWitnesses.lean`, under standard Lean axioms):

- `Papers.arxiv_2402_14759.exists_credalRealisable_not_empiricalRisk_eq_zero_counterexample`: on `Bool × Bool`, with convex credal segment $\mathcal{P} = \mathrm{credalSegment}\;\delta_{(\mathrm{false}, \mathrm{false})}\;\delta_{(\mathrm{false}, \mathrm{true})}$ (`IsCredalSet 𝓟`) and $\mathcal{H} = \{\mathrm{id}\}$, existential credal realisability holds ($p^* = \delta_{(\mathrm{false}, \mathrm{false})}$, $L_{p^*}(\mathrm{id}) = 0$), yet under $\hat{p} = \delta_{(\mathrm{false}, \mathrm{true})} \in \mathcal{P}$ with $n = 1$, $\mathbb{P}_{\hat{p}^{\otimes 1}}(\hat{h}(T) \in B_{\mathcal{P}}(1/2)) = 1 > 0 = \mathbb{P}_{\hat{p}^{\otimes 1}}(\exists h \in B_{\mathcal{P}}(1/2) : \hat{L}_T(h) = 0)$.
- `Papers.arxiv_2402_14759.exists_uniformlyCredalRealisable_upperCredalRisk_eq_one_counterexample`: on `Bool × Bool`, with $\mathcal{P} = \mathrm{credalSegment}\;\delta_{(\mathrm{false}, \mathrm{false})}\;\delta_{(\mathrm{true}, \mathrm{true})}$ and $\mathcal{H} = \{\mathrm{id}, \mathrm{const}\;\mathrm{false}\}$, strong uniform credal realisability holds ($L_p(\mathrm{id}) = 0$ for all $p \in \mathcal{P}$), yet a globally valid ERM selector $\hat{h}_n$ satisfies $\mathbb{P}_{\delta_{(\mathrm{false}, \mathrm{false})}^{\otimes n}}(\sup_{p \in \mathcal{P}} L_p(\hat{h}_n(T)) > \varepsilon) = 1$ for all $n > 0$ and all $\varepsilon < 1$.

**Formalized strengthened bounds** (`Papers/arxiv_2402_14759/CredalRealisability.lean`):

- `Papers.arxiv_2402_14759.measureReal_mem_credalBadHypotheses_le_of_aligned_training` (Option 1) and `Papers.arxiv_2402_14759.measureReal_mem_credalBadHypotheses_le_of_isUniformlyCredalRealisable` (Option 2, Eq. (18));
- `Papers.arxiv_2402_14759.credalRiskSpread`, `Papers.arxiv_2402_14759.credalPACEpsilon`, `Papers.arxiv_2402_14759.measureReal_upperCredalRisk_erm_gt_credalPACEpsilon_le`, `Papers.arxiv_2402_14759.measureReal_upperCredalRisk_erm_le_credalPACEpsilon_ge`, and their aligned-training counterparts (worst-case credal PAC bound $\sup_{p \in \mathcal{P}} L_p(\hat{h}) \le \Delta(\mathcal{H}, \mathcal{P}) + (\log |\mathcal{H}| + \log(1/\delta))/n$, reducing identically to Theorem 1 when $\mathcal{P} = \{P\}$);
- `Papers.arxiv_2402_14759.measureReal_expectedRisk_erm_gt_le_of_isUniformlyCredalRealisable` (uniform training-distribution PAC bound across all $\hat{p} \in \mathcal{P}$ under Eq. (18));
- `Papers.arxiv_2402_14759.measureReal_upperCredalRisk_erm_gt_le_of_oscillation`, `Papers.arxiv_2402_14759.measureReal_upperCredalRisk_erm_le_oscillation_add_ge`, and `Papers.arxiv_2402_14759.measureReal_upperCredalRisk_erm_gt_le_of_dominance` (worst-case credal risk PAC bounds under additive variation $\Delta$ or multiplicative dominance $c$).

## Source & Attribution

- **Title**: *Generalising realisability in statistical learning theory under epistemic uncertainty*
- **Author(s)**: Fabio Cuzzolin
- **Copyright**: Copyright © 2024 Fabio Cuzzolin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14759 (`arXiv:2402.14759v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
