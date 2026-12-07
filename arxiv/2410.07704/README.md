# A Generalization Result for Convergence in Learning-to-Optimize (`arXiv:2410.07704v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, Polish-space measurability theorems,
variational Kurdyka–Łojasiewicz convergence results, sharpness examples, and Catoni PAC-Bayesian
convergence generalization theorem from Michael Sucker and Peter Ochs, *"A Generalization Result
for Convergence in Learning-to-Optimize"* (`arXiv:2410.07704v2`).

## Source & Attribution

- **Title**: *A Generalization Result for Convergence in Learning-to-Optimize*
- **Author(s)**: Michael Sucker, Peter Ochs
- **Copyright**: Copyright © 2024 Michael Sucker, Peter Ochs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07704 (`arXiv:2410.07704v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Reusable Mathematical Infrastructure (`PaperLib`)

- `PaperLib/Probability/PacBayes/Catoni.lean`: Catoni's scalar comparison function
  `catoniPhi`, its real and `WithTop ℝ` inverses `catoniPhiInv` and `catoniPhiInvTop`, convexity,
  strict monotonicity, `a → 0⁺` convergence, and Catoni's PAC-Bayes inequality (`pacBayes_catoni`,
  `pacBayes_catoni_top`, `pacBayes_catoni_outer`).
- `PaperLib/MeasureTheory/Constructions/ClosedGraphMeasurability.lean`: closedness of compact
  lower preimages, Effros measurability and measurable effective domain of closed-graph and
  outer-semicontinuous correspondences into $\sigma$-compact Polish spaces, and
  Kuratowski–Ryll–Nardzewski measurable selection on effective domains
  (`exists_measurable_mem_dom_of_isClosed_graph`).

### Paper Formalization (`Papers/arxiv_2410_07704/`)

- `Papers/arxiv_2410_07704.lean`: top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2410_07704/Defs.lean`: Polish probability spaces (`IsPolishProbSpace`), absolutely
  continuous posteriors (`absContProbMeasures`), parametric algorithmic updates (`iterState`),
  `IsAlgorithmMeasurable`, product/conditional trajectory probability laws (`randSeqMeasure`,
  `trajGivenHPMeasure`, `jointParamTrajGivenHMeasure`, `dataMeasure`), extended-real calculus,
  set-valued outer limits (`outerLimit`) and measurability (`IsMeasurableSetValued`),
  regular/limiting/partial subdifferentials, Kurdyka–Łojasiewicz predicates (`HasPaperKLAt`,
  `IsPaperKLFunction`), `IsNonsmoothLoss`, and trajectory events (`setCrit`, `critSection`,
  `setConv`, `setDesc`, `setErr`, `setBoundTilde`, `setBound`, `setGood`).
- `Papers/arxiv_2410_07704/MarkovGeneralization.lean`: scoped probability-measure instances,
  initial and Markov transition marginals for `trajGivenHPMeasure`, Fubini disintegration of
  `jointParamTrajGivenHMeasure`, conditional point-mass product identity
  `dirac_prod_trajGivenHPMeasure_real_eq_trajEventProb`, and Catoni's PAC-Bayes trajectory
  generalization theorem (`thm_gen_property_trajectory`, `_top`, `_absCont`, `_outer`, `_polish`).
- `Papers/arxiv_2410_07704/VariationalConvergence.lean`: Appendix A subdifferential and KL
  calculus (`mem_regularSubdiff_iff_inner`, `mem_limitingSubdiff_iff_seq`,
  `hasPaperKLAt_iff_ereal_edist`), the Attouch–Bolte–Svaiter KL descent convergence theorem
  (`thm_convergence_to_stationary_point`, `thm_convergence_to_stationary_point_finite_length`),
  Bolzano–Weierstrass subsequence extraction (`exists_subseq_tendsto_of_mem_setBoundTilde`), and
  sharp Appendix B examples (`example_violation_of_boundedness_sharp` and
  `example_violation_of_relative_error_sharp`).
- `Papers/arxiv_2410_07704/Measurability.lean`: closedness of `setCrit`
  (`lem_stationary_points_closed`), Polish-space Borel measurability of `setConv`, `setDesc`,
  `setErr`, `setBound`, and `setGood`, correspondence measurability
  (`lem_closed_valued_and_measurable`, `isMeasurableSetValued_partialSubdiff`), and measurable
  subgradient selection (`cor_existence_measurable_selection`,
  `cor_existence_measurable_selection_global`).
- `Papers/arxiv_2410_07704/MainTheorem.lean`: `cor_inclusion_of_sets` (`setGood ℓ v ⊆ setConv ℓ`),
  `measure_setGood_le_setConv`, the main PAC-Bayesian convergence theorem
  (`thm_convergence_C1_functions`, `_setGood`, `_exists`, `_top`, `_absCont`, `_outer`,
  `_polish`), Remark 7.7 gap and large-sample limit theorems
  (`jointParamTraj_setConv_eq_setGood_add_diff`, `strictSubset_setGood_setConv_witnessLoss`,
  `tendsto_catoni_conv_lower_bound_atTop_N`, `catoni_linear_approx_sign_lt`), and joint
  non-vacuity witnesses (`exists_nontrivial_l2o_convergence_witness`,
  `nonvacuity_thm_convergence_C1_functions_polish`).

Section 8 numerical benchmarks and Appendices G–I neural-network architecture diagrams contain
empirical implementation descriptions without mathematical theorems.

## TeX-to-Lean Correspondence

| TeX Item | Location | Lean Declarations |
|---|---|---|
| Assumption 6.1 | `sections/prelim.tex:L14-16` | `IsPolishProbSpace`, `IsPolishProbSpace.polish_and_borel_trajSpace` |
| Assumption 6.2 | `sections/prelim.tex:L21-23` | `IsAlgorithmMeasurable`, `nonvacuity_isAlgorithmMeasurable` |
| Theorem 6.3 | `sections/prelim.tex:L35-42` | `thm_gen_property_trajectory`, `thm_gen_property_trajectory_top`, `thm_gen_property_trajectory_absCont`, `thm_gen_property_trajectory_outer`, `thm_gen_property_trajectory_polish` |
| Definition 6.4 (critical point) | `sections/prelim.tex:L46-48` | `IsCriticalPoint` |
| Theorem 6.5 | `sections/prelim.tex:L50-59` | `thm_convergence_to_stationary_point`, `thm_convergence_to_stationary_point_finite_length` |
| Assumption 6.7 | `sections/prelim.tex:L69-71` | `IsNonsmoothLoss`, `continuousOn_toReal_effDom_iff`, `isNonsmoothLoss_witnessLoss` |
| Lemma 7.1 | `sections/theory.tex:L12-19` | `lem_convergent_sequences_are_measurable`, `lem_convergent_sequences_are_measurable_of_isClosed` |
| Lemma 7.2 | `sections/theory.tex:L25-33` | `lem_measurability_suff_desc_cond`, `mem_setDesc_iff_ereal` |
| Lemma 7.3 | `sections/theory.tex:L39-47` | `lem_measurability_relative_error_condition` |
| Lemma 7.4 | `sections/theory.tex:L52-59` | `lem_bounded_sequences_are_measurable`, `measurableSet_setBoundTilde` |
| Corollary 7.5 | `sections/theory.tex:L66-71` | `cor_inclusion_of_sets`, `setGood_subset_setConv`, `measure_setGood_le_setConv` |
| Theorem 7.6 | `sections/theory.tex:L83-92` | `thm_convergence_C1_functions`, `thm_convergence_C1_functions_setGood`, `thm_convergence_C1_functions_exists`, `thm_convergence_C1_functions_top`, `thm_convergence_C1_functions_absCont`, `thm_convergence_C1_functions_outer`, `thm_convergence_C1_functions_polish`, `nonvacuity_thm_convergence_C1_functions_polish` |
| Definition 10.1 (regular & limiting subdifferentials) | `sections/appendix.tex:L23-34` | `regularSubdiff`, `limitingSubdiff`, `mem_regularSubdiff_iff_inner`, `mem_limitingSubdiff_iff_seq` |
| Definition 10.2 (KL property & KL function) | `sections/appendix.tex:L37-51` | `HasPaperKLAt`, `IsPaperKLFunction`, `hasPaperKLAt_iff_ereal_edist` |
| Example 11.1 (violation of boundedness) | `sections/appendix.tex:L56-76` | `harmonicState`, `expNegLoss`, `harmonicState_suff_desc`, `harmonicState_rel_err`, `not_isBounded_harmonicState`, `not_exists_tendsto_harmonicState`, `example_violation_of_boundedness_sharp` |
| Example 11.2 (violation of relative error) | `sections/appendix.tex:L78-92` | `quadBowlLoss`, `partialStepSeq`, `partialStepSeq_suff_desc`, `not_relErr_partialStepSeq`, `tendsto_partialStepSeq`, `not_isCriticalPoint_partialStepSeq_limit`, `example_violation_of_relative_error_sharp` |
| Lemma 12.1 | `sections/appendix.tex:L96-98` | `lem_stationary_points_closed` |
| Definition 14.1 (measurable set-valued map) | `sections/appendix.tex:L212-214` | `IsMeasurableSetValued`, `isMeasurableSetValued_iff_isEffrosMeasurable` |
| Lemma 14.2 | `sections/appendix.tex:L216-218` | `lem_closed_valued_and_measurable`, `isMeasurableSetValued_partialSubdiff` |
| Corollary 14.3 | `sections/appendix.tex:L223-225` | `cor_existence_measurable_selection`, `cor_existence_measurable_selection_global` |

## Formalization Notes

### Verification of Numbered Claims

All numbered theorems, lemmas, and corollaries in `arXiv:2410.07704v2` hold mathematically as
stated under their standing Polish/Borel probability, measurability, nonsmooth loss, and
Kurdyka–Łojasiewicz assumptions.

### Extended-Real, Subdifferential, and Measure-Theoretic Conventions

- **Finite vs. extended KL divergence and outer probability (`Theorem 6.3`, `Theorem 7.6`)**:
  In `MarkovGeneralization.lean` and `MainTheorem.lean`, both the real-valued finite-KL bounds
  (`thm_gen_property_trajectory`, `thm_convergence_C1_functions`) and the unconditional
  `WithTop ℝ` (`_top`), absolutely continuous posterior `M_1(P_H)` (`_absCont`), Polish-space
  (`_polish`), and outer-measure (`_outer`) forms are proved via `catoniPhiInvTop` (mapping
  `+∞ ↦ (1 - exp(-a))⁻¹`).
- **Subdifferential distance at empty fibers (`Definition 10.2`)**:
  In `HasPaperKLAt`, `Metric.infDist 0 (limitingSubdiff f x)` is guarded by
  `(limitingSubdiff f x).Nonempty`; `hasPaperKLAt_iff_ereal_edist` proves exact equivalence to
  the unguarded extended-real infimum over `limitingSubdiff f x` in `EReal` where
  `dist(0, ∅) = +∞ = ⊤`.
- **Coordinate order and effective domain of measurable selections (`Lemma 7.3`, `Corollary 14.3`)**:
  Matching `sections/theory.tex:L38` and `sections/appendix.tex:L241-243`,
  `partialSubdiff ℓ` has domain `ℝ^d × ℝ^q` (`(z, p)` order), `cor_existence_measurable_selection`
  constructs a measurable selection `v : dom (partialSubdiff ℓ) → ℝ^d`, and
  `cor_existence_measurable_selection_global` provides its global measurable extension via
  `extendSubdiffSel`.

### Appendix B Sharpness and Remark 7.7(iii) Asymptotics

- **Isolating single violated hypotheses (`Examples 11.1–11.2`)**:
  `example_violation_of_boundedness_sharp` proves that `harmonicState` on `expNegLoss` satisfies
  every hypothesis of `thm_convergence_to_stationary_point` (including relative error with `b = 1`
  in `harmonicState_rel_err`) except boundedness and diverges (`not_exists_tendsto_harmonicState`).
  `example_violation_of_relative_error_sharp` proves that `partialStepSeq z₀` (`z₀ 1 ≠ 0`) on
  `quadBowlLoss` satisfies every hypothesis except relative error (`not_relErr_partialStepSeq`)
  and converges to a non-critical point (`not_isCriticalPoint_partialStepSeq_limit`).
- **Heuristic sign in `Remark 7.7(iii)` (`sections/theory.tex:L112-119`)**:
  When linearizing `1 - Φ_{λ/N}⁻¹((1 - pGood) + c / λ)` for `c = D_KL(ρ ‖ P_H) + log(1 / ε)`,
  the exact large-`N` limit proved in `tendsto_catoni_conv_lower_bound_atTop_N` is
  `pGood - c / λ` (with a minus sign on the complexity penalty rather than the `+` printed in the
  informal remark; see `catoni_linear_approx_sign_lt`).
