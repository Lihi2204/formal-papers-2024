# Limiting Behavior of a Kindness Model (`arXiv:2402.02579`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Nicolas Lanchier and Max Mercer, *Limiting behavior of a kindness model*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Nicolas Lanchier and Max Mercer, *Limiting behavior of a kindness model*, `arXiv:2402.02579` (`kindness.tex`).

- **Non-degeneracy hypothesis (`[Nontrivial V]`, `|V| ≥ 2`)**: In `kindness.tex`, the finite connected graph $G = (V, E)$ is implicitly assumed to have at least two vertices so that every vertex has at least one neighbor and the edge set is nonempty (on a one-vertex graph there are no edges, no interactions occur, and $\xi_t \equiv \xi_0$ does not converge to $\pm \mathbf{1}_V$). The formalization makes this `[Nontrivial V]` hypothesis explicit in Theorem 1 (`kindness_limiting_behavior`), Lemma 3 (`ae_tendsto_kindnessProcess_pure`, `ae_tendsto_embeddedKindness_pure`, `ae_tendsto_discreteTotalKindness_endpoints`), Lemma 4 (`exists_adj_mul_le_one_sub_of_lt_exitTime`, `exists_adj_mul_le_one_sub_of_configSum_mem_Icc`), and Lemma 7 (`exists_exp_decay_hitLower_lt_hitUpper`, `exists_exp_decay_hitLower_lt_hitUpper_uniform`, `prob_hitLower_lt_hitUpper_le_of_bounds`), alongside the sensitivity bounds $\mu_-, \mu_+ \in [0, 1]$ stated in Section 1 of the paper.

## Source & Attribution

- **Title**: *Limiting behavior of a kindness model*
- **Author(s)**: Nicolas Lanchier, Max Mercer
- **Copyright**: Copyright © 2024 Nicolas Lanchier, Max Mercer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02579 (`arXiv:2402.02579v1`, staged LaTeX source `kindness.tex`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (together with [`Papers/arxiv-2402.02579.lean`](Papers/arxiv_2402_02579/) and companion `README.md` files) are an AI-generated mathematical formalization adapted from the source preprint, translating its definitions, lemmas, theorem, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

Every definition, intermediate lemma (Lemmas 2–7), and main result (Theorem 1) in `kindness.tex` is formalized in Lean 4 with zero `sorry`s, zero external axioms, and zero open-conjecture assumptions on canonical `Mathlib` and `TauCeti` carriers (`SimpleGraph`, `MeasureTheory.Measure`, `MeasureTheory.Submartingale`, `MeasureTheory.Supermartingale`, `MeasureTheory.hittingAfter`, `MeasureTheory.stoppedProcess`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.poissonMeasure`, and `TauCeti.Probability` renewal processes).

- Umbrella module: [`Papers/arxiv-2402.02579.lean`](Papers/arxiv_2402_02579/) (`'Papers.arxiv_2402_02579'`).

| Module | Source section (`kindness.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2402_02579/Defs.lean) | Section 1 (lines 73–93), Section 2 Lemma 2, Lemma 4, Lemma 5, Lemma 6 | `kindProb`, `unkindProb`, `kindUpdate`, `unkindUpdate`, `pureKind`, `pureUnkind`, `configSum`, `edgeDrift`, `edgeDisagreementSum`, `totalDrift`, `exists_adj_mul_le_one_sub_of_configSum_mem_Icc`, `edgeExpTilt`, `totalExpTilt`, `totalExpTilt_nonpos`, `log_moment_bounds_of_lt_exp`, `eventually_nhdsWithin_Ioi_one_log_moment_bounds` |
| [`GraphicalSpace.lean`](Papers/arxiv_2402_02579/GraphicalSpace.lean) | Section 1 (lines 71–94) & Section 2 (lines 255–261) | `DartChoice`, `KindnessMarks`, `KindnessSample`, `uniformNegOneOne`, `initConfigMeasure`, `dartChoiceMeasure`, `unitMarkMeasure`, `kindnessMarksMeasure`, `clockStreamMeasure`, `kindnessMeasure`, `initialKindness`, `integral_rpow_neg_sum_initialKindness`, `networkJumpCount`, `edgeActivationCount`, `hasLaw_networkJumpCount_poissonMeasure`, `hasLaw_edgeActivationCount_poissonMeasure`, `ae_tendsto_networkJumpCount_atTop` |
| [`Subordination.lean`](Papers/arxiv_2402_02579/Subordination.lean) | Section 1 & Section 2 (continuous-time Poisson subordination, filtrations, hitting times, and martingale/drift bridges) | `marksPrefix`, `stepPair`, `marksFiltration`, `indepFun_marksPrefix_stepPair`, `IsMarksPrefixProcess`, `subordinateProcess`, `kindnessFiltration`, `stoppedProcess_hittingAfter_subordinateProcess`, `isStoppingTime_hittingAfter_subordinateProcess`, `IsMarksPrefixProcess.submartingale_subordinateProcess`, `IsMarksPrefixProcess.supermartingale_subordinateProcess` |
| [`Martingale.lean`](Papers/arxiv_2402_02579/Martingale.lean) | Section 1 (lines 74–94) & Section 2 Lemma 2, Lemma 4, Lemma 5 | `kindnessStep`, `embeddedKindness`, `kindnessProcess`, `discreteTotalKindness`, `totalKindness`, `hitLowerTime`, `hitUpperTime`, `exitTime`, `stoppedTotalKindness`, `discreteTotalKindness_submartingale`, `totalKindness_submartingale`, `exists_adj_mul_le_one_sub_of_lt_exitTime`, `stoppedTilt_supermartingale`, `exists_rpow_neg_stoppedTotalKindness_supermartingale` |
| [`Convergence.lean`](Papers/arxiv_2402_02579/Convergence.lean) | Section 2 Lemma 3 (lines 140–162) | `ae_tendsto_discreteTotalKindness_endpoints`, `ae_tendsto_embeddedKindness_pure`, `ae_tendsto_kindnessProcess_pure`, `ae_exitTime_lt_top` |
| [`MainTheorem.lean`](Papers/arxiv_2402_02579/MainTheorem.lean) | Section 1 Theorem 1 (lines 94–101) & Section 2 Lemma 7 (lines 250–284) | `exitTime_eq_min`, `prob_hitLower_lt_hitUpper_le_of_bounds`, `exists_exp_decay_hitLower_lt_hitUpper_uniform`, `exists_exp_decay_hitLower_lt_hitUpper`, `kindness_limiting_behavior`, `tendsto_exp_decay_bound_atTop_zero`, `kindness_limiting_behavior_complete_fin3`, `totalDrift_eq_zero_of_eq` |
