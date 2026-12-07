# Classifying Words with 3-sort Automata (`arXiv:2401.01314`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Classifying Words with 3-sort Automata*
- **Author(s)**: Tomasz Jastrząb, Frédéric Lardeux, Eric Monfroy
- **Copyright**: Copyright © 2024 Tomasz Jastrząb, Frédéric Lardeux, Eric Monfroy
- **Source**: https://arxiv.org/abs/2401.01314 (`arXiv:2401.01314v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, propositional SAT/CNF inference models,
`(k + 2)`-state extension-reduction equivalence, weighted-frequency and probabilistic automaton
transformations, probabilistic word classifiers, worked example, and binary evaluation metrics from
Jastrząb, Lardeux, and Monfroy, *Classifying Words with 3-sort Automata* (`arXiv:2401.01314`).

All Lean 4 declarations live inside `namespace Papers.arxiv_2401_01314`, re-exported by
`Papers/arxiv_2401_01314.lean`, and build directly on `Mathlib.Computability.NFA` (`NFA`,
`NFA.Path`), `Cslib.Computability.Automata.NA.Basic` (`NA.FinAcc`), and
`CslibFrontier.Logics.Propositional.CNF` (`Cslib.Logic.PL.CNF`).

**Scope note on Section 4 experiments:** Section 4 of `arXiv:2401.01314` (`main.tex:915-1122`)
reports empirical benchmarks on WaltzDB biological sequences and synthetic regular-expression
datasets (Tables 1–4 and Figures 4–6). Those empirical experimental measurements are outside the
scope of deductive formalization; all mathematical definitions and identities in Section 4
(Equations (32)–(33), range bounds, perfection characterizations, and the F1 harmonic-mean identity)
are formalized and proved.

## Module Architecture

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2401_01314.Defs` | §§2.1, 2.4, 3.1–3.3 | `ThreeSortNFA` (Def. 1), `Cslib` `NA.FinAcc` bridges, `Sample`, prefixes/suffixes, suffix cover `Ω`, preorder `≽`, ILS fitness, computable physical path enumeration `pathFinset` & `pathOcc` with Kirchhoff flow balance, `WeightConfig`, `ThreeSortNWFFA` (Def. 2), `ThreeSortNPFA` (Def. 3). |
| `Papers.arxiv_2401_01314.CNFHelpers` | §§2.2–2.3 | `automatonOfBoolVars`, `CoreConstraints` (Eqs. (1)–(5)), path reachability characterizations (Eqs. (6)–(11)), Tseitin CNF combinators over `Cslib.Logic.PL.CNF`, shared CNF blocks, and counterexample for literal Eq. (7). |
| `Papers.arxiv_2401_01314.InferenceModels` | §2.4 | Explicit CNF models `P_k` (`prefixModelCNF`, `O(σ k²)`), `S_k` (`suffixModelCNF`, `O(σ k³)`), and `H_k` (`hybridModelCNF`) with soundness, completeness, clause bounds, ILS fitness link, suffix preorder proofs, and joint non-vacuity witness. |
| `Papers.arxiv_2401_01314.ExtensionReduction` | §2.5 | `k`-to-`(k + 2)` extension (`extendToKPlusTwo`) and reduction (`reduceToK`), Constraints (12)–(31), exact language preservation, biconditional consistency equivalence, quadratic extended CNF model (`extendedModelCNF`), and counterexample for the literal universal duplication biconditional. |
| `Papers.arxiv_2401_01314.WeightedProbabilistic` | §§3.1–3.3 | Physical-path counting functions `φ`, `toNWFFA` (`3NFA → 3_NWFFA`), weighted Kirchhoff flow conservation, `toNPFA` (`3_NWFFA → 3_NPFA`), scale invariance, substochasticity, exact stochasticity characterization, and counterexamples for literal Def. 3 parenthesization and zero-denominator sink states. |
| `Papers.arxiv_2401_01314.Classifiers` | §§3.4, 4 | Path scores, the four classifiers `C_MM`, `C_MA`, `C_SM`, `C_SA`, unit-interval bounds, ordering hierarchy, unique-path collapse, substochastic path-mass bound, exact rational verification of the worked example (`w = abb`), and Section 4 `ConfusionMatrix` metrics (Eqs. (32)–(33)). |

## Paper-to-Lean Mapping

All declarations below are in `namespace Papers.arxiv_2401_01314`.

| Paper Item (`main.tex`) | Lean 4 Declaration(s) |
| :--- | :--- |
| Definition 1: `3NFA` (`main.tex:301-307`), `L(A)_A`, `L(A)_R`, non-ambiguity | `ThreeSortNFA`, `ThreeSortNFA.acceptLanguage`, `ThreeSortNFA.rejectLanguage`, `ThreeSortNFA.IsNonAmbiguous`, `isNonAmbiguous_of_deterministic`, `sinkCounterexampleNFA_isNonAmbiguous`, `ThreeSortNFA.toAcceptNA`, `ThreeSortNFA.toRejectNA`, `ThreeSortNFA.language_toAcceptNA`, `ThreeSortNFA.language_toRejectNA` |
| Sample `S = (S⁺, S⁻)`, consistency, `Pref`, `Suf`, `Ω(v)`, `≽`, ILS fitness (`main.tex:309-313, 430-438`) | `Sample`, `Sample.IsConsistent`, `Sample.prefixes`, `Sample.suffixes`, `Sample.suffixCover`, `Sample.suffixGe`, `Sample.ilsFitness`, `suffixGe_refl`, `suffixGe_trans`, `suffixGe_total` |
| Section 2.2: Core propositional model, Constraints (1)–(5) (`main.tex:340-375`) | `automatonOfBoolVars`, `CoreConstraints`, `coreConstraints_iff_isConsistent`, `coreModelCNF`, `eval_coreModelCNF_sound`, `eval_coreModelCNF_complete` |
| Section 2.3: Path equations (6)–(11) (`main.tex:377-416`) | `pathReach_nil_iff`, `pathReach_singleton_iff`, `pathReach_append_singleton_iff`, `pathReach_cons_iff`, `pathReach_append_iff`, `prefixStepCNF`, `suffixStepCNF` |
| Section 2.4: Prefix model `P_k` (`O(σ k²)`) (`main.tex:424`) | `PrefixVar`, `prefixModelCNF`, `prefixModelCNF_satisfiable_iff`, `prefixModelCNF_length_le` |
| Section 2.4: Suffix model `S_k` (`O(σ k³)`) (`main.tex:425`) | `SuffixVar`, `suffixModelCNF`, `suffixModelCNF_satisfiable_iff`, `suffixModelCNF_length_le` |
| Section 2.4: Hybrid model `H_k` & ILS fitness (`main.tex:419-439`) | `HybridVar`, `hybridJoinCNF`, `hybridPathBuildCNF`, `hybridModelCNF`, `hybridModelCNF_satisfiable_iff`, `hybridModelCNF_length_le`, `hybridPathBuildCNF_length_le_ilsFitness`, `inference_models_nonvacuous` |
| Section 2.5: `(k + 2)` extension, Constraints (12)–(31), reduction (`main.tex:442-578`) | `embedState`, `accSink`, `rejSink`, `extendToKPlusTwo`, `NoOutgoingSinks`, `IsValidExtended3NFA`, `reduceToK`, `extendToKPlusTwo_acceptLanguage`, `extendToKPlusTwo_rejectLanguage`, `sinkReach_cons_iff`, `sinkReach_append_iff`, `extendToKPlusTwo_isValidExtended`, `reduceToK_isConsistent`, `exists_consistent_k_iff_exists_validExtended` |
| Section 2.5: Quadratic `O(σ (k + 2)²)` extended CNF model (`main.tex:442, 494-578`) | `ExtVar`, `sinkSuffixStepCNF`, `fsCoverCNF`, `extendedModelCNF`, `extendedModelCNF_satisfiable_iff`, `extendedModelCNF_length_le` |
| Section 3.1: Physical paths `Π_{w, q₁, q₂}` & occurrences `occ(p)` (`main.tex:660-686`) | `pathFinset`, `mem_pathFinset`, `pathFinset_nonempty_iff_mem_evalFrom`, `pathOcc`, `sum_pathOcc_eq_length`, `pathOcc_flow_balance` |
| Definition 2 & Section 3.2: `3_NWFFA` & `3NFA → 3_NWFFA` (`main.tex:596-734`) | `WeightConfig`, `ThreeSortNWFFA`, `finalPathCount`, `card_sigma_pathFinset_eq_finalPathCount`, `transPathOccSum`, `freqFinal*`, `freqTrans*`, `toNWFFA`, `toNWFFA_pos_flow_conservation` |
| Definition 3 & Section 3.3: `3_NPFA` & `3_NWFFA → 3_NPFA` (`main.tex:741-885`) | `ThreeSortNPFA`, `ThreeSortNPFA.InUnitInterval`, `ThreeSortNPFA.IsStochastic`, `ThreeSortNPFA.IsSubstochastic`, `posDenom`, `negDenom`, `toNPFA`, `toNPFA_inUnitInterval`, `toNPFA_pos_sum_eq_one_of_pos`, `toNPFA_neg_sum_eq_one_of_pos`, `toNPFA_isSubstochastic`, `toNPFA_isStochastic_iff`, `toNPFA_scale_pos_invariant` |
| Section 3.4: Classifiers `C_MM`, `C_MA`, `C_SM`, `C_SA` (`main.tex:894-903`) | `mulPathScore`, `sumPathScore`, `mulPathScore_le_sumPathScore`, `allPaths`, `scoreMM`, `scoreMA`, `scoreSM`, `scoreSA`, `posScore*`, `negScore*`, `classifiesPos*`, `score*_mem_Icc`, `scoreMA_le_scoreMM`, `scoreSA_le_scoreSM`, `scoreMM_le_scoreSM`, `scoreMA_le_scoreSA`, `scoreMA_eq_scoreMM_of_card_eq_one`, `scoreSA_eq_scoreSM_of_card_eq_one`, `sum_mulPathScore_le_one` |
| Section 3.4: Worked example on `w = abb` (`main.tex:905-912`) | `workedExampleWord`, `workedExampleNPFA`, `workedExampleNPFA_stochastic`, `workedExample_scores`, `workedExample_all_reject_and_margins` |
| Section 4: Accuracy and F1-score, Eqs. (32)–(33) (`main.tex:971-977, 1008`) | `ConfusionMatrix`, `ConfusionMatrix.accuracy`, `ConfusionMatrix.f1Score`, `ConfusionMatrix.precision`, `ConfusionMatrix.recallScore`, `ConfusionMatrix.accuracy_mem_Icc`, `ConfusionMatrix.f1Score_mem_Icc`, `ConfusionMatrix.f1Score_eq_harmonicMean_precision_recall`, `ConfusionMatrix.accuracy_eq_one_iff`, `ConfusionMatrix.f1Score_eq_one_iff` |

## Formalization Notes

During formalization of `arXiv:2401.01314`, four minor literal formulation discrepancies in the
compiled LaTeX source (`main.tex`) were identified and resolved with
both compiling counterexamples under the standard Lean axioms and sharp repairs:

1. **Empty-word reachability equation (Equation (7), `main.tex:387`):** The displayed formula
   `\rho_{\lambda, q_i, q_j} = \text{True}` is quantified over all `(i, j) ∈ K²`, rather than the
   diagonal `i = j` (Kronecker delta). Taken literally, combining `\rho_{\lambda, q_1, q_j} = True`
   for all `j` with the prefix-split conjunction `(\rho_{u, q_1, q_j} ∧ \rho_{v, q_j, q_i})`
   forces every non-empty word to reach accepting states from arbitrary intermediate states, making
   the core+path system unsatisfiable on realizable 2-state samples.
   - **Counterexample witness:** `Papers.arxiv_2401_01314.literal_pathLambda_unsatisfiable`
     (together with realizability witness
     `Papers.arxiv_2401_01314.exists_consistent_pathLambdaCounterexampleSample`).
   - **Repair used:** Kronecker delta `q_i = q_j` (`pathReach_nil_iff`, `pathReach_append_iff`).

2. **Incoming-transition duplication in the `k`-to-`(k + 2)` extension (`main.tex:461`):** The
   prose specifies duplicating incoming transitions of accepting states `q_j ∈ F₊` to `q_{k+1}`
   via the universal biconditional `\forall q_j \in F_+, \delta(a, q_i, q_j) \leftrightarrow
   \delta'(a, q_i, q_{k+1})` (and symmetrically for `F₋` and `q_{k+2}`). Whenever `|F₊| ≥ 2` and
   two accepting states disagree on whether an incoming `(a, q_i)` edge is present, no truth value
   for `\delta'(a, q_i, q_{k+1})` can satisfy the biconditional for both states simultaneously.
   - **Counterexample witness:**
     `Papers.arxiv_2401_01314.literal_duplication_biconditional_inconsistent` (on the consistent
     3-state `3NFA` verified by `Papers.arxiv_2401_01314.dupCounterexampleNFA_consistent`).
   - **Repair used:** Existential disjunction
     `\delta'(a, q_i, q_{k+1}) ↔ ∃ q_j ∈ F₊, \delta(a, q_i, q_j)` (`extendToKPlusTwo`), which
     yields exact non-empty language preservation (`extendToKPlusTwo_acceptLanguage`,
     `extendToKPlusTwo_rejectLanguage`) and the full consistency equivalence
     (`exists_consistent_k_iff_exists_validExtended`).

3. **Sum-to-1 parenthesization in Definition 3 (`main.tex:772-776`):** The displayed normalization
   condition places the final-state probability `\Gamma_{(f,\pm)}(q)` inside the double sum over
   `(q', s) ∈ Q × Σ`, evaluating algebraically to
   `(\sum_{q', s} \Gamma_{(\delta,\pm)}(q, s, q')) + |Q|·|Σ|·\Gamma_{(f,\pm)}(q)` rather than
   `\Gamma_{(f,\pm)}(q) + \sum_{q', s} \Gamma_{(\delta,\pm)}(q, s, q') = 1`. Whenever
   `|Q|·|Σ| > 1` and `\Gamma_{(f,\pm)}(q) > 0`, the probabilities constructed in Section 3.3
   (`main.tex:809-884`) satisfy the unparenthesized sum-to-1 law and strictly exceed `1` under the
   literal parenthesization.
   - **Counterexample witness:** `Papers.arxiv_2401_01314.literal_def3_pos_sum_eq` and
     `Papers.arxiv_2401_01314.literal_def3_violated_by_section33`.
   - **Repair used:** `ThreeSortNPFA.IsStochastic` places `finalPosProb q` / `finalNegProb q`
     outside the double sum over `(q', s)`.

4. **Zero-denominator / inactive states in Section 3.3 normalization (`main.tex:809-884`):** Even
   with the repaired sum-to-1 condition, the Section 3.3 normalization divides by the total
   positive (resp. negative) outgoing + final weight at each state `q`. On a consistent `3NFA`
   containing a rejecting sink state `q_r ∈ F₋` with no outgoing transitions (or any state
   unreached by positive words), the positive denominator `posDenom` vanishes at `q_r`, so the
   normalized probabilities sum to `0` rather than `1` at `q_r`.
   - **Counterexample witness:** `Papers.arxiv_2401_01314.section33_not_stochastic_at_reject_sink`
     (on the consistent 2-state `3NFA` verified by
     `Papers.arxiv_2401_01314.sinkCounterexample_consistent`).
   - **Repair used:** Unconditional substochasticity (`toNPFA_isSubstochastic`), exact sum-to-1 at
     every active state (`toNPFA_pos_sum_eq_one_of_pos`, `toNPFA_neg_sum_eq_one_of_pos`), and the
     necessary-and-sufficient stochasticity characterization `toNPFA_isStochastic_iff`.
