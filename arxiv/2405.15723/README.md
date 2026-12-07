# Bisimulation Learning (`arXiv:2405.15723v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alessandro Abate, Mirco Giacobbe, and Yannik Schnitzer, *Bisimulation Learning* (`arXiv:2405.15723v1`).

Every formal mathematical definition, lemma, theorem, remark, and theoretical counterexample/case study from Sections 2, 3, 4, and 5.2.4 of the source paper is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. The empirical runtime benchmarks in Section 5.1 and Sections 5.2.1–5.2.3 (Tables 1–2, measuring Z3, nuXmv, Ultimate, and CPAChecker execution times) are computational experiments outside the scope of formal proof.

## Source & Attribution

- **Title**: *Bisimulation Learning*
- **Author(s)**: Alessandro Abate, Mirco Giacobbe, Yannik Schnitzer
- **Copyright**: Copyright © 2024 Alessandro Abate, Mirco Giacobbe, Yannik Schnitzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15723v1 (`arXiv:2405.15723v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2405_15723` and are re-exported by `Papers/arxiv_2405_15723.lean`:

- `Papers/arxiv_2405_15723/TransitionSystem.lean`: Non-blocking and deterministic transition systems, labelled transition systems, infinite/finite trajectories, partitions, divergence-sensitivity, quotients, stutter-insensitive and strong bisimulations, bridges to `Cslib.LTS` (`toLTS`, `isDeterministic_iff_toLTS_deterministic`, `isTrajectory_iff_omegaExecution`, `IsStrongBisimulation`), and **Lemmas 1–2**.
- `Papers/arxiv_2405_15723/ModelChecking.lean`: $\mathrm{LTL}_{\setminus \bigcirc}$ syntax and semantics (`top`, `atom`, `and`, `not`, `untilOp`, `eventually`, `globally`), block-boundary stutter equivalence and stutter-invariance, general Baier–Katoen preservation for divergence-sensitive stutter-insensitive bisimulations, **Theorem 1**, and **Remark 1** (Figure 4).
- `Papers/arxiv_2405_15723/WellFoundedBisimulation.lean`: **Theorem 2** and its converse characterization, **Remark 3** (strong bisimulations via constant ranking functions and an infinite-state separation example), **Definition 7**, **Theorem 3**, **Remark 4** (completeness converse), and Section 4.1 CEGIS learner–verifier soundness, counterexample novelty, and finite-state termination bound.
- `Papers/arxiv_2405_15723/DecisionTree.lean`: **Definition 8** (`BDTTemplate`), semantic bridge to `Cslib.DecisionTree`, Equation (8) threshold labelling, label-preserving top-node BDT constructions (`obsTree`, `taggedObsTree`), and single-layer template enlargement (`enlarge`).
- `Papers/arxiv_2405_15723/Examples.lean`: Section 2 (Figure 1) & Section 4.2 (Figure 8) infinite-state Euclidean algorithm on $\mathbb{Z} \times \mathbb{Z}$ (certified 3-class bisimulation and exact conditional termination precondition) and Section 5.2.4 countdown impossibility theorem (no finite stutter-insensitive bisimulation or finite classifier exists).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2405_15723` |
| :--- | :--- |
| Section 2 & Figure 1 (`fig:euclid`, L195–248) | `euclidTS`, `euclidBDT`, `euclidClassifier`, `euclidQuotStep`, `euclidRank`, `euclid_verifier_unsat`, `euclid_isStutterInsensitiveBisimulation`, `euclid_terminates_iff` |
| Definition 1 (`def:ts`, L286–300) | `TransitionSystem`, `TransitionSystem.IsDeterministic`, `LabelledTransitionSystem`, `TransitionSystem.IsTrajectory`, `TransitionSystem.IsInitTrajectory`, `TransitionSystem.IsFiniteTrajectory` |
| Definition 2 (Partitions, L303–306) | `Setoid`, `TransitionSystem.equivClass` |
| Definition 3 (Divergence Sensitivity, L310–312) | `TransitionSystem.IsDivergent`, `TransitionSystem.IsDivergenceSensitive` |
| Definition 4 (`def:quotient`, L316–328) | `TransitionSystem.quotient`, `TransitionSystem.quotientTrans`, `TransitionSystem.quotientTrans_nonblocking` |
| Definition 5 (Label-preserving Partitions, L333–336) | `LabelledTransitionSystem.IsLabelPreserving`, `LabelledTransitionSystem.quotient` |
| Definition 6 (`def:stuttBisim`, L341–346) | `LabelledTransitionSystem.IsStutterInsensitiveBisimulation` |
| Lemma 1 (`lem:detQuo`, L368–374) | `LabelledTransitionSystem.isDeterministic_quotient_of_stutterInsensitiveBisimulation` |
| Section 3.1 $\mathrm{LTL}_{\setminus \bigcirc}$ (L378–395) | `LTLFormula`, `LTLFormula.eventually`, `LTLFormula.globally`, `LTLFormula.SatTrace`, `LabelledTransitionSystem.SatTraj`, `LabelledTransitionSystem.Satisfies` |
| Lemma 2 (`lem:stuttdiv`, L397–405) | `LabelledTransitionSystem.isDivergenceSensitive_of_stutterInsensitiveBisimulation` |
| Theorem 1 (`thm:divsens`, L407–419) | `LabelledTransitionSystem.satisfies_iff_quotient_of_divergenceSensitive`, `LabelledTransitionSystem.satisfies_iff_quotient_of_deterministic` |
| Remark 1 (Figure 4, L422–461) | `nondetCounterexampleTS`, `nondetCounterexampleSetoid`, `nondetCounterexample_not_deterministic`, `nondetCounterexample_isStutterInsensitiveBisimulation`, `nondetCounterexample_not_divergenceSensitive`, `nondetCounterexample_satisfies_eventually_red`, `nondetCounterexample_quotient_not_satisfies_eventually_red` |
| Theorem 2 (`thm:rankstutt`, L472–495; L470) | `LabelledTransitionSystem.isStutterInsensitiveBisimulation_of_rankingFunctions`, `LabelledTransitionSystem.exists_rankingFunctions_of_stutterInsensitiveBisimulation`, `LabelledTransitionSystem.isStutterInsensitiveBisimulation_iff_rankingFunctions` |
| Remark 3 (Strong bisimulations, L546–548) | `LabelledTransitionSystem.IsStrongBisimulation`, `LabelledTransitionSystem.isStrongBisimulation_iff_const_rankingFunctions`, `natSimpleCountdownTS`, `natSimpleCountdownTS_has_finite_stutterInsensitiveBisimulation`, `natSimpleCountdownTS_no_finite_strongBisimulation` |
| Definition 7 (State Classifier, L556–559) | `LabelledTransitionSystem.IsLabelPreservingClassifier`, `LabelledTransitionSystem.StateClassifier` |
| Theorem 3 (`thm:stateclass`, L563–578) | `LabelledTransitionSystem.isStutterInsensitiveBisimulation_of_classifier`, `LabelledTransitionSystem.classifier_bisimulation_and_quotient`, `LabelledTransitionSystem.classifier_quotient_preimage_eq` |
| Remark 4 (Totality/completeness of `g`, L579–581) | `LabelledTransitionSystem.exists_classifier_triple_of_stutterInsensitiveBisimulation` |
| Section 4.1 Learner–Verifier CEGIS (Eq. (4)–(7), L661–687, L903) | `phi1`, `phi2`, `LearnerSat`, `VerifierCounterexample`, `verifier_unsat_sound`, `counterexample_not_mem_samples`, `cegis_finite_termination_bound` |
| Definition 8 (BDT Templates, L691–706) | `BDTTemplate`, `BDTTemplate.eval`, `BDTTemplate.toCslibDecisionTree`, `BDTTemplate.eval_eq_cslib_eval` |
| Section 4.2 Label-preserving BDTs & Enlargement (Eq. (8), L748–784) | `BDTTemplate.labelOfThresholds`, `BDTTemplate.obsTree`, `BDTTemplate.obsTree_labelPreserving`, `BDTTemplate.taggedObsTree`, `BDTTemplate.taggedObsTree_labelPreserving`, `BDTTemplate.enlarge`, `BDTTemplate.leafCount_enlarge`, `BDTTemplate.depth_enlarge`, `BDTTemplate.enlarge_labelPreserving` |
| Section 5.2.4 Limitations (`fig:ctx`, L901–944) | `countdownTS`, `countdownFormula`, `countdownFormula_two`, `countdown_sat_iff`, `countdown_stutterInsensitiveBisimulation_eq`, `countdown_no_finite_stutterInsensitiveBisimulation`, `countdown_no_finite_classifier_bisimulation` |

## Formalization Notes

- **Quotient domain in Theorem 3 (`main.tex:569, 573`)**: As stated in the proof of Theorem 3 (`main.tex:573`), the quotient state space under a classifier $f \colon S \to C$ consists of the nonempty preimages $S/_{\simeq_f} = \{f^{-1}[c] \mid c \in C\} \setminus \{\emptyset\}$. Accordingly, `classifier_bisimulation_and_quotient` and `classifier_quotient_preimage_eq` state the quotient transition identity $T/_{\simeq_f}(f^{-1}[c]) = \{f^{-1}[g(c)]\}$ for every class $c \in C$ with nonempty preimage $(f^{-1}[c]).\mathrm{Nonempty}$, and additionally prove that $f^{-1}[g(c)]$ is automatically nonempty.
- **Generality of Theorem 3**: Theorem 3 holds for an arbitrary class type $C$ without requiring `Finite C`; the finiteness requirement of Definition 7 is captured in `StateClassifier` and in the impossibility corollary `countdown_no_finite_classifier_bisimulation`.
- **Self-loop subcase in Lemma 1 (`lem:detQuo`, `main.tex:372-374`)**: The source proof explicitly rules out two distinct off-diagonal successors $Q, V \neq R$; the formalization proves determinism of $\mathcal{M}/_\simeq$ in full, also ruling out simultaneous divergence ($R \in T/_\simeq(R)$) and exit ($V \in T/_\simeq(R)$ with $V \neq R$).
- **Upstream library bridges**: The formalization connects `TransitionSystem` to `Cslib.LTS` (`TransitionSystem.toLTS`, `isDeterministic_iff_toLTS_deterministic`, `isTrajectory_iff_omegaExecution`, `IsStrongBisimulation`) and `BDTTemplate` to `Cslib.DecisionTree` (`BDTTemplate.toCslibDecisionTree`, `eval_eq_cslib_eval`).
