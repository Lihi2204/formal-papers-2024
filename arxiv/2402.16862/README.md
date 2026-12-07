# Revisiting Common Randomness, No-Signaling and Information Structure in Decentralized Control (`arXiv:2402.16862v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Apurva Dhingra and Ankur A. Kulkarni, *Revisiting Common Randomness,
No-signaling and Information Structure in Decentralized Control* (`arXiv:2402.16862v1`).

## Source & Attribution

- **Title**: *Revisiting Common Randomness, No-signaling and Information Structure in Decentralized
  Control*
- **Author(s)**: Apurva Dhingra and Ankur A. Kulkarni
- **Copyright**: Copyright © 2024 Apurva Dhingra and Ankur A. Kulkarni (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2402.16862](https://arxiv.org/abs/2402.16862)
  (`arXiv:2402.16862v1`); arXiv cs.IT (2024); staged LaTeX source in
  `Active_CR_SCL_Version2.tex` (with included sections
  `Section3n4_version2.tex`, `section4_proof2.tex`, and `proof_ccex3.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as stated in
  Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2402_16862/` and
  `Papers/arxiv_2402_16862.lean`, together with this `README.md`, are an
  AI-generated mathematical formalization adapted from the source preprint: mathematical
  definitions, conjectures, counterexamples, polytope classifications, communication protocols,
  propositions, lemmas, and proofs have been translated and verified in Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (Conjectures 3.1 and 4.1 in
  the paper are negative questions refuted in the paper by explicit counterexamples).

## Scope & Foundational Assumptions

- **Carriers**: Bipartite decentralized control strategies $P(X, Y \mid A, B)$ are formalized both
  as real conditional probability tables `BipartiteStrategy A B X Y` (`IsBipartiteStrategy`) and via
  an equivalence (`bipartiteKernelEquivStrategy`) with `PMF`-valued decision kernels
  `BipartiteKernel A B X Y := A → B → PMF (X × Y)`. Strategy polytopes $\mathscr{B}$, $\mathscr{L}$,
  and $\mathscr{NS}$ are formalized via `convexHull ℝ` and `Set.extremePoints ℝ`. Measure-theoretic
  conditional probabilities (`ProbabilityTheory.cond`) and conditional mutual informations
  (`InformationTheory.condMutualInfoRVReal` from
  `PaperLib.InformationTheory.Entropy.Conditional`) are evaluated on `(jointPMF μ κ).toMeasure`.
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Map

Top-level umbrella: [`Papers/arxiv_2402_16862.lean`](Papers/arxiv_2402_16862/)
(`namespace Papers.arxiv_2402_16862`).

| Module | Source section | Main declarations |
|:--- |:--- |:--- |
| [`Background.lean`](Papers/arxiv_2402_16862/Background.lean) | Section 2 — Background (`Active_CR_SCL_Version2.tex:136-300`) | `BipartiteStrategy`, `IsBipartiteStrategy`, `BipartiteKernel`, `bipartiteKernelEquivStrategy`, `IsBehaviouralStrategy`, `BehaviouralStrategies`, `isBehaviouralStrategy_iff_condIndep_and_noSignaling`, `IsLocalStrategyWith`, `IsLocalStrategy`, `LocalStrategies`, `isLocalStrategy_iff_exists_fintype`, `localStrategies_eq_convexHull_behaviouralStrategies`, `IsPassiveCommonRandomness`, `IsActiveCommonRandomness`, `localPoly_factorization_iff_condIndep_and_passive`, `IsNoSignalingStrategy`, `NoSignalingStrategies`, `behaviouralStrategies_subset_localStrategies`, `localStrategies_subset_noSignalingStrategies` |
| [`Posterior.lean`](Papers/arxiv_2402_16862/Posterior.lean) | Section 5 — No-signaling and posterior distributions (`Active_CR_SCL_Version2.tex:306-336`) | `IsObservationPrior`, `IsStrictlyPositivePrior`, `priorA`, `priorB`, `priorAGivenB`, `priorBGivenA`, `jointABXY`, `jointAX`, `jointBY`, `posteriorAGivenBY`, `posteriorBGivenAX`, `IsPosteriorInvariant`, `marginalY_eq_iff_posteriorAGivenBY_eq`, `marginalX_eq_iff_posteriorBGivenAX_eq`, `isNoSignalingStrategy_iff_isPosteriorInvariant`, `isNoSignalingStrategy_iff_posterior_eq_of_marginal_pos` |
| [`PassiveCounterexamples.lean`](Papers/arxiv_2402_16862/PassiveCounterexamples.lean) | Section 3.1 — No-signaling with passive common randomness (`Section3n4_version2.tex:1-123`) & Section 7 — Appendix (`proof_ccex3.tex:1-65`) | `AnantharamBorkarPassiveConjecture`, `uniformBinaryPrior`, `anantharamBorkarStrategy`, `isNoSignalingStrategy_anantharamBorkarStrategy`, `not_isLocalStrategy_anantharamBorkarStrategy`, `anantharamBorkarStrategy_mem_noSignaling_diff_local`, `not_anantharamBorkarPassiveConjecture_fin2_fin3`, `binaryCounterexampleStrategy`, `isNoSignalingStrategy_binaryCounterexampleStrategy`, `binaryCorrelation`, `chshValue`, `chshValue_le_two_of_isLocalStrategy`, `chshValue_binaryCounterexampleStrategy`, `binaryCounterexampleStrategy_mem_noSignaling_diff_local`, `not_anantharamBorkarPassiveConjecture_fin2` |
| [`NoSignalingPolytope.lean`](Papers/arxiv_2402_16862/NoSignalingPolytope.lean) | Section 3.1.1 — Geometry of no-signaling and Counter-example 3.1 (`Section3n4_version2.tex:124-153`, Figure 1 `polytope.jpeg`) | `localVertex`, `LocalVertices`, `ncard_localVertices`, `localStrategies_fin2_eq_convexHull_localVertices`, `extremePoints_localStrategies_fin2`, `behaviouralStrategies_ssubset_localStrategies_fin2`, `nonLocalVertex`, `NonLocalVertices`, `ncard_nonLocalVertices`, `isNoSignalingStrategy_nonLocalVertex`, `not_isLocalStrategy_nonLocalVertex`, `noSignalingStrategies_fin2_eq_convexHull`, `extremePoints_noSignalingStrategies_fin2`, `extremePoints_noSignalingStrategies_diff_localVertices`, `localStrategies_ssubset_noSignalingStrategies_fin2`, `binaryCounterexampleStrategy_eq_vertex_combination` |
| [`ActiveCommonRandomness.lean`](Papers/arxiv_2402_16862/ActiveCommonRandomness.lean) | Section 4.1 — Active common randomness (`Section3n4_version2.tex:156-346`, `section4_proof2.tex:117-149`) | `IsCommonRandomnessKernel`, `jointWAB`, `activeCRStrategy`, `IsActiveCRGeneratedWith`, `IsActiveCRGenerated`, `ActiveCommonRandomnessConjecture`, `ActiveCommonRandomnessConjectureAny`, `counterexampleActiveCRKernel`, `counterexampleActiveKernelX`, `counterexampleActiveKernelY`, `counterexampleActiveSlice`, `isActiveCommonRandomness_counterexampleActiveCRKernel`, `activeCRStrategy_counterexample_eq_binaryCounterexampleStrategy`, `not_activeCommonRandomnessConjecture_fin4`, `exists_noSignaling_activeCR_not_local`, `fullObservationCRKernel`, `activeCRStrategy_fullObservationCRKernel`, `swapObservationStrategy`, `not_isNoSignalingStrategy_swapObservationStrategy` |
| [`OneWayCommunication.lean`](Papers/arxiv_2402_16862/OneWayCommunication.lean) | Section 4.2 — Interpretation as communication (`Section3n4_version2.tex:348-435`) | `oneWayUniformCR`, `oneWayKernelX`, `oneWayKernelY`, `oneWayCondStrategy`, `oneWayProtocolStrategy`, `oneWayCondStrategy_two_of_mul_eq_zero`, `oneWayCondStrategy_two_one_one`, `oneWayProtocolStrategy_eq_binaryCounterexampleStrategy`, `activeCRStrategy_counterexample_eq_oneWayProtocolStrategy`, `isPosteriorInvariant_oneWayProtocolStrategy`, `posterior_oneWayProtocolStrategy_eq` |
| [`InformationCharacterization.lean`](Papers/arxiv_2402_16862/InformationCharacterization.lean) | Section 2.3 (`Active_CR_SCL_Version2.tex:256-264`) & Section 5 (`Active_CR_SCL_Version2.tex:309-334`) | `jointPMF`, `obsA`, `obsB`, `actX`, `actY`, `pmfToPrior`, `condMutualInfoRVReal_eq_zero_iff_isNoSignalingStrategy`, `isNoSignalingStrategy_toStrategy_iff_cond_real_eq`, `condMutualInfoRVReal_obs_act_eq_zero_iff_isNoSignalingStrategy`, `uniformBinaryPMF`, `condMutualInfoRVReal_binaryCounterexampleKernel_eq_zero`, `condMutualInfoRVReal_obs_act_binaryCounterexampleKernel_eq_zero`, `condMutualInfoRVReal_swapObservationKernel_ne_zero` |
