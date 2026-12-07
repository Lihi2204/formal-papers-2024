# Abstract Markov Random Fields (`arXiv:2407.02134v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Abstract Markov Random Fields*
- **Author(s)**: Leon Lang, Clélia de Mulatier, Rick Quax, Patrick Forré
- **Copyright**: Copyright © 2026 Leon Lang, Clélia de Mulatier, Rick Quax, Patrick Forré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02134 (`arXiv:2407.02134v3`); DOI: https://doi.org/10.46298/compositionality-8-1; Compositionality, Volume 8 (2026) (March 20, 2026) compositionality:14620
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
worked counterexamples across Sections 2–5 and Appendices A–D of `arXiv:2407.02134v3`
(`markov_random_fields.tex`).

Every declaration lives strictly inside `namespace Papers.arxiv_2407_02134` and is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no
additional axioms.

### Indexing and Formalization Conventions

- **Finite variable indexing**: Index sets $\{1, \dots, n\}$ and $\{1, \dots, q\}$ in the source
  paper are modeled via 0-based `Fin n` and `Fin q`. Accordingly, time step $i \ge 2$ in the
  second law of thermodynamics corresponds to `1 ≤ i.val`, and $T \ge 1$ latent diffusion
  variables $Z_1, \dots, Z_T$ are modeled on `Fin (T + 1)` (`Z_0, ..., Z_T`) paired with data
  variable `X` in `Fin (T + 2)`.
- **Canonical carriers**: Probability mass functions use `PMF Ω` and `PMF.fiberCond`, graphical
  separation and global Markov properties use `SimpleGraph (Fin n)`, `SimpleGraph.Separates`,
  `SimpleGraph.pathGraph`, and `ProbabilityTheory.IsGlobalMarkov`, Shannon/KL/cross-entropy
  connect directly to `InformationTheory.{pmfShannonEntropyReal,shannonEntropyRVReal,
  condMutualInfoRVReal,pmfCrossEntropy,discreteKLDiv}`, and doubly stochastic matrices use
  `doublyStochastic ℝ E`.

## Module and Source Correspondence

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| [`RandomVariables.lean`](Papers/arxiv_2407_02134/RandomVariables.lean) | Section 2.1 | `pmfMeasurableSpace`, `RVClass` commutative idempotent monoid, `MeasurablePMFFun`, `shannonEntropyFun`, `rvAveragedCond`, `shannonEntropyFun_chainRule`, `interactionInfo`, `condInteractionInfo` |
| [`HuTheorem.lean`](Papers/arxiv_2407_02134/HuTheorem.lean) | Sections 2.2, 4.1 | `IsChainRule`, `iterCR`, `finsetIterCR`, `Atom`, `huMeasure`, `huMeasure_eq_iterCR` / `hu_kuo_ting_generalized`, `huMeasure_singleton_atom`, `smul_huMeasure_singleton_atom`, `subset_determination` |
| [`ProbabilisticIndep.lean`](Papers/arxiv_2407_02134/ProbabilisticIndep.lean) | Sections 2.3, 5.1 | `PIndepFun`, `PIndep`, `pIndepFun_iff_condMutualInfoRVReal_eq_zero`, `isSeparoid_pIndep`, `IsPFCMI`, `IsPMRF`, `IsPMarkovChain`, `IsACPMF`, `fiberCond_map_cond_eq`, `IsPFCMI.fiberCond`, `IsPMRF.fiberCond`, `IsEqualTransitions.fiberCond` |
| [`Separoids.lean`](Papers/arxiv_2407_02134/Separoids.lean) | Section 3, Sec. 4.4–4.5 prep | `IsSeparoid`, `IsSeparoid.indep_iff_mul_cond`, `IsCondMutIndep`, `tfae_isCondMutIndep`, `CondPartition`, `IsFCMI`, `IsCutset`, `cutsetCondPartition`, `IsSeparoidMRF`, `isSeparoidMRF_iff_hasCutsetProp`, `IsSeparoidMarkovChain`, `tfae_isSeparoidMarkovChain` |
| [`FIndepAndDual.lean`](Papers/arxiv_2407_02134/FIndepAndDual.lean) | Sections 4.2–4.3 | `fIndep`, `isSeparoid_fIndep`, `fIndep.mul_cond`, `IsFCondMutIndep`, `tfae_fIndep`, `totalCorrelation`, `dualTotalCorrelation`, `tfae_isFCondMutIndep_dual` |
| [`FFCMIsAndMRF.lean`](Papers/arxiv_2407_02134/FFCMIsAndMRF.lean) | Sections 4.4–4.5 | `IsFFCMI`, `condPartImage`, `condPartAtomSet_eq`, `finsetIterCR_finsetProd_eq_sum`, `tfae_fFCMI`, `IsDisconnectedAtom`, `isDisconnectedAtom_of_mem_condPartImage`, `isFMRF_iff_forall_disconnectedAtom`, `isFMarkovChain_iff_non_interval`, `isFMarkovChain_finsetIterCR_eq_endpoints` |
| [`ProbabilisticStability.lean`](Papers/arxiv_2407_02134/ProbabilisticStability.lean) | Sections 5.2–5.3 | `PMFTuple`, `acSet`, `measurableSet_acSet`, `MeasACFun`, `MultiplicativeKernel`, `klFun`, `crossEntropyFun`, `shannonTupleFun`, `clusterFormula`, `finsetIterCR_eq_sum_powerset`, `IsStableProp`, `RestrictedPMFFun`, `restrictFun_isChainRule`, `mrfProp`, `isStableProp_mrfProp`, `isFMRF_restrictFun_of_implies_mrfProp` |
| [`Applications.lean`](Papers/arxiv_2407_02134/Applications.lean) | Sections 5.4–5.5 | `physicsProp`, `isStableProp_physicsProp`, `second_law_kl_atoms`, `klFun_antitone_of_physicsProp`, `entropy_mono_of_doublyStochastic`, `diffusionForwardPMF`, `diffusionReversePMF`, `diffusionElbo`, `diffusion_elbo_le_log`, `diffusion_elbo_eq_decomp` |
| [`CohomologyAndTotalCorr.lean`](Papers/arxiv_2407_02134/CohomologyAndTotalCorr.lean) | Appendices A–B | `IsTopElem`, `ChainRuleFun`, `annihilatedSubgroup`, `IsMonoidModuleHom`, `chainRuleEquivAnnihilated`, `hochschildCoboundary0`, `hochschildCoboundary1`, `finsetTotalCorrelation_eq_sum`, `card_sub_one_smul_finsetIterCR_eq_sum`, `IsTorsionFreeGroup`, `tfae_isFCondMutIndep_totalCorrelation`, `torsionCounterexample` |
| [`GraphMinimalAndSlices.lean`](Papers/arxiv_2407_02134/GraphMinimalAndSlices.lean) | Section 2.3, Appendices C–D | `IsSmallestGraphRep`, `minimalRepGraph`, `smallestGraphRep_eq`, `marginalizeGraph`, `GraphImpliesMRF`, `subfield_graphs_smallest`, `huMeasure_connected_atom_eq_boundary`, `shannonSlice`, `isPFCMI_iff_forall_shannonSlice`, `isPMRF_iff_forall_shannonSlice`, `isPMarkovChain_iff_non_interval_shannonSlice`, `data_processing_inequality` |
