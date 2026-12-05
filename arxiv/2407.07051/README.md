# Counting Small Induced Subgraphs: Hardness via Fourier Analysis (`arXiv:2407.07051`)

Lean 4 (`v4.36.0`) formalization of Radu Curticapean and Daniel Neuen, *"Counting Small Induced
Subgraphs: Hardness via Fourier Analysis"* (`arXiv:2407.07051`).

## Source & Attribution

- **Title**: *Counting Small Induced Subgraphs: Hardness via Fourier Analysis*
- **Author(s)**: Radu Curticapean, Daniel Neuen
- **Copyright**: Copyright © 2025 Radu Curticapean, Daniel Neuen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07051 (`arXiv:2407.07051`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Explicit complexity / open-conjecture hypotheses (not kernel axioms)**:
  - `Cslib.Complexity.ETH` and `Cslib.Complexity.rETH` appear strictly as explicit `Prop` hypotheses
    to the fine-grained lower bounds (`density_makes_hard_*`, `hardness_eth_*`, `cor_hardness_*`,
    `thm_intro_hardness_*`).
  - `Papers.arxiv_2407_07051.curticapeanDN25_conjecture` formalizes the Section 7 open conjecture
    strictly as a `Prop` definition (never assumed as an axiom).

## Module Overview

All paper declarations live in `namespace Papers.arxiv_2407_07051` and are re-exported by
[`Papers/arxiv_2407_07051.lean`](Papers/arxiv_2407_07051/):

- `Defs.lean`: Graph invariants, properties, slices, induced/subgraph/colored-subgraph counts,
  alternating enumerators (`GraphInvariant.altEnum`), and slice restriction (`altEnum_slice_eq`,
  `colSubCount_restrictToHColors`).
- `BooleanPoly.lean`, `GraphPoly.lean`: Boolean multilinear polynomials, Fourier basis change,
  uncertainty principle, multilinear Schwartz–Zippel, transitive prime-power full degree,
  von zur Gathen–Roche symmetric degree bound, small-image composition, graph polynomials,
  subgraph-basis inversion (`cor:phi=sub`), and weighted inclusion-exclusion (`lem:incl-excl`,
  `lem:sub-monotonicity`).
- `AltEnumMonotonePrimePower.lean`, `AltEnumMonotone.lean`, `AltEnumBounds.lean`,
  `InducedFree.lean`, `AllEven.lean`: Alternating-enumerator lower bounds for moderately sparse,
  hereditary (including Appendix `thm:Fcopies` and Prömel–Steger support bounds), edge-monotone,
  fully symmetric, avoided Hamming weight, small-image, and all-even graph invariants.
- `WeisfeilerLemanClosed.lean`, `WeisfeilerLeman.lean`: Weisfeiler–Leman dimension of graph motif
  parameters, homomorphism-basis conversion, monotone WL lower bound, quotient treewidth bound, and
  exact WL dimension `⌊k / 2⌋` of the all-even property.
- `ColoredGraphEnc.lean`, `ComputabilityBridge.lean`, `TreewidthDP.lean`, `TreewidthDPPatterns.lean`,
  `TreewidthDPAlg.lean`: Native multi-tape Turing machine encodings and vertex-cover homomorphism
  dynamic programming (`thm:algorithm-alternating-enumerator-vc` and the `f(k) · n^(⌊k/2⌋ + 1)`
  algorithm for all-even induced subgraphs).
- `ParameterizedComplexity.lean`, `GridCliqueGadget.lean`, `MinorGadget.lean`, `ExcludedGrid/*.lean`
  (18 modules ending at `ExcludedGrid/GridMinor.lean`), `GridMinorHardness.lean`,
  `InclusionExclusionTable.lean`, `ParamHardness.lean`: Self-contained excluded grid theorem
  (`exists_treewidth_bound_of_not_isMinor_squareGridGraph`), `#W[1]` and `Mod_p W[1]` grid-minor
  and alternating-enumerator hardness (`thm:grid-minor`, `thm:hardness-w`), and Section 7 conjecture.
- `PrefixAdversary.lean`, `LinkedRouter.lean`, `LinkedEmbedding.lean`, `RandSparsify.lean`,
  `SublinearIndSub.lean`, `DensityHardness.lean`, `FineGrainedHardness.lean`: Sublinear-time
  input-prefix adversaries, sparse routing and embedding, randomized modular isolation,
  density-makes-hard theorems (`fact:density-makes-hard`, `fact:density-makes-hard-decision`), and
  fine-grained `ETH` / `rETH` lower bounds (`thm:hardness-eth`).
- `MainResultsCore.lean`, `MainResults.lean`: Introduction and Section 4–5 hardness theorems and
  corollaries, the zero-invariant counterexample and sharp repair for `thm:intro-hardness-hw`, and
  unconditional non-degenerate joint-hypothesis non-vacuity witnesses.

## Formalized Results

Every compiled definition, fact, lemma, proposition, theorem, corollary, and conjecture in
`indsub-fourier.tex` is formalized under
`namespace Papers.arxiv_2407_07051`:

| Source item (`indsub-fourier.tex`) | Lean declaration(s) | Module |
| --- | --- | --- |
| `fact:density-makes-hard` (L299) | `density_makes_hard_counting_eth` | `DensityHardness.lean` |
| `thm:intro-hardness-small` (L406) | `thm_intro_hardness_small`, `thm_intro_hardness_hereditary` | `MainResultsCore.lean` |
| `thm:intro-hardness-monotone` (L429) | `thm_intro_hardness_monotone` | `MainResultsCore.lean` |
| `thm:intro-hardness-symmetric` (L443) | `thm_intro_hardness_symmetric` | `MainResultsCore.lean` |
| `thm:intro-hardness-hw` (L459) | `counterexample_intro_hardness_hw_zero`, `thm_intro_hardness_hw` | `MainResults.lean` |
| `thm:intro-hardness-alleven-small` (L487) | `thm_intro_hardness_alleven` | `MainResults.lean` |
| `ETH`, `rETH` (L607, L613) | `Cslib.Complexity.ETH`, `Cslib.Complexity.rETH` | `CslibFrontier` |
| `eq:fourier-restriction` (L657) | `mobiusCoeff_restrictFun` | `BooleanPoly.lean` |
| `lem:uncertainty` (L686) | `uncertainty_principle` | `BooleanPoly.lean` |
| `eq:poly-basis-change` (L699) | `poly_basis_change` | `BooleanPoly.lean` |
| `def:alt-enum` (L738) | `GraphInvariant.altEnum` | `Defs.lean` |
| `lem:polynomial-alternating-enumerator` (L755) | `mobiusCoeff_graphBoolFun_eq_altEnum`, `graphPoly_eq_sum_altEnum` | `GraphPoly.lean` |
| `cor:alt-enum-vs-degree` (L776) | `totalDegree_graphBoolFun_ge_iff`, `totalDegree_graphBoolFun_ge_iff_of_ne_zero` | `GraphPoly.lean` |
| `cor:polynomial-via-sub-poly` (L784) | `graphPoly_eq_sum_subPoly` | `GraphPoly.lean` |
| `cor:phi=sub` (L810) | `indSubCount_eq_sum_altEnum_mul_copyCount` | `GraphPoly.lean` |
| `thm:hardness-w` (L830) | `hardness_w_rat`, `hardness_w_mod` | `ParamHardness.lean` |
| `thm:hardness-eth` (L841) | `hardness_eth_rat`, `hardness_eth_mod` | `FineGrainedHardness.lean` |
| `thm:algorithm-alternating-enumerator-vc` (L858) | `algorithm_alternating_enumerator_vc` | `TreewidthDPAlg.lean` |
| `thm:alternating-enumerator-small` (L884) | `alternating_enumerator_small` | `AltEnumBounds.lean` |
| `lem:small-support-large-degree` (L895) | `card_support_ge_two_pow_sub_totalDegree` | `BooleanPoly.lean` |
| `cor:hardness-small` (L935) | `cor_hardness_small` | `MainResultsCore.lean` |
| `cor:hardness-small-mod` (L949) | `cor_hardness_small_mod` | `MainResultsCore.lean` |
| Section 4.1 Prömel–Steger bound (L966) | `hereditary_supp_le_pow` | `InducedFree.lean` |
| `thm:alternating-enumerator-monotone` (L993) | `alternating_enumerator_monotone`, `alternating_enumerator_monotone_charZero` | `AltEnumMonotone.lean` |
| `lem:full-degree-prime-power` (L1026) | `totalDegree_eq_card_of_transitive_prime_pow` | `BooleanPoly.lean` |
| `lem:alternating-enumerator-monotone-prime-power` (L1097) | `alternating_enumerator_monotone_prime_power` | `AltEnumMonotonePrimePower.lean` |
| `cor:hardness-monotone` (L1288) | `cor_hardness_monotone` | `MainResultsCore.lean` |
| `cor:hardness-monotone-mod` (L1299) | `cor_hardness_monotone_mod` | `MainResultsCore.lean` |
| `thm:deg-fully-symmetric` (L1323) | `totalDegree_ge_prime_sub_one_of_fullySymmetric` | `BooleanPoly.lean` |
| `thm:alternating-enumerator-symmetric` (L1332) | `alternating_enumerator_symmetric`, `alternating_enumerator_symmetric_bertrand` | `AltEnumBounds.lean` |
| `cor:hardness-symmetric` (L1378) | `cor_hardness_symmetric` | `MainResultsCore.lean` |
| `thm:alternating-enumerator-hw` (L1416) | `alternating_enumerator_hw`, `alternating_enumerator_hw_nonneg` | `AltEnumBounds.lean` |
| `fact:deg-complement` (L1427) | `totalDegree_compl` | `AltEnumBounds.lean` |
| `fact:beta-phi-complement` (L1440) | `exists_small_edge_of_avoidedHW` | `AltEnumBounds.lean` |
| `cor:hardness-hw` (L1510) | `cor_hardness_hw` | `MainResults.lean` |
| `lem:alternating-enumerator-small-image` (L1536) | `alternating_enumerator_small_image` | `AltEnumBounds.lean` |
| `cor:alternating-enumerator-monotone-small-image` (L1576) | `alternating_enumerator_monotone_small_image` | `AltEnumBounds.lean` |
| `cor:hardness-monotone-small-image` (L1595) | `cor_hardness_monotone_small_image` | `MainResults.lean` |
| `thm:alternating-enumerator-alleven` (L1627) | `alternating_enumerator_alleven_ne_zero_iff` | `AllEven.lean` |
| `cor:hardness-alleven` (L1688) | `cor_hardness_alleven` | `MainResults.lean` |
| Section 5.1 Corollary (`f(k) · n^(⌊k/2⌋ + 1)` algorithm, L1697) | `algorithm_allEven` | `TreewidthDPAlg.lean` |
| `lem:alternating-enumerator-intersection` (L1719) | `alternating_enumerator_mul` | `AllEven.lean` |
| `thm:alternating-enumerator-alleven-bipartite` (L1750) | `alternating_enumerator_alleven_bipartite` | `AllEven.lean` |
| `thm:alternating-enumerator-alleven-small` (L1775) | `alternating_enumerator_alleven_small` | `AllEven.lean` |
| `cor:hardness-alleven-small` (L1800) | `cor_hardness_alleven_small` | `MainResults.lean` |
| `thm:wl-dimension-graph-motif` (L1841) | `wlDim_graphMotif` | `WeisfeilerLeman.lean` |
| `lem:ind-to-hom-basis` (L1858) | `indSubCount_hom_basis` | `WeisfeilerLeman.lean` |
| `lem:wl-lower-bound-from-alternating-enumerator` (L1871) | `wlDim_ge_of_altEnum_ne_zero` | `WeisfeilerLeman.lean` |
| Section 6 Monotone WL Corollary (L1881) | `wlDim_monotone_gt_div_four` | `WeisfeilerLeman.lean` |
| `thm:wl-alleven` (L1888) | `wlDim_allEven` | `WeisfeilerLeman.lean` |
| `lem:vertex-cover-quotient` (L1895) | `treewidth_le_vertexCoverNum_of_isQuotient` | `WeisfeilerLeman.lean` |
| Section 7 Conjecture (L1931) | `curticapeanDN25_conjecture` | `ParamHardness.lean` |
| `fact:colsub-preprocess` (L1966) | `ColoredGraph.colSubCount_restrictToHColors` | `Defs.lean` |
| `lem:incl-excl` (L1978) | `weighted_incl_excl` | `GraphPoly.lean` |
| `lem:sub-monotonicity` (L1992) | `sub_monotonicity` | `GraphPoly.lean` |
| `fact:slice-restriction` (L2054) | `GraphInvariant.altEnum_slice_eq` | `Defs.lean` |
| `thm:grid-minor` (L2068) | `grid_minor_sharpW1Hard`, `grid_minor_modW1Hard` | `GridMinorHardness.lean` |
| `fact:density-makes-hard-decision` (L2122) | `density_makes_hard_decision_eth`, `density_makes_hard_decision_reth` | `DensityHardness.lean` |
| `thm:Fcopies` (L2183) | `card_inducedFree_le_pow` | `InducedFree.lean` |
| Joint-hypothesis non-vacuity witnesses | `nonvacuity_monotone_symmetric_hw`, `nonvacuity_hereditary_and_sparse`, `nonvacuity_alleven_small` | `MainResults.lean` |

## Formalization Notes

- **`thm:intro-hardness-hw` (`indsub-fourier.tex:459-464`, `arXiv:2407.07051`)**: The literal
  statement in the Introduction asserts that assuming `ETH`, there exists a universal constant
  `δ > 0` such that for every `k`-vertex graph invariant `Φ` with avoided Hamming-weight count
  `β_Φ ≤ k² / 2`, `#IndSub(Φ → G)` cannot be computed in time `O(n^(δ · β_Φ / k))`. When `Φ ≡ 0`
  (or any invariant with `β_Φ = 0`), the upper bound `β_Φ = 0 ≤ k² / 2` holds while the target
  exponent is `δ · 0 / k = 0`, and `#IndSub(0 → G) = 0` is unconditionally computable in constant
  time `O(1) = O((n + 1)^0)`. In `MainResults.lean`, we record this boundary counterexample in
  `Papers.arxiv_2407_07051.counterexample_intro_hardness_hw_zero` (proved unconditionally under
  standard Lean axioms) and formalize the sharp repair
  `Papers.arxiv_2407_07051.thm_intro_hardness_hw` under the natural non-degeneracy hypothesis
  `0 < Φ.avoidedHW k` (matching Section 4.4's `cor:hardness-hw`, `indsub-fourier.tex:1510-1519`,
  which explicitly requires `0 < d ≤ k / 2` and `β_Φ ≥ d · k`).
