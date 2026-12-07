# Counting Small Induced Subgraphs: Hardness via Fourier Analysis (`arXiv:2407.07051v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Radu Curticapean and Daniel Neuen, *"Counting Small Induced
Subgraphs: Hardness via Fourier Analysis"* (`arXiv:2407.07051v3`).

## Source & Attribution

- **Title**: *Counting Small Induced Subgraphs: Hardness via Fourier Analysis*
- **Author(s)**: Radu Curticapean, Daniel Neuen
- **Copyright**: Copyright © 2025 Radu Curticapean, Daniel Neuen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07051 (`arXiv:2407.07051v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

All theorems in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); open complexity conjectures appear strictly as explicit `Prop`
hypotheses or definitions (never as kernel axioms):

- `Cslib.Complexity.ETH` and `Cslib.Complexity.rETH` (Conjectures 2.1 and 2.2) appear strictly as
  explicit `Prop` hypotheses to the fine-grained lower bounds (`density_makes_hard_*`,
  `hardness_eth_*`, `cor_hardness_*`, `thm_intro_hardness_*`).
- `Papers.arxiv_2407_07051.curticapeanDN25Conjecture` formalizes Conjecture 7.1 strictly as a
  `Prop` definition.

## Module Overview

All paper declarations live in `namespace Papers.arxiv_2407_07051` (with internal excluded-grid
helpers in `namespace Papers.arxiv_2407_07051.ExcludedGrid`) across the modules under
[`Papers/arxiv_2407_07051/`](Papers/arxiv_2407_07051/):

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
  hereditary (including Appendix B `thm:Fcopies` and Prömel–Steger support bounds), edge-monotone,
  fully symmetric, avoided Hamming weight, small-image, and all-even graph invariants.
- `WeisfeilerLemanClosed.lean`, `WeisfeilerLeman.lean`: Weisfeiler–Leman dimension of graph motif
  parameters, homomorphism-basis conversion, monotone WL lower bound, quotient treewidth bound, and
  exact WL dimension `⌊k / 2⌋` of the all-even property.
- `ColoredGraphEnc.lean`, `ComputabilityBridge.lean`, `TreewidthDP.lean`, `TreewidthDPPatterns.lean`,
  `TreewidthDPAlg.lean`: Native multi-tape Turing machine encodings and vertex-cover homomorphism
  dynamic programming (Theorem 3.9, `thm:algorithm-alternating-enumerator-vc`, and the
  `f(k) · n^(⌊k/2⌋ + 1)` algorithm in Corollary 5.5 for all-even induced subgraphs).
- `ParameterizedComplexity.lean`, `GridCliqueGadget.lean`, `MinorGadget.lean`, `ExcludedGrid/*.lean`
  (18 modules ending at `ExcludedGrid/GridMinor.lean`), `GridMinorHardness.lean`,
  `InclusionExclusionTable.lean`, `ParamHardness.lean`: Self-contained excluded grid theorem
  (`exists_treewidth_bound_of_not_isMinor_squareGridGraph`), `#W[1]` and `Mod_p W[1]` grid-minor
  and alternating-enumerator hardness (Theorem A.5 `thm:grid-minor`, Theorem 3.7 `thm:hardness-w`),
  and Conjecture 7.1.
- `PrefixAdversary.lean`, `LinkedRouter.lean`, `LinkedEmbedding.lean`, `RandSparsify.lean`,
  `SublinearIndSub.lean`, `DensityHardness.lean`, `FineGrainedHardness.lean`: Sublinear-time
  input-prefix adversaries, sparse routing and embedding, randomized modular isolation,
  density-makes-hard theorems (Theorem 1.1 `fact:density-makes-hard`, Theorem A.6
  `fact:density-makes-hard-decision`), and fine-grained `ETH` / `rETH` lower bounds (Theorem 3.8
  `thm:hardness-eth`).
- `MainResultsCore.lean`, `MainResults.lean`: Introduction and Sections 4–5 hardness theorems and
  corollaries, the zero-invariant counterexample and sharp repair for Theorem 1.5
  (`thm:intro-hardness-hw`), and unconditional non-degenerate joint-hypothesis non-vacuity
  witnesses.

## Formalized Results

Every compiled definition, fact, lemma, proposition, theorem, corollary, and conjecture in
`indsub-fourier.tex` is formalized under `namespace Papers.arxiv_2407_07051`:

| Source item (`indsub-fourier.tex`) | Lean declaration(s) | Module |
| --- | --- | --- |
| Theorem 1.1 `fact:density-makes-hard` (L299) | `density_makes_hard_counting_eth` | `DensityHardness.lean` |
| Theorem 1.2 `thm:intro-hardness-small` (L406) | `thm_intro_hardness_small`, `thm_intro_hardness_hereditary` | `MainResultsCore.lean` |
| Theorem 1.3 `thm:intro-hardness-monotone` (L429) | `thm_intro_hardness_monotone` | `MainResultsCore.lean` |
| Theorem 1.4 `thm:intro-hardness-symmetric` (L443) | `thm_intro_hardness_symmetric` | `MainResultsCore.lean` |
| Theorem 1.5 `thm:intro-hardness-hw` (L459) | `counterexample_intro_hardness_hw_zero`, `thm_intro_hardness_hw` | `MainResults.lean` |
| Theorem 1.6 `thm:intro-hardness-alleven-small` (L487) | `thm_intro_hardness_alleven` | `MainResults.lean` |
| Conjectures 2.1–2.2 `ETH`, `rETH` (L607, L613) | `Cslib.Complexity.ETH`, `Cslib.Complexity.rETH` | `CslibFrontier` |
| Eq. (9) `eq:fourier-restriction` (L656) | `mobiusCoeff_restrictFun` | `BooleanPoly.lean` |
| Lemma 2.3 `lem:uncertainty` (L686) | `uncertainty_principle` | `BooleanPoly.lean` |
| Eq. (11) `eq:poly-basis-change` (L698) | `poly_basis_change` | `BooleanPoly.lean` |
| Definition 3.1 `def:alt-enum` (L737) | `GraphInvariant.altEnum` | `Defs.lean` |
| Lemma 3.3 `lem:polynomial-alternating-enumerator` (L755) | `mobiusCoeff_graphBoolFun_eq_altEnum`, `graphPoly_eq_sum_altEnum` | `GraphPoly.lean` |
| Corollary 3.4 `cor:alt-enum-vs-degree` (L776) | `totalDegree_graphBoolFun_ge_iff`, `totalDegree_graphBoolFun_ge_iff_of_ne_zero` | `GraphPoly.lean` |
| Corollary 3.5 `cor:polynomial-via-sub-poly` (L784) | `graphPoly_eq_sum_subPoly` | `GraphPoly.lean` |
| Corollary 3.6 `cor:phi=sub` (L810) | `indSubCount_eq_sum_altEnum_mul_copyCount` | `GraphPoly.lean` |
| Theorem 3.7 `thm:hardness-w` (L830) | `hardness_w_rat`, `hardness_w_mod` | `ParamHardness.lean` |
| Theorem 3.8 `thm:hardness-eth` (L841) | `hardness_eth_rat`, `hardness_eth_mod` | `FineGrainedHardness.lean` |
| Theorem 3.9 `thm:algorithm-alternating-enumerator-vc` (L858) | `algorithm_alternating_enumerator_vc` | `TreewidthDPAlg.lean` |
| Theorem 4.1 `thm:alternating-enumerator-small` (L884) | `alternating_enumerator_small` | `AltEnumBounds.lean` |
| Lemma 4.2 `lem:small-support-large-degree` (L895) | `card_support_ge_two_pow_sub_totalDegree` | `BooleanPoly.lean` |
| Corollary 4.4 `cor:hardness-small` (L935) | `cor_hardness_small` | `MainResultsCore.lean` |
| Corollary 4.5 `cor:hardness-small-mod` (L949) | `cor_hardness_small_mod` | `MainResultsCore.lean` |
| Theorem 4.6 Prömel–Steger bound (L966) | `hereditary_supp_le_pow` | `InducedFree.lean` |
| Theorem 4.7 `thm:alternating-enumerator-monotone` (L993) | `alternating_enumerator_monotone`, `alternating_enumerator_monotone_charZero` | `AltEnumMonotone.lean` |
| Lemma 4.8 `lem:full-degree-prime-power` (L1026) | `totalDegree_eq_card_of_transitive_prime_pow` | `BooleanPoly.lean` |
| Claim 4.9 `claim:coefficients-equal-in-orbit` (L1038) | `mobiusCoeff_map_of_isBoolFunAut` | `BooleanPoly.lean` |
| Claim 4.10 `claim:p-divides-orbit-size` (L1052) | `prime_dvd_card_autOrbit` | `BooleanPoly.lean` |
| Lemma 4.11 `lem:alternating-enumerator-monotone-prime-power` (L1097) | `alternating_enumerator_monotone_prime_power` | `AltEnumMonotonePrimePower.lean` |
| Corollary 4.14 `cor:hardness-monotone` (L1288) | `cor_hardness_monotone` | `MainResultsCore.lean` |
| Corollary 4.15 `cor:hardness-monotone-mod` (L1299) | `cor_hardness_monotone_mod` | `MainResultsCore.lean` |
| Theorem 4.16 `thm:deg-fully-symmetric` (L1323) | `totalDegree_ge_prime_sub_one_of_fullySymmetric` | `BooleanPoly.lean` |
| Theorem 4.17 `thm:alternating-enumerator-symmetric` (L1332) | `alternating_enumerator_symmetric`, `alternating_enumerator_symmetric_bertrand` | `AltEnumBounds.lean` |
| Corollary 4.19 `cor:hardness-symmetric` (L1378) | `cor_hardness_symmetric` | `MainResultsCore.lean` |
| Theorem 4.21 `thm:alternating-enumerator-hw` (L1416) | `alternating_enumerator_hw`, `alternating_enumerator_hw_nonneg` | `AltEnumBounds.lean` |
| Fact 4.22 `fact:deg-complement` (L1427) | `totalDegree_compl` | `AltEnumBounds.lean` |
| Fact 4.23 `fact:beta-phi-complement` (L1440) | `exists_small_edge_of_avoidedHW` | `AltEnumBounds.lean` |
| Corollary 4.25 `cor:hardness-hw` (L1510) | `cor_hardness_hw` | `MainResults.lean` |
| Lemma 4.26 `lem:alternating-enumerator-small-image` (L1536) | `alternating_enumerator_small_image` | `AltEnumBounds.lean` |
| Claim 4.27 `claim:look-up-table` (L1548) | `totalDegree_comp_le_mul_card_image_sub_one` | `BooleanPoly.lean` |
| Corollary 4.28 `cor:alternating-enumerator-monotone-small-image` (L1576) | `alternating_enumerator_monotone_small_image` | `AltEnumBounds.lean` |
| Corollary 4.29 `cor:hardness-monotone-small-image` (L1595) | `cor_hardness_monotone_small_image` | `MainResults.lean` |
| Theorem 5.1 `thm:alternating-enumerator-alleven` (L1627) | `alternating_enumerator_alleven_ne_zero_iff` | `AllEven.lean` |
| Corollary 5.4 `cor:hardness-alleven` (L1688) | `cor_hardness_alleven` | `MainResults.lean` |
| Corollary 5.5 (`f(k) · n^(⌊k/2⌋ + 1)` algorithm, L1697) | `algorithm_allEven` | `TreewidthDPAlg.lean` |
| Lemma 5.6 `lem:alternating-enumerator-intersection` (L1719) | `alternating_enumerator_mul` | `AllEven.lean` |
| Theorem 5.7 `thm:alternating-enumerator-alleven-bipartite` (L1750) | `alternating_enumerator_alleven_bipartite` | `AllEven.lean` |
| Theorem 5.8 `thm:alternating-enumerator-alleven-small` (L1775) | `alternating_enumerator_alleven_small` | `AllEven.lean` |
| Corollary 5.10 `cor:hardness-alleven-small` (L1800) | `cor_hardness_alleven_small` | `MainResults.lean` |
| Definition 6.1 (L1833) | `IsGraphMotifParam` | `WeisfeilerLemanClosed.lean` |
| Theorem 6.2 `thm:wl-dimension-graph-motif` (L1841) | `wlDim_graphMotif` | `WeisfeilerLeman.lean` |
| Lemma 6.3 `lem:ind-to-hom-basis` (L1858) | `indSubCount_hom_basis` | `WeisfeilerLeman.lean` |
| Lemma 6.4 `lem:wl-lower-bound-from-alternating-enumerator` (L1871) | `wlDim_ge_of_altEnum_ne_zero` | `WeisfeilerLeman.lean` |
| Corollary 6.5 (Monotone WL Corollary, L1881) | `wlDim_monotone_gt_div_four` | `WeisfeilerLeman.lean` |
| Theorem 6.6 `thm:wl-alleven` (L1888) | `wlDim_allEven` | `WeisfeilerLeman.lean` |
| Lemma 6.7 `lem:vertex-cover-quotient` (L1895) | `treewidth_le_vertexCoverNum_of_isQuotient` | `WeisfeilerLeman.lean` |
| Conjecture 7.1 (L1931) | `curticapeanDN25Conjecture` | `ParamHardness.lean` |
| Fact A.1 `fact:colsub-preprocess` (L1966) | `ColoredGraph.colSubCount_restrictToHColors` | `Defs.lean` |
| Lemma A.2 `lem:incl-excl` (L1978) | `weighted_incl_excl` | `GraphPoly.lean` |
| Lemma A.3 `lem:sub-monotonicity` (L1992) | `sub_monotonicity` | `GraphPoly.lean` |
| Fact A.4 `fact:slice-restriction` (L2054) | `GraphInvariant.altEnum_slice_eq` | `Defs.lean` |
| Theorem A.5 `thm:grid-minor` (L2068) | `grid_minor_sharpW1Hard`, `grid_minor_modW1Hard` | `GridMinorHardness.lean` |
| Theorem A.6 `fact:density-makes-hard-decision` (L2122) | `density_makes_hard_decision_eth`, `density_makes_hard_decision_reth` | `DensityHardness.lean` |
| Theorem B.1 `thm:Fcopies` (L2183) | `card_inducedFree_le_pow` | `InducedFree.lean` |
| Joint-hypothesis non-vacuity witnesses | `nonvacuity_monotone_symmetric_hw`, `nonvacuity_hereditary_and_sparse`, `nonvacuity_alleven_small` | `MainResults.lean` |

## Formalization Notes

- **Theorem 1.5 (`thm:intro-hardness-hw`, `indsub-fourier.tex:459-464`, `arXiv:2407.07051v3`)**:
  The literal statement in the Introduction asserts that assuming `ETH`, there exists a universal
  constant `δ > 0` such that for every `k`-vertex graph invariant `Φ`, `#IndSub(Φ → G)` cannot be
  computed in time `O(n^(δ · β_Φ / k))`. When `Φ ≡ 0` (or any invariant with `β_Φ = 0`), the
  target exponent is `δ · 0 / k = 0`, and `#IndSub(0 → G) = 0` is unconditionally computable in
  constant time `O(1) = O((n + 1)^0)`. In `MainResults.lean`, we record this boundary counterexample in
  `Papers.arxiv_2407_07051.counterexample_intro_hardness_hw_zero` (proved unconditionally under
  standard Lean axioms) and formalize the sharp repair
  `Papers.arxiv_2407_07051.thm_intro_hardness_hw` under the natural non-degeneracy hypothesis
  `0 < Φ.avoidedHW k` (matching Section 4.4's Corollary 4.25 `cor:hardness-hw`,
  `indsub-fourier.tex:1510-1519`, which explicitly requires `0 < d ≤ k / 2` and `β_Φ ≥ d · k`).
- **Theorem 3.9 (`thm:algorithm-alternating-enumerator-vc`, `indsub-fourier.tex:858-862`) and
  Corollary 5.5 (`indsub-fourier.tex:1697-1699`)**: The paper states running times
  `f(k) · n^{t(k) + 1}` and `f(k) · n^{⌊k/2⌋ + 1}` in the word-RAM model. On a native multi-tape
  Turing machine with graph encoding `encGraph G` (where scanning dense input encodings takes
  `Ω(|encGraph G|)` steps even when `t(k) ≤ 1`), `algorithm_alternating_enumerator_vc` and
  `algorithm_allEven` in `TreewidthDPAlg.lean` prove both the native multi-tape TM bound
  `ComputableInO` with an existential polynomial input-encoding factor `((encGraph G).length + 1)^d`
  on top of `f(k) · (n + 1)^{t(k)}` (resp. `f(k) · (n + 1)^{⌊k/2⌋}`) and the exact word-RAM
  operation-count bound `evalIndSubVCOpCount Φ k n ≤ f(k) · (n + 1)^{t(k) + 1}` (resp.
  `f(k) · (n + 1)^{⌊k/2⌋ + 1}`).
- **Weisfeiler–Leman dimension (`WeisfeilerLemanClosed.lean:169` vs. `indsub-fourier.tex:1825`)**:
  While `indsub-fourier.tex:1825` defines WL dimension as the minimal `k ≥ 1` distinguishing all
  `f`-distinct graph pairs, Theorem 6.2 (`thm:wl-dimension-graph-motif`,
  `indsub-fourier.tex:1841-1847`) equates the WL dimension of a graph motif parameter with
  `max_{F ∈ ℒ} tw(F)`, which can be `0`. Defining `wlDim` as `sInf {k : ℕ | IsWLDetermined k Ψ}`
  makes `wlDim_graphMotif` hold unconditionally even at treewidth `0`, while
  `wlDim_eq_sInf_one_le` shows exact agreement with `min {k ≥ 1 | IsWLDetermined k Ψ}` whenever
  `1 ≤ wlDim Ψ` (including Corollary 6.5 `wlDim_monotone_gt_div_four` and Theorem 6.6
  `wlDim_allEven` for `k ≥ 2`).

