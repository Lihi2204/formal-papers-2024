# Internal Pattern Matching in Small Space and Applications (`arXiv:2404.17502`)

Lean 4 (`v4.36.0`) formalization of Gabriel Bathie, Panagiotis Charalampopoulos, and Tatiana
Starikovskaya, *Internal Pattern Matching in Small Space and Applications* (`arXiv:2404.17502`,
CPM 2024). All definitions, algorithms, upper bounds, and lower bounds are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2404_17502`.

## Source & Attribution

- **Title**: *Internal Pattern Matching in Small Space and Applications*
- **Author(s)**: Gabriel Bathie, Panagiotis Charalampopoulos, Tatiana Starikovskaya
- **Copyright**: Copyright (c) 2024 Gabriel Bathie, Panagiotis Charalampopoulos, and Tatiana Starikovskaya
- **Source**: https://arxiv.org/abs/2404.17502 (`arXiv:2404.17502`); DOI: https://doi.org/10.4230/LIPIcs.CPM.2024.26
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Result Mapping

Every formalizable definition, fact, observation, claim, lemma, theorem, and corollary in
`main.tex` is formalized in `namespace Papers.arxiv_2404_17502`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Corollary 1.1 (`\label{cor:ipm}`, L163–167) | `ipmQuery`, `ipmQuery_spec`, `ipmQuery_step_pos`, `cor_ipm_complexity` | [IPM.lean](Papers/arxiv_2404_17502/IPM.lean) |
| Fact 2.1 (`\label{cor:progression}`, L238–240) | `fine_wilf`, `occurrences_arithProg_of_lt_two_mul`, `occurrences_arithProg_cover` | [Strings.lean](Papers/arxiv_2404_17502/Strings.lean) |
| Fact 2.5 (`\label{lem:duval}`, L257–259) | `minRotation`, `duvalMinRotation`, `duvalMinRotation_spec` | [Duval.lean](Papers/arxiv_2404_17502/Duval.lean) |
| Facts 2.2–2.4, 2.6–2.9 (background data structures, L244–286) | Modeled via `PFunctor.FreeM` oracle interfaces (`AnchoredIPMOp`, `PillarF`), KMP (`CslibFrontier.Algorithms.Lean.KMP.Search`), and explicit complexity composition (`lemma_anchored_ipm_complexity`) | [Strings.lean](Papers/arxiv_2404_17502/Strings.lean), [AnchoredIPM.lean](Papers/arxiv_2404_17502/AnchoredIPM.lean), [IPM.lean](Papers/arxiv_2404_17502/IPM.lean) |
| Lemma 3.1 (`\label{lem:sst3d}`, L307–309) | `AnchoredIPMQuery`, `IsAnchoredOcc`, `anchoredIPM_iff_range3D`, `anchoredIPMProg`, `anchoredIPMProg_counts`, `anchoredIPMProg_spec`, `lemma_anchored_ipm_complexity` | [AnchoredIPM.lean](Papers/arxiv_2404_17502/AnchoredIPM.lean) |
| Definition 3.2 (`\label{def:partition-set}`, L335–342) | `IsTauPartitioningSet` | [PartitionSet.lean](Papers/arxiv_2404_17502/PartitionSet.lean) |
| Theorem 3.3 (`\label{thm:part}`, L344–349) | `HasPeriodicAvoidance`, `exists_tauPartitioningSet` | [PartitionSet.lean](Papers/arxiv_2404_17502/PartitionSet.lean) |
| Definition 3.4 (`\label{def:tau-runs}`, L351–354) | `IsTauRun`, `TauRun`, `lyndonRoot`, `firstLyndonOcc`, `firstLyndonOcc_spec` | [TauRuns.lean](Papers/arxiv_2404_17502/TauRuns.lean) |
| Fact 3.5 (`\label{fact:runs_overlap}`, L358–360) | `tauRun_overlap_le`, `card_tauRuns_le`, `sum_tauRun_lengths_le` | [TauRuns.lean](Papers/arxiv_2404_17502/TauRuns.lean) |
| Lemma 3.6 (`\label{lemma:runs_compute}`, L362–366) | `computeTauRuns`, `computeTauRuns_spec` | [TauRuns.lean](Papers/arxiv_2404_17502/TauRuns.lean) |
| Theorem 3.7 (`\label{thm:long-ipm}`, L379–381) | `step1FourCaseWitness_spec`, `extendedIPMAnchors`, `card_extendedIPMAnchors_le`, `extendedIPMQuery`, `extendedIPMQuery_spec`, `thm_long_ipm_complexity` | [ExtendedIPMBase.lean](Papers/arxiv_2404_17502/ExtendedIPMBase.lean), [ExtendedIPM.lean](Papers/arxiv_2404_17502/ExtendedIPM.lean) |
| Lemma 3.8 (`\label{lemma:ipm-lb}`, L464–466) | `LCECellProbeDS`, `IPMCellProbeDS`, `bille_lce_cellProbe_lb`, `lceTreeOfIPM`, `lceDSOfIPM`, `ipm_cellProbe_lower_bound` | [CellProbeLB.lean](Papers/arxiv_2404_17502/CellProbeLB.lean) |
| Corollary 4.1 (internal queries in PILLAR, L512–515) | `PillarF`, `singleStringReadOnlyOracle_valid`, `filterRightMatchPillarProg_spec`, `filterLeftMatchPillarProg_spec`, `twoPeriodPillarProg_spec`, `periodPillarProg_spec`, `cyclicEquivPillarProg_spec`, `cor_internal_queries_complexity` | [PillarModel.lean](Papers/arxiv_2404_17502/PillarModel.lean), [PillarFilters.lean](Papers/arxiv_2404_17502/PillarFilters.lean), [PillarApps.lean](Papers/arxiv_2404_17502/PillarApps.lean) |
| Corollary 4.2 (approximate PM in read-only small space, L519–530) | `IsHammingOcc`, `IsEditOcc`, `IsCircularHammingOcc`, `IsCircularEditOcc`, `IsWildcardHammingOcc`, `hamming_window_cover`, `edit_window_cover`, `circularHamming_window_cover`, `circularEdit_window_cover`, `wildcardHamming_window_cover`, `PillarWindowAlgo`, `cor_approx_pm_transfer`, `cor_approx_pm_bounds`, `cor_approx_pm_five_families` | [PillarApps.lean](Papers/arxiv_2404_17502/PillarApps.lean) |
| Theorem 5.1 (`\label{thm:index-lb}`, L547–549) | `OneWayAIProtocol`, `RandomizedOneWayAI`, `augmentedIndex_det_avg_lower_bound`, `augmentedIndex_oneWay_lower_bound` | [StreamingLB.lean](Papers/arxiv_2404_17502/StreamingLB.lean) |
| Theorem 5.2 (`\label{thm:lb-lcs}`, L551–553) | `lcsStrA`, `lcsStrB`, `lcs_reduction_iff`, `streaming_lcs_space_lower_bound` | [StreamingLB.lean](Papers/arxiv_2404_17502/StreamingLB.lean) |
| Theorem 5.3 (`\label{th:streaming-lb-cpm}`, L563–565) | `cpmStrA`, `cpmStrB`, `cpm_reduction_iff`, `streaming_cpm_space_lower_bound` | [StreamingLB.lean](Papers/arxiv_2404_17502/StreamingLB.lean) |
| Theorem 6.1 (`\label{thm:lcs-aux}`, L586–589) | `IsTMaximalCommonSubstring`, `asymmetricStreamingMaximal`, `asymmetricStreamingMaximal_spec`, `thm_lcs_aux_complexity` | [AsymmetricStreaming.lean](Papers/arxiv_2404_17502/AsymmetricStreaming.lean) |
| Claim 6.2 (`\label{claim:lcs-lcsuff}`, L593–597) | `lcSufLen`, `maxCommonSuffixOfA`, `twoPointerScan`, `twoPointerScan_spec` | [AsymmetricStreaming.lean](Papers/arxiv_2404_17502/AsymmetricStreaming.lean) |
| Observation 6.3 (L612–614) | `longestSuffixStart`, `longestSuffixStart_mono` | [AsymmetricStreaming.lean](Papers/arxiv_2404_17502/AsymmetricStreaming.lean) |
| Corollary 6.4 (`\label{cor:lcs}`, L626–629) | `asymmetricStreamingLCS`, `cor_lcs_spec`, `cor_lcs_complexity` | [AsymmetricStreaming.lean](Papers/arxiv_2404_17502/AsymmetricStreaming.lean) |
| Corollary 6.5 (`\label{cor:cpm}`, L635–638) | `asymmetricStreamingCPM`, `cor_cpm_spec`, `cor_cpm_complexity` | [AsymmetricStreaming.lean](Papers/arxiv_2404_17502/AsymmetricStreaming.lean) |
| Theorem 7.1 (`\label{thm:readonly}`, L648–650) | `PiecePrecomp`, `WindowState`, `totalStateWords`, `checkWindowPos`, `cyclicIntervalsMod`, `thm_readonly_cpm` | [ReadOnlyCPMBase.lean](Papers/arxiv_2404_17502/ReadOnlyCPMBase.lean), [ReadOnlyCPM.lean](Papers/arxiv_2404_17502/ReadOnlyCPM.lean) |
| Observation 7.2 (`\label{obs:duality}`, L662–665) | `obs_duality` | [ReadOnlyCPMBase.lean](Papers/arxiv_2404_17502/ReadOnlyCPMBase.lean) |
| Intended-domain non-vacuity witnesses & notes | `witness_strings_and_duval`, `witness_tauRun`, `witness_partitioning_anchored_ipm`, `witness_cellProbe_lce_and_ipm`, `witness_streaming_ai_lcs_cpm`, `witness_pillar_and_approx_pm`, `witness_asymmetric_streaming_and_readonly_cpm`, `claim62_visited_node_counterexample` | [Witnesses.lean](Papers/arxiv_2404_17502/Witnesses.lean) |

## Upstream Libraries Reused

* **Mathlib**: `hammingDist` (`Mathlib.InformationTheory.Hamming`), `Real.binEntropy`
  (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`), `PFunctor.FreeM`
  (`Mathlib.Data.PFunctor.Univariate.M`), `List.lcpLen`, `Finset`, `Nat.log`.
* **Cslib**: `Cslib.BitString` (`Cslib.Foundations.Data.BitString`), `Cslib.Probability.PMF`.
* **CslibFrontier**:
  * `Cslib.Algorithms.Lean.KMP` (`CslibFrontier.Algorithms.Lean.KMP.Search`) for linear-time exact
    pattern matching and short-pattern IPM (`Strings.lean`, `IPM.lean`).
  * `Cslib.Algorithms.Lean.EditDistance` (`editDist`, `Costs.unit`) for unit-cost Levenshtein
    edit distance (`PillarApps.lean`).
  * `Cslib.CellProbe` (`Mem`, `ProbeTree`, `ProbeTree.read`, `ProbeTree.probes`,
    `CslibFrontier.Computability.CellProbe.Defs`) for the cell-probe lower bounds (`CellProbeLB.lean`,
    `Witnesses.lean`).
  * `Cslib.Streaming` (`Algorithm`, `Randomized`, `SpaceLE`, `errorProb`,
    `CslibFrontier.Computability.Streaming.Basic`) and `Cslib.Probability.PMF` (`entropy`,
    `conditionalEntropy`, `mutualInfo`, `CslibFrontier.Probability.{Entropy,MutualInformation}`)
    for the Augmented Index and streaming space lower bounds (`StreamingLB.lean`, `Witnesses.lean`).

## Modeling Conventions

* **0-based half-open indexing**: `arXiv:2404.17502` uses 1-based closed intervals `S[i..j]`. The
  Lean formalization uniformly uses 0-based half-open slices `slice S l r = (S.drop l).take (r - l)`
  of length `r - l` (so `|T| < 2|P|` is `t' - t < 2 * (p' - p)` in Corollary 1.1, and nonempty
  `T`-maximal common substrings satisfy `l < r`).
* **Short-text arithmetic progression step**: For `|T| < 2|P|`, `occurrences_arithProg_of_lt_two_mul`
  ([Strings.lean](Papers/arxiv_2404_17502/Strings.lean)) and `IsValidPillarOracle.ipm_spec` ([PillarModel.lean](Papers/arxiv_2404_17502/PillarModel.lean))
  pack all occurrences into a single `ArithProg` with `2 ≤ count → 0 < step` and
  `3 ≤ count → step = minPeriod P`, while `occurrences_arithProg_cover` states Fact 2.1 literally
  with common difference `minPeriod P`.

## Formalization Notes

1. **Theorem 3.7 Case-I anchor window (`main.tex` lines 409–413, `arXiv:2404.17502`)**: In the
   proof of Theorem 3.7, Case I chooses `x = min([p .. p + 3τ] ∩ P)` and invokes Property (b) of a
   `τ`-partitioning set to conclude that every occurrence `j` of `P` aligns `j + (x - p)` with an
   element of `P`. When `x < p + τ`, the left context of `x` extends before `p` and may differ
   between `p` and `j`, so `j + (x - p) ∈ P` need not hold; the compiling theorem
   `caseI_literal_counterexample` in [ExtendedIPM.lean](Papers/arxiv_2404_17502/ExtendedIPM.lean) exhibits a concrete
   length-49 binary string `caseICexStr` (`τ = 4`) and valid `4`-partitioning set `caseICexSet`
   satisfying both Definition 3.2 and `HasPeriodicAvoidance` where `x = 5 = p`, yet the occurrence
   at `j = 28` has `28 ∉ caseICexSet`. Shifting the Case-I search window to the interior interval
   `(p + τ, p + 4τ)` guarantees `τ` matching characters on both sides of `x`, so Property (a)
   directly ensures `j + (x - p) ∈ P` and Theorem 3.7 holds unconditionally (`extendedIPMQuery_spec`,
   `thm_long_ipm_complexity`). In Subcase II(a), storing anchors for both endpoints `l` and `r` of
   each `τ`-run (`runAnchors`) symmetrically handles both left-breaking and right-breaking runs.
2. **Claim 6.2 visited-node characterization (`main.tex` line 601, `arXiv:2404.17502`)**: The proof
   of Claim 6.2 states that *"The LCSu of A and B is the depth of the deepest visited node that
   corresponds to a suffix of A"*. Because suffix-link jumps are taken only after a mismatch, a
   suffix of `A` occurring in `B` can be a proper prefix (tree ancestor) of a visited node without
   itself being visited. The compiling theorem `claim62_visited_node_counterexample` in
   [Witnesses.lean](Papers/arxiv_2404_17502/Witnesses.lean) verifies on `A = [0, 1, 2, 3, 1, 2]` (`a = 6`) and
   `B = [0, 1, 2, 3, 4, 4, 4, 4, 4, 4]` (`b = 10`, `a < b < a^2`) that `lcSufLen A B = 2` (for
   suffix `[1, 2]`), whereas every visited substring in `claim62VisitedSubstrings A B` that is a
   suffix of `A` has length `0`. Claim 6.2 itself holds unconditionally and is proved in full via
   `twoPointerScan_spec` ([AsymmetricStreaming.lean](Papers/arxiv_2404_17502/AsymmetricStreaming.lean)) by precomputing the
   deepest suffix-of-`A` ancestor (`maxCommonSuffixOfA`) at each visited node in `O(|A|)` time and
   space.
