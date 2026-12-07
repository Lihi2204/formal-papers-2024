# Boundary Labeling in a Circular Orbit (`arXiv:2403.19052`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Boundary Labeling in a Circular Orbit* (TeX manuscript title:
*On Orbital Labeling with Circular Contours*) by Annika Bonerath, Martin Nöllenburg, Soeren
Terziadis, Markus Wallinger, and Jules Wulms.

## Source & Attribution

- **Title**: *Boundary Labeling in a Circular Orbit* (TeX manuscript title: *On Orbital Labeling with Circular Contours*)
- **Author(s)**: Annika Bonerath, Martin Nöllenburg, Soeren Terziadis, Markus Wallinger, Jules Wulms
- **Copyright**: Copyright © 2024 Annika Bonerath, Martin Nöllenburg, Soeren Terziadis, Markus Wallinger, Jules Wulms (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19052 (`arXiv:2403.19052v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All definitions, algorithms, correctness proofs, complexity reductions, and counterexample witnesses
live in `namespace Papers.arxiv_2403_19052` and are exported via `Papers/arxiv_2403_19052.lean`.
Euclidean leader geometry is modeled natively in `Plane := EuclideanSpace ℝ (Fin 2)` using genuine
circular orbital arcs (`orbitalArc`) and closed radial segments (`segment ℝ`), algorithmic time
bounds are certified in `Cslib.Algorithms.Lean.TimeM ℕ`, NP-hardness is certified in
`Cslib.Complexity.NPHard` via polynomial-time reductions from `Cslib.Complexity.Partition` under
standard binary encodings (`encNat`, `encIntBin`, `encList`, `encPair`), and minimum-cost bipartite
matching reuses `Cslib.Algorithms.Lean.MaxFlow` (`IsMinCostPerfectMatching`, `IsFeasiblePotential`,
`permMatching`, and `hungarian`).

| Module | Contents |
| --- | --- |
| `Defs.lean` | Circular angle arithmetic, Euclidean `Plane`/`Disk`/`Feature`/`Leader`/`Leader.trace`, exact non-crossing criteria, COSA space (Section 2), 3-feature non-vacuity witness |
| `UniformPorts.lean` | Observation 3.1 (`A_≡^locked`, `A_≡^free`), Lemma 3.2 (fixed-port & global uncrossing), non-uniform counterexample witness |
| `FreeCandidates.lean` | Observations 4.1–4.3 (innermost-feature freedom, unique avoiding outer leaders), Lemma 4.4 (locked port offsets) |
| `CuttingLine.lean` | Lemma 4.5 (crossing-free radial cutting line), Lemma 4.6 (`≤ n²` aligned innermost ports), flat-slope continuum witness |
| `LockedOrderArcs.lean` | Two-piece linear orbital angle, outer leader disjointness, aggregate open arcs `(L_j, U_j)`, canonical `lockedLabelingAt` |
| `LockedOrder.lean` | Section 4.1 exact `O(n²)` `TimeM ℕ` solver for `C^free O^locked S A^locked` and `C^free O^locked S_≡ A_≡^free` |
| `LockedOrderNotes.lean` | Compiling witnesses for disconnected admissible sets and unattained open infima in Section 4.1 |
| `PoBoundaryDefs.lean` | Genuine Euclidean `po`-leaders on `Plane`, `PoInstance`, `PoTree`, coordinate non-crossing characterization |
| `PoBoundaryLabeling.lean` | Complete Benkert–Haverkort–Kroll–Nöllenburg [5] `O(m³)` interval dynamic program (`solvePoBoundaryLabeling`) |
| `FreeOrderUniform.lean` | Lemma 4.7 reduction to `po`-Boundary Labeling and Theorem 4.8 exact `O(n⁵)` solver for `C^free O^free S_≡ A_≡` |
| `NPHardnessDefs.lean` | Binary-encoded Euclidean decision instances (`encOrbitalDecision*`), exact Cartesian coordinate fidelity, polynomial-time `Partition` reductions (`partitionToOrbital*`) |
| `NPHardnessYes.lean` | YES-direction constructive crossing-free orbital labeling for `partitionToOrbital` across all anchor modes |
| `NPHardness.lean` | Converse (NO-direction) proof, Theorem 4.9 `Cslib.Complexity.NPHard` proofs for all three `S_≢` variants, and odd-sum parameter witness |
| `LockedCandidatesOrder.lean` | Circular two-pointer sweep (`sortedOffsetHits`) and Section 5.1 exact `O(n² |C|)` solver (`C^locked O^locked`) |
| `RealHungarian.lean` | Real-valued `O(n³)` primal-dual Hungarian solver (`hungarianReal`) + upstream `Cslib.Algorithms.Lean.MaxFlow.hungarian` bridge |
| `LockedCandidatesMatching.lean` | Regular-`n`-gon decomposition, Section 5.2 exact `O(n² |C|) ≤ O(n |C|²)` solver (`C^locked O^free S_≡ A_≡`), naive matching witness |

## Paper-to-Lean Fidelity Table

| Paper Result | Lean Declaration (`Papers.arxiv_2403_19052.*`) | Module |
| --- | --- | --- |
| Sections 1–2: Disk, features, `or`-leaders, COSA space | `Disk`, `Feature`, `Leader`, `Leader.trace`, `OrbitalInstance`, `RawLabeling`, `IsValidLabeling`, `IsOptimalLabeling` | `Defs.lean` |
| Non-vacuity witness | `sampleThreeFeatureInstance`, `exists_nondegenerate_valid_labeling` | `Defs.lean` |
| Observation 3.1 | `observation_3_1_locked`, `observation_3_1_free` | `UniformPorts.lean` |
| Lemma 3.2 | `min_perm_assignment_isCrossingFree`, `lemma_3_2` | `UniformPorts.lean` |
| Observation 4.1 | `observation_4_1` | `FreeCandidates.lean` |
| Observation 4.2 | `observation_4_2` | `FreeCandidates.lean` |
| Observation 4.3 | `observation_4_3` | `FreeCandidates.lean` |
| Lemma 4.4 | `lockedPortOffset`, `portAngle_eq_innermost_add_offset`, `lemma_4_4` | `FreeCandidates.lean` |
| Section 4.1 `O(n²)` algorithm | `admissible_iff_in_open_arcs`, `solveLockedOrderFreeCandidates`, `solveLockedOrderFreeCandidates_time_le`, `solveLockedOrderFreeCandidates_correct`, `solveLockedOrderFreeCandidates_uniformFree` | `LockedOrderArcs.lean`, `LockedOrder.lean` |
| Lemma 4.5 | `lemma_4_5` | `CuttingLine.lean` |
| Lemma 4.6 | `candidateInnermostPorts`, `card_candidateInnermostPorts_le`, `lemma_4_6` | `CuttingLine.lean` |
| Benkert et al. [5] `O(m³)` `po`-BL DP | `solvePoBoundaryLabeling`, `solvePoBoundaryLabeling_time_le`, `solvePoBoundaryLabeling_correct` | `PoBoundaryDefs.lean`, `PoBoundaryLabeling.lean` |
| Lemma 4.7 | `poInstanceOfOrbital`, `lemma_4_7` | `FreeOrderUniform.lean` |
| Theorem 4.8 | `solveFreeOrderUniform`, `theorem_4_8_time_le`, `theorem_4_8` | `FreeOrderUniform.lean` |
| Theorem 4.9 | `OrbitalDecisionInstance.feature_position_coords`, `computableInPolyTime_partitionToOrbital`, `computableInPolyTime_partitionToOrbitalLocked`, `theorem_4_9_uniformFree`, `theorem_4_9_uniformLocked`, `theorem_4_9_nonUniformLocked` | `NPHardnessDefs.lean`, `NPHardnessYes.lean`, `NPHardness.lean` |
| Section 5.1 `O(n² |C|)` algorithm | `solveLockedCandidatesLockedOrder`, `section_5_1_locked`, `section_5_1_uniformFree` | `LockedCandidatesOrder.lean` |
| Section 5.2 `O(n |C|²)` algorithm | `hungarianReal`, `hungarianReal_time_le`, `hungarianReal_correct`, `hungarian_int_orbital_bridge`, `solveLockedCandidatesFreeOrder`, `section_5_2_locked`, `section_5_2_uniformFree` | `RealHungarian.lean`, `LockedCandidatesMatching.lean` |

## Formalization Notes

During formalization of `arXiv:2403.19052v1`, six minor statement or proof-detail subtleties were
identified, witnessed by compiling counterexamples, and sharply repaired while preserving all main
algorithmic and complexity theorems of the paper:

1. **Lemma 3.2 (`S_≡` hypothesis)**: The text states Lemma 3.2 in Section 3 without explicitly
   repeating `S_≡`, although the port-swapping argument requires equal label lengths so that
   swapping two features' cyclic slots leaves the port set invariant.
   `Papers.arxiv_2403_19052.lemma_3_2_nonUniform_counterexample` exhibits a 3-feature `S_≢`
   instance (`nonUniformCounterexampleInstance`) whose unique length-minimal COSA labeling crosses,
   while `lemma_3_2` proves the theorem verbatim for all `C O^free S_≡ A_≡` instances.
2. **Section 4.1 (disconnected admissible region and open infimum)**: The paper describes the
   aggregate admissible set `⋂ I_{i,j}` as a single interval and optimizes over its endpoints. In
   general, intersecting circular open arcs can yield a disconnected union of open intervals
   (`Papers.arxiv_2403_19052.section_4_1_disconnected_admissible_counterexample`), and because
   strict Euclidean disjointness makes the feasible region open, the infimum over strictly
   crossing-free labelings need not be attained inside the open feasible set
   (`Papers.arxiv_2403_19052.section_4_1_open_infimum_counterexample`). The repaired `O(n²)` solver
   `solveLockedOrderFreeCandidates` scans all `O(n)` critical-point subintervals and computes exact
   feasibility together with the exact infimum total leader length
   (`solveLockedOrderFreeCandidates_correct`).
3. **Lemma 4.6 (existential vs. universal port alignment)**: The text writes that in an optimal
   labeling some feature has zero orbital angle. When opposing radii balance (`r_0 + r_1 = r_2`), a
   continuum of optimal labelings exists whose interior labelings have no zero-length orbital arc
   (`Papers.arxiv_2403_19052.lemma_4_6_continuum_counterexample`). `lemma_4_6` proves the exact
   existential statement required by Theorem 4.8: an optimal labeling with
   `wrapAngle (L.portAngle i₀) ∈ candidateInnermostPorts inst` always exists.
4. **Lemma 4.7 (typographic length of `V`)**: The statement writes `(n - 1) 2π` for the length of
   the vertical boundary `V`, whereas the construction places the `n - 1` ports at `y(v) ∈ (0, 2π)`
   (`(k + 1) * 2π / n`). Formalizing `poInstanceOfOrbital` with `y_k = (k + 1) * (2π / n) ∈ (0, 2π)`
   and `x_V = inst.disk.radius` recovers the exact 1-to-1 correspondence (`lemma_4_7`).
5. **Theorem 4.9 (odd-sum factor-of-2 gap)**: On the odd-sum NO-instance `X = [1, 2] ∉ Partition`
   (`S = 3`, `n = 2`), the literal parameter choice in the paper's proof of Theorem 4.9
   (`C = S + 2 = 5`, `λ(p_U) = λ(p_D) = 1`, `r_U, r_D > (S + 2) / (4π) = 5 / (4π)`,
   `p_i = (0, i / (4π n²))`, budget `L_radial + 1 / 2`) still admits a crossing-free labeling below
   budget because `|A - B| = 1` gives `θ_U + θ_D = π / (S + 2) = π / 5` rather than `2π / (S + 2)`
   (`Papers.arxiv_2403_19052.theorem_4_9_odd_sum_counterexample`). Scaling the disk radius to
   `R = 8 (n + 1)² (S + 2)` in `partitionToOrbital` closes the gap uniformly for all inputs
   (including odd sums, zero entries, and empty lists) and proves `Cslib.Complexity.NPHard` for all
   three variants (`theorem_4_9_uniformFree`, `theorem_4_9_uniformLocked`,
   `theorem_4_9_nonUniformLocked`).
6. **Section 5.2 (naive `K_{n, |C|}` bipartite matching when `|C| > n`)**: Under the Section 1
   non-overlapping tiling requirement (`S_≡`, `∑ λ = C`), valid ports must form a regular `n`-gon
   inside `C`. When `|C| > n`, an unconstrained minimum-weight matching in `K_{n, |C|}` can select
   non-equidistant candidates that yield overlapping labels (`C = {0, π / 2, π}`) or produce a
   matching when no valid tiling exists (`C = {0, 2π / 3, 4π / 3}`;
   `Papers.arxiv_2403_19052.section_5_2_bipartite_matching_counterexample`). Extracting all
   `≤ ⌊|C| / n⌋` disjoint complete regular `n`-gons in `C` via `extractRegularNgonRoots` and
   solving each square `n × n` assignment via `hungarianReal` (`O(n³)`) yields an exact optimal
   crossing-free solver in `O(n² |C|) ≤ O(n |C|²)` time (`section_5_2_locked`,
   `section_5_2_uniformFree`).
