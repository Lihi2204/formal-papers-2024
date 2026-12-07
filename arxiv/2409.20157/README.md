# RSVP: Beyond Weisfeiler Lehman Graph Isomorphism Test

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sourav Dutta and Arnab Bhattacharya, *RSVP: Beyond Weisfeiler Lehman Graph Isomorphism Test* (`arXiv:2409.20157`).

All mathematical definitions, correctness proofs, executable timed runtime bounds, Weisfeiler–Lehman separation benchmarks, and Cai–Fürer–Immerman incompleteness results are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *RSVP: Beyond Weisfeiler Lehman Graph Isomorphism Test*
- **Author(s)**: Sourav Dutta, Arnab Bhattacharya
- **Copyright**: Copyright © 2024 Sourav Dutta, Arnab Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.20157 (`arXiv:2409.20157v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2409_20157` and are re-exported by `Papers/arxiv_2409_20157.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_20157/Defs.lean` | Vertex-deleted subgraph `deleteVertex`, canonical hop-parent sets `rsvpParentSet`, active hops `rsvpActiveHops`, odd-prime encoding `IsPrimeEncoding` / `rsvpPrime`, `avpdQ` / `avpd`, pair/vertex signatures `rsvpPairSig` / `rsvpVertexSig`, certificates `rsvpCertificate`, and `rsvpEquivalent`. |
| `Papers/arxiv_2409_20157/Correctness.lean` | Isomorphism transport for all RSVP stages, **Theorem 1**, **Corollary 1**, one-sided soundness (`isEmpty_iso_of_rsvpCertificate_ne`), and non-vacuity witness (`correctness_nonvacuity_witness`). |
| `Papers/arxiv_2409_20157/DetourBound.lean` | Unique-predecessor detour lemma and global quadratic parent-set bound `∑ v₁, ∑ vₜ, ∑ h, \|pl(v₁, vₜ, h)\|² ≤ 8 m n²`. |
| `Papers/arxiv_2409_20157/TimedBFS.lean` | Adjacency-list representation `AdjListGraph` and executable `TimeM ℕ` implementations of Step 1 (`allPairsBfsM`) and Step 2 (`multiSourceReachM`) with correctness and tight runtime bounds. |
| `Papers/arxiv_2409_20157/TimedAggregate.lean` | Executable `TimeM ℕ` implementation of Step 3 (`aggregateHopParentM` via bucket sort and hop grouping) with correctness and linear runtime bound. |
| `Papers/arxiv_2409_20157/Complexity.lean` | Executable `TimeM ℕ` implementations of Steps 4–5 (`rsvpGraphCertM`, `rsvpCompareM`, `rsvpAlgoM`) using `Cslib.Algorithms.Lean.TimeM.mergeSort`, functional equivalence with `rsvpEquivalent`, **Theorem 2**, and non-vacuity witness (`theorem_2_nonvacuity_witness`). |
| `Papers/arxiv_2409_20157/WLBenchmarks.lean` | General `2`-FWL indistinguishability for strongly regular graphs (`isSRGWith_wlHistogram_two_eq`), Fig. 1(a) `C₆` vs `2 K₃` (`1`-WL fails, RSVP separates), and Fig. 1(b) `4×4` Rook's graph vs Shrikhande graph (`IsSRGWith 16 6 2 2`; `1`-WL and `2`-FWL fail, RSVP separates). |
| `Papers/arxiv_2409_20157/Incompleteness.lean` | **Observation** (incompleteness) and Table 1 CFI benchmark: 28-vertex `cfiK4Untwisted` vs `cfiK4Twisted`, proved non-isomorphic (`cfiK4_not_iso`) via a `ℤ/2ℤ` linear invariant while having identical RSVP certificates for every encoding `P : ℕ → ℕ` (`cfiK4_rsvpEquivalent`, `observation_rsvp_incomplete`). |

## Mapping to Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2409_20157` |
| :--- | :--- |
| Graph Isomorphism (`main.tex:83-91, 157-162`) | `SimpleGraph.Iso` (`G₁ ≃g G₂`, Mathlib) |
| Steps 1–3: `G - v₁`, modified BFS, aggregated `HP` (`main.tex:164-224`) | `deleteVertex`, `rsvpParentSet`, `rsvpActiveHops`, `allPairsBfsM`, `multiSourceReachM`, `aggregateHopParentM` |
| Step 4: Odd-prime encoding, `AvPD`, signatures (`main.tex:226-260`) | `IsPrimeEncoding`, `rsvpPrime`, `isPrimeEncoding_rsvpPrime`, `prime_prod_factorization_eq`, `avpdQ`, `avpd`, `rsvpPairSig`, `rsvpVertexSig` |
| Step 5: Graph certificates and comparison (`main.tex:262-272`) | `rsvpCertificate`, `rsvpEquivalent`, `rsvpEquivalent_iff_exists_equiv`, `rsvpAlgoM`, `rsvpAlgoM_ret_iff` |
| **Theorem 1** (`\label{th:prime}`, `main.tex:277-300`) | `theorem_1_rsvpVertexSig_eq_of_iso`, `theorem_1_rsvpVertexSig_eq_of_iso_canon` |
| **Corollary 1** (`\label{cor:iso}`, `main.tex:302-311`) | `corollary_1_rsvpCertificate_eq_of_iso`, `corollary_1_rsvpCertificate_eq_of_iso_canon` |
| **Observation** — one-sided soundness (`main.tex:313-315`) | `isEmpty_iso_of_rsvpCertificate_ne` |
| **Observation** & Table 1 CFI I/II — incompleteness (`main.tex:313-320, 352`) | `cfiK4Untwisted`, `cfiK4Twisted`, `cfiK4_not_iso`, `cfiK4_rsvpEquivalent`, `observation_rsvp_incomplete` |
| **Theorem 2** (`\label{th:run}`, `main.tex:365-400`) | `theorem_2_rsvp_runtime_bound`, `theorem_2_rsvp_runtime_bound_all`, `rsvpAlgoM_ret_iff` |
| Fig. 1(a) & Table 1 row 1: `C₆` vs `2 K₃` (`main.tex:119-122, 337`) | `cycle6Graph`, `twoTrianglesGraph`, `cycle6_twoTriangles_wl1_indistinguishable`, `cycle6_twoTriangles_rsvp_separated`, `cycle6_twoTriangles_not_iso` |
| Fig. 1(b) & Table 1 row 2: `4×4` Rook vs Shrikhande (`main.tex:139-141, 244-247, 338, 402-404`) | `isSRGWith_wlHistogram_two_eq`, `rook4Graph`, `shrikhandeGraph`, `rook4Graph_isSRGWith`, `shrikhandeGraph_isSRGWith`, `rook4_shrikhande_wl1_indistinguishable`, `rook4_shrikhande_wl2_indistinguishable`, `rook4_shrikhande_rsvp_separated`, `rook4_shrikhande_not_iso` |

## Upstream Library Reuse

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Iso`, `SimpleGraph.induce`, `SimpleGraph.Reachable`, `SimpleGraph.dist`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.IsSRGWith`, `Nat.nth Nat.Prime`, `Nat.factorization`, `Multiset.sort`, `ZMod`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`) and `Cslib.Algorithms.Lean.MergeSort` (`TimeM.mergeSort`, `TimeM.mergeSort_correct`, `TimeM.mergeSort_time`).
- **CslibFrontier**: `SimpleGraph.colorHistogram`, `SimpleGraph.IsRegularOfDegree.colorHistogram_eq` (`ColorRefinement`), `SimpleGraph.wlColoring`, `SimpleGraph.wlHistogram`, `SimpleGraph.tupleAtom` (`WeisfeilerLeman`), and `Equiv.exists_apply_eq_iff_map_univ_eq` (`FiberEquiv`).

## Formalization Details

- **Modified BFS semantics**: Deleting `v₁` and running modified BFS from each neighbor `s ∈ N(v₁)` visits every reachable vertex `p ≠ v₁` once at its exact shortest-path distance `d_{G - v₁}(s, p)` and traverses every incident edge `(p, vₜ)`. The resulting parent set `rsvpParentSet G v₁ vₜ h` is therefore canonical and completely independent of adjacency-list order.
- **Average pairwise distance (`AvPD`) and parent-count convention**: Every pair `p, q ∈ rsvpParentSet G v₁ vₜ h` is adjacent to `vₜ`, so `G.Reachable p q` and `G.dist p q ≤ 2` always hold (`rsvpParentSet_reachable_and_dist_le_two`). Following the formal definition `c = |pl|` (`main.tex:214`), `avpdQ` evaluates to `(∑ p ∈ pl, ∑ q ∈ pl, G.dist p q) / (|pl| (|pl| - 1))` when `|pl| ≥ 2`, `1` when `|pl| = 1` (preserving the multiplicative prime factor `P(h)^1`), and `0` when `pl = ∅` (matching the disconnected corner case `main.tex:216`).
- **Exact Step 4 runtime bound (`Theorem 2`)**: In `main.tex:389-392`, the proof of Theorem 2 estimates the Step 4 `AvPD` summation as `O(n³)` overall, whereas on dense graphs such as `Kₙ` the exact sum `∑ v₁, ∑ vₜ, ∑ h, |pl(v₁, vₜ, h)|²` grows as `Θ(n⁴)`. The stated bound `O(m² + m n² + n³)` of Theorem 2 holds unconditionally: `DetourBound.lean` establishes via a unique-predecessor detour argument that for every finite simple graph `∑ v₁, ∑ vₜ, ∑ h, |pl(v₁, vₜ, h)|² ≤ 8 m n²`, yielding an end-to-end timed bound of `112 * (m² + m n² + n³)` in `Complexity.lean` under the unit-cost RAM `TimeM ℕ` model (counting graph traversal, arithmetic, sorting, and list comparison operations).
- **Weisfeiler–Lehman dimension convention**: Following Cai–Fürer–Immerman and `CslibFrontier`, `G.wlHistogram 2 r` denotes the `2`-dimensional folklore WL (`2`-FWL) algorithm, which has the same distinguishing power as the oblivious `3`-WL algorithm referenced in `main.tex:139-141, 402-404`.
