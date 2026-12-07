# Extending Stable and Popular Matching Algorithms from Bipartite to Arbitrary Instances

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gergely Csáji, *Extending Stable and Popular Matching Algorithms from Bipartite to Arbitrary Instances* (`arXiv:2409.16173`), covering all compiled definitions, examples, remarks, lemmas, claims, theorems, corollary, and polynomial-time algorithms on finite loopless multigraphs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Extending Stable and Popular Matching Algorithms from Bipartite to Arbitrary Instances*
- **Author(s)**: Gergely Csáji
- **Copyright**: Copyright © 2024 Gergely Csáji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16173 (`arXiv:2409.16173v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers & Dependencies

All declarations live inside `namespace Papers.arxiv_2409_16173` and build directly on canonical upstream libraries without duplicating foundational definitions:

- `PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic`: undirected multigraphs `Combinatorics.Multigraph V E`, incidence `Inc`, adjacency links `IsLink`, and looplessness `IsLoopless`.
- `CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian` (`Cslib.Algorithms.Lean.MaxFlow.hungarian`): constructive integer-cost bipartite Hungarian algorithm used for exact half-integral LP duals in `MaxW-fPRI`.
- `Mathlib.LinearAlgebra.Matrix.Dual` (`Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`): strong linear programming duality for real-weighted `MaxW-fPRI`.
- `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` (`Turing.MultiTapeTM.ComputableInPolyTime`): formal multi-tape Turing machine polynomial-time computability for Tan's algorithm, the Hungarian dual solver, and all five matching algorithms.

## Module Structure

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2409_16173.lean` | Root re-export module for all 19 submodules |
| `Papers/arxiv_2409_16173/Defs.lean` | Core multigraph matching, stability, pairing, popularity, and criticality definitions |
| `Papers/arxiv_2409_16173/PopularBasics.lean` | Feasible-to-sensible and mixed pairings, pairing transpose, Remarks 1–2, Example 1 |
| `Papers/arxiv_2409_16173/HalfIntegrality.lean` | Balinski (1965) half-integrality, Lemma 1, and critical half-matching existence |
| `Papers/arxiv_2409_16173/DoubleCover.lean` | Bipartite double cover and balanced orientation helpers for half-integrality |
| `Papers/arxiv_2409_16173/TanAlgorithm.lean` | Tan (1991) / Cechlárová–Fleiner (2005) stable half-matching and meta-projection |
| `Papers/arxiv_2409_16173/MaxSRTI.lean` | Theorem 1 (`Max-γ-fSRTI`), unconditional Lemma 1, and Theorem 2 (`Max-fSRTI`) |
| `Papers/arxiv_2409_16173/PairingCycle.lean` | Alternating walk/cycle extraction (Claim 5) for sensible pairings |
| `Papers/arxiv_2409_16173/PairingDecomposition.lean` | Complete finite walk/cycle decomposition of sensible pairings |
| `Papers/arxiv_2409_16173/MaxPopular.lean` | Theorem 3 (`Max-fPRI`), Claim 6 (items 1–5), Remark 3, and `P_6` witness |
| `Papers/arxiv_2409_16173/PopularCritical.lean` | Theorem 4 (`Crit-fPRI`), Claims 7–8, and Claim 9 (items 1–7) |
| `Papers/arxiv_2409_16173/PopularMaxWeight.lean` | LP duality, Corollary 1 (`MaxW-fPRI`), Hungarian duals, and `P_4` witness for Claim 9 item 5 |
| `Papers/arxiv_2409_16173/PolyTimeTan.lean` | Executable Tan algorithm `tanList` and `tanList_polyTime` |
| `Papers/arxiv_2409_16173/PolyTimeTanSound.lean` | Semantic soundness `tanList_sound` of `tanList` |
| `Papers/arxiv_2409_16173/PolyTimeHungarian.lean` | Executable list-based Hungarian dual solver `hungarianDualList` and equivalence |
| `Papers/arxiv_2409_16173/PolyTimeHungarianComp.lean` | Polynomial-time certificate `hungarianDualList_polyTime` |
| `Papers/arxiv_2409_16173/PolyTimeSRTI.lean` | Polynomial-time `algMaxGammaSRTI` (Thm. 1) and `algMaxSRTI` (Thm. 2) |
| `Papers/arxiv_2409_16173/PolyTimePopular.lean` | Polynomial-time `algMaxPRI` (Thm. 3) and `algCritPRI` (Thm. 4) |
| `Papers/arxiv_2409_16173/PolyTime.lean` | Polynomial-time `algMaxWeightPRI` (Cor. 1) and unified algorithm re-exports |
| `Papers/arxiv_2409_16173/Witnesses.lean` | Non-degenerate non-bipartite multigraph witnesses inhabiting all main results |

## Source-to-Lean Coverage

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2409_16173`) |
| :--- | :--- |
| Section 2 definitions (`main.tex:179–321`) | `IsFractionalMatching`, `IsHalfMatching`, `RoommatesInstance`, `GammaRoommatesInstance`, `StrictRoommatesInstance`, `IsFeasiblePairing`, `IsSensiblePairing`, `IsPopularFractionalMatching`, `IsPopularMixedMatching`, `IsExtraPopular`, `IsBarelyDefendable`, `IsCriticalMatching`, `IsPopularCritical`, `IsExtraPopularCritical`, `IsMaxWeightMatching`, `IsPopularMaxWeight`, `IsExtraPopularMaxWeight` (`Defs.lean`) |
| Example 1 (`main.tex:270–276`) | `example1Instance`, `example1M_isHalfMatching`, `example1N_isHalfMatching`, `example1_popularMixed_not_popularFractional` (`PopularBasics.lean`) |
| Remark 1 (`main.tex:292–297`) | `StrictRoommatesInstance.IsExtraPopular.isPopularFractionalMatching`, `StrictRoommatesInstance.IsExtraPopular.isPopularMixedMatching`, `StrictRoommatesInstance.IsPopularMixedMatching.isBarelyDefendable`, `StrictRoommatesInstance.IsPopularFractionalMatching.isBarelyDefendable` (`PopularBasics.lean`) |
| Remark 2 (`main.tex:298–301`) | `IsSensiblePairing.transpose`, `deltaPairing_transpose`, `isSensiblePairing_feasibleToSensible`, `deltaPairing_feasibleToSensible`, `isSensiblePairing_mixedPairing`, `deltaPairing_mixedPairing` (`PopularBasics.lean`) |
| Tan (1991) / Cechlárová–Fleiner (2005) & Meta-Projection (`main.tex:294–295, 305–321`) | `exists_stable_halfMatching`, `tanHalfMatching_isHalfMatching`, `tanHalfMatching_isWeaklyStable`, `copyMultigraph`, `metaProjection` (`TanAlgorithm.lean`); `tanList_polyTime` (`PolyTimeTan.lean`); `tanList_sound` (`PolyTimeTanSound.lean`) |
| Balinski (1965) & Lemma 1 (`main.tex:353–369`) | `exists_convexComb_halfMatchings`, `lemma1_exists_optimal_halfMatching_gammaStable`, `exists_optimal_halfMatching_weaklyStable`, `exists_halfMatching_critical` (`HalfIntegrality.lean`); `lemma1_exists_optimal_halfMatching_gammaStable_unconditional` (`MaxSRTI.lean`) |
| Theorem 1 (`main.tex:370–372`) & Claims 1–2 (`main.tex:377–387`) | `gammaCopy_projection_isGammaStable`, `claim_maxsrti_approx_halfMatching`, `thm_maxsrti_of_stable`, `thm_maxsrti` (`MaxSRTI.lean`); `algMaxGammaSRTI_polyTime`, `algMaxGammaSRTI_sound` (`PolyTimeSRTI.lean`) |
| Theorem 2 (`main.tex:414–416`) & Claims 3–4 (`main.tex:421–431`) | `weakCopy_projection_isWeaklyStable`, `claim_maxsrtisimple_approx_halfMatching`, `thm_maxsrtisimple_of_stable`, `thm_maxsrtisimple` (`MaxSRTI.lean`); `algMaxSRTI_polyTime`, `algMaxSRTI_sound` (`PolyTimeSRTI.lean`) |
| Theorem 3 (`main.tex:456–458`), Claim 5 (`main.tex:477–481`), & Claim 6 (`main.tex:524–531`) | `claim_aux` (`PairingCycle.lean`); `exists_sensiblePairing_walkDecomposition` (`PairingDecomposition.lean`); `claim4_case1`–`claim4_case5`, `thm_maxpri_of_stable`, `thm_maxpri` (`MaxPopular.lean`); `algMaxPRI_polyTime`, `algMaxPRI_sound` (`PolyTimePopular.lean`) |
| Remark 3 (`main.tex:553–557`) | `remark3_part1_extraPopularNoSens4`, `remark3_repaired_maxSize_barelyDefendableNoSens3`, `remark3_literal_counterexample` (`MaxPopular.lean`) |
| Theorem 4 (`main.tex:601–603`), Claims 7–8 (`main.tex:608–620`), & Claim 9 (`main.tex:630–640`) | `popCrit_isCritical_of_stable`, `claim_popmax_c1`–`claim_popmax_c7`, `thm_popcrit_of_stable`, `thm_popcrit` (`PopularCritical.lean`); `claim_popmax_c5_literal_counterexample` (`PopularMaxWeight.lean`); `algCritPRI_polyTime`, `algCritPRI_isSome_iff`, `algCritPRI_sound` (`PolyTimePopular.lean`) |
| Corollary 1 (`MaxW-fPRI`, `main.tex:668–670`) | `exists_optimal_dual_and_maxWeight`, `corollary1_maxWeight_of_dual_and_stable`, `corollary1_maxWeight_popular`, `hungarianHalfDual_isOptimalDual` (`PopularMaxWeight.lean`); `hungarianDualList_eq_hungarian` (`PolyTimeHungarian.lean`); `hungarianDualList_polyTime` (`PolyTimeHungarianComp.lean`); `algMaxWeightPRI_polyTime`, `algMaxWeightPRI_sound` (`PolyTime.lean`) |
| Non-vacuity witnesses | `witnessStrictEnc_nonbipartite_multigraph`, `witnessCritN₀_isCritical`, `witness_maxGammaSRTI_inhabited`, `witness_maxSRTI_inhabited`, `witness_maxPRI_inhabited`, `witness_critPRI_inhabited`, `witness_maxWeightPRI_inhabited` (`Witnesses.lean`) |

## Formalization Notes

During formal verification of `arXiv:2409.16173`, two minor statement-level discrepancies in the compiled source text were identified and resolved with explicit counterexample theorems (under standard Lean axioms) and sharp repairs preserving all downstream results:

1. **Remark 3, sentence 2 (`main.tex:554–555`, `arXiv:2409.16173`)**:
   The first sentence of Remark 3 holds verbatim (`Papers.arxiv_2409_16173.remark3_part1_extraPopularNoSens4`): the Theorem 3 output `M` is extra-popular even when sensible-pairing axiom (4) (which restricts `(e, ∅)` pairings to vertices unsaturated in `N`) is omitted (`IsExtraPopularNoSens4`). The second sentence states that `M` also has maximum size among all fractional-matchings `N` that are barely defendable under the *same* axiom-(4)-omitted definition (`∀ K, ∃ φ` obeying axioms (1)–(3) and (5) with `Δ_φ(N, K) ≥ 0`). Because transposing a pairing `(N, M)` to `(M, N)` exchanges axioms (3) and (4), dropping axiom (4) on defending pairings for `N` removes axiom (3) on the transposed pairing `(M, N)`, allowing an alternating `N–N` path to avoid the `M`-unsaturation guard. In `Papers.arxiv_2409_16173.remark3_literal_counterexample` (`MaxPopular.lean`), we exhibit a concrete 6-vertex path instance (`P_6`) in which the Theorem 3 half-matching `M` has size `2` while a fractional-matching `N` (`remark3CounterN`) of size `5/2` is barely defendable when axiom (4) is omitted. The sharp dual repair—omitting axiom (3) instead of axiom (4) in the defending pairing (`IsBarelyDefendableNoSens3`)—holds unconditionally and is proved in `Papers.arxiv_2409_16173.remark3_repaired_maxSize_barelyDefendableNoSens3` and `Papers.arxiv_2409_16173.thm_maxpri`.

2. **Theorem 4, Claim 9, item 5 (`main.tex:637` vs. proof at `main.tex:653`, `arXiv:2409.16173`)**:
   In the proof of Theorem 4, item 5 of Claim 9 is stated at `main.tex:637` as asserting that for an open alternating walk starting at an `M`-edge `e_0` (`e_0 ≠ ∅`, `e_0 ≠ e_{j_l}`), every positive-weight copy of `e_0` in `M'` has level at least `0` at `v_0` (the internal vertex shared with `f_1`). In `Papers.arxiv_2409_16173.claim_popmax_c5_literal_counterexample` (`PopularMaxWeight.lean`), we exhibit a 4-vertex path instance (`P_4`) with `C = {1}` satisfying all hypotheses of Theorem 4 and Claim 9 where a positive-weight copy of `e_0` has level `-1` at `v_0` (and level `+1` at the outer endpoint `u_0`). As the proof at `main.tex:653` itself shows—by noting that `u_0` is unsaturated in `N`, hence `u_0 ∉ C`, so `e_0` has level `≥ 0` at `u_0`—the intended conclusion is level `≤ 0` at `v_0` (equivalently, level `≥ 0` at `u_0`), which is precisely what the telescoping vote-sum bound at `main.tex:662` uses. We prove the sharp repaired form in `Papers.arxiv_2409_16173.claim_popmax_c5` (`PopularCritical.lean`) and complete the proof of Theorem 4 (`thm_popcrit`) without weakening any conclusion.
