# Rank-$N$ Dimer Models on Surfaces (`arXiv:2408.12066v1`)

Lean 4 formalization of Sri Tata, *Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *Rank-$N$ Dimer Models on Surfaces*
- **Author(s)**: Sri Tata
- **Copyright**: Copyright © 2024 Sri Tata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12066 (`arXiv:2408.12066v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every declaration across all 24 paper modules in `Papers.arxiv_2408_12066` and the supporting `PaperLib` modules compiles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Coverage**: All compiled mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries of `arXiv:2408.12066v1` (Sections II–IV and Appendices A–B) are formalized, together with non-vacuity checks on `TauCeti.BipartiteRibbonGraph.torusDessin` (genus `1`) and `cycleRibbonGraph 2` (genus `0`).
- **Source discrepancy**: Eq. (6) in `main.tex:222` states the edge linear action without transposition; using the literal non-transposed action violates Eqs. (11) and (15) on `SL_3(ℤ)` connections, as proved by an explicit counterexample in `TransposeCounterexample.lean`. The formalization uses the transposed edge action `(Φ e)ᵀ.mulVecLin` in `WebTrace.lean`; see [Formalization Notes](#formalization-notes).

## Canonical Shared Infrastructure

The formalization reuses upstream canonical carriers and two general-purpose `PaperLib` library modules:

- **`TauCeti.Combinatorics.RibbonGraph.{Basic,EulerCharacteristic,Genus,Examples}`**: finite bipartite ribbon graphs (`TauCeti.BipartiteRibbonGraph`), face permutations, Euler characteristic, genus, and `torusDessin`.
- **`PaperLib.Geometry.PoincareHopf.SpinStructure`**: 2D relative winding (`PoincareHopf.relativeWinding`), singularity crossings, loop reversal/smoothing, discrete spin quadratic refinements (`SpinStructure.QuadraticRefinement`), `H^1` torsor structure, `spinPairingMatrix` orthogonality/inverse, `arfInvariant`, and `±1` theorem.
- **`PaperLib.LinearAlgebra.ExteriorAlgebra.Berezin`**: paired Grassmann generators, Berezin integration (`ExteriorAlgebra.berezinPairInt`), blowup-chain and alternating-cycle sign lemmas, and Berezin determinant identities.

## Module Map (`Papers.arxiv_2408_12066`)

1. `Papers/arxiv_2408_12066/Defs.lean` — incidence fibers, `DimerCover`, `Ciliation`, `clickBlack`/`clickWhite`, canonical reference ciliation `DimerCover.ciliation`, `GraphConnection`, `GLConnection`, `BipartiteLoop`, and `GLConnection.monodromy`.
2. `Papers/arxiv_2408_12066/Blowup.lean` — `Multiweb`, `BlowupMatching`, `toMultiweb`, edge/vertex inversion permutations (`sigmaEdgePerm`, `sigmaBlackPerm`, `sigmaWhitePerm`), `blowupSign`, and reference lift `DimerCover.liftBlowup`.
3. `Papers/arxiv_2408_12066/WebTrace.lean` — vertex antisymmetric tensors (`ketBlack`, `braWhite`), `edgeTensorAction` (`(Φ e)ᵀ.mulVecLin`), `webTrace` (Eqs. (5)–(9)), click signs `(-1)^(N + 1)`, disjoint union multiplicativity, and `GL_N`/`SL_N` gauge transformation laws.
4. `Papers/arxiv_2408_12066/MultiwebSplit.lean` — edge-splitting web `Multiweb.splitWeb`, `blowupMultiwebTrace`, `splitWebTrace`, `multiwebTrace`, and equivalence of Eq. (10) and Eq. (11) (`splitWebTrace_eq_factorialProd_mul_blowupMultiwebTrace`, `multiwebTrace_eq_blowupMultiwebTrace`).
5. `Papers/arxiv_2408_12066/LoopMonodromy.lean` — spanning simple loop multiweb `BipartiteLoop.loopMultiweb`, exterior-power monodromy trace identity `blowupMultiwebTrace_loopMultiweb_slN` and `multiwebTrace_loopMultiweb_slN` (Eq. (15)), and `cycleRibbonGraph`.
6. `Papers/arxiv_2408_12066/TransposeCounterexample.lean` — literal Eq. (6) (`main.tex:222`) operator `edgeTensorActionLiteralEq3` (retaining legacy `Eq3` identifier suffix), explicit `SL_3(ℤ)` connection `sl3CounterexampleConnection` on `cycleRibbonGraph 3`, and disproof `splitWebTraceLiteralEq3_ne_unit_mul_factorialProd_mul_trace`.
7. `Papers/arxiv_2408_12066/SurfaceHomology.lean` — cellular mod-2 chain complex (`chainBoundary1`, `chainBoundary2`), `SurfaceHomologyZ2`, dimension `2g` (`finrank_surfaceHomologyZ2`), and nondegenerate `surfaceIntersectionForm`.
8. `Papers/arxiv_2408_12066/ChordPairing.lean` — combinatorial chord-pairing loop system (`chordLoopQuad`, `permLoopQuad`) and `Fin 4` adjacent-swap base case.
9. `Papers/arxiv_2408_12066/ChordPairingSwap.lean` — adjacent transposition invariance and `permLoopQuad_eq_permSignZ2`.
10. `Papers/arxiv_2408_12066/LoopSystem.lean` — global ciliated edge linear orders (`blackEdgeOrder`, `whiteEdgeOrder`) and `orderedInversionForm` with polarization and cycle quadratic-refinement laws.
11. `Papers/arxiv_2408_12066/LoopQuadForm.lean` — intrinsic loop-system quadratic form `edgeLoopQuadForm` / `invQuadForm` and ciliation-click shift identities.
12. `Papers/arxiv_2408_12066/LoopSystemRelations.lean` — face boundary parity identity `invQuadForm_faceBoundaryCycle` and `invQuadForm_ciliation_faceBoundary` (Eq. (17), Section II.B).
13. `Papers/arxiv_2408_12066/BlowupLoopQuadForm.lean` — projected blowup loop cycle `blowupDiffCycle` and exact Kasteleyn blowup permutation sign identity `permSign_blowupMatching_eq`.
14. `Papers/arxiv_2408_12066/SurfaceSpin.lean` — `KasteleynSigning`, vertex sign gauges, discrete spin correspondence `kasteleynQuadRefinement`, gauge-fixed surjectivity `exists_kasteleynSigning_ref_one`, `H^1` torsor law, Appendix B pairing matrix inverse and `Arf(η) = ±1`, and `torusDessin` check.
15. `Papers/arxiv_2408_12066/CycleWinding.lean` — Section II.B / Section III geometric vector-field construction along bipartite alternating cycles (`AlternatingCycle`, `BlowupAlternatingCycle`, `sec22CycleVectorField`, `relativeWinding`, `loopSpinSign_relativeWinding`) and `face_even_singularity_index_of_kasteleyn`.
16. `Papers/arxiv_2408_12066/PermCycles.lean` — finite permutation cycle partition (`cycleFinset`, `permCycles`, `cycleEquivFin`), transposition merge/split laws, `perm_sign_eq_prod_permCycles`, and adjacent-inversion combinatorics (`invCount`, `exists_adj_inversion`, `invCount_swap_adj`).
17. `Papers/arxiv_2408_12066/RacetrackLoops.lean` — crossing-resolution relations (`CrossingResolutionStep`, `CrossingResolutionTrace`, `prod_loopSpinSign_after_resolutions`) and genuine racetrack loop decomposition (`blowupLoopPerm`, `racetrackLoops`, `racetrackLoopCycle`, `racetrackLoopWinding`, `prod_racetrackLoops_loopSpinSign_eq`, `prod_racetrackLoops_loopSpinSign_eq_canonical`).
18. `Papers/arxiv_2408_12066/RacetrackEdgeSwaps.lean` — two-edge blowup swap combinatorics (`replaceTwoEdges`, `blowupLoopPerm_replaceTwoEdges`), multiweb/inversion invariance, `crossingResolutionStep_of_blowup_swap`, and edge white-endpoint swaps (`swapEdgeWhiteEndpoints`).
19. `Papers/arxiv_2408_12066/RacetrackResolution.lean` — vertex black-sheet and white-sheet adjacent-crossing swaps (`swapBlackSheets`, `swapWhiteSheets`) and constructive crossing-resolution trace `exists_racetrack_crossingResolutionTrace`.
20. `Papers/arxiv_2408_12066/Racetrack.lean` — Section IV.A racetrack construction (`RacetrackEdgeSegment`, `RacetrackRamp`, `rampCrosses_iff`), crossing-inversion bijection (`racetrackTotalCrossings_eq_totalInversions`), `kasteleyn_blowupMatching_sign_eq`, unconditional crossing-resolution spin-sign theorems (`prod_loopSpinSign_racetrack_of_uncrossed`, `racetrack_crossingResolution_eq_spin_sign`, `prod_loopSpinSign_racetrack_kasteleyn`, `prod_loopSpinSign_racetrack`), and genuine `torusDessin` check.
21. `Papers/arxiv_2408_12066/RankOneDimers.lean` — Appendix A Berezin determinant (`berezinIntegral_exp_eq_det`), rank-1 Kasteleyn theorem (`det_kasteleynMatrix_eq_spin_sum`), Grassmann cycle Lemma 2 (`alternatingCycle_grassmann_coeff_eq_loopSpinSign`, `prod_alternatingCycle_grassmann_eq_loopSpinSign`), planar & surface dimer counts (`card_dimerCover_eq_arf_sum`), and `torusDessin` check.
22. `Papers/arxiv_2408_12066/RankNDimers.lean` — twisted Kasteleyn matrix `twistedKasteleynMatrix`, Theorem 3 (`det_twistedKasteleynMatrix_eq_spin_sum`), genus-zero planar reduction (`det_twistedKasteleynMatrix_of_genus_zero_field`), and Corollary 4 (`homologyPartitionFunc_eq_spin_sum`, `totalPartitionFunc_eq_arf_sum`, `sum_multiwebTrace_eq_arf_sum`).
23. `Papers/arxiv_2408_12066/BlowupGrassmann.lean` — Section IV.B blowup Grassmann chain collapse, Lemma 5 (`lem:grassmann_equals_winding_blowup`: `alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign`, `prod_alternatingCycle_grassmann_blowup_eq_loopSpinSign`), Eq. (38) (`blowupGrassmannProd_eq_refSignN_mul_monomial`), racetrack-loop Berezin/determinant bridges (`blowupPairGrassmann_eq_racetrackLoops_sign`, `berezinIntegral_blowupPairGrassmann_eq_racetrackLoops_sign`, `det_twistedKasteleynMatrix_eq_spin_sum_racetrackLoops`), `berezinIntegral_twistedKasteleyn_nilpotentExp_eq_det`, and `torusDessin` verification.
24. `Papers/arxiv_2408_12066/RankNExamples.lean` — joint non-vacuity checks with non-commuting `SL_2(ℚ)` connections on `torusDessin` (`g = 1`) and `cycleRibbonGraph 2` (`g = 0`).

## Paper-to-Lean Index

| Paper Result (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. II.A, Eqs. (5)–(9) (`webTrace`, clicks, disjoint union, `SL_N` invariance) | `webTrace`, `webTrace_clickBlack`, `webTrace_clickWhite`, `webTrace_disjointUnion`, `webTrace_gaugeConnection_slN` (`WebTrace`) |
| Sec. II.A, Eqs. (10)–(13) (multiweb trace, blowup matching sum) | `splitWebTrace_eq_factorialProd_mul_blowupMultiwebTrace`, `multiwebTrace_eq_blowupMultiwebTrace`, `BlowupMatching.blowupSign_eq_neg_one_pow` (`MultiwebSplit`, `Blowup`) |
| Sec. II.A, Eq. (15) (`tr(loop_k, Φ) = ± tr(⋀^k mon(loop))`) | `blowupMultiwebTrace_loopMultiweb_slN`, `multiwebTrace_loopMultiweb_slN` (`LoopMonodromy`) |
| Sec. II.B, Eq. (17) (Kasteleyn face condition & spin correspondence) | `invQuadForm_ciliation_faceBoundary`, `kasteleynQuadRefinement`, `exists_kasteleynSigning_ref_one`, `kasteleynQuadRefinement_eq_iff_gauge` (`LoopSystemRelations`, `SurfaceSpin`), `face_even_singularity_index_of_kasteleyn` (`CycleWinding`) |
| Sec. III Theorem 1 (Rank-1 Kasteleyn on surfaces) | `det_kasteleynMatrix_eq_spin_sum` (`RankOneDimers`) |
| Sec. III Lemma 2 (`lem:grassmann_equals_winding`) | `AlternatingCycle.relativeWinding` (`CycleWinding`), `prod_alternatingCycle_grassmann_kasteleyn`, `alternatingCycle_grassmann_coeff_eq_loopSpinSign`, `prod_alternatingCycle_grassmann_eq_loopSpinSign`, `dimerPairGrassmann_eq_quadRefinement` (`RankOneDimers`) |
| Sec. III.A–B (Planar & surface dimer counts) | `det_kasteleynMatrix_of_genus_zero`, `natAbs_det_kasteleynMatrix_of_genus_zero`, `homologyDimerCount_eq_spin_sum`, `card_dimerCover_eq_arf_sum` (`RankOneDimers`) |
| Sec. IV Theorem 3 (`thm:dks_on_surfaces`) & planar reduction | `det_twistedKasteleynMatrix_eq_spin_sum`, `det_twistedKasteleynMatrix_eq_spin_sum_racetrack`, `det_twistedKasteleynMatrix_of_genus_zero_field` (`RankNDimers`), `det_twistedKasteleynMatrix_eq_spin_sum_racetrackLoops` (`BlowupGrassmann`) |
| Sec. IV Corollary 4 (`Z_ξ(Φ)`, `Z(Φ)`) | `homologyPartitionFunc_eq_spin_sum`, `totalPartitionFunc_eq_arf_sum`, `sum_multiwebTrace_eq_arf_sum` (`RankNDimers`) |
| Sec. IV.A (`item:blowup_loop_projection`) | `rampCrosses_iff`, `racetrackTotalCrossings_eq_totalInversions` (`Racetrack`) |
| Sec. IV.B Lemma 5 (`lem:grassmann_equals_winding_blowup`) & Eq. (38) | `BlowupAlternatingCycle.relativeWinding` (`CycleWinding`), `prod_blowupChain_flanked_grassmann_kasteleyn`, `alternatingCycle_blowup_grassmann_coeff_eq_loopSpinSign`, `prod_alternatingCycle_grassmann_blowup_eq_loopSpinSign`, `blowupGrassmannProd_eq_refSignN_mul_monomial`, `blowupPairGrassmann_eq_racetrackLoops_sign`, `berezinIntegral_blowupPairGrassmann_eq_racetrackLoops_sign` (`BlowupGrassmann`) |
| Sec. IV.B Lemma 6 (`(-1)^s = ∏ (-1)^{1 + wind}`) | `racetrackLoops`, `racetrackLoopWinding`, `prod_loopSpinSign_after_resolutions` (`RacetrackLoops`), `exists_racetrack_crossingResolutionTrace` (`RacetrackResolution`), `prod_loopSpinSign_racetrack_of_uncrossed`, `racetrack_crossingResolution_eq_spin_sign`, `prod_loopSpinSign_racetrack_kasteleyn`, `prod_loopSpinSign_racetrack`, `kasteleyn_blowupMatching_sign_eq` (`Racetrack`) |
| App. A Proposition 7 (`prop:grassmanInt_equals_det`) | `berezinIntegral_prod_one_sub_eq_det`, `berezinIntegral_nilpotentExp_eq_det`, `berezinIntegral_exp_eq_det` (`RankOneDimers`), `berezinIntegral_twistedKasteleyn_nilpotentExp_eq_det` (`BlowupGrassmann`) |
| App. B Lemmas 8–10 (`lem:winding_across_sing`, `lem:winding_reversing_loop`, `lem:resolving_intersection`) | `PoincareHopf.relativeWinding_across_singularity`, `PoincareHopf.relativeWinding_reverse`, `PoincareHopf.relativeWinding_smoothCrossing`, `PoincareHopf.prod_loopSpinSign_resolveCrossing` (`SpinStructure`), `resolving_intersection_loopSpinSign` (`SurfaceSpin`) |
| App. B.1.1 Theorem 11 (Johnson), Lemma 12 (`lem:inv_quad_form`), Lemma 13 (`Arf(η) = ±1`) | `kasteleynQuadRefinement`, `card_surfaceSpinStructure`, `surfaceSpinPairingMatrix_row_orthogonal`, `surfaceSpinPairingMatrix_inv_apply`, `surfaceArfInvariant_eq_one_or_neg_one` (`SurfaceSpin`) |

## Formalization Notes

This section documents mathematical discrepancies identified while formalizing Sri Tata, *Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`), against `main.tex`.

### 1. Transpose Convention in Edge Connection Action (Eq. (6), `main.tex:222`)

- **Compiled source location**: `main.tex`, lines 211–223 (Section II.A, Eq. (6)) compared with lines 294–315 (Eq. (11)) and lines 340–346 (Eq. (15)).
- **Source statement**: Eq. (5) (`main.tex:213-219`) fixes dual basis vectors `⟨σ(1), e_1(w)|` at white vertices and `|σ(1), e_1(b)⟩` at black vertices. Eq. (6) (`main.tex:222`) then writes:
  $$\phi_e\left(\sum_i v_i |i, e\rangle\right) = \sum_{i,j} (\phi_e)_{i,j} v_j |i, e\rangle,$$
  which sends a basis vector `|k, e⟩` (taking `v_i = δ_{i,k}`) to `∑_i (ϕ_e)_{i,k} |i, e⟩`, i.e., left matrix multiplication `(\Phi e).mulVecLin`, yielding pairing entries `⟨j, e | ϕ_e | i, e⟩ = (ϕ_e)_{j,i}`.
- **Discrepancy**: In Eq. (11) (`main.tex:307`), each blowup matching edge `(b^{(i)}, w^{(j)})` contributes `(\phi_{b,w})_{i,j}` (row index `i` at the black vertex and column index `j` at the white vertex), and in Eq. (15) (`main.tex:345`), the loop-$k$ multiweb trace matches `tr(⋀^k mon(loop))` with `mon(L) = ϕ_{b_1,w_1} ϕ_{w_1,b_2} ⋯` (Eq. (14)). Under the literal non-transposed action of Eq. (6), contracting `⟨w|` against `ϕ_e |b⟩` reverses row and column indices to `(ϕ_{b,w})_{j,i}`, turning every edge connection matrix into its transpose `(ϕ_{b,w})ᵀ` and changing `tr(⋀^k mon(loop))` whenever the edge matrices do not commute (`tr(Aᵀ Bᵀ Cᵀ) ≠ tr(A B C)` in general).
- **Lean counterexample**: In `Papers/arxiv_2408_12066/TransposeCounterexample.lean`, `edgeTensorActionLiteralEq3`, `webTraceLiteralEq3`, and `splitWebTraceLiteralEq3` (retaining legacy `Eq3` identifier suffixes) implement the literal non-transposed action of Eq. (6). On the connected 6-cycle `cycleRibbonGraph 3` (`N = 3, k = 1`) equipped with the explicit `SL_3(ℤ)` connection `sl3CounterexampleConnection` (`sl3CounterexampleConnection_det`), theorem `splitWebTraceLiteralEq3_ne_unit_mul_factorialProd_mul_trace` proves that `splitWebTraceLiteralEq3` evaluates to `±24` (reflecting `tr(Aᵀ Bᵀ Cᵀ) = 3`), whereas `(m₀.factorialProd) * tr(⋀^1 mon(loop)) = ±32` (reflecting `tr(A B C) = 4`), so no sign `u : ℤˣ` reconciles literal Eq. (6) with Eq. (11) and Eq. (15).
- **Formalization resolution**: In `Papers/arxiv_2408_12066/WebTrace.lean`, `edgeTensorAction` applies `(Φ e)ᵀ.mulVecLin`, corresponding to `\phi_e(|i, e⟩) = ∑_j (\phi_e)_{i,j} |j, e⟩` (equivalently `⟨j, e | ϕ_e | i, e⟩ = (\phi_e)_{i,j}`), under which `multiwebTrace_eq_blowupMultiwebTrace` (Eq. (10) = Eq. (11)) and `multiwebTrace_loopMultiweb_slN` (Eq. (15)) hold verbatim.
