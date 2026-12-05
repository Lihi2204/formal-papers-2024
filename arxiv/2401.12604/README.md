# On Pigeonhole Principles and Ramsey in TFNP

Lean 4 (`v4.36.0`) formalization of *On Pigeonhole Principles and Ramsey in TFNP* by
Siddhartha Jain, Jiawei Li, Robert Robere, and Zhiyang Xun (`arXiv:2401.12604`).

## Scope

This package formalizes the query-complexity (`TFNP^{dt}`) definitions, reductions, separations,
and proof-complexity characterizations of `arXiv:2401.12604` unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with one explicitly disclosed external
dependency:

- **Formalized unconditionally (21 modules, zero `sorry`s, standard Lean axioms only):**
  - Polynomial robustness of `t-PPP^{dt}` (Theorem 1.10).
  - Matching pseudodistribution, decision-tree collision-freedom bound, and strictness /
    characterization of the Pigeon Hierarchy `PiH^{dt}` and the Pecking Order
    (Lemma 4.8, Theorem 4.7, Theorem 4.9, Theorem 1.8, Theorem 1.11, Theorem 1.12).
  - Randomized decision-tree lower bound separating `2-Pigeon` from `n-PWPP^{dt}`
    (Theorem 1.13 / Corollary 5.1, Lemmas 5.2, 5.3, 5.4, 5.5, 5.6).
  - Ramsey and bipartite Ramsey number bounds (`R_b(K, K) ≤ 4^K` and `2^K ≥ N^2 → N < R_b(K, K)`),
    graph-product reductions from `t-Pigeon` to `Ramsey` and `BiRamsey`, black-box refutation of
    the Goldberg–Papadimitriou conjecture (`Ramsey^{dt} ∉ PPP^{dt}` and `Ramsey^{dt}, BiRamsey^{dt}
    ∉ SAP^{dt}`), and weak `BiRamsey ∈ PAP^{dt}` (Lemma 3.1, Theorem 1.3 / Theorem 3.2,
    Theorem 1.14, Theorem 1.1, Theorem 1.15).
  - Iterated pigeonhole classes `UPLC^{dt}`, `PLC^{dt}`, and `TUPLC^{dt}`: `halfPigeon ∈ UPLC^{dt}`,
    `UPLC ∉ SAP^{dt}`, `UPLC^{dt} ⊆ n-PWPP^{dt}`, `PPP^{dt} ⊈ UPLC^{dt}`, `PLC^{dt} ⊈ UPLC^{dt}`,
    and `TUPLC^{dt} = PAP^{dt}` (Lemma 6.15, Theorem 1.16, Lemma 6.16, Theorem 1.17, Lemma 6.19).
  - Unconditional `ℤ`-Sherali–Adams equivalence `PPADS^{dt} = ℤ-SA` (Theorem 6.6,
    Göös et al. 2022) and convex duality / multilinear rounding (Theorem 6.7,
    Hubáček–Khaniki–Thapen 2024).
  - Gluability framework (`IsGluable`, `IsPolyLogGluable`) and Theorem 6.4:
    every polylog-gluable problem outside `PPADS^{dt}` lies outside `PAP^{dt}`.
  - Gluability of `Sink-of-DAG` (`SoD`, Lemma 6.13).
  - `PPA^{dt} ⊈ PPADS^{dt}` (Beame et al. 1995), gluability of `Lonely_N`, and the `PPA` half of
    Theorem 1.18 (Corollary 6.10): `PPA^{dt} ⊈ PAP^{dt}` (along with an explicit disproof of the
    paper's 1-hop `Leaf_n` completion argument in Lemma 6.9; see `## Formalization Notes`).
  - Total function `BQP` search problems `AllZeroColumn` (`AZC`) and Yamakawa–Zhandry (`YZ`) in
    `PAP^{dt}` via `λ`-wise independent polynomial hash families (Lemma 6.23, Theorem 1.19 / Lemma 6.24).
- **Omitted external corollary (`PLS^{dt} ⊈ PAP^{dt}`, the `PLS` half of Theorem 1.18):**
  The two ingredients proved in `arXiv:2401.12604` are both formalized unconditionally here:
  `isPolyLogGluable_sodFamily` (Lemma 6.13) and
  `not_mem_PAPdt_of_isPolyLogGluable_of_not_mem_PPADSdt` (Theorem 6.4).
  Combining them to conclude `sodFamily ∉ PAPdt` (and hence `¬ PLSdt ⊆ PAPdt`) requires only
  Theorem 6.12, the external cited theorem `[Goeoes2022, Corollary 1]` (`PLS^{dt} ⊈ PPADS^{dt}`,
  Göös–Hollender–Jain–Maystre–Pires–Robere–Tao, *Separations in Proof Complexity and TFNP*,
  FOCS 2022, pp. 1150–1161, DOI `10.1109/FOCS54457.2022.00111`), which is not yet formalized in
  this repository and is intentionally neither axiomatized nor assumed as a hypothesis wrapper.

## Module Overview

Root export: `Papers/arxiv_2401_12604.lean` (namespace `Papers.arxiv_2401_12604`).

| Module | Contents |
|---|---|
| `Basic.lean` | `QueryRel`, `DTReduction`, `RandDTReduction`, `SearchFamily`, `InTFNPdt`, `PolyLogRed`, `pigeonRel`, `tPPPdt`, `tPWPPdt`, `PPPdt`, `PiHdt`, `PAPdt`, `SAPdt` |
| `Robustness.lean` | `PolynomiallyClose`, `tPPPdt_eq_of_polynomiallyClose` (Theorem 1.10) |
| `Pseudoexpectation.lean` | `Conjunction`, `PseudoExpectation`, `PseudoDistribution`, `HolePigeonReduction`, `no_holePigeonReduction_of_collisionFree` (Theorem 4.7) |
| `DecisionTreeBound.lean` | `sum_evalConj_le_of_tInconsistent`, `isCollisionFree_of_queryComplexityGt` (Lemma 4.8) |
| `MatchingPseudo.lean` | `PigeonAssign`, `matchingEval`, `sum_matchingEval_le_of_tInconsistent` (Matching pseudodistribution, Section 4) |
| `PeckingOrder.lean` | `no_dtReduction_pigeon_of_lt` (Theorem 4.9, Theorem 1.11), `tPPPdt_ssubset_succ` (Theorem 1.8), `tPPPdt_eq_iff_polynomiallyClose` (Theorem 1.12) |
| `Compression.lean` | `PigeonDT`, `no_randDTReduction_pigeon_to_weak`, `not_mem_nPWPPdt_tightPigeonTwo` (Theorem 1.13 / Corollary 5.1) |
| `BiRamseyBounds.lean` | `biRamseyNumber`, `biRamseyNumber_le_four_pow`, `lt_biRamseyNumber_of_sq_le` |
| `Ramsey.lean` | `ramseyFamily`, `biRamseyFamily`, `exists_pigeonToRamsey_of_erdos` (Theorem 1.3 / Theorem 3.2), `ramseyFamily_not_mem_SAPdt`, `biRamseyFamily_not_mem_SAPdt` (Theorem 1.14), `ramseyFamily_not_mem_PPPdt` (Theorem 1.1), `biRamseyWeakFamily_mem_PAPdt` (Theorem 1.15) |
| `IteratedPigeonhole.lean` | `uplcFamily`, `plcFamily`, `tuplcFamily`, `halfPigeonFamily_mem_UPLCdt`, `uplcFamily_not_mem_SAPdt`, `uplcFamily_mem_nPWPPdt`, `not_PPPdt_subset_UPLCdt`, `not_PLCdt_subset_UPLCdt` |
| `TightUPLC.lean` | `PAPdt_subset_TUPLCdt`, `tuplcFamily_mem_PAPdt`, `TUPLCdt_eq_PAPdt` (Lemma 6.19) |
| `SheraliAdams.lean` | `sinkOfLineFamily`, `PPADSdt`, `RealSAProof`, `ZSheraliAdamsProof`, `HasPolyLogZSA`, `zSA_of_sinkOfLine_reduction` |
| `SheraliAdamsEquiv.lean` | `sinkOfLine_reduction_of_zSA`, `mem_PPADSdt_iff_hasPolyLogZSA` (Theorem 6.6) |
| `SheraliAdamsDuality.lean` | `exists_epsNonwitnessing_of_no_realSA`, `zSA_of_realSA`, `exists_epsNonwitnessing_of_no_zSA` (Theorem 6.7), `exists_epsNonwitnessing_of_not_mem_PPADSdt` |
| `Gluability.lean` | `IsGluable`, `IsPolyLogGluable`, `not_mem_tPPPdt_of_isPolyLogGluable_of_not_mem_PPADSdt`, `not_mem_PAPdt_of_isPolyLogGluable_of_not_mem_PPADSdt` (Theorem 6.4) |
| `Ppa.lean` | `leafFamily`, `PPAdt`, `lonelyFamily`, `lonelyFamily_mem_PPAdt`, `lonelyFamily_not_mem_PPADSdt`, `leafFamily_not_mem_PPADSdt` |
| `SodBasic.lean` | `sodRel`, `sodFamily`, `PLSdt`, `isTotal_sodRel`, `SodState` |
| `Pls.lean` | `isGluable_sodRel`, `isPolyLogGluable_sodFamily` (Lemma 6.13) |
| `PpaGluability.lean` | `isGluable_lonelyRel`, `isPolyLogGluable_lonelyFamily`, `lonelyFamily_not_mem_PAPdt`, `leafFamily_not_mem_PAPdt`, `not_PPAdt_subset_PAPdt` (`PPA` half of Theorem 1.18 / Corollary 6.10), `leafOneHopComplete_not_gluable` |
| `Quantum.lean` | `polyBoolHash`, `azcFamily`, `yzFamily`, `azcFamily_mem_PAPdt` (Lemma 6.23), `yzFamily_mem_PAPdt` (Theorem 1.19 / Lemma 6.24) |
| `Witnesses.lean` | Unconditional non-degenerate joint-hypothesis witnesses for all custom structures and predicates |

## Paper-to-Lean Theorem Mapping

| Paper Claim (`arXiv:2401.12604`) | Lean Declaration (`Papers.arxiv_2401_12604`) |
|---|---|
| Conjecture 1 (`GoldbergPapadimitriouConjecture`) | `GoldbergPapadimitriouConjecture` (refuted by `ramseyFamily_not_mem_PPPdt`) |
| Theorem 1.1 | `ramseyFamily_not_mem_PPPdt` |
| Theorem 1.3 / Theorem 3.2 | `exists_pigeonToRamsey_of_erdos` |
| Theorem 1.8 | `tPPPdt_ssubset_succ`, `not_polyLogRed_tightPigeon_succ` |
| Theorem 1.10 | `tPPPdt_eq_of_polynomiallyClose` |
| Theorem 1.11 | `no_dtReduction_pigeon_of_lt`, `exists_poly_dom_of_polyLogRed_tightPigeon` |
| Theorem 1.12 | `tPPPdt_eq_iff_polynomiallyClose` |
| Theorem 1.13 / Corollary 5.1 | `no_randDTReduction_pigeon_to_weak`, `not_mem_nPWPPdt_tightPigeonTwo` |
| Theorem 1.14 | `ramseyFamily_not_mem_SAPdt`, `biRamseyFamily_not_mem_SAPdt` |
| Theorem 1.15 | `biRamseyWeakFamily_mem_PAPdt` |
| Theorem 1.16 | `uplcFamily_not_mem_SAPdt` |
| Theorem 1.17 | `not_PPPdt_subset_UPLCdt`, `not_PLCdt_subset_UPLCdt` |
| Theorem 1.18 | `not_PPAdt_subset_PAPdt` (`PPA` half; `PLS` half omitted pending Theorem 6.12 / `[Goeoes2022, Cor. 1]`) |
| Theorem 1.19 / Lemma 6.24 | `yzFamily_mem_PAPdt`, `yzToPigeonRed` |
| Lemma 2.12 | `tPPPdt_subset_succ`, `tPPPdt_subset_of_le`, `tPWPPdt_subset_of_le` |
| Lemma 3.1 | `pigeonToRamseyRed`, `pigeonToBiRamseyRed` |
| Lemma 4.3 | `PseudoDistribution.toPseudoExpectation`, `PseudoDistribution.evalConj_toPseudoExpectation` |
| Theorem 4.7 | `no_holePigeonReduction_of_collisionFree` |
| Lemma 4.8 | `sum_evalConj_le_of_tInconsistent`, `isCollisionFree_of_queryComplexityGt` |
| Theorem 4.9 | `no_holePigeonReduction_pigeon_of_lt`, `no_dtReduction_pigeon_of_lt` |
| Theorem 6.4 | `not_mem_tPPPdt_of_isPolyLogGluable_of_not_mem_PPADSdt`, `not_mem_PAPdt_of_isPolyLogGluable_of_not_mem_PPADSdt` |
| Theorem 6.6 | `mem_PPADSdt_iff_hasPolyLogZSA` |
| Theorem 6.7 | `exists_epsNonwitnessing_of_no_realSA`, `zSA_of_realSA`, `exists_epsNonwitnessing_of_no_zSA` |
| Lemma 6.9 | `leafOneHopComplete_not_gluable` (1-hop completion refuted); `isPolyLogGluable_lonelyFamily` (gluability proved for `Lonely_N`) |
| Corollary 6.10 | `not_PPAdt_subset_PAPdt`, `leafFamily_not_mem_PAPdt`, `lonelyFamily_not_mem_PAPdt` |
| Lemma 6.13 | `isGluable_sodRel`, `isPolyLogGluable_sodFamily` |
| Lemma 6.15 | `halfPigeonFamily_mem_UPLCdt` |
| Lemma 6.16 | `uplcFamily_mem_nPWPPdt`, `UPLCdt_subset_nPWPPdt` |
| Lemma 6.19 | `TUPLCdt_eq_PAPdt` |
| Lemma 6.23 | `azcFamily_mem_PAPdt`, `azcToPigeonRed` |

## Upstream Libraries Reused

- `CslibFrontier.Foundations.BitString.DecisionTree`, `PartialAssignment`, `Multilinear`:
  decision trees, partial assignments, multilinear polynomials, and `lowDegree`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic`, `Erdos`:
  `SimpleGraph.ramseyNumber` and Erdős's probabilistic Ramsey lower bound.
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`:
  algebraic Farkas' lemma for Sherali–Adams convex duality.
- `CslibFrontier.Probability.KWiseIndependent.Polynomial`:
  `Cslib.Probability.IsKWiseIndependentHash` and `isKWiseIndependentHash_polynomialHash` for
  `AllZeroColumn` and Yamakawa–Zhandry.

## Formalization Notes

- **Status of Lemma 6.9 (`Leaf_n` gluability vs. 1-hop completion) and Corollary 6.10 (Section 6.1, `arXiv:2401.12604`)**:
  In the proof of Lemma 6.9 (`Leaf_n` is gluable), the source text defines the completion of a
  partial assignment by querying the neighbors of all vertices appearing in the assignment (1-hop
  completion, `leafOneHopComplete`). As stated, this 1-hop completion does not satisfy the
  gluability property: two individually non-witnessing, jointly consistent 1-hop completions can
  merge into a partial assignment that immediately witnesses a proper leaf (by closing off a
  3-vertex component whose odd size forces an unmatched endpoint). We prove this unconditionally
  for every `N ≥ 5` in `Papers.arxiv_2401_12604.leafOneHopComplete_not_gluable`, so Lemma 6.9 is
  not proved for `Leaf_n` itself via 1-hop completion. The headline separation
  `PPA^{dt} ⊈ PAP^{dt}` (Corollary 6.10 / `PPA` half of Theorem 1.18) remains true and is
  proved unconditionally by routing through the `PPA^{dt}`-complete problem `Lonely_N`
  (`Papers.arxiv_2401_12604.isPolyLogGluable_lonelyFamily`,
  `Papers.arxiv_2401_12604.lonelyFamily_not_mem_PAPdt`,
  `Papers.arxiv_2401_12604.leafFamily_not_mem_PAPdt`, and
  `Papers.arxiv_2401_12604.not_PPAdt_subset_PAPdt`), where every component has size at most 2
  so 1-hop completion closes every touched component completely.
- **Parameter `c` in `tPWPPdt` (`Basic.lean`)**:
  In `Basic.lean`, `tPWPPdt` specializes the constant `c` in `M = (t - 1 + c) * 2^n` to
  positive integers `c ≥ 1`, whereas Definition 1.4 in the paper allows any constant `c > 0`.
  In `Compression.lean`, the quantitative randomized lower bound
  `no_randDTReduction_pigeon_to_weak` holds for any `cN ≥ 1` (covering rational/real `c > 0`),
  while `not_mem_nPWPPdt_tightPigeonTwo` specializes `tPWPPdt` to integer `c ≥ 1`.

## Source & Attribution

- **Title**: *On Pigeonhole Principles and Ramsey in TFNP*
- **Author(s)**: Siddhartha Jain, Jiawei Li, Robert Robere, Zhiyang Xun
- **Copyright**: Copyright © 2024 Siddhartha Jain, Jiawei Li, Robert Robere, Zhiyang Xun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12604 (`arXiv:2401.12604`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
