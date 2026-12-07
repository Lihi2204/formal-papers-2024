# Formalization of `arXiv:2407.09144`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexei Vernitski, *Gauss diagrams as cubic graphs: The choice of the
Hamiltonian cycle matters* (`arXiv:2407.09144`, version `2024-07-12`).

## Scope

This formalization covers all mathematical definitions, examples, constructions, and theorems of
Sections 1–4 of the paper, together with the interlacement graph background mentioned in Section 5.
All definitions and theorems compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

- `Papers/arxiv_2407_09144.lean`: root re-export module for `Papers.arxiv_2407_09144`.
- `Papers/arxiv_2407_09144/GaussDiagram.lean`: Gauss diagrams as cubic bipartite Hamiltonian graphs,
  `cyclicVertexEquiv`, `six_le_card_of_cubic_bipartite_hamiltonian`, `chordPartner`,
  `chordMatching`, `chordMatching_bipartite_parity`, `IsDihedralEquiv`,
  `toBasedOrientedGaussCode`, `IsRealizableMatching`, `IsRealizable`, and
  `isRealizableMatching_iff_exists_sign_isPlanar`.
- `Papers/arxiv_2407_09144/Interlacement.lean`: interlacement graphs (`interlaceGraph`,
  `gaussInterlaceGraph`), `even_degree_gaussInterlaceGraph`, dihedral and graph-isomorphism
  invariance, `isConnected_toOrientedPDCode`, `isPlanar_toOrientedPDCode_iff_faceCount`,
  `PDCodeMapIso`, and `not_pdCodeMapIso_of_not_interlaceGraphEquiv`.
- `Papers/arxiv_2407_09144/Minimality.lean`: minimality of the 10-vertex examples — classification
  of 6- and 8-vertex cubic bipartite Hamiltonian chord matchings (`trefoilMatching`,
  `figureEightMatching`), `isRealizable_of_card_lt_ten`,
  `isDihedralEquiv_chordMatching_of_card_lt_ten`, and `interlaceGraphEquiv_of_card_lt_ten`.
- `Papers/arxiv_2407_09144/MobiusLadder.lean`: the 5-Möbius ladder `mobiusLadder5`, three
  Hamiltonian cycles (`hamiltonianCycle1`, `hamiltonianCycle2`, `hamiltonianCycle3`), chord
  matchings `gaussMatching1`, `gaussMatching2`, `gaussMatching3`, computable orbit-count bridge
  `orbitCount_eq_card_orbitMin`, unrealizability `not_isRealizable_hamiltonianCycle1`, planar
  diagrams `curve5_1` (`5_1`) and `curve5_2` (`5_2`), interlacement graph distinction
  `isEmpty_interlaceGraph_iso_gaussMatching2_gaussMatching3`, and headline results
  `hamiltonianCycle_affects_realizability` and `hamiltonianCycle_affects_curve`.
- `Papers/arxiv_2407_09144/FlipMatching.lean`: `flipPerm`, `HasAdjacentInterlacingChords`,
  `singleFlipMatching`, `singleFlipMatching_singleFlipMatching`,
  `crossingRotation_toBasedOrientedGaussCode`, and `isPlanar_toBasedOrientedGaussCode_neg`.
- `Papers/arxiv_2407_09144/FlipSigns.lean`: Euler-characteristic proof of
  `sign_eq_of_isPlanar_hasAdjacentInterlacingChords`.
- `Papers/arxiv_2407_09144/FlipSurgery.lean`: bigon surgery proof of
  `isRealizableMatching_singleFlipMatching` and `isRealizableMatching_singleFlipMatching_iff`.
- `Papers/arxiv_2407_09144/SingleFlip.lean`: graph-theoretic single-flip relation `IsSingleFlip`,
  `IsSingleFlip.symm`, `isRealizable_of_isSingleFlip`, `isRealizable_iff_of_isSingleFlip`, and
  `isSingleFlip_hamiltonianCycle2_hamiltonianCycle3`.

## Source Correspondence

| Paper Location | Lean Declaration(s) |
| --- | --- |
| Section 1, Gauss diagram definition & chord pairing | `cyclicVertexEquiv`, `chordPartner`, `chordMatching`, `IsRealizable` |
| Section 1, minimality claim ("minimal in size") | `isRealizable_of_card_lt_ten`, `isDihedralEquiv_chordMatching_of_card_lt_ten`, `interlaceGraphEquiv_of_card_lt_ten` |
| Section 2, Figures 1, 2, 4, 5, 6, 7 (left) | `mobiusLadder5`, `hamiltonianCycle1`, `hamiltonianCycle2`, `not_isRealizable_hamiltonianCycle1`, `curve5_1`, `isRealizable_hamiltonianCycle2`, `hamiltonianCycle_affects_realizability` |
| Section 3, Figures 3, 7 (right), 8 | `hamiltonianCycle3`, `curve5_2`, `isRealizable_hamiltonianCycle3`, `not_pdCodeMapIso_curve5_1_curve5_2`, `hamiltonianCycle_affects_curve` |
| Section 4, single flip & Figures 9–10 | `IsSingleFlip`, `IsSingleFlip.symm`, `isRealizable_of_isSingleFlip`, `isRealizable_iff_of_isSingleFlip`, `isSingleFlip_hamiltonianCycle2_hamiltonianCycle3` |
| Section 5, interlacement graph | `interlaceGraph`, `gaussInterlaceGraph`, `even_degree_gaussInterlaceGraph` |

## Source & Attribution

- **Title**: *Gauss diagrams as cubic graphs: The choice of the Hamiltonian cycle matters*
- **Author(s)**: Alexei Vernitski
- **Copyright**: Copyright © 2024 Alexei Vernitski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09144 (`arXiv:2407.09144v1`); arXiv math.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
