# A Simple Construction of Tournaments with Finite and Uncountable Dichromatic Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arpan Sadhukhan's preprint *"A Simple Construction of Tournaments with Finite and Uncountable Dichromatic Number"* (`arXiv:2401.00829v1`).

## Source & Attribution

- **Title**: *A Simple Construction of Tournaments with Finite and Uncountable Dichromatic Number*
- **Author(s)**: Arpan Sadhukhan
- **Copyright**: \Copyright{Arpan Sadhukhan}
- **Source**: https://arxiv.org/abs/2401.00829 (`arXiv:2401.00829v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, lemmas, observations, and claims in Sections 2.1–2.4 of `arXiv:2401.00829v1` are formalized without `sorry` in Lean 4 using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 2.4, the absence of a countable acyclic coloring (`¬ ∃ c : (ℝ × ℝ) → ℕ, uncountableTournament.IsAcyclicColoring c`) and the uncountable lower bound `ℵ₁ ≤ uncountableTournament.cardinalDichromaticNumber` are proved unconditionally under standard Lean axioms, while the vertex-count identity `#(ℝ × ℝ) = ℵ₁` and the exact equality `uncountableTournament.cardinalDichromaticNumber = ℵ₁` are proved under the explicit hypothesis `(hch : Cardinal.ContinuumHypothesis)`, matching the paper's use of the Continuum Hypothesis.

## Module Structure

| Paper Section | Lean Module | Main Declarations |
|---|---|---|
| Section 2.1 (Checkerboards) | [`Checkerboard.lean`](Papers/arxiv_2401_00829/Checkerboard.lean) | `IsCSparse`, `IsWeakCSparse`, `IsCSparse.preimage_prodMap`, `card_le_two_mul_sub_one_of_isCSparse`, `card_le_add_sub_one_of_isCSparse`, `sparseBlock`, `isCSparse_sparseBlock`, `cSparsePartitionNumber_self_eq`, `card_le_add_two_mul_sub_two_of_isWeakCSparse` |
| Section 2.2 ($\vec{T}_k$) | [`FiniteTournament.lean`](Papers/arxiv_2401_00829/FiniteTournament.lean) | `finiteTournament`, `isTournament_finiteTournament`, `isCSparse_iff_isAcyclic_induce_finiteTournament`, `chromaticNumber_finiteTournament`, `echromaticNumber_finiteTournament` |
| Section 2.3 ($\vec{K}_n^{(m)}$) | [`MultipartiteLowerBound.lean`](Papers/arxiv_2401_00829/MultipartiteLowerBound.lean) | `multipartiteOrientation`, `isOrientationOf_multipartiteOrientation`, `isWeakCSparse_of_not_exists_isCyclicTriangle`, `div_le_triangleFreeChromaticNumber_multipartiteOrientation`, `div_le_chromaticNumber_multipartiteOrientation` |
| Section 2.4 ($\vec{T}_{\aleph_1}$) | [`UncountableTournament.lean`](Papers/arxiv_2401_00829/UncountableTournament.lean) | `uncountableTournament`, `isTournament_uncountableTournament`, `countable_of_pairwise_disjoint_ereal_interval`, `not_exists_nat_acyclicColoring_uncountableTournament`, `aleph_one_le_cardinalDichromaticNumber_uncountableTournament`, `mk_uncountableTournament_of_ch`, `cardinalDichromaticNumber_uncountableTournament_of_ch` |
| Umbrella Export | [`../arxiv-2401.00829.lean`](Papers/arxiv_2401_00829/) | Public re-export of all four modules |
