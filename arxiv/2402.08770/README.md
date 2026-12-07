# Unitarily Equivalent Bilateral Weighted Shifts with Operator Weights

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unitarily equivalent bilateral weighted shifts with operator weights*
- **Author(s)**: Michał Buchała
- **Copyright**: Copyright © 2024 Michał Buchała (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08770 (`arXiv:2402.08770v1`); DOI: https://doi.org/10.7494/OpMath.2024.44.5.651; Opuscula Math. 44 (5), 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Michał Buchała's paper *Unitarily equivalent bilateral weighted shifts with operator weights* (`arXiv:2402.08770`, Sections 2–3: `preliminaries.tex` and `unitary_equivalence.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `lp (fun _ : ℤ ↦ H) 2` (`l2Z H`) and `EuclideanSpace ℂ (Fin k)` as the canonical Hilbert-space carriers.

Where individual hypotheses of a paper theorem are mathematically redundant in the proof, the Lean formalization proves the strictly stronger generalization (and documents it in each declaration docstring):

- `unitaryEquivalence_bilateralShift_iff_forward`, `comp_bilateralShift_eq_iff_modulus_and_polarFactor`, and `unitaryEquivalence_bilateralShift_doublyCommuting_forward` do not require quasi-invertibility on `T` (only on `S`).
- `isUnitarilyEquivalent_modulus_of_isDiagonalForm` does not require quasi-invertibility on `S` or `T`.
- `unitaryEquivalence_bilateralShift_diagonalForm_iff_eigenbasis` holds for arbitrary `m : ℕ`.
- `zero_col_basis_inner_ne_zero_of_comp_bilateralShift_eq` and `exists_perm_inner_matrixEntry_ne_zero_of_comp_bilateralShift_eq` hold for strictly positive weights and arbitrary orthonormal bases without assuming commutativity or distinct eigenvalues.
- `unitaryEquivalence_bilateralShift_dimTwo_iff_le_two_diagonals` requires distinct eigenvalues only for each target weight `T j` (not for `S j`).

## Module Structure & Source Mapping

| Source location (`arXiv:2402.08770`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (`preliminaries.tex`, definitions) | [`Preliminaries.lean`](Papers/arxiv_2402_08770/Preliminaries.lean) | `l2Z`, `IsStrictPositiveOp`, `IsQuasiInvertible`, `IsUnitarilyEquivalent`, `IsDoublyCommuting`, `coordProjZ`, `coordSingleZ`, `matrixEntry`, `IsUniformlyBounded`, `diagOp`, `bilateralShift`, `unweightedShift`, `unweightedShiftUnit`, `IsDiagonalForm` |
| Section 2, basic shift properties, intertwining & polar decomposition (`LemBasicPropertiesOfOperatorShifts`, `LemInterweavingWeightedShifts`, `LemPolarDecompositionOfShift`) | [`ShiftLemmas.lean`](Papers/arxiv_2402_08770/ShiftLemmas.lean) | `posProd`, `bilateralShift_pow_apply`, `bilateralShift_pow_modulus`, `bilateralShift_adjoint_pow_modulus`, `comp_bilateralShift_pow_eq_iff`, `comp_bilateralShift_adjoint_pow_eq_iff`, `bilateralShift_polarFactor`, `polarFactor_bilateralShift_mem_unitary_of_isQuasiInvertible` |
| Section 3, general characterization, uniqueness from a column, unitary & doubly commuting weights, diagonal form, normal commuting weights on `ℂ^m`, polar factors (`ThmGeneralCharacterizationOfUnitaryEquivalence` through `ThmCharacterizationOfUnitaryEquivalenceByPolarDecompositions`) | [`GeneralCharacterization.lean`](Papers/arxiv_2402_08770/GeneralCharacterization.lean) | `shiftPow`, `colOp`, `exists_unitary_of_colOp`, `colOp_eq_of_comp_bilateralShift_eq_natCast`, `colOp_eq_of_comp_bilateralShift_eq_neg_natCast`, `eq_of_comp_bilateralShift_eq_of_colOp_eq`, `unitaryEquivalence_bilateralShift_iff`, `isUnitarilyEquivalent_bilateralShift_of_mem_unitary`, `unitaryEquivalence_bilateralShift_doublyCommuting_iff`, `unitaryEquivalence_bilateralShift_diagonalForm_iff`, `isUnitarilyEquivalent_modulus_of_isDiagonalForm`, `unitaryEquivalence_bilateralShift_diagonalForm_iff_eigenbasis`, `comp_bilateralShift_eq_iff_modulus_and_polarFactor` |
| Section 3, positive weights, `ℂ²` two-diagonal theorem, sharp `k`-diagonal example, non-vacuity witnesses (`LemNonnegativeWeightsUnitaryConstantOnDiagonals` through `Example`) | [`PositiveWeights.lean`](Papers/arxiv_2402_08770/PositiveWeights.lean) | `nonzeroDiagonals`, `matrixEntry_add_one_eq_of_comp_bilateralShift_eq`, `zero_col_basis_inner_ne_zero_of_comp_bilateralShift_eq`, `exists_perm_inner_matrixEntry_ne_zero_of_comp_bilateralShift_eq`, `unitaryEquivalence_bilateralShift_dimTwo_iff_le_two_diagonals`, `diagFinOp`, `exampleShiftS`, `exampleShiftT`, `example_unitaryEquivalence_sharp`, `exampleWeights`, `exampleWeights_two_dimTwo_witness`, `exampleWeights_two_diagonalForm_witness` |
| Umbrella export | [`arxiv-2402.08770.lean`](Papers/arxiv_2402_08770/) | Re-exports all four submodules |

## Concrete Non-Vacuity Witnesses

In `PositiveWeights.lean`, the explicit positive, pairwise distinct, uniformly bounded weight family `exampleWeights k n i = (k * zCode n + i + 1)⁻¹` instantiates:

- `exampleWeights_sharp` (for any `k ≥ 2`) and `exampleWeights_two_sharp` (`k = 2`), producing unitarily equivalent bilateral shifts on `ℓ²(ℤ, ℂ^k)` intertwined by a unitary with `k` nonzero diagonals while proving no intertwining unitary has at most `k - 1` nonzero diagonals;
- `exampleWeights_two_dimTwo_witness`, confirming non-vacuity of `unitaryEquivalence_bilateralShift_dimTwo_iff_le_two_diagonals` on a pair on `ℂ²` intertwined by a unitary with `2` nonzero diagonals and by no unitary of diagonal form;
- `exampleWeights_two_diagonalForm_witness`, confirming non-vacuity of `unitaryEquivalence_bilateralShift_diagonalForm_iff_eigenbasis` on `ℂ²` with shifted diagonal weights.
