# Ducci on $\mathbb{Z}_m^n$ and the Maximum Length for $n$ Odd

Formalization in Lean 4 of Mark L. Lewis and Shannon M. Tefft, *Ducci on $\mathbb{Z}_m^n$ and the Maximum Length for $n$ Odd* (`arXiv:2403.05319`).

## Formalization Notes

- In the base case $l = 1$ of Lemma `\label{coefficient_at_period}`, the parity of $a_{d, s}$ modulo $2$ is derived directly from reduction modulo $2$ (`Ducci.coeff_zmod_two_of_odd`) and combined with the congruence modulo $m_1$ via the Chinese Remainder Theorem. In the inductive step $l \to l + 1$, the lifting computation is carried out directly in $\mathbb{Z}/m\mathbb{Z}$ via cyclic convolution (`Ducci.coeff_add`), yielding the same positive odd witness $z = n (z')^2 m_1 + 2 z'$.
- All paper-specific declarations live inside `namespace Papers.arxiv_2403_05319`.

## Source & Attribution

- **Title**: *Ducci on $\mathbb{Z}_m^n$ and the Maximum Length for $n$ Odd*
- **Author(s)**: Mark L. Lewis, Shannon M. Tefft
- **Copyright**: Copyright © 2024 Mark L. Lewis, Shannon M. Tefft (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05319 (`arXiv:2403.05319`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every compiled definition, lemma, and theorem of `main.tex` (`arXiv:2403.05319`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional assumptions.

All statements are formulated on the shared modular Ducci carriers in `PaperLib.NumberTheory.DucciSequence.Basic` and `PaperLib.NumberTheory.DucciSequence.Coefficients` (`Ducci.step`, `Ducci.shift`, `Ducci.basicTuple`, `Ducci.cycle`, `Ducci.len`, `Ducci.per`, `Ducci.maxLen`, `Ducci.maxPer`, `Ducci.cycleSet`, `Ducci.cycleSubgroup`, and `Ducci.coeff`).

## Module Map

| Module | Source section / labels | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_05319/Predecessors.lean` | Section 2 (`Background`): predecessors (`main.tex:102`), `\label{n_odd_Length_0}` | `IsPredecessor`, `HasPredecessor`, `predecessors`, `halfShift`, `predecessors_eq_pair_of_odd_even`, `ncard_predecessors_eq_two_of_odd_even`, `hasPredecessor_iff_even_sum`, `maxLen_eq_zero_of_odd_odd`, `cycleSubgroup_eq_top_of_odd_odd`, `existsUnique_predecessor_of_odd_odd` |
| `Papers/arxiv_2403_05319/PeriodCoefficients.lean` | Sections 2–3: `\label{coefficients_sum_to_power_of_2}`, `\label{coefficient_at_period}` | `sum_coeff_eq_two_pow`, `coeff_modEq_of_odd_modulus`, `coeff_modEq_two_mul_odd`, `exists_odd_pos_coeff_modEq` |
| `Papers/arxiv_2403_05319/MainTheorems.lean` | Sections 1 & 3: `\label{n_odd_length}`, `\label{n_odd_Cycle_subgroup}` | `maxLen_eq_of_odd`, `len_eq_of_odd_sum`, `len_eq_of_odd_val_sum`, `sumDvdSubgroup`, `exists_odd_sum_preimage_of_mem_cycleSet`, `cycleSubgroup_eq_of_odd`, `cycleSet_eq_of_odd` |
| `Papers/arxiv_2403_05319/Examples.lean` | Worked examples (`main.tex:54`, `169-171`) & concrete checks | `iterate_three_zero_three_vals`, `cycle_three_zero_three`, `predecessors_three_zero_three`, `maxLen_three_six`, `maxLen_five_twelve`, `coeff_at_period_three_four_example` |
| `Papers/arxiv_2403_05319.lean` | Umbrella export | Re-exports all four paper modules |
