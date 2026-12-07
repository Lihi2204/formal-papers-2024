# Elemental Patterns from the Erdős Straus Conjecture (`arXiv:2403.16047`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kyle Bradford, *Elemental Patterns from the Erdős Straus Conjecture*
(`arXiv:2403.16047v1`, 2024).

## Formalization Notes

Discrepancies identified between the compiled LaTeX source (`divisors.tex`, `arXiv:2403.16047v1`) and Lean 4 verification:

1. **Missing prime factor `p` in the Type I pairwise-GCD expression for `z` (Section 4, proof of Proposition 3, `divisors.tex`, line 414)**
   - **Source text**: Setting `m = gcd(x, y, z)`, `a = gcd(x, y) / m`, `b = gcd(x, z) / m`, and `c = gcd(y, z) / m` for a Type I solution `(x, y, z)` (`p ∤ y`), the text writes `x = a * b * m`, `y = a * c * m`, and `z = b * c * m`.
   - **Note**: For a Type I solution of `4 / p = 1 / x + 1 / y + 1 / z`, the prime `p` divides `z` while dividing neither `x` nor `y`. Consequently `p` divides none of `m`, `b`, or `c`, so `z` carries an additional factor of `p`: `z = p * b * c * m`. The statement of Proposition 3 itself and the subsequent algebraic steps (`(b + c) * p = 4 * a * b * c * m - a` and `d = a ^ 2 * m`) are unaffected.
   - **Counterexample and formalization**: At the prime `p = 5`, `(x, y, z) = (2, 4, 20)` is a Type I solution (`4 / 5 = 1 / 2 + 1 / 4 + 1 / 20`, `5 ∤ 4`) with `m = 2`, `a = 1`, `b = 1`, and `c = 2`, for which `b * c * m = 4 ≠ 20 = z`, whereas `z = 5 * b * c * m`. Proved in `Papers.arxiv_2403_16047.not_typeI_thd_eq_mul_gcd_five`, with the repaired parametrization `z = p * b * c * m` proved in `Papers.arxiv_2403_16047.typeI_gcd_parametrization` (`Papers/arxiv_2403_16047/NecessaryConditions.lean`).

2. **Type I offset row for `p = 47` in Table 1 (Section 3, `divisors.tex`, line 175)**
   - **Source text**: For `p = 47` (`⌈47 / 4⌉ = 12`), Table 1 lists `{0, 1, 2, 3, 4, 5, 9, 12}` as the set of offsets `k` (`x = ⌈p / 4⌉ + k`) yielding Type I solutions.
   - **Note**: At `p = 47` and `k = 5` (`x = 17`), the equation `4 / 47 = 1 / 17 + 1 / y + 1 / z` (equivalently `21 * y * z = 799 * (y + z)`) has no solution in positive integers `17 ≤ y ≤ z` (and hence no Type I solution). Conversely, `k = 6` (`x = 18`, which belongs to the `k ∣ ⌈p / 4⌉` family noted on line 155 since `6 ∣ 12`, with divisor witness `d = 54` giving `(18, 36, 564)`) and `k = 8` (`x = 20`, with divisor witness `d = 50` giving `(20, 30, 564)`) both yield Type I solutions. The complete set of Type I offsets for `p = 47` is `{0, 1, 2, 3, 4, 6, 8, 9, 12}`. All other rows of Table 1 and all rows of Table 2 for primes `p < 100` match their exact solution sets.
   - **Counterexample and formalization**: Proved in `Papers.arxiv_2403_16047.not_exists_isErdosStrausSolution_fortySeven_seventeen`, `Papers.arxiv_2403_16047.not_exists_isTypeIDivisorWitness_fortySeven_seventeen`, `Papers.arxiv_2403_16047.isTypeIDivisorWitness_fortySeven_eighteen_fiftyFour`, and `Papers.arxiv_2403_16047.isTypeIDivisorWitness_fortySeven_twenty_fifty` (`Papers/arxiv_2403_16047/ResiduePatterns.lean`), as well as `Papers.arxiv_2403_16047.typeIOffsets_thirty_to_sixty` and `Papers.arxiv_2403_16047.typeIOffsets_fortySeven_ne_table_one` (`Papers/arxiv_2403_16047/SmallPrimeTables.lean`).

## Source & Attribution

- **Title**: *Elemental Patterns from the Erdős Straus Conjecture*
- **Author(s)**: Kyle Bradford
- **Copyright**: Copyright © 2024 Kyle Bradford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16047 (`arXiv:2403.16047v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Scope**: Formalizes the complete mathematical content of `divisors.tex` (`arXiv:2403.16047v1`):
  - The modular divisor conjecture (`BradfordDivisorConjecture`, Conjecture 1) and its one-to-one correspondence with ordered solutions `(x, y, z)` (`1 ≤ x ≤ y ≤ z`) of the Erdős–Straus equation `4 / p = 1 / x + 1 / y + 1 / z` for primes `p`.
  - Section 1 prime-square non-divisibility properties (`p ^ 2 ∤ x`, `p ^ 2 ∤ y`, `p ^ 2 ∤ z`) and universal interval bounds `⌈p / 4⌉₊ ≤ x ≤ ⌈p / 2⌉₊`.
  - Section 2 sufficient and necessary modular divisor conditions for Type I (`p ∤ y`) and Type II (`p ∣ y`) solutions (Propositions 1–4 and Corollaries 1–2), explicit bijections (`typeIWitnessEquiv`, `typeIIWitnessEquiv`, `divisorWitnessSumEquiv`), and the logical equivalence `BradfordDivisorConjecture ↔ Nat.ErdosStrausConjecture`.
  - Section 3 offset parameterization `x = ⌈p / 4⌉₊ + k` (`0 ≤ k ≤ ⌈p / 4⌉₊`), guaranteed `k = 0` Type I solutions for odd primes `p % 24 ≠ 1`, guaranteed Type I solutions for primes `p % 4 = 3` when `k ∣ ⌈p / 4⌉₊`, derivation of Mordell's mod-`840` reduction outside `{1, 121, 169, 289, 361, 529}`, Type II vs. Type I separation at `p = 41, k = 3` (`x = 14`), and complete computational verification of Table 1 and Table 2 for all primes `p < 100`.
  - Section 4 proofs, including self-contained proofs of the auxiliary pairwise-GCD parametrizations cited from Bradford (*Integers* **21**, 2021, A24).
- **Axioms**: Every theorem and equivalence is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Namespace**: All paper-specific definitions, theorems, and instances reside in `Papers.arxiv_2403_16047`.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module (`Papers.arxiv_2403_16047`) | Key Declarations |
|:--- |:--- |:--- |
| Abstract & Conjecture 1 | `SufficientConditions.lean`, `NecessaryConditions.lean` | `BradfordDivisorConjecture`, `bradfordDivisorConjecture_iff_erdosStrausConjecture` |
| Section 1: Introductory Material (Equation (1), `p^2 ∤ x, y, z`) | `NecessaryConditions.lean` | `ceil_quarter_le_fst_of_isErdosStrausSolution`, `fst_le_ceil_half_of_isErdosStrausSolution`, `not_sq_dvd_fst_of_isErdosStrausSolution`, `not_sq_dvd_snd_of_isErdosStrausSolution`, `not_sq_dvd_thd_of_isErdosStrausSolution` |
| Section 2: Propositions 1–2 & Corollaries 1–2 | `SufficientConditions.lean` | `IsTypeIDivisorWitness`, `IsTypeIIDivisorWitness`, `typeISnd`, `typeIThd`, `typeIISnd`, `typeIIThd`, `prop_one`, `cor_one`, `cor_one_explicit`, `prop_two`, `cor_two`, `cor_two_explicit` |
| Section 2: Propositions 3–4 & Solution Bijection | `NecessaryConditions.lean` | `typeIDivisor`, `typeIIDivisor`, `prop_three`, `prop_three_typeI`, `prop_four`, `prop_four_typeII`, `typeIWitnessEquiv`, `typeIIWitnessEquiv`, `divisorWitnessSumEquiv` |
| Section 3: Mod-`840` Reduction & Residue-Class Patterns | `ResiduePatterns.lean` | `mordellExceptionalResidues`, `exists_isErdosStrausSolution_of_not_mem_mordellExceptionalResidues`, `bradfordDivisorConjecture_iff_prime_mem_mordellExceptionalResidues`, `exists_isTypeI_ceil_quarter_of_mod_twentyFour_ne_one`, `exists_isTypeI_add_of_mod_four_eq_three` |
| Section 3: Figure 1, Table 1 & Table 2 (`p < 100`) | `SmallPrimeTables.lean` | `typeIOffsets`, `typeIIOffsets`, `admissibleSmallDenominators`, `typeIOffsets_lt_thirty`, `typeIOffsets_thirty_to_sixty`, `typeIOffsets_sixty_to_hundred`, `typeIIOffsets_lt_thirty`, `typeIIOffsets_thirty_to_sixty`, `typeIIOffsets_sixty_to_hundred`, `exists_isErdosStrausSolution_of_prime_lt_hundred` |
| Section 4: Proofs (including GCD parametrizations) | `SufficientConditions.lean`, `NecessaryConditions.lean`, `ResiduePatterns.lean` | `typeI_gcd_parametrization`, `typeII_gcd_parametrization`, `not_typeI_thd_eq_mul_gcd_five` |
