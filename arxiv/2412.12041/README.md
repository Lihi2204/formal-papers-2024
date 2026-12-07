# Formalization of *Conjecture: the set of prime numbers is supernatural* (`arXiv:2412.12041v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All definitions, lemmas, propositions, corollary, open conjecture reformulations, and
computational tables in the compiled source `Mayeux_Hard_Conjecture.tex`
(`arXiv:2412.12041v2`, including figures `exp.png`, `Fermat.png`, and `Fermat2.png`) were
formalized without mathematical statement discrepancies under standard Lean axioms.

## Source & Attribution

- **Title**: *Conjecture: the set of prime numbers is supernatural*
- **Author(s)**: Arnaud Mayeux
- **Copyright**: Copyright © 2025 Arnaud Mayeux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12041 (`arXiv:2412.12041v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, lemmas, propositions, corollary, open
conjecture formulations, and experimental composite witnesses in `Mayeux_Hard_Conjecture.tex`
(`arXiv:2412.12041v2`). Every theorem in this package is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

Because Conjecture 2.1 (*the set of prime numbers is supernatural*) and its Knuth up-arrow
extension (Remark 3.4) are open problems in elementary number theory, they are defined as
`Prop` predicates (`MayeuxPrimeSupernaturalConjecture` and `MayeuxSuperKnuthConjecture`) and
passed as explicit hypotheses wherever assumed (Proposition 3.1, Corollary 3.2, and
Proposition 3.3).

## Module Structure

- `Papers/arxiv_2412_12041/Elevation.lean`: universe-polymorphic elevation structures
  `(E, +, ×, ∧)`, morphisms `ElevationHom`, identity and composition laws, and the canonical
  instances on `ℕ+` and function spaces `ι → E` (Definition 1.1, Example 1.2).
- `Papers/arxiv_2412_12041/NaturalFunctions.lean`: the symbol set `symbolSet` ($\mathscr{F}_s$),
  one-step closure operators `addOp`, `mulOp`, `elevOp` ($A_+, A_\times, A_\wedge$), words over
  these operators, the set of natural functions `naturalFunctions` ($\mathscr{F}_{\mathrm{Natural}}$),
  its induced elevation structure, polynomial functions `PolynomialFunctions`, Fermat's function
  `fermatNatFun`, and explicit power-tower examples (Definitions 1.3–1.4, Example 1.5).
- `Papers/arxiv_2412_12041/Monotonicity.lean`: minimal word length `naturalLength`
  (Definition 1.7), strict-monotonicity preservation lemmas (Lemmas 1.8–1.10), the dichotomy
  that every natural function is either constant or strictly increasing (Proposition 1.6), and
  the contrast between `n ↦ n^n` on `ℕ` and on `ℕ+` (Remark 1.11).
- `Papers/arxiv_2412_12041/Experiments.lean`: formal membership in `naturalFunctions`, explicit
  composite witnesses, and exact witness minimality (`IsLeast`) for the non-polynomial functions
  tested in Section 4: the 10 functions in `exp.png`, the prose example `n ↦ 3^(3^n) + 1`,
  the 59 functions in `Fermat.png` (including `f_{46}(n) = 2^(2^n) + 93` prime for `1 ≤ n < 7`),
  the 20 functions in `Fermat2.png` (including `f_{1267}(n) = 2^(2^n) + 2535` prime for
  `1 ≤ n < 7`), and the full shifted Fermat range `n ↦ 2^(2^n) + 2k + 1` for `0 ≤ k ≤ 1300`.
- `Papers/arxiv_2412_12041/Conjecture.lean`: Conjecture 2.1 (`MayeuxPrimeSupernaturalConjecture`),
  the natural/supernatural subset reformulation (Subsection 2.2), the four partial verification
  cases of Proposition 2.2, conditional consequences (Propositions 3.1 and 3.3, Corollary 3.2),
  and the Knuth hyperoperation extension (Remark 3.4).

## Source-to-Lean Correspondence

| Paper item (`Mayeux_Hard_Conjecture.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition 1.1 (Elevation structure & morphism) | `ElevationStructure`, `ElevationHom`, `ElevationHom.id`, `ElevationHom.comp` |
| Example 1.2 (`ℕ+`, `ℕ+ → ℕ+`, evaluation) | `pnatElevation`, `funElevation`, `evalElevationHom` |
| Definition 1.3 (Operators $A_+, A_\times, A_\wedge$) | `symbolSet`, `addOp`, `mulOp`, `elevOp` |
| Definition 1.4 ($\mathscr{F}_{\mathrm{Natural}}$) | `naturalFunctions`, `naturalFunctionsElevation` |
| Example 1.5 (Polynomials, Fermat, towers) | `PolynomialFunctions`, `polynomialFunctions_subset_add_mul_symbolSet`, `fermatNatFun_mem_iter`, `example_*_mem_naturalFunctions` |
| Proposition 1.6, Definition 1.7 | `naturalLength`, `naturalFunction_const_or_strictMono` |
| Lemmas 1.8–1.10 | `naturalFun_lem0`, `naturalFun_lem1`, `naturalFun_lem2` |
| Remark 1.11 (`n ↦ n^n` on `ℕ` vs `ℕ+`) | `nat_self_pow_not_const`, `nat_self_pow_not_strictMono`, `pnat_self_pow_strictMono` |
| Conjecture 2.1 & Subsection 2.2 | `MayeuxPrimeSupernaturalConjecture`, `IsNaturalSubset`, `IsSupernaturalSubset`, `mayeuxPrimeSupernaturalConjecture_iff_isSupernaturalSubset` |
| Proposition 2.2 (items 1–4) | `evidence_polynomial`, `evidence_exp_add`, `evidence_fermat`, `evidence_experiments` |
| Proposition 3.1 | `infinitely_many_composite_values_of_conjecture` |
| Corollary 3.2 | `infinitely_many_composite_fermat_pnat_of_conjecture`, `infinitely_many_composite_fermat_of_conjecture` |
| Proposition 3.3 | `arbitrarily_large_prime_formula_of_not_conjecture` |
| Remark 3.4 (Knuth up-arrow extension) | `knuthArrow`, `knuthFunctions`, `MayeuxSuperKnuthConjecture`, `mayeuxSuperKnuthConjecture_imp` |
| Section 4 (`exp.png`, `3^(3^n)+1`, `0 ≤ k ≤ 1300`) | `ExperimentalFunctions`, `expTableFunctions`, `threeTowerAddOneFun`, `fermatTableOneFunctions`, `fermatTableTwoFunctions`, `fermatShiftRangeFunctions`, `expFun*_isLeast_not_prime`, `fermatTable*Functions_isLeast_not_prime`, `fermatShiftFun_46_prime_lt_seven`, `fermatShiftFun_1267_prime_lt_seven`, `experimentalFunctions_subset_naturalFunctions`, `experimentalFunctions_range_not_subset_prime` |
