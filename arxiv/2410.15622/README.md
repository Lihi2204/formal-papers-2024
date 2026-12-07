# Semigroups of Ideals and Isomorphism Problems (`arXiv:2410.15622`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pedro A. García-Sánchez and Salvatore Tringali, *Semigroups of ideals and isomorphism problems* (`arXiv:2410.15622`, DOI: `10.1090/proc/17122`).

All compiled mathematical definitions, constructions, remarks, examples, lemmas, propositions, theorems, and corollaries in `main.tex` are formalized inside `namespace Papers.arxiv_2410_15622` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and no additional axioms. Minor statement discrepancies in two remarks/examples and one proof cross-reference typo are accompanied by Lean counterexamples and sharp repairs documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Semigroups of ideals and isomorphism problems*
- **Author(s)**: Pedro García-Sánchez, Salvatore Tringali
- **Copyright**: Copyright © 2025 Pedro García-Sánchez, Salvatore Tringali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15622 (`arXiv:2410.15622v1`); DOI: https://doi.org/10.1090/proc/17122; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Mathematical Foundations

The formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Power semigroups**: `PowerSemigroup`, `PowerSemigroup.congr`, `PowerSemigroup.singleton` (`PaperLib.Algebra.Group.Pointwise.PowerMonoid.{Defs,Automorphism,Monoid}`)
- **Unit-cancellative monoids**: `Monoid.IsUnitCancellativeMonoid`, `IsCancelMul.toIsUnitCancellativeMonoid` (`PaperLib.Algebra.MonoidFactorization.Noncommutative`)
- **Two-sided ideals and Green's relations**: `Semigroup.IsTwoSidedIdeal`, `Semigroup.GreenJLE`, `Semigroup.GreenJ` (`PaperLib.GroupTheory.Semigroup.{GreenRelations,ReesQuotient}`)
- **Periodic semigroups and positive powers**: `Semigroup.IsPeriodic`, `Semigroup.ppow` (`PaperLib.GroupTheory.Semigroup.Monogenic`)
- **Skew formal power series**: `UnivariateSkewPowerSeries` (`PaperLib.RingTheory.PowerSeries.Skew`)
- **Numerical semigroups**: `AddSubmonoid.IsNumericalSemigroup`, `AddSubmonoid.numericalConductor`, `AddSubmonoid.mem_of_numericalConductor_le` (`TauCeti.NumberTheory.NumericalSemigroup.Basic`)
- **Standard algebraic structures**: `NNRat`, `AddSubmonoid NNRat`, `Multiplicative`, `nonZeroDivisors`, `GaloisField`, `IsCancelMul`, `IsDedekindFiniteMonoid`, `Con`, `Subsemigroup`, `Submonoid`, `WithOne` (`Mathlib`)

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2410_15622.lean](Papers/arxiv_2410_15622/) | Root umbrella re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2410_15622/Defs.lean) | Core definitions (`Unitization`, `IdealSemigroup`, `fgIdealSubsemigroup`, `principalIdealSubsemigroup`, `IsDuo`, `IsArchimedean`, `IsStronglyArchimedean`, `IsReducedMonoid`, `IsFGUpToUnits`, `SemigroupDvd`, `IsAssociated`, `ReducedQuotient`, `IsDivisorClosed`, `divisorClosedClosure`, `GloballyIsomorphic`) |
| [Prelim.lean](Papers/arxiv_2410_15622/Prelim.lean) | Section 2 results (`\label{rem:morphisms}` through `\label{lem:pi-dc-general}`), disproofs and sharp repairs for `\label{rem:duo-makes-it-easier(5)}` and `\label{exa:more-examples}` |
| [Examples.lean](Papers/arxiv_2410_15622/Examples.lean) | Section 1 normalizing right discrete valuation domains and skew formal power series, plus non-commutative `GaloisField 2 2` witness and Section 1 counterexamples |
| [IdealIsom.lean](Papers/arxiv_2410_15622/IdealIsom.lean) | Section 3 ideal-semigroup characterization and isomorphism theorem (`\label{lem:els-principal-div-closed}` through `\label{th:isom-ideals-sp}`) |
| [FGIsom.lean](Papers/arxiv_2410_15622/FGIsom.lean) | Section 3 finitely generated ideal results (`\label{lem:cos-tri-2023}` through `\label{thm:isom-ideals-fg-primary}`) |
| [SpecialMonoids.lean](Papers/arxiv_2410_15622/SpecialMonoids.lean) | Rational Puiseux monoids and numerical monoids, including Higgins (1969) Theorem 3.2 |
| [PowerSemigroup.lean](Papers/arxiv_2410_15622/PowerSemigroup.lean) | Section 4 global isomorphism results (`\label{lem:iso-image-contains-one-old}` through `\label{thm:glob-iso-sp}`) and non-commutative reduced witness |
| [Formalization Notes](#formalization-notes) | Statement discrepancies, verified Lean counterexamples, and sharp repairs |

## Source Correspondence

| Source item (`main.tex` label & line) | Lean declaration(s) in `Papers.arxiv_2410_15622` |
| :--- | :--- |
| Section 1 (`\label{sect:1}`, lines 110–206) | `GloballyIsomorphic`, `IsTwoSidedId`, `Unitization`, `IdealSemigroup`, `IdealSemigroup.congr`, `idealSpan`, `IsFGTwoSidedIdeal`, `IsPrincipalTwoSidedIdeal`, `fgIdealSubsemigroup`, `principalIdealSubsemigroup`, `IsDuo`, `IsArchimedean`, `IsStronglyArchimedean`, `IsStronglyArchimedean.isArchimedean`, `IsReducedMonoid` (`Defs.lean`) |
| Examples 7(1)–(2) (`\label{exa:strongly-archi-cance-non-commutative-duo}`, lines 209–232) | `IsRightDiscreteValuationDomain`, `IsNormalizingRightDVD`, `pow_mul_unit_pow_eq`, `nonZeroDivisors_eq_iUnion_pow_mul_units`, `nonZeroDivisors_eq_iUnion_pow_mul_units_false`, `isStronglyArchimedean_nonZeroDivisors_of_rightDVD`, `isDuo_nonZeroDivisors_of_rightDVD`, `isCancelMul_nonZeroDivisors`, `isRightDiscreteValuationDomain_skewSeries_X`, `isNormalizingRightDVD_skewSeries_X`, `isStronglyArchimedean_nonZeroDivisors_skewSeries`, `isDuo_nonZeroDivisors_skewSeries`, `isCancelMul_nonZeroDivisors_skewSeries`, `comm_nonZeroDivisors_skewSeries_iff`, `comm_nonZeroDivisors_skewSeries_divisionRing_false`, `exists_noncomm_stronglyArchimedean_cancel_duo` (`Examples.lean`; see [Formalization Notes](#formalization-notes)) |
| Remark 8 (`\label{rem:morphisms}`, lines 240–242) | `isUnit_iff_exists_mul_one_and_one`, `isDedekindFiniteMonoid_iff_isUnit_mul`, `mulHom_map_one_of_bijective` (`Prelim.lean`) |
| Remarks 9(1)–(6) (`\label{rem:duo-makes-it-easier}`, lines 246–284) | `isTwoSidedIdeal_monoid_iff_mul_univ`, `idealSemigroup_one_val_eq_one_iff`, `idealSemigroup_eq_one_of_mem_isUnit`, `idealSemigroup_ne_one_iff_disjoint_units`, `subsingleton_idealSemigroup_of_group`, `isTwoSidedIdeal_iff_mul_univ_of_duo`, `coe_idealSpan_of_duo`, `isFGTwoSidedIdeal_iff_of_duo`, `isPrincipalTwoSidedIdeal_iff_of_duo`, `IsDuo.unitization`, `idealSpan_mul_idealSpan_of_duo`, `mem_fgIdealSubsemigroup_iff_isFG_of_duo`, `mem_principalIdealSubsemigroup_iff_isPrincipal_of_duo`, `isTwoSidedIdeal_iff_proper_unitization_of_no_id`, `isDuo_iff_isDuo_unitization_of_isUnitCancellative`, `isDedekindFiniteMonoid_of_duo`, `nonUnitsIdeal`, `nonUnitsIdeal_ne_one` (`Prelim.lean`; see [Formalization Notes](#formalization-notes) for item (5)) |
| Proposition 10(1)–(4) (`\label{prop:red-duo-sgrp}`, lines 291–329) | `reducedCon_iff_isAssociated_of_duo`, `IsDuo.reducedQuotient`, `isCancelMul_reducedQuotient_of_duo`, `isReducedMonoid_reducedQuotient_of_monoid`, `isReducedMonoid_reducedQuotient_unitization`, `reducedQuotientMulEquivPrincipal` (`Prelim.lean`) |
| Remark 11 (`\label{rem:associated-in-unit-canc-duos}`, lines 334–342) | `isAssociated_iff_exists_unit_right`, `isAssociated_iff_exists_unit_left`, `mul_units_eq_units_mul_of_unitCancellative_duo`, `isAssociated_iff_eq_of_reduced_unitCancellative_duo`, `reducedQuotientMulEquivOfReduced` (`Prelim.lean`) |
| Example 12 (`\label{exa:more-examples}`, lines 344–350) | `nonUnitsSubsemigroup`, `mul_nonUnits_eq_nonUnits_mul_of_unitCancellative_duo`, `isDuo_nonUnitsSubsemigroup`, `isCancelMul_nonUnitsSubsemigroup`, `isArchimedean_nonUnitsSubsemigroup`, `isStronglyArchimedean_nonUnitsSubsemigroup`, `isDuo_unitization_nonUnits`, `isReducedMonoid_unitization_nonUnits`, `isUnitCancellative_unitization_nonUnits`, `isCancelMul_unitization_nonUnits`, `isArchimedean_unitization_nonUnits`, `isStronglyArchimedean_unitization_nonUnits` (`Prelim.lean`; see [Formalization Notes](#formalization-notes)) |
| Lemma 13 (`\label{lem:dc-under-isomorphism}`, lines 357–365) | `IsDivisorClosed.map_mulEquiv`, `divisorClosedClosure_map_mulEquiv` (`Prelim.lean`) |
| Lemma 14 (`\label{lem:desc-div-closed-submonoid}`, lines 371–386) | `divClosedStep`, `coe_divisorClosedClosure_eq_iUnion` (`Prelim.lean`) |
| Lemma 15 (`\label{lem:pi-dc-general}`, lines 393–404) | `isDivisorClosed_principalIdealSubsemigroup` (`Prelim.lean`) |
| Lemma 16(1)–(2) (`\label{lem:els-principal-div-closed}`, lines 414–430) | `semigroupDvd_idealSemigroup_subset`, `semigroupDvd_idealSemigroup_le`, `idealSemigroup_ppow_subset_of_mem_divisorClosedClosure`, `idealSemigroup_pow_subset_of_mem_divisorClosedClosure`, `idealSemigroup_set_pow_subset_of_mem_divisorClosedClosure` (`IdealIsom.lean`) |
| Proposition 17 (`\label{prop:awesome-strongly-primary}`, lines 432–451) | `isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_principal`, `isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_idealSpan` (`IdealIsom.lean`) |
| Theorem 18 (`\label{th:isom-ideals-sp}`, lines 455–464) | `mulEquiv_idealSemigroup_maps_principal`, `principalIdealEquiv_of_idealSemigroupEquiv`, `reducedQuotientMulEquiv_of_idealSemigroupEquiv`, `reducedQuotient_nonempty_mulEquiv_of_idealSemigroup` (`IdealIsom.lean`) |
| Lemma 19 (`\label{lem:cos-tri-2023}`, lines 469–475) | `list_prod_mem_idealSpan_singleton_of_sublist`, `prod_idealSpan_singleton_le_of_strictMono`, `prod_idealSpan_singleton_subset_of_strictMono` (`FGIsom.lean`) |
| Lemma 20 (`\label{lem:primary-power-fg-included-pi}`, lines 478–486) | `fg_ideal_pow_le_principal_of_isArchimedean`, `fg_ideal_pow_subset_principal_of_isArchimedean`, `mem_fgIdealSubsemigroup_pow_le_principal_of_isArchimedean` (`FGIsom.lean`) |
| Proposition 21 (`\label{prop:arch-implies-strongly-arch}`, lines 488–504) | `IsFGUpToUnits` (`Defs.lean`), `isFGUpToUnits_nonZeroDivisors_of_rightDVD` (`Examples.lean`), `nonUnitsIdeal_isFG_of_isFGUpToUnits`, `isArchimedean_iff_isStronglyArchimedean_of_isFGUpToUnits` (`FGIsom.lean`) |
| Proposition 22(1)–(2) (`\label{prop:primary-dc-fg-contains-pi}`, lines 509–530) | `isArchimedean_implies_forall_nonTrivial_divClosed_fgSubsemigroup_contains_principal`, `isArchimedean_implies_forall_nonTrivial_divClosed_fg_contains_principal`, `forall_nonTrivial_divClosed_fg_contains_principal_implies_isArchimedean`, `isArchimedean_iff_forall_nonTrivial_divClosed_fg_contains_principal` (`FGIsom.lean`) |
| Theorem 23 (`\label{thm:isom-ideals-fg-primary}`, lines 534–540) | `mulEquiv_fgIdealSubsemigroup_maps_principal`, `principalIdealEquiv_of_fgIdealEquiv`, `reducedQuotientMulEquiv_of_fgIdealEquiv`, `reducedQuotient_nonempty_mulEquiv_of_fgIdeal` (`FGIsom.lean`) |
| Corollary 24 (`\label{cor:fin-generated-ideals-in-puiseux-monoids}`, lines 544–553) | `isReducedMonoid_multiplicative_addSubmonoid_nnrat`, `isDuo_multiplicative_addSubmonoid_nnrat`, `isArchimedean_multiplicative_addSubmonoid_nnrat`, `mulEquiv_of_fgIdealSubsemigroup_equiv_nnrat`, `addEquiv_of_fgIdealSubsemigroup_equiv_nnrat` (`SpecialMonoids.lean`) |
| Corollary 25 (`\label{cor:numerical-mons}`, lines 560–565) | `isStronglyArchimedean_multiplicative_of_isNumericalSemigroup`, `eq_of_isNumericalSemigroup_of_addEquiv` (Higgins 1969, Theorem 3.2), `eq_of_isNumericalSemigroup_of_mulEquiv`, `eq_of_isNumericalSemigroup_of_idealSemigroup_equiv` (`SpecialMonoids.lean`; see [Formalization Notes](#formalization-notes)) |
| Lemma 26 (`\label{lem:iso-image-contains-one-old}`, lines 575–583) | `idealSemigroup_map_subset_of_one_mem_symm`, `idealSemigroupEquiv_of_powerSemigroupEquiv` (`PowerSemigroup.lean`) |
| Lemma 27 (`\label{lem:idemp-monoid}`, lines 589–599) | `one_mem_of_mul_self_eq_of_isPeriodic_units`, `one_mem_powerSemigroup_of_mul_self_eq_of_isPeriodic_units`, `isPeriodic_units_of_isReducedMonoid` (`PowerSemigroup.lean`) |
| Lemma 28 (`\label{lem:globally-isomorphism-have-isomorphic-unit-groups}`, lines 603–611) | `isUnit_powerSemigroup_iff`, `unitsPowerSemigroupEquiv`, `unitsEquiv_of_powerSemigroupEquiv`, `units_nonempty_mulEquiv_of_globallyIsomorphic`, `isReducedMonoid_iff_of_globallyIsomorphic`, `both_isReducedMonoid_of_globallyIsomorphic` (`PowerSemigroup.lean`) |
| Theorem 29 (`\label{thm:glob-iso-sp}`, lines 616–627) | `idealSemigroupEquivOfPowerSemigroupEquivOfReduced`, `idealSemigroupEquiv_of_powerSemigroupEquiv_of_reduced`, `nonempty_idealSemigroupEquiv_of_globallyIsomorphic_of_reduced`, `mulEquiv_of_globallyIsomorphic_of_stronglyArchimedean_cancel_duo_reduced` (`PowerSemigroup.lean`) |

## Non-Vacuity Witnesses

Each main hypothesis bundle is shown to be jointly inhabited on nontrivial, non-group objects:

- `exists_noncomm_stronglyArchimedean_cancel_duo` (`Examples.lean`): concrete non-commutative, strongly Archimedean, cancellative, duo monoid constructed from `UnivariateSkewPowerSeries` over `GaloisField 2 2` twisted by the inverse Frobenius automorphism.
- `idealSemigroup_isom_nonvacuous` (`IdealIsom.lean`): joint inhabitation of Lemma 16, Proposition 17, and Theorem 18 on `Multiplicative ℕ` with nontrivial `IdealSemigroup`, `principalIdealSubsemigroup`, and `ReducedQuotient`.
- `fgIdeal_isom_nonvacuous` (`FGIsom.lean`): joint inhabitation of Propositions 21–22 and Theorem 23 on `Multiplicative ℕ`.
- `puiseux_fgIdeal_isom_nonvacuous` (`SpecialMonoids.lean`): distinct nontrivial rational Puiseux monoids `AddSubmonoid.closure {(1 / 2 : NNRat), (1 / 3 : NNRat)}` and `AddSubmonoid.closure {(1 : NNRat), (2 / 3 : NNRat)}` satisfying all hypotheses of Corollary 24.
- `numerical_idealSemigroup_isom_nonvacuous` (`SpecialMonoids.lean`): proper numerical monoid `AddSubmonoid.closure ({2, 3} : Set ℕ)` satisfying all hypotheses of Corollary 25 with nontrivial ideal semigroup.
- `powerSemigroup_isom_nonvacuous` (`PowerSemigroup.lean`): nontrivial, non-group, non-commutative, strongly Archimedean, cancellative, reduced, duo monoid `Unitization (nonUnitsSubsemigroup ...)` and its isomorphic unitization satisfying all hypotheses of Theorem 29.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2410_15622'
```

## Formalization Notes

This document records minor statement discrepancies, one proof cross-reference typo, and verified sharp repairs identified while formalizing Pedro A. García-Sánchez and Salvatore Tringali, *Semigroups of ideals and isomorphism problems* (`arXiv:2410.15622`, `main.tex`). All counterexamples and repaired statements below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2410_15622`.

### Statement Discrepancies and Sharp Repairs

### 1. Remarks 9(5) (`\label{rem:duo-makes-it-easier(5)}`, `main.tex:276`)

1. **First sentence** (*"a non-empty subset $I$ of a semigroup $S$ is an ideal of $S$ if and only if it is a proper ideal of a unitization $\widehat{S}$ of $S$"*):
   When $S$ already possesses an identity element (so $\widehat{S} \cong S$), the full set $I = S$ is an ideal of $S$ whose image in $\widehat{S}$ is the whole monoid $\widehat{S}$ rather than a proper ideal.
   - **Verified counterexample**: `Papers.arxiv_2410_15622.rem_duo_makes_it_easier_5_first_sentence_false` (`Prelim.lean`), witnessed on `Multiplicative ℕ` with `I = Set.univ`.
   - **Sharp repairs**:
     - Non-unital semigroups (`¬ ∃ e : S, IsTwoSidedId e`): `isTwoSidedIdeal_iff_proper_unitization_of_no_id` and `proper_isTwoSidedIdeal_unitization_iff_of_no_id`.
     - Unital semigroups (`∃ e : S, IsTwoSidedId e`): `isTwoSidedIdeal_iff_unitization_of_exists_id` and `isTwoSidedIdeal_unitization_iff_of_exists_id`.

2. **Second sentence** (*"Moreover, $S$ is duo if and only if $\widehat{S}$ is"*):
   While $S$ being duo always implies that $\widehat{S}$ is duo (`IsDuo.unitization`), the converse fails for general non-unital semigroups: an element $a \in S$ satisfying $ax = x$ has $ax = 1_{\widehat{S}} \cdot x$ in $\widehat{S}$ even when no $w \in S$ satisfies $ax = wa$.
   - **Verified counterexample**: `Papers.arxiv_2410_15622.rem_duo_makes_it_easier_5_second_sentence_false` (`Prelim.lean`), using a three-family non-unital semigroup `RightAbsorbSemigroup` whose unitization is duo while `RightAbsorbSemigroup` is not.
   - **Sharp repairs**: `isDuo_iff_isDuo_unitization_of_exists_id` (when $S$ has a two-sided identity) and `isDuo_iff_isDuo_unitization_of_isUnitCancellative` (when $\widehat{S}$ is unit-cancellative, covering all downstream uses in the paper).

### 2. Example 12 (`\label{exa:more-examples}`, `main.tex:350`)

- **Final sentence** (*"Furthermore, it is obvious that $K$ is cancellative if and only if $H$ is"*, where $H$ is a unit-cancellative duo monoid and $K := H \setminus H^\times$):
  Cancellativity of $H$ implies cancellativity of $K$ (`isCancelMul_nonUnitsSubsemigroup`), but the converse does not hold in general, even when $H$ is commutative, unit-cancellative, and strongly Archimedean: adjoining a nontrivial unit group that acts non-faithfully on $(\mathbb{N}^+, +)$ yields a cancellative non-units subsemigroup $K$ inside a non-cancellative monoid $H$.
  - **Verified counterexample**: `Papers.arxiv_2410_15622.exa_more_examples_last_sentence_false` (`Prelim.lean`), constructed on `TwoUnitNonCancelMonoid` where two distinct units act trivially on positive integers.
  - **Sharp repairs**: `isCancelMul_nonUnitsSubsemigroup_iff_of_unitAction` (assuming units act faithfully on non-units: $au = a \implies u = 1$ for $a \in K, u \in H^\times$) and `isCancelMul_nonUnitsSubsemigroup_iff_of_isReducedMonoid` (assuming $H$ is reduced, as in the paper's reduced unitization application).

### 3. Examples 7(1)–(2) (`\label{exa:strongly-archi-cance-non-commutative-duo}`, `main.tex:213–230`)

- **`main.tex:215`** (*"$(p^n R^\times)^k = p^{nk} R^\times$ for all $n, k \in \mathbb{N}$"*):
  The identity holds for all $n \in \mathbb{N}$ and positive $k \in \mathbb{N}^+$ (`pow_mul_unit_pow_eq`), whereas at $k = 0$ the left-hand side is $\{1\} \subseteq R^\times = p^{n \cdot 0} R^\times$ (`pow_mul_unit_pow_subset`), which is a strict inclusion whenever $R^\times \neq \{1\}$ (`pow_mul_unit_pow_zero_ne_of_nontrivial_units`, instantiated on the concrete skew formal power series ring in `skewSeries_galoisField22_pow_zero_ne`).
- **`main.tex:213–215`** (*"$R^\bullet = \bigcup_{n \in \mathbb{N}} p^n R^\times$"*):
  Equality requires $p \neq 0$ (`nonZeroDivisors_eq_iUnion_pow_mul_units_iff`), since $p = 0$ puts $0 \in p^1 R^\times$ whereas $0 \notin R^\bullet$, refuted for general normalizing right discrete valuation domains in `Papers.arxiv_2410_15622.nonZeroDivisors_eq_iUnion_pow_mul_units_false` (`Examples.lean`, witnessed on $(\mathbb{Q}, 0)$). In Examples 7(2), $x \neq 0$ holds automatically.
- **`main.tex:230`** (*"$R^\bullet$ is a commutative monoid if and only if $\sigma$ is the identity map on $F$"*):
  Because $F$ was introduced at `main.tex:225` as a skew field (division ring), commutativity of $R^\bullet$ over a general division ring holds if and only if *both* $F$ is commutative and $\sigma = \mathrm{id}_F$ (`comm_nonZeroDivisors_skewSeries_iff_divisionRing`), refuted without commutativity of $F$ in `Papers.arxiv_2410_15622.comm_nonZeroDivisors_skewSeries_divisionRing_false` (`Examples.lean`, witnessed on $\mathbb{H}[\mathbb{Q}]$ with $\sigma = \mathrm{id}$); over a commutative field $F$ it reduces to $\sigma = \mathrm{id}_F$ (`comm_nonZeroDivisors_skewSeries_iff`).

### 4. Proof Cross-Reference Typo in Corollary 25 (`\label{cor:numerical-mons}`, `main.tex:564`)

- In the proof of Corollary 25 (`main.tex:564`), the text cites `\ref{thm:isom-ideals-fg-primary}` (Theorem 23, for finitely generated ideal semigroups $\mathfrak{I}_{\mathrm{fin}}$) by typo where `\ref{th:isom-ideals-sp}` (Theorem 18, for full ideal semigroups $\mathfrak{I}$, as correctly discussed at `main.tex:557`) applies. The formalization (`eq_of_isNumericalSemigroup_of_idealSemigroup_equiv` in `SpecialMonoids.lean`) applies Theorem 18 directly.

### Formalization Notes (Hypothesis Generalizations)

- **Proposition 22(2)** (`\label{prop:primary-dc-fg-contains-pi(2)}`, `main.tex:514`): `forall_nonTrivial_divClosed_fg_contains_principal_implies_isArchimedean` (`FGIsom.lean`) holds for any duo monoid without requiring `[IsCancelMul H]`, since intersecting `divisorClosedClosure (IdealSemigroup H) {bH}` with `fgIdealSubmonoid H` directly produces a nontrivial divisor-closed submonoid of `fgIdealSubmonoid H`.
- **Proposition 21** (`\label{prop:arch-implies-strongly-arch}`, `main.tex:490`): `nonUnitsIdeal_isFG_of_isFGUpToUnits` and `isArchimedean_iff_isStronglyArchimedean_of_isFGUpToUnits` (`FGIsom.lean`) hold for any finitely-generated-up-to-units duo monoid without invoking unit-cancellativity.
- **Proposition 10(3)** (`\label{prop:red-duo-sgrp(3)}`, `main.tex:300`): proved both for monoids (`isReducedMonoid_reducedQuotient_of_monoid`) and for the unitization of an arbitrary duo semigroup (`isReducedMonoid_reducedQuotient_unitization`) in `Prelim.lean`.
