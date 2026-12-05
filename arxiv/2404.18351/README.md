# Maximal Ideals in Commutative Rings and the Axiom of Choice (`arXiv:2404.18351v3`)

Lean 4 formalization of Alexei Entin, *"Maximal Ideals in Commutative Rings and the Axiom of Choice"* (`arXiv:2404.18351v3`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This package formalizes all definitions, observations, lemmas, propositions, theorems, remarks, and set-theoretic equivalences in Sections 1–4 of `main.tex` (`arXiv:2404.18351v3`) inside `namespace Papers.arxiv_2404_18351`, exported via [Papers/arxiv_2404_18351.lean](Papers/arxiv_2404_18351/):

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Maximal Ideal Theorem (`MIT`, line 60) & Axiom of Choice (`AC`, line 64) | `MaximalIdealPrinciple`, `SetFamilyChoicePrinciple`, `DependentChoicePrinciple`, `ChoiceGraphPrinciple`, `MaximalIdealSelector`, `ChoiceSelector`, `dependentChoice_implies_maximalIdeal`, `choiceSelectorToMaximalIdealSelector` | [WeakZorn.lean](Papers/arxiv_2404_18351/WeakZorn.lean) |
| Theorem 1 (, line 86) & `MIT ↔ AC` | `PolynomialLocalizationMaximalFor`, `thm_main_choiceGraph`, `thm_main_zorn`, `thm_main_setFamilyChoice_of_uniqueChoice`, `thm_main`, `maximalIdeal_iff_setFamilyChoice`, `thm_main_joint_nonvacuity` | [MainTheorem.lean](Papers/arxiv_2404_18351/MainTheorem.lean) |
| Definition 2 (line 92, chain) | `IsPosetChain`, `PosetChain`, `IsPosetChain.isChain`, `isPosetChain_iff_isChain_of_em` | [WeakZorn.lean](Papers/arxiv_2404_18351/WeakZorn.lean) |
| Definition 3 (line 93, upper bound) | `IsPosetUpperBound`, `isPosetUpperBound_iff_mem_upperBounds`, `exists_isPosetUpperBound_iff_bddAbove` | [WeakZorn.lean](Papers/arxiv_2404_18351/WeakZorn.lean) |
| Definition 4 (, line 94) & line 95 chain compatibility | `IsUpwardCompatible`, `IsPosetChain.isUpwardCompatible` | [WeakZorn.lean](Papers/arxiv_2404_18351/WeakZorn.lean) |
| Definition 5 (line 98, maximal element), `ZL` (line 100), `WZL` (line 102), & `ZL ⇒ WZL` (line 104) | `IsMaximalElem`, `ZornPrinciple`, `WeakZornPrinciple`, `ZornSelector`, `WeakZornSelector`, `zorn_implies_weakZorn`, `zornSelectorToWeakZornSelector` | [WeakZorn.lean](Papers/arxiv_2404_18351/WeakZorn.lean) |
| Proposition 6 (, line 106) & `WZL ⇒ MIT` remark (line 118) | `PartialChoiceGraph`, `prop_wzl_implies_choiceGraph_zf`, `prop_wzl_implies_zorn_zf`, `prop_wzl_zf`, `weakZorn_iff_zorn_zf`, `weakZorn_implies_maximalIdeal_zf`, `weakZornSelectorToMaximalIdealSelector` | [WeakZorn.lean](Papers/arxiv_2404_18351/WeakZorn.lean) |
| Proposition 7 (, lines 124, 188) | `isMaximalElem_of_isMaximalCompatible_upperBound`, `maximalElemOfBigLocalizationMaximal`, `maximalElemOfBigLocalizationMaximal_val`, `prop_central` | [MainTheorem.lean](Papers/arxiv_2404_18351/MainTheorem.lean) |
| Definition 8 (line 128, `f ≤ x`) & Observations (i)–(ii) (lines 131–132) | `IsDominatedBy`, `dominatedIdeal`, `isDominatedBy_linear_comb`, `not_isDominatedBy_add_right`, `isDominatedBy_mul_iff`, `isDominatedBy_pow_iff` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |
| Definition 9 (line 134, small & big polynomials) | `IsSmallPoly`, `IsBigPoly`, `isSmallPoly_zero`, `isSmallPoly_X`, `isBigPoly_one` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |
| Lemma 10 (, line 138) | `not_isDominatedBy_mul`, `isBigPoly_mul`, `bigSubmonoid`, `zero_notMem_bigSubmonoid` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |
| Definition 11 (line 143) & Definition 12 (line 145) | `IsSmallIdeal`, `IsMaximalSmallIdeal`, `isMaximalSmallIdeal_iff_not_lt` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |
| Lemma 13 (, lines 147–149, localization pullback & primality) | `zero_notMem_of_localization_hasMaximalIdeal`, `localizationFractionIdeal`, `comap_localization_maximal_disjoint_mem_zf`, `comap_localization_maximal_disjoint_zf`, `exists_maximal_disjoint_ideal_of_localization_maximal_zf`, `isPrime_of_maximal_disjoint_mem_zf`, `isPrime_of_maximal_disjoint_zf`, `lem_loc_zf`, `isPrime_of_isMaximalSmallIdeal` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |
| Lemma 14 (, line 155) | `localizationMaximalToMaximalSmallIdeal`, `exists_isMaximalSmallIdeal` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |
| Lemma 15 (, line 159) | `isSmallIdeal_span_of_isUpwardCompatible` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |
| Proposition 16 (, lines 163–180) | `variableSet`, `IsMaximalCompatible`, `exists_mem_variableSet_of_mem_support`, `eq_span_variableSet_of_isMaximalSmallIdeal`, `isUpwardCompatible_variableSet_of_isMaximalSmallIdeal`, `isMaximalCompatible_variableSet_of_isMaximalSmallIdeal`, `prop_main` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |
| Remark 17 (lines 182–184, converse & bijection) | `isMaximalSmallIdeal_span_of_isMaximalCompatible`, `maximalCompatibleEquivMaximalSmallIdeal`, `polynomialOrder_joint_nonvacuity` | [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean) |

## Choice-Free Reductions & Witness Tracking

Because `arXiv:2404.18351v3` studies set-theoretic equivalences with the Axiom of Choice, special care is taken so that Lean's ambient `Classical.choice` never trivializes any implication:

1. **Choice-free ZF and selector reductions**: Every core poset (`IsPosetChain`, `IsUpwardCompatible`, `IsPosetUpperBound`, `IsMaximalElem`), Zorn, Weak Zorn, choice-graph, Krull forward-direction, and membership-form localization theorem in [WeakZorn.lean](Papers/arxiv_2404_18351/WeakZorn.lean), [PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean), and [MainTheorem.lean](Papers/arxiv_2404_18351/MainTheorem.lean) is proved without invoking `Classical.choice` — including `isUpwardCompatible_empty_iff_nonempty`, `IsUpwardCompatible.nonempty`, `IsPosetChain.isUpwardCompatible`, `zorn_implies_weakZorn`, `zornSelectorToWeakZornSelector`, `prop_wzl_implies_choiceGraph_zf`, `prop_wzl_implies_zorn_zf`, `weakZorn_iff_zorn_zf`, `diaconescu_em_of_dependentChoice`, `choiceSelectorToZornSelector`, `dependentChoice_implies_zorn`, `weakZorn_implies_maximalIdeal_zf`, `choiceSelectorToMaximalIdealSelector`, `dependentChoice_implies_maximalIdeal`, `zero_notMem_of_localization_hasMaximalIdeal`, `comap_localization_maximal_disjoint_mem_zf`, `isPrime_of_maximal_disjoint_mem_zf`, `isMaximalElem_of_isMaximalCompatible_upperBound`, `dependentChoice_of_choiceGraph_and_uniqueChoice`, and `nontrivial_localization_of_zero_notMem`. (Meanwhile `isUpwardCompatible_iff_finset_coe_bddAbove`, `weakZorn_defs_joint_nonvacuity`, and the `Set.Disjoint` wrappers `comap_localization_maximal_disjoint_zf`, `exists_maximal_disjoint_ideal_of_localization_maximal_zf`, `exists_maximal_disjoint_ideal_of_cond_localization_maximal_zf`, `isPrime_of_maximal_disjoint_zf`, and `lem_loc_zf` only touch `Classical.choice` through Mathlib's `Finset.coe` / `Set` lattice `Disjoint` / `Fin` helpers.)
2. **Explicit witness piping on `MvPolynomial`**: In `Mathlib`, `MvPolynomial X R` (`AddMonoidAlgebra R (X →₀ ℕ)`) internally references `Classical.choice` in `Finsupp`'s ring operations. To certify that Proposition 7 and Theorem 1 construct their witnesses from the localization maximal-ideal hypothesis via Entin's polynomial domination ideal rather than ambient choice, `localizationMaximalToMaximalSmallIdeal` and `maximalElemOfBigLocalizationMaximal` thread the given maximal ideal `M` explicitly through `P = Ideal.comap (algebraMap _ _) M` and `Y = variableSet P`, with `maximalElemOfBigLocalizationMaximal_val` (`rfl`) certifying definitional equality of the resulting maximal element, and `thm_main_setFamilyChoice_of_uniqueChoice` isolating `UniqueChoicePrinciple` on the single-valued total graph produced by `thm_main_choiceGraph`.

## Module Map

- **[WeakZorn.lean](Papers/arxiv_2404_18351/WeakZorn.lean)** — Section 1 & Section 2 poset predicates (`Definitions 2–5`), chain upward compatibility (`IsPosetChain.isUpwardCompatible`), `ZL ⇒ WZL` (`zorn_implies_weakZorn`), Proposition 6 (`prop_wzl_zf`), Diaconescu's theorem (`diaconescu_em_of_dependentChoice`), Bourbaki–Witt (`choiceSelectorToZornSelector`, `dependentChoice_implies_zorn`), `WZL ⇒ MIT` (`weakZorn_implies_maximalIdeal_zf`), and `weakZorn_defs_joint_nonvacuity`.
- **[PolynomialOrder.lean](Papers/arxiv_2404_18351/PolynomialOrder.lean)** — Section 3 polynomial domination (`Definition 8`, Observations (i)–(ii)), small/big polynomials (`Definition 9`), `bigSubmonoid` (**Lemma 10**), small and maximal small ideals (`Definitions 11–12`), choice-free localization pullback and primality (**Lemma 13(i)–(ii)**), maximal small ideal existence (**Lemma 14**), compatible span smallness (**Lemma 15**), **Proposition 16** (`prop_main`), **Remark 17** (`maximalCompatibleEquivMaximalSmallIdeal`), and `polynomialOrder_joint_nonvacuity`.
- **[MainTheorem.lean](Papers/arxiv_2404_18351/MainTheorem.lean)** — Section 4 proof of **Proposition 7** (`maximalElemOfBigLocalizationMaximal`, `prop_central`), **Theorem 1** (`thm_main_choiceGraph`, `thm_main_zorn`, `thm_main`), `ULiftInt` domain bridge (`nontrivial_localization_of_zero_notMem`, `maximalIdeal_iff_weakZorn`, `maximalIdeal_iff_zorn`, `maximalIdeal_iff_setFamilyChoice`), and `thm_main_joint_nonvacuity`.
- **[Counterexamples.lean](Papers/arxiv_2404_18351/Counterexamples.lean)** — Formal counterexamples on the shared definitions for empty posets/variable sets (`PEmpty`) and multiplicative submonoids containing `0` (`⊤ : Submonoid (MvPolynomial X R)`).

## Formalization Notes

Two boundary conditions remain tacitly assumed in parts of `main.tex` in `arXiv:2404.18351v3` and are needed to avoid edge-case degeneration on empty variable sets and trivial localizations. Formal counterexamples to the unguarded readings on the exact shared definitions are proved in [Counterexamples.lean](Papers/arxiv_2404_18351/Counterexamples.lean) alongside the repaired theorems.

### Non-Empty Poset and Variable-Set Condition

Under Definition 4 (, `main.tex:94`), a subset `Y ⊆ X` is upward compatible if every finite subset `F` of `Y` has an upper bound in `X`. When `X` is empty (`PEmpty`), `Y = ∅` is a chain (`Definition 2`, `main.tex:92`), yet `F = ∅` has no upper bound in `X = PEmpty`:

- `Papers.arxiv_2404_18351.counterexample_chain_not_upwardCompatible_empty` proves `IsPosetChain (∅ : Set PEmpty) ∧ ¬ IsUpwardCompatible (∅ : Set PEmpty)` (`main.tex:95`).
- Because `PEmpty` has no upward-compatible subsets at all, the premise of Weak Zorn's Lemma (`main.tex:102`) holds vacuously on `PEmpty` while `PEmpty` has no maximal element; `Papers.arxiv_2404_18351.counterexample_unrepaired_weakZorn_empty` and `Papers.arxiv_2404_18351.counterexample_zorn_not_implies_unrepaired_weakZorn` refute the unguarded readings of `main.tex:102` and `main.tex:104` (whereas in Zorn's Lemma on `main.tex:100`, `∅` is a chain so its premise automatically entails `Nonempty X`).
- Similarly, when `X = PEmpty` and `R = ℚ`, every multiplicative subset `S ⊆ ℚ[∅]` with `0 ∉ S` consists of units so `Localization S` is a field with maximal ideal `⊥` (`Papers.arxiv_2404_18351.localization_bot_isMaximal_rat_pempty`), yet `0 ∈ ℚ[∅]` is not small (`Definition 9`, `main.tex:134`) so `ℚ[∅]` has no small ideal at all; `Papers.arxiv_2404_18351.counterexample_lem_max_small_and_prop_central_empty` refutes Lemma 14 (, `main.tex:155`) and Proposition 7 (, `main.tex:124`) for `X = PEmpty`.
- Adding `[Nonempty X]` (equivalently `IsUpwardCompatible (∅ : Set X)`, cf. `isUpwardCompatible_empty_iff_nonempty`) yields the sharp repaired theorems `IsPosetChain.isUpwardCompatible`, `WeakZornPrinciple`, `zorn_implies_weakZorn`, `exists_isMaximalSmallIdeal`, and `prop_central` (while Lemma 10, Lemma 13, Lemma 15, Proposition 16, and Remark 17 hold unconditionally even for empty `X`).

### Exclusion of Zero from Multiplicative Subsets

In `arXiv:2404.18351v3`, Theorem 1 (, `main.tex:86`) and Lemma 14 (, `main.tex:155`) explicitly require `0 ∉ S` (while Lemma 13 on `main.tex:147` drops the redundant `0 ∉ S` hypothesis because a maximal ideal in `S⁻¹ A` entails `0 ∉ S`, cf. `zero_notMem_of_localization_hasMaximalIdeal`). However, Proposition 7 (, `main.tex:124`) still quantifies over arbitrary multiplicative subsets `S` of `R[X]`:

- For every commutative ring `R` and variable set `X`, the full multiplicative submonoid `S = ⊤ : Submonoid (MvPolynomial X R)` contains `0`, making `Localization S` the zero ring with no maximal ideal (`Papers.arxiv_2404_18351.counterexample_localization_top_no_maximalIdeal` and `Papers.arxiv_2404_18351.counterexample_unrestricted_submonoid_hypothesis_false`), which would make the localization premise of Proposition 7 unsatisfiable (`False`) rather than equivalent to `MIT`.
- Including `(0 : MvPolynomial X R) ∉ S` (matching Theorem 1 on `main.tex:86` and Lemma 14 on `main.tex:155`) yields the sharp repaired `prop_central`, whose joint satisfiability on `R = ℤ` is established by `thm_main_joint_nonvacuity` and bridged to `MaximalIdealPrinciple` via `nontrivial_localization_of_zero_notMem`.

## Source & Attribution

- **Title**: *Maximal Ideals in Commutative Rings and the Axiom of Choice*
- **Author(s)**: Alexei Entin
- **Copyright**: Copyright © 2025 Alexei Entin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18351 (`arXiv:2404.18351v3`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
