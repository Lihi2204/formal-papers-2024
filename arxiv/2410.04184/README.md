# Non-monotonic Extensions to Formal Concept Analysis via Object Preferences (`arXiv:2410.04184`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *Non-monotonic Extensions to Formal Concept Analysis via Object Preferences* by Lucas Carr, Nicholas Leisegang, Thomas Meyer, and Sebastian Rudolph (`arXiv:2410.04184`).

## Source & Attribution

- **Title**: *Non-monotonic Extensions to Formal Concept Analysis via Object Preferences*
- **Author(s)**: Lucas Carr, Nicholas Leisegang, Thomas Meyer, Sebastian Rudolph
- **Copyright**: Copyright © 2024 Lucas Carr, Nicholas Leisegang, Thomas Meyer, Sebastian Rudolph (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04184 (`arXiv:2410.04184v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all definitions, lemmas, theorems, concrete examples, and lattice counterexamples from `arXiv:2410.04184` in `namespace Papers.arxiv_2410_04184`, reusing Mathlib's `Mathlib.Order.Concept` (`upperPolar`, `lowerPolar`, `extentClosure`, `intentClosure`, `Concept`, and its `CompleteLattice` instance), `Mathlib.Order.Minimal` (`Minimal`), and `Mathlib.Order.SupClosed` (`InfClosed`, `SupClosed`).

As detailed in [Formalization Notes](#formalization-notes), Theorem 2's Rational Monotonicity postulate does not hold for arbitrary partial orders on objects (a finite counterexample is proved under all standing hypotheses of Definitions 1 and 8, including on the paper's own running example), while the remaining six KLM postulates hold unconditionally for every finite extended formal context and all seven postulates hold sharply when the object preference order is modular (a ranked / strict weak order). All other results in the paper hold unconditionally as stated (and several generalize beyond finite object sets).

## Module Structure

- `Papers/arxiv_2410_04184.lean`: Root export module.
- `Papers/arxiv_2410_04184/Defs.lean`: Core definitions (Definitions 1–15), semantic equivalence characterizations, Tarskian consequence operator `consequenceClosureOp`, general KLM `IsRationalConsequence`, and attribute-logic KLM bundles `IsCumulativeAttrConsequence` / `IsRationalAttrConsequenceStar`.
- `Papers/arxiv_2410_04184/NonMonotonic.lean`: Theorem 1 (extensivity, idempotence, and non-monotonicity of the minimised-return operator), Appendix Lemmas 1–2, Theorem 2 (the six unconditional KLM postulates, counterexample refuting unguarded Rational Monotonicity, sharp modular-order repair, and converse), plus a finite ranked-valuation witness for general KLM `IsRationalConsequence`.
- `Papers/arxiv_2410_04184/TypicalConcepts.lean`: Properties of the typicality map `φ` (idempotence, anti-extensivity, surjectivity, bottom-element typicality), Theorem 3 (`verify`), and Theorem 4 (binary meet closure, `InfClosed`, bundled `SemilatticeInf` on `K.typicalConcepts`, and arbitrary nonempty meets under valid partial orders).
- `Papers/arxiv_2410_04184/Examples.lean`: Example 1 (`Example-running` with both `robin ⪯ penguin` and `duck, robin ⪯ penguin`), Example 2 (`example: nixon diamon variation`), Figures 1a, 1b, and 2, valid-order join/top counterexamples, and non-degenerate joint non-vacuity witness `animalExtContextModular_joint_witness`.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2410_04184` | Notes |
| :--- | :--- | :--- |
| Def. 1 (`def:formal-context`, L101–104) | `FormalContext` | Finiteness/nonemptiness via `[Finite]`/`[Nonempty]` where needed |
| Example 1 (`Example-running`, L106–124, L149–150, L222) | `Animal`, `AnimalAttr`, `animalContext`, `animalContext_concept_duck_penguin`, `animalContext_concept_antarctic`, `animalContext_not_respectsImp_bird_flies` | Exact cross-table and computations verified |
| Def. 2 (`definition: derivation operators`, L128–136) | `FormalContext.objDeriv`, `FormalContext.attrDeriv`, `FormalContext.extentClosureOp`, `FormalContext.intentClosureOp` | Direct aliases to `Mathlib.Order.Concept` |
| Def. 3 (`def:formal-concept`, L140–143, L155–161) | `FormalContext.FormalConcept` | Direct alias to `Concept G M K.incidence` with Mathlib `CompleteLattice` |
| Def. 4 (`def:classical implications`, L168–173) | `FormalContext.impRespectedBy`, `FormalContext.RespectsImp`, `FormalContext.respectsImp_iff_attrDeriv_subset`, `FormalContext.respectsImp_iff_subset_intentClosure` | Object-level and Galois characterizations |
| Def. 5–6 (`definition: logical consequence`, `definition: classical entailment`, L182–201) | `LogicalConsequence`, `ClassicalEntailment`, `consequenceClosureOp` | Tarskian `ClosureOperator` verified |
| Def. 7 (`definition: rational consequence`, L232–259) | `IsRationalConsequence`, `rankedValuation_isRationalConsequence` | All 8 KLM postulates + ranked valuation witness |
| Def. 8 (`definition-extended_context`, L272–275) | `ExtendedFormalContext` | Extends `FormalContext` with `order : PartialOrder G` |
| Def. 9 (`definition: minimised derivation`, L283–291) | `ExtendedFormalContext.minDeriv`, `ExtendedFormalContext.mem_minDeriv_iff`, `ExtendedFormalContext.minReturn` | Built on `Mathlib.Order.Minimal` |
| Theorem 1 (`properties minimised-return operator`, L293–304) | `ExtendedFormalContext.minReturn_extensive`, `ExtendedFormalContext.minReturn_idempotent`, `ExtendedFormalContext.minDeriv_minReturn_eq`, `exists_minReturn_not_monotone`, `animalExtContextRobin_not_monotone` | Extensivity and idempotence generalize beyond finite `G` |
| Def. 10 (`def non-monotonic conditional`, L312–315) | `ExtendedFormalContext.RespectsNonMonCond`, `ExtendedFormalContext.respectsNonMonCond_iff_minDeriv_subset` | Both equivalent forms verified |
| Example 2 (`example: nixon diamon variation`, L319–337) | `MythFigure`, `MythAttr`, `mythExtContext`, `mythExtContext_properties` | Classical failure, non-monotonic conditional, and modularity |
| Def. 11–12 (`def: negation in implication`, `def: negation in preferential implcation`, L350–360) | `FormalContext.RespectsNegImp`, `FormalContext.respectsNegImp_iff_inter_eq_empty`, `FormalContext.negImpRespectedBy_of_not_impRespectedBy`, `exists_not_respectsImp_and_not_respectsNegImp`, `ExtendedFormalContext.RespectsNegNonMonCond`, `ExtendedFormalContext.respectsNegNonMonCond_iff_inter_eq_empty` | Object-level and context-level negation laws |
| Appendix Lemma 1 (`lemma 1`, L706–715) | `FormalContext.attrDeriv_union` | Direct from `lowerPolar_union` |
| Appendix Lemma 2 (`lemma-imp`, L717–726) | `ExtendedFormalContext.minDeriv_union_eq_of_respectsNonMonCond` | Uses `[Finite G]` (and general `WellFounded` form) |
| Theorem 2 (`Satisfies rational consequence`, L363–366, Appendix L681–762) | `ExtendedFormalContext.respectsNonMonCond_isCumulative`, `exists_extendedFormalContext_not_rationalMonotonicity`, `animalExtContext_not_rationalMonotonicity`, `ExtendedFormalContext.respectsNonMonCond_isRationalStar_of_isModular`, `not_isModular_exists_not_rationalMonotonicity` | Six postulates unconditional; RM refuted for general partial orders and sharply repaired under `IsModular` (see Formalization Notes) |
| Def. 13 (`typical concept 1`, L379–382) | `ExtendedFormalContext.typicalConceptOf`, `ExtendedFormalContext.typicalConcepts` | Uses `Concept.ofObjects` |
| Def. 14 (`map`, L388–396) | `ExtendedFormalContext.typicalMap`, `ExtendedFormalContext.typicalMapSubtype`, `ExtendedFormalContext.typicalMap_idempotent`, `ExtendedFormalContext.typicalMap_le`, `ExtendedFormalContext.bot_mem_typicalConcepts` | Idempotence, anti-extensivity, surjectivity, and `⊥ ∈ 𝔗` |
| Theorem 3 (`verify`, L398–404) | `ExtendedFormalContext.mem_typicalConcepts_iff_extent`, `ExtendedFormalContext.mem_typicalConcepts_iff_minDeriv_eq_extent` | Generalizes beyond finite `G` |
| Figures 1a & 1b (`fig:lattice1`, `fig:lattice2`, L408–504) | `fig1aExtContext_not_infClosed`, `exists_typicalConcepts_not_infClosed`, `fig1bExtContext_not_supClosed`, `fig1bExtContext_top_notMem_typicalConcepts`, `fig1bExtContext_no_upperBound` | Exact lattice counterexamples for meets, joins, `⊤`, and upper bounds |
| Def. 15 (`def:valid-order`, L510–512) | `ExtendedFormalContext.IsValidOrder`, `ExtendedFormalContext.isValidOrder_iff_isExtent` | Valid partial order condition |
| Theorem 4 (unnamed theorem, L561–574) | `ExtendedFormalContext.minDeriv_inter_eq_minDeriv_of_isValidOrder`, `ExtendedFormalContext.inf_mem_typicalConcepts_of_isValidOrder`, `ExtendedFormalContext.infClosed_typicalConcepts_of_isValidOrder`, `ExtendedFormalContext.typicalConceptsSemilatticeInf`, `ExtendedFormalContext.sInf_mem_typicalConcepts_of_isValidOrder`, `exists_isValidOrder_not_supClosed_and_no_top` | Binary and arbitrary nonempty meets; Figure 2 valid-order join/top counterexample |

## Formalization Notes

1. **Rational Monotonicity in Theorem 2 (`Satisfies rational consequence`, `main.tex:363-366`, Appendix `main.tex:756-762`, `arXiv:2410.04184`)**:
   - The first six KLM postulates listed in Theorem 2 — Reflexivity, Left Logical Equivalence, Right Weakening, Cut, And, and Cautious Monotonicity — hold for every finite extended formal context (`Papers.arxiv_2410_04184.ExtendedFormalContext.respectsNonMonCond_isCumulative`).
   - However, the seventh postulate, Rational Monotonicity (`A ⇝ B` and `¬(A ⇝ ¬C)` imply `A ∪ C ⇝ B`), does not hold for arbitrary partial orders `(G, ⪯)` under Definitions 1 and 8. In the Appendix proof (`main.tex:761`), the inclusion `A̲' ∩ C' ⊆ (A ∪ C)̲'` is valid, but the reverse inclusion `(A ∪ C)̲' ⊆ A̲' ∩ C'` fails whenever an object `y ∈ (A ∪ C)'` is dominated in `A'` by an object `x ∉ C'` while being incomparable to a minimal witness `z ∈ A̲' ∩ C'`.
   - **Compiling counterexamples (under all standing hypotheses of Definitions 1 and 8, standard Lean axioms)**:
     - `Papers.arxiv_2410_04184.exists_extendedFormalContext_not_rationalMonotonicity` constructs a 3-object, 3-attribute finite extended formal context (on the `2 + 1` poset `0 ≺ 1` with `2` incomparable) that even satisfies `IsValidOrder` (Definition 15) yet violates Rational Monotonicity (`{0} ⇝ {1}` and `¬({0} ⇝ ¬{2})`, while `¬({0, 2} ⇝ {1})`).
     - `Papers.arxiv_2410_04184.animalExtContext_not_rationalMonotonicity` shows that Rational Monotonicity also fails on the paper's own running example (`Example-running` with `duck, robin ⪯ penguin`, Figure 2): `{southern} ⇝ {northern}` and `¬({southern} ⇝ ¬{antarctic})`, yet `¬({southern, antarctic} ⇝ {northern})` because `orca` and `penguin` are incomparable.
   - **Sharp repair**: Requiring the preference order to be **modular** (a ranked / strict weak order, `∀ x y z, x ≺ y → x ≺ z ∨ z ≺ y`, matching Lehmann–Magidor ranked models) restores `(A ∪ C)̲' = A̲' ∩ C'` (`minDeriv_union_eq_inter_of_isModular`), Rational Monotonicity (`respectsNonMonCond_rm_of_isModular`), and all seven postulates of Theorem 2 (`respectsNonMonCond_isRationalStar_of_isModular`). Moreover, modularity is sharp: for any non-modular partial order on `G`, `not_isModular_exists_not_rationalMonotonicity` constructs an incidence relation on `(G, Fin 3)` violating Rational Monotonicity. Joint non-vacuity of `IsModular` and `IsValidOrder` on a non-total, non-monotonic finite context is witnessed by `animalExtContextModular_joint_witness`.

2. **Valid-order remark on Figure 1b (`fig:lattice2`, `main.tex:574`, `arXiv:2410.04184`)**:
   - The remark following Theorem 4 (`main.tex:574`) states that Figure 1b (`fig:lattice2`, with `a ⪯ b, c, d`) satisfies the valid partial order condition of Definition 15 (`def:valid-order`) while lacking a `⊤` typical concept.
   - In `fig:lattice2`, object `c` has intent `{X, Y, Z} ⊇ {X, Z} = {a}'`, so for `A = ∅` we have `∅̲' = {a}` while `(∅̲')'' = {a, c} ≠ {a}`; hence `fig1bExtContext_not_isValidOrder` proves `¬ fig1bExtContext.IsValidOrder`.
   - The underlying mathematical statement — that even a valid partial order need not preserve joins (`SupClosed`) or admit `⊤` as a typical concept — is true and is witnessed directly by the paper's Figure 2 context (`animalExtContext_isValidOrder`, `animalExtContext_not_supClosed`, `animalExtContext_top_notMem_typicalConcepts`, packaged in `exists_isValidOrder_not_supClosed_and_no_top`).

3. **Left Logical Equivalence (`main.tex:347` vs. `main.tex:693`, `arXiv:2410.04184`)**:
   - Section 4.3 (`main.tex:347`) defines semantic equivalence of attribute sets by `A' = B'`, whereas the Appendix proof (`main.tex:693`) writes `A = B`. We formalize LLE under the stronger semantic equivalence `A' = B'` (`ExtendedFormalContext.respectsNonMonCond_lle`, which is equivalent to mutual classical implication `attrEquiv_iff_respectsImp`) and include syntactic equality as the immediate corollary `ExtendedFormalContext.respectsNonMonCond_lle_eq`.
