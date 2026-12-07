# Formalization of Davis–Wilson (2024): *The cohomology of the connective spectra for K-theory revisited*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every theorem, proposition, lemma, and counterexample in Donald M. Davis and W. Stephen Wilson's paper *The cohomology of the connective spectra for K-theory revisited* (`arXiv:2401.06615`; *New York Journal of Mathematics* 30 (2024), 513–520), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The cohomology of the connective spectra for {K}-theory revisited*
- **Author(s)**: Donald M. Davis, W. Stephen Wilson
- **Copyright**: Copyright © 2024 Donald M. Davis, W. Stephen Wilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06615 (`arXiv:2401.06615v2`); New York Journal of Mathematics, volume 30, pages 513-520, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes 100% of compiled Section 1–5 definitions, lemmas, propositions, theorems, and examples in `final.tex` (`\label{main}`, the degree-49 counterexample for $\mathcal{A}//\mathcal{A}_2$, the polynomial models $H^*(BSpin)$ and $H^*(BSpin^c)$ with their Thom $\mathcal{A}$-modules, and the exact sequence $0 \to \Sigma^2(\mathcal{A}//\mathcal{A}_1) \to \mathcal{A}//E_1 \to \mathcal{A}//\mathcal{A}_1 \to 0$).
- **Canonical Algebraic Carriers**: Models $H^*(bo) = \mathcal{A}//\mathcal{A}_1$, $H^*(bu) = \mathcal{A}//E_1$, and $\mathcal{A}//\mathcal{A}_n$ using `AlgebraicTopology.SteenrodHopfQuotient` over `AlgebraicTopology.ModTwoSteenrodAlgebra` with the Serre–Cartan admissible basis (`PaperLib.AlgebraicTopology.SteenrodAlgebra.SerreCartanBasis`), and models $H^*(BO)$, $U \cdot H^*(BO)$, $H^*(BSpin)$, and $H^*(BSpin^c)$ using `TauCeti.SymmetricFunction (ZMod 2)`, `AlgebraicTopology.SymmetricThom`, Wu's formula (`PaperLib.AlgebraicTopology.CharacteristicClass.SymmetricSteenrod`), and quotients by Steenrod-closed Stiefel–Whitney ideals.

## Module Map

| Module | Contents | Key Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2401_06615.lean` | Paper root export | Re-exports all modules in `Papers.arxiv_2401_06615` |
| `Defs.lean` | Quotient modules, filtrations, basis predicates, Thom API | `headLe`, `excessLe`, `anQuot`, `a1Quot`, `e1Quot`, `boBasisPred`, `buBasisPred`, `symmW`, `thomWord` |
| `ThomOrder.lean` | Thom monomial order and Lemma `thom` | `thomWeight`, `thomMonoLT`, `thom_example_w4_lt`, `lemma_thom`, `thomMonoLT_thomRemainder` |
| `Degree49Counterexample.lean` | Degree-49 obstruction for $\mathcal{A}//\mathcal{A}_2$ | `no_naive_a2_basis_deg49`, `a2Quot_deg49_ne_zero`, `naive_a2_basis_false_at_deg49` |
| `BSpinModel.lean` | $BSO$/$BSpin$ ideals, polynomial ring $H^*(BSpin)$, Thom module | `bspinAlgEquiv`, `bspinRelIdeal_eq_span_bspinGen`, `bspin_w3_eq_zero`, `bspin_w5_eq_zero`, `bspin_w9_eq_zero`, `bspin_w17_ne_zero`, `boToBSpinThom`, `thomMonoLT_bspinNorm` |
| `SteenrodProps.lean` | Head-filtration bounds & binary carry reduction | `proposition_basic_graded`, `proposition_basic`, `proposition_basic_sharp_mid`, `proposition_basic_sharp_lt`, `proposition_An_graded`, `proposition_An` |
| `Injectivity.lean` | Linear independence of the $H^*(bo)$ basis | `boIndex`, `linearIndependent_boToBSpinThom`, `boBasis_linearIndependent`, `boBasis_ne_zero` |
| `Surjectivity.lean` | Induction `intermed`, spanning, ABP cyclic equiv, Lemma `excess` | `induction_intermed_graded`, `lemma_stringk`, `boBasis_span_eq_top`, `boBasis`, `boToBSpinThom_injective`, `bo_abp_cyclic_equiv`, `lemma_excess` |
| `BSpincModel.lean` | Polynomial ring $H^*(BSpin^c)$, Thom module, $H^*(bu)$ independence | `bspincAlgEquiv`, `bspinc_w2_ne_zero`, `buIndex`, `buToBSpincThom`, `buBasis_linearIndependent` |
| `ConnectiveKU.lean` | Exact sequence $0 \to \Sigma^2 H^*(bo) \to H^*(bu) \to H^*(bo) \to 0$ & Theorem `main` | `mulSq2Map`, `buToBoProj`, `bo_bu_bo_exact`, `buBasis_span_eq_top`, `buBasis`, `theorem_bu_main`, `theorem_main` |

## Upstream Reusable Additions (`PaperLib/`)

- `PaperLib/AlgebraicTopology/SteenrodAlgebra/SerreCartanBasis.lean`: formalizes the Serre–Cartan basis of the mod-$2$ Steenrod algebra (`serreCartanBasis`), internal $\mathbb{N}$-grading (`isInternal_steenrodDegSubmodule`), sub-Hopf algebras $\mathcal{A}_n$ and $E_1$, Hopf quotients `SteenrodHopfQuotient`, head and excess filtrations ($T_b$, $E_r$), and unstability vanishing (`sqWord_eq_zero_of_excess_gt`).
- `PaperLib/AlgebraicTopology/CharacteristicClass/SymmetricSteenrod.lean`: formalizes Steenrod square operations on `TauCeti.SymmetricFunction (ZMod 2)`, Wu's formula for `TauCeti.stableEsymm (ZMod 2)`, and the twisted Thom $\mathcal{A}$-module `SymmetricThom`.

## Formalization Notes

All compiled definitions, lemmas, propositions, theorems, and examples in Donald M. Davis and W. Stephen Wilson, *The cohomology of the connective spectra for K-theory revisited* (*New York Journal of Mathematics* 30 (2024), 513–520, `arXiv:2401.06615`; `final.tex`, lines 310–796) were formalized faithfully as stated without statement discrepancies under standard Lean axioms.
