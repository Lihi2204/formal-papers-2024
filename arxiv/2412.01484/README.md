# Definite Descriptions and Hybrid Tense Logic (`arXiv:2412.01484v1`)

Lean 4 formalization of Andrzej Indrzejczak and Michał Zawidzki,
*"Definite Descriptions and Hybrid Tense Logic"* (Synthese 202, 98 (2023),
[`arXiv:2412.01484v1`](https://arxiv.org/abs/2412.01484), DOI:
[`10.1007/s11229-023-04319-8`](https://doi.org/10.1007/s11229-023-04319-8)).

## Overview

This package formalizes the syntax, constant-domain relational tense semantics,
hybrid tableau calculi ($\mathscr{TC}$, $\mathscr{TC}+(\mathsf{cut})$,
$\mathscr{TC}'$, and their $@_{\bm{j}}\bot/\bot$ variants), metatheory
(coincidence, substitution, soundness, Hintikka completeness, cut admissibility,
and calculus equivalence), examples, constructive Craig interpolation, and
nominal-free pure hybrid frame-class extensions for first-order hybrid tense
logic with Russellian definite descriptions
($\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$).

Every declaration lives inside `namespace Papers.arxiv_2412_01484` (exported by
`Papers/arxiv_2412_01484.lean`), compiles with zero `sorry`s, and depends only
on the standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
Where literal printed proof rules or interpolation clauses in the paper admit
counterexamples, the formalization proves explicit counterexamples alongside the
sharp repairs and full downstream metatheorems (see `## Formalization Notes`).

## Source & Attribution

- **Title:** Definite Descriptions and Hybrid Tense Logic
- **Authors:** Andrzej Indrzejczak, Michał Zawidzki
- **Original copyright:** Copyright © 2024 the author(s)
- **Source & version:** `https://arxiv.org/abs/2412.01484` (`arXiv:2412.01484v1`),
  published in *Synthese* 202, 98 (2023), DOI:
  `https://doi.org/10.1007/s11229-023-04319-8`
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0),
  `https://creativecommons.org/licenses/by/4.0/` (legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of warranties (CC BY 4.0 §5):** The source work and this
  adaptation are provided "as-is" without representations or warranties of any
  kind, and the original authors and licensors bear no liability as set forth in
  the license legal code.
- **Modifications & non-endorsement:** This directory is an AI-generated Lean 4
  adaptation translating and formalizing the mathematical definitions,
  counterexamples, repaired calculi, and proofs into Lean 4. No endorsement by
  the original authors is implied.

## Formalization Notes

1. **Missing $@_{\bm{j}}\bot/\bot$ closure rule (`fig::TCHFLK`, `main.tex:324`):**
   Because rules of $\mathscr{TC}$ produce $@$-prefixed formulas (and object
   equalities/inequalities) while $(\bot)$ requires a direct syntactic pair
   $\varphi, \neg\varphi$, the printed tableau calculi without an explicit rule
   closing $@_{\bm{j}}\bot$ (`CalculusVariant.tchflk`, `.tchflkCut`,
   `.tchflkPrime`) cannot refute $\neg @_{\bm{j}}\top$ for $\top := \neg\bot$
   (`not_tabProof_tchflk_top`, `not_tabProof_tchflkCut_top`,
   `not_tabProof_tchflkPrime_top` in `Incompleteness.lean`), refuting
   completeness (`not_complete_of_not_allowsAtBot`, `not_complete_tchflk`,
   `not_complete_tchflkPrime`). Adding the closure rule $@_{\bm{j}}\bot / \bot$
   (`RuleStep.closeAt` in `.tchflkAtBot`, `.tchflkCutAtBot`,
   `.tchflkPrimeAtBot`) restores provability of $\top$
   (`tabProof_tchflkAtBot_top`).

2. **Multi-premise $(\imath_2^o),(\imath_2^t)$ vs. prime rules $({\imath_2^o}'),({\imath_2^t}')$ (`thm::Completeness`, `prop::cut`, `lem::equivalence`, `main.tex:708-710, 740-747`):**
   Even with $@_{\bm{j}}\bot/\bot$ included (`CalculusVariant.tchflkAtBot`), the
   literal cut-free calculus fails on the valid sentences
   `phiObj` (`(λx. x = x)(ιy. y = y) → c₀ = c₁`) and
   `phiTense` (`(\bm{j}_0 \land \imath\bm{x}. c_0 = c_0) \to @_{\bm{j}_1}\bm{j}_0`),
   because $(\imath_2^o)$ requires $@_{\bm{j}}\varphi[y/b_1],@_{\bm{j}}\varphi[y/b_2]$
   and $(\imath_2^t)$ requires $@_{\bm{j}_2}\varphi[\bm{x}/\bm{j}_2]$ already on
   the branch, whereas a positive branch containing only
   $@_{\bm{j}}(\lambda x\psi)(\imath y\varphi)$ or $@_{\bm{j}_1}\imath\bm{x}\varphi$
   need not contain those negated uniqueness witnesses without $(\mathsf{cut})$
   or branching. `Incompleteness.lean` proves validity (`valid_phiObj`,
   `valid_phiTense`) together with unprovability in cut-free `.tchflk` and
   `.tchflkAtBot` (`not_tabProof_tchflkAtBot_phiObj`,
   `not_tabProof_tchflkAtBot_phiTense`), refuting literal completeness, cut
   admissibility, and equivalence (`not_complete_tchflk`,
   `not_complete_tchflkAtBot`, `not_complete_tchflkCut`,
   `not_complete_tchflkPrime`, `not_cut_admissible_tchflk`,
   `not_cut_admissible_tchflkAtBot`, `not_equiv_tchflk_tchflkPrime`,
   `not_equiv_tchflkAtBot_tchflkPrimeAtBot`). Replacing $(\imath_2^o),(\imath_2^t)$
   with the single-premise prime rules $({\imath_2^o}'),({\imath_2^t}')$ together
   with $@_{\bm{j}}\bot/\bot$ gives the repaired calculus
   `CalculusVariant.tchflkPrimeAtBot`, for which completeness
   (`completeness_tchflkPrimeAtBot`), cut admissibility
   (`cut_admissible_tchflkPrimeAtBot`, `cut_admissible_tchflkCutAtBot`), and
   equivalence with `.tchflkCutAtBot`
   (`tabProof_tchflkPrimeAtBot_iff_tchflkCutAtBot`) all hold.

3. **Interpolation formulas using $\downarrow_{\bm{x}}(\dots)[\bm{j}_2/\bm{x}]$ (`thm::Interpolation`, `main.tex:862, 865, 874, 876, 918-929`):**
   In the interpolation proof, the four rules $(\texttt{L}{\imath^t_2}')$,
   $(\texttt{R}{\imath^t_2}')$, $(\texttt{L}\neg{@\imath}^t)$, and
   $(\texttt{R}\neg{@\imath}^t)$ propose forming the combined interpolant via
   $\downarrow_{\bm{x}}(\chi_1 \circ \chi_2)[\bm{j}_2/\bm{x}]$. Because
   $\downarrow_{\bm{x}}$ binds $\bm{x}$ to the *root* evaluation world rather
   than quantifying universally (`L`-side) or existentially (`R`-side) over all
   worlds, all four formulas fail even when $\bm{j}_2$ appears only under $@$-prefixes
   (`not_valid_lIota2_claimedInterp`, `not_valid_rIota2_claimedInterp`,
   `not_valid_lNegAtIota_claimedInterp`, `not_valid_rNegAtIota_claimedInterp` in
   `InterpolationErrata.lean`). Replacing $\downarrow_{\bm{x}}$ with the
   hybrid-definable world quantifiers `Form.univWorld` (`bindUnivNom`) on the
   `L`-side and `Form.exWorld` (`bindExNom`) on the `R`-side repairs all four
   cases (`BiasedIotaRules.lean`) and yields constructive proofs of
   `craig_interpolation`, `craig_interpolation_sentence`, and
   `craig_interpolation_frameClass` (`Interpolation.lean`).

4. **Printed typos and standard side conditions:**
   - `fig::TCHFLK` (`main.tex:363`) prints the second premise of $(\imath_2^t)$ as
     $@_{\bm{j}_2}\varphi$ while `main.tex:552, 663, 730` use
     $@_{\bm{j}_2}\varphi[\bm{x}/\bm{j}_2]$; our formalization uses
     $@_{\bm{j}_2}\varphi[\bm{x}/\bm{j}_2]$. Likewise, `main.tex:844` prints
     $\varphi[x/a]$ for $\varphi[y/a]$ in $(\texttt{X}\imath_1^o)$, and
     `main.tex:876` prints $\downarrow x$ for $\downarrow_{\bm{x}}$.
   - `lem::Coincidence` (`main.tex:522-525`) states agreement on variables
     "occurring in $\varphi$"; the exact semantic condition is agreement on free
     variables (`freeBVars`, `fvars`, `freeTVars` in `sat_coincidence`). Similarly,
     tableau deduction and completeness are formulated for formulas with no free
     bound variables (`Form.NoFreeBinders`, strictly generalizing `Form.IsSentence`).
   - §4.2 (`main.tex:609`) writes $n \in \mathbb{N}^+$ in the predicate clause of
     $\M_\B$, whereas `main.tex:187, 227` and `ex::Wedding` (`main.tex:391`,
     0-ary predicate `B`) include $n = 0$; our formalization handles all `n : ℕ`.
   - `fig::Examples`(b) (`main.tex:440-442`) applies $(\mathsf{nom})$ directly to
     $@_{\bm{j}_2}\bm{j}_3$ and $@_{\bm{j}_3}\chi$ without writing the two-step
     symmetry derivation $@_{\bm{j}_3}\bm{j}_3 \mapsto @_{\bm{j}_3}\bm{j}_2$ via
     $(\mathsf{ref}_{\bm{j}})$ and $(\mathsf{nom})$; `ddRule_derivable` includes
     those explicit steps.
   - Frame-class completeness and interpolation extensions (`main.tex:717, 934`)
     are formalized for arbitrary finite lists `Ax : List (Form Pred Cons Nom)`
     of nominal-free pure hybrid sentences (`Form.IsPureHybrid`) via the
     semantic reduction `validOnFrames_iff_valid_pureAxConj`.

## Item-by-Item Fidelity Table

| Paper Item | Source Ref | Scope / Status | Lean Declaration(s) | Module | Key Assumptions / Binders | Fidelity & Proof Notes |
|---|---|---|---|---|---|---|
| Language $\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$, terms & formulas | `sec:Preliminaries`, `main.tex:166-211` | Formalized | `ObjAtom`, `TenseAtom`, `Form`, `Form.NoFreeBinders`, `Form.IsSentence` | `Syntax.lean`, `SymbolOccurrences.lean`, `Substitution.lean`, `Renaming.lean`, `PartialReplacement.lean` | Universe-polymorphic `Pred : ℕ → Type u`, `Cons : Type v`, `Nom : Type w` | Exact AST with `ℕ`-indexed bound/free/tense variables, capture-avoiding substitutions, and partial object replacement `Form.IsObjRepl` |
| Tense frames, models, assignments, satisfaction & validity | `sec:Preliminaries`, `main.tex:217-270` | Formalized | `TenseFrame`, `TenseModel`, `Assignment`, `Sat`, `Satisfiable`, `Valid`, `GlobalEntails`, `LocalEntails` | `Semantics.lean` | `Nonempty Time`, `Nonempty Obj`, `SetRel Time Time` (`Mathlib.Basic.Rel`) | Exact constant-domain semantics; includes universe-lifting `valid_ulift` (`Coincidence.lean`) |
| `ex::BaldKing` & `fig::BaldKing` | `main.tex:273-301` | Formalized | `baldKingFrame`, `baldKingModel`, `baldKing_sat_iff`, `baldKing_sat_at`, `baldKing_not_sat_at`, `baldKing_neg_body_sat_at`, `baldKing_tense_claims` | `Examples.lean` | Concrete `Fin 5` worlds, `Fin 2` objects, `BaldPred` | Verifies every truth-value claim and tense modal assertion at `t₀..t₄` |
| Tableau calculus $\mathscr{TC}$ & `fig::TCHFLK` | `sec::Tableaux`, `main.tex:303-386` | Formalized (+ repaired variants) | `CalculusVariant`, `RuleStep`, `ClosedTab`, `TabProof` | `TableauRules.lean`, `AlphaRenaming.lean`, `NominalRenaming.lean` | Six variants `.tchflk`, `.tchflkCut`, `.tchflkPrime`, `.tchflkAtBot`, `.tchflkCutAtBot`, `.tchflkPrimeAtBot` | Exact printed rules in `.tchflk`; repaired $(\imath_2^t)$ typo `@_{j₂} φ[x/j₂]`; includes finite-depth alpha/nominal renaming and weakening `ClosedTab.mono` |
| `ex::Wedding` & `fig::Examples`(a) | `main.tex:387-426, 495-503` | Formalized | `WeddingPred`, `WeddingCons`, `wedding_closedTab` | `Derivations.lean` | Concrete predicates `W, M, B` (incl. 0-ary `B`) and constants `t, j, l` | Closed `.tchflk` tableau proof for the wedding/Brexit inference |
| Rule $(\mathsf{DD})$ & `fig::Examples`(b) | `main.tex:427-464, 505-509` | Formalized | `ddRule_derivable` | `Derivations.lean` | `[Infinite Nom]` | Derives $(\mathsf{DD})$ in `.tchflk` with explicit $(\mathsf{ref}_{\bm{j}})+(\mathsf{nom})$ symmetry step |
| Barcan formula & `fig::Examples`(c) | `main.tex:465-492, 511-514` | Formalized | `valid_barcan`, `barcan_tabProof` | `WorldQuantifiers.lean`, `Derivations.lean` | `[Infinite Nom]` | Both semantic validity and `.tchflk` tableau proof |
| `lem::Coincidence` | `main.tex:522-525` | Formalized (precise binder scope) | `sat_coincidence`, `sat_model_coincidence` | `Coincidence.lean` | Agreement on `freeBVars`, `fvars`, `freeTVars` / `preds`, `consSet`, `noms` | Sharp form matching free vs. bound occurrences |
| `lem::Substitution` | `main.tex:527-530` | Formalized | `sat_substBVar`, `sat_substTVar`, `sat_isObjRepl` | `SubstSemantics.lean` | Freshness of substituting bound/tense vars wrt `allBVars` / `allTVars` | Covers object substitution, tense substitution, and partial replacement |
| `lem::SoundRules` | `main.tex:537-565` | Formalized | `RuleSound`, `ruleStep_sound`, `ruleStep_sound_sat` | `Soundness.lean` | All `CalculusVariant`s incl. `closeAt`, `prime`, `cut` | Full case analysis over all tableau rules, renaming fresh witnesses semantic-preservingly |
| `thm::Soundness` | `main.tex:569-574` | Formalized | `closedTab_unsat`, `tabProof_valid` | `Soundness.lean` | All `CalculusVariant`s and all formulas | Bottom-up satisfiability preservation yields `Valid` |
| `prop::Equivalence` | `main.tex:590-599` | Formalized | `SimRel`, `ApproxRel`, `sim_equivalence`, `approx_equivalence`, `hintikkaBranch_nondegenerate_witness` | `HintikkaBranch.lean`, `NonVacuity.lean` | `IsHintikkaBranch B` | Reflexivity, symmetry, transitivity of $\sim_\B$ and $\approx_\B$, witnessed on a 2-world/2-object branch |
| Branch structure & `Fact` | `main.tex:601-627` | Formalized | `IsHintikkaBranch.objRepl_iff`, `IsHintikkaBranch.atNom_iff`, `branchFrame`, `branchModel`, `branchAssign` | `HintikkaBranch.lean`, `BranchModel.lean` | `IsHintikkaBranch B` (covers `n : ℕ` incl. `0`) | Quotient sets over `BranchObjAtom` and `BranchNom` |
| `lem::BranchModel` | `main.tex:631-704` | Formalized | `branchModel_sat_of_mem`, `branchModel_not_sat_of_neg_mem`, `branchModel_sat_atNom_or_neg`, `exists_hintikka_of_consistent_finite`, `hintikkaBranch_nondegenerate_witness` | `BranchModel.lean`, `Completeness.lean`, `NonVacuity.lean` | `ψ.NoFreeBinders` | Well-founded induction on `ψ.size` using `alphaRenaming` and `IsHintikkaBranch` saturation; unconditionally witnessed |
| `thm::Completeness` | `main.tex:708-715` | Disproved literally; Repaired & Formalized | `not_complete_tchflk`, `not_complete_tchflkAtBot`, `completeness_tchflkPrimeAtBot`, `tabProof_tchflkPrimeAtBot_iff_valid` | `Incompleteness.lean`, `Completeness.lean`, `FormulaEncoding.lean` | `[Infinite Nom]`, `φ.NoFreeBinders` | Explicit refutations on `.top`, `phiObj`, `phiTense` for `.tchflk`/`.tchflkAtBot`; Hintikka expansion of enumerably scheduled rules proves completeness for `.tchflkPrimeAtBot` |
| Frame-class completeness extension | `main.tex:717` | Formalized (finite axiom lists) | `Form.IsPureHybrid`, `FrameValid`, `ValidOnFrames`, `FrameClass`, `validOnFrames_iff_valid_pureAxConj`, `completeness_frameClass`, `irreflPureAxiom`, `frameClass_irrefl_witness` | `Interpolation.lean` | `Ax : List (Form Pred Cons Nom)` of `IsPureHybrid` sentences, `[Infinite Nom]`, `φ.NoFreeBinders` | Exact reduction to `(pureAxConj Ax).imp φ`, witnessed on non-empty `[irreflPureAxiom]` |
| `prop::cut` | `main.tex:740-742` | Disproved literally; Repaired & Formalized | `not_cut_admissible_tchflk`, `not_cut_admissible_tchflkAtBot`, `closedTab_to_closedTabWithCut`, `cut_admissible_tchflkPrimeAtBot`, `cut_admissible_tchflkCutAtBot`, `cut_admissible_tchflkPrimeAtBot_witness` | `Incompleteness.lean`, `Completeness.lean`, `NonVacuity.lean` | `[Infinite Nom]`, `φ.NoFreeBinders` | Literal `(cut)`-admissibility fails in `.tchflk`/`.tchflkAtBot` (`phiObj`, `phiTense`); holds in `.tchflkPrimeAtBot` and `.tchflkCutAtBot` with explicit `ClosedTabWithCut.cut` witness |
| `lem::equivalence` & `fig::Derivability` | `main.tex:745-808` | Disproved literally; Repaired & Formalized | `not_equiv_tchflk_tchflkPrime`, `not_equiv_tchflkAtBot_tchflkPrimeAtBot`, `closedTab_tchflkAtBot_to_primeAtBot`, `closedTab_tchflkPrimeAtBot_to_cutAtBot`, `tabProof_tchflkPrimeAtBot_iff_tchflkCutAtBot` | `Incompleteness.lean`, `Derivations.lean`, `Completeness.lean` | `[Infinite Nom]`, `φ.NoFreeBinders` | `.tchflkAtBot` embeds into `.tchflkPrimeAtBot` and `.tchflkPrimeAtBot` embeds into `.tchflkCutAtBot`, yielding equivalence between `.tchflkPrimeAtBot` and `.tchflkCutAtBot` |
| `thm::Interpolation` | `main.tex:811-932` | Disproved clauses; Repaired & Formalized | `not_valid_lIota2_claimedInterp`, `not_valid_rIota2_claimedInterp`, `not_valid_lNegAtIota_claimedInterp`, `not_valid_rNegAtIota_claimedInterp`, `biasedInterp_of_closedTab`, `craig_interpolation`, `craig_interpolation_sentence` | `InterpolationErrata.lean`, `BiasedTableau.lean`, `BiasedEliminators.lean`, `BiasedHelpers.lean`, `BiasedOnePremise.lean`, `BiasedTwoPremise.lean`, `BiasedFreshPremise.lean`, `BiasedIotaRules.lean`, `Interpolation.lean` | `[Infinite Nom]`, `NoFreeBinders` / `IsSentence` | Explicit counterexamples to the 4 `↓_x`-clauses; repaired via definable world quantifiers `Form.univWorld`/`Form.exWorld` |
| Frame-class interpolation extension | `main.tex:934` | Formalized (finite axiom lists) | `craig_interpolation_frameClass`, `frameClass_irrefl_witness` | `Interpolation.lean` | `Ax : List (Form Pred Cons Nom)` of `IsPureHybrid` sentences, `[Infinite Nom]`, `NoFreeBinders` | Preserves shared signature of `φ` and `ψ` since `Ax` is nominal/pred/const-free; non-trivially witnessed on `[irreflPureAxiom]` |
| Russell's principle `(\mathsf{R}_\lambda)` | `main.tex:947-949` | Formalized | `sat_russell_lambdaIota` | `WorldQuantifiers.lean` | `x ≠ y`, `x ∉ φ.freeBVars` | Exact semantic equivalence $(\lambda x\psi)(\imath y\varphi) \leftrightarrow \exists x(\forall y(\varphi \leftrightarrow y = x) \land \psi)$ |
| Definable world quantifiers & rigidification | `main.tex:956` | Formalized | `Form.exWorld`, `Form.univWorld`, `sat_exWorld`, `sat_univWorld` | `WorldQuantifiers.lean` | Arbitrary `Form Pred Cons Nom` | Hybrid encodings $\mathsf{E}_{\bm{x}}$ and $\mathsf{A}_{\bm{x}}$ used to repair temporal interpolation elimination |

## Module Inventory

- `Papers/arxiv_2412_01484.lean`: root umbrella exporting all 30 submodules.
- `Syntax.lean`, `SymbolOccurrences.lean`, `Substitution.lean`, `Renaming.lean`, `PartialReplacement.lean`: syntax, free/all variable and symbol sets, substitutions, renamings, and partial object replacements.
- `Semantics.lean`, `Coincidence.lean`, `SubstSemantics.lean`, `WorldQuantifiers.lean`, `Examples.lean`: relational tense frames/models, satisfaction, coincidence, substitution lemmas, Russell's principle, definable world quantifiers, and `ex::BaldKing`.
- `TableauRules.lean`, `AlphaRenaming.lean`, `NominalRenaming.lean`, `Derivations.lean`, `Soundness.lean`: tableau rule definitions, finite alpha/nominal renaming, branch weakening, example proofs (`ex::Wedding`, `(DD)`, Barcan), calculus simulations, and soundness.
- `HintikkaBranch.lean`, `BranchModel.lean`, `FormulaEncoding.lean`, `Completeness.lean`, `Incompleteness.lean`: Hintikka saturation, branch quotient model, countable enumeration and completeness/cut-admissibility/equivalence for `.tchflkPrimeAtBot`, and refutations for `.tchflk`, `.tchflkAtBot`, `.tchflkCut`, `.tchflkPrime`.
- `BiasedTableau.lean`, `BiasedEliminators.lean`, `BiasedHelpers.lean`, `BiasedOnePremise.lean`, `BiasedTwoPremise.lean`, `BiasedFreshPremise.lean`, `BiasedIotaRules.lean`, `InterpolationErrata.lean`, `Interpolation.lean`: biased interpolants, object/nominal quantifier eliminators, rule-by-rule interpolation steps, refutations of the four $\downarrow_{\bm{x}}$ interpolation clauses, constructive Craig interpolation, and finite pure-hybrid frame-class extensions.
- `NonVacuity.lean`: unconditional non-degenerate joint-hypothesis witnesses for `IsHintikkaBranch` (2-world, 2-object branch) and `ClosedTabWithCut .tchflkPrimeAtBot` (explicit `ClosedTabWithCut.cut` derivation).
