# Definite Descriptions and Hybrid Tense Logic (`arXiv:2412.01484v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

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

Every declaration lives inside `namespace Papers.arxiv_2412_01484`, compiles with zero
`sorry`s, and depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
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

1. **Missing $@_{\bm{j}}\bot/\bot$ closure rule (Figure 2, `main.tex:324`):**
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

2. **Multi-premise $(\imath_2^o),(\imath_2^t)$ vs. prime rules $({\imath_2^o}'),({\imath_2^t}')$ (Theorem 7, Proposition 8, Lemma 9, `main.tex:708-710, 740-747`):**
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

3. **Interpolation formulas using $\downarrow_{\bm{x}}(\dots)[\bm{j}_2/\bm{x}]$ (Theorem 10, `main.tex:862, 865, 874, 876, 918-929`):**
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
   - Figure 2 (`main.tex:363`) prints the second premise of $(\imath_2^t)$ as
     $@_{\bm{j}_2}\varphi$ while `main.tex:552, 663, 730` use
     $@_{\bm{j}_2}\varphi[\bm{x}/\bm{j}_2]$; our formalization uses
     $@_{\bm{j}_2}\varphi[\bm{x}/\bm{j}_2]$. Likewise, `main.tex:844` prints
     $\varphi[x/a]$ for $\varphi[y/a]$ in $(\texttt{X}\imath_1^o)$, and
     `main.tex:876` prints $\downarrow x$ for $\downarrow_{\bm{x}}$.
   - Lemma 1 (`main.tex:522-525`) states agreement on variables
     "occurring in $\varphi$"; the exact semantic condition is agreement on free
     variables (`freeBVars`, `fvars`, `freeTVars` in `sat_coincidence`). Similarly,
     tableau deduction and completeness are formulated for formulas with no free
     bound variables (`Form.NoFreeBinders`, strictly generalizing `Form.IsSentence`).
   - §4.2 (`main.tex:609`) writes $n \in \mathbb{N}^+$ in the predicate clause of
     $\mathcal{M}_{\mathfrak{B}}$, whereas `main.tex:187, 227` and Example 2 (`main.tex:391`,
     0-ary predicate `B`) include $n = 0$; our formalization handles all `n : ℕ`.
   - Figure 3(b) (`main.tex:440-442`) applies $(\mathsf{nom})$ directly to
     $@_{\bm{j}_2}\bm{j}_3$ and $@_{\bm{j}_3}\chi$ without writing the two-step
     symmetry derivation $@_{\bm{j}_3}\bm{j}_3 \mapsto @_{\bm{j}_3}\bm{j}_2$ via
     $(\mathsf{ref}_{\bm{j}})$ and $(\mathsf{nom})$; `ddRule_derivable` includes
     those explicit steps.
   - Frame-class completeness and interpolation extensions (`main.tex:717, 934`)
     are formalized in full generality for arbitrary (possibly infinite) sets
     `Ax : Set (Form Pred Cons Nom)` of nominal-free pure hybrid sentences
     (`Form.IsPureHybrid`) via the zero-premise axiom rules `RuleStepAx.axRule`
     (`ClosedTabAx`, `TabProofAx` in `FrameClassRules.lean`), yielding
     `completeness_frameClass_set`, `tabProofAx_tchflkPrimeAtBot_iff_validOnFrames`,
     and `craig_interpolation_frameClass_set` (`Interpolation.lean`, witnessed on
     an infinite acyclic axiom set by `frameClass_acyclic_infinite_witness` in
     `NonVacuity.lean`), alongside the finite-list conjunction relativizations
     `validOnFrames_iff_valid_pureAxConj`, `completeness_frameClass`, and
     `craig_interpolation_frameClass`.

## Item-by-Item Fidelity Table

| Paper Item | Source Ref | Scope / Status | Lean Declaration(s) | Module | Key Assumptions / Binders | Fidelity & Proof Notes |
|---|---|---|---|---|---|---|
| Language $\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$, terms & formulas | Section 2, `main.tex:166-211` | Formalized | `ObjAtom`, `TenseAtom`, `Form`, `Form.NoFreeBinders`, `Form.IsSentence` | `Syntax.lean`, `SymbolOccurrences.lean`, `Substitution.lean`, `Renaming.lean`, `PartialReplacement.lean` | Universe-polymorphic `Pred : ℕ → Type u`, `Cons : Type v`, `Nom : Type w` | Exact AST with `ℕ`-indexed bound/free/tense variables, capture-avoiding substitutions, and partial object replacement `Form.IsObjRepl` |
| Tense frames, models, assignments, satisfaction & validity | Section 2, `main.tex:217-270` | Formalized | `TenseFrame`, `TenseModel`, `Assignment`, `Sat`, `Satisfiable`, `Valid`, `GlobalEntails`, `LocalEntails` | `Semantics.lean` | `Nonempty Time`, `Nonempty Obj`, `SetRel Time Time` (`Mathlib.Basic.Rel`) | Exact constant-domain semantics; includes universe-lifting `valid_ulift` (`Coincidence.lean`) |
| Example 1 (Bald King) & Figure 1 | `main.tex:273-301` | Formalized | `baldKingFrame`, `baldKingModel`, `baldKing_sat_iff`, `baldKing_sat_at`, `baldKing_not_sat_at`, `baldKing_neg_body_sat_at`, `baldKing_tense_claims` | `Examples.lean` | Concrete `Fin 5` worlds, `Fin 2` objects, `BaldPred` | Verifies every truth-value claim and tense modal assertion at `t₀..t₄` |
| Tableau calculus $\mathscr{TC}$ & Figure 2 | Section 3, `main.tex:303-386` | Formalized (+ repaired variants) | `CalculusVariant`, `RuleStep`, `ClosedTab`, `TabProof` | `TableauRules.lean`, `AlphaRenaming.lean`, `NominalRenaming.lean` | Six variants `.tchflk`, `.tchflkCut`, `.tchflkPrime`, `.tchflkAtBot`, `.tchflkCutAtBot`, `.tchflkPrimeAtBot` | Exact printed rules in `.tchflk`; repaired $(\imath_2^t)$ typo `@_{j₂} φ[x/j₂]`; includes finite-depth alpha/nominal renaming and weakening `ClosedTab.mono` |
| Example 2 (Wedding) & Figure 3(a) | `main.tex:387-426, 495-503` | Formalized | `WeddingPred`, `WeddingCons`, `wedding_closedTab` | `Derivations.lean` | Concrete predicates `W, M, B` (incl. 0-ary `B`) and constants `t, j, l` | Closed `.tchflk` tableau proof for the wedding/Brexit inference |
| Example 3, rule $(\mathsf{DD})$ & Figure 3(b) | `main.tex:427-464, 505-509` | Formalized | `ddRule_derivable` | `Derivations.lean` | `[Infinite Nom]` | Derives $(\mathsf{DD})$ in `.tchflk` with explicit $(\mathsf{ref}_{\bm{j}})+(\mathsf{nom})$ symmetry step |
| Example 4, Barcan formula & Figure 3(c) | `main.tex:465-492, 511-514` | Formalized | `valid_barcan`, `barcan_tabProof` | `WorldQuantifiers.lean`, `Derivations.lean` | `[Infinite Nom]` | Both semantic validity and `.tchflk` tableau proof |
| Lemma 1 (Coincidence) | `main.tex:522-525` | Formalized (precise binder scope) | `sat_coincidence`, `sat_model_coincidence` | `Coincidence.lean` | Agreement on `freeBVars`, `fvars`, `freeTVars` / `preds`, `consSet`, `noms` | Sharp form matching free vs. bound occurrences |
| Lemma 2 (Substitution) | `main.tex:527-530` | Formalized | `sat_substBVar`, `sat_substTVar`, `sat_isObjRepl` | `SubstSemantics.lean` | Freshness of substituting bound/tense vars wrt `allBVars` / `allTVars` | Covers object substitution, tense substitution, and partial replacement |
| Lemma 3 (Soundness of rules) | `main.tex:537-565` | Formalized | `RuleSound`, `RuleSoundOnFrame`, `ruleStep_sound`, `ruleStep_sound_onFrame`, `ruleStep_sound_sat` | `Soundness.lean` | All `CalculusVariant`s incl. `closeAt`, `prime`, `cut` | Full case analysis over all tableau rules, renaming fresh witnesses semantic-preservingly |
| Theorem 4 (Soundness) | `main.tex:569-574` | Formalized | `closedTab_unsat`, `tabProof_valid` | `Soundness.lean` | All `CalculusVariant`s and all formulas | Bottom-up satisfiability preservation yields `Valid` |
| Proposition 5 (Equivalence) | `main.tex:590-599` | Formalized | `SimRel`, `ApproxRel`, `sim_equivalence`, `approx_equivalence`, `hintikkaBranch_nondegenerate_witness` | `HintikkaBranch.lean`, `NonVacuity.lean` | `IsHintikkaBranch B` | Reflexivity, symmetry, transitivity of $\sim_{\mathfrak{B}}$ and $\approx_{\mathfrak{B}}$, witnessed on a 2-world/2-object branch |
| Branch structure & Fact 1 | `main.tex:601-627` | Formalized | `IsHintikkaBranch.objRepl_iff`, `IsHintikkaBranch.atNom_iff`, `branchFrame`, `branchModel`, `branchAssign` | `HintikkaBranch.lean`, `BranchModel.lean` | `IsHintikkaBranch B` (covers `n : ℕ` incl. `0`) | Quotient sets over `BranchObjAtom` and `BranchNom` |
| Lemma 6 (Branch model) | `main.tex:631-704` | Formalized | `branchModel_sat_of_mem`, `branchModel_not_sat_of_neg_mem`, `branchModel_sat_atNom_or_neg`, `exists_hintikka_of_consistent_finite`, `exists_hintikka_of_consistent_finite_ax`, `hintikkaBranch_nondegenerate_witness` | `BranchModel.lean`, `Completeness.lean`, `NonVacuity.lean` | `ψ.NoFreeBinders` | Well-founded induction on `ψ.size` using `alphaRenaming` and `IsHintikkaBranch` saturation; unconditionally witnessed |
| Theorem 7 (Completeness) | `main.tex:708-715` | Disproved literally; Repaired & Formalized | `not_complete_tchflk`, `not_complete_tchflkAtBot`, `completeness_tchflkPrimeAtBot`, `tabProof_tchflkPrimeAtBot_iff_valid` | `Incompleteness.lean`, `Completeness.lean`, `FormulaEncoding.lean` | `[Infinite Nom]`, `φ.NoFreeBinders` | Explicit refutations on `.top`, `phiObj`, `phiTense` for `.tchflk`/`.tchflkAtBot`; Hintikka expansion of enumerably scheduled rules proves completeness for `.tchflkPrimeAtBot` |
| Frame-class completeness extension | `main.tex:717` | Formalized (arbitrary axiom sets) | `Form.IsPureHybrid`, `FrameValid`, `ValidOnFrames`, `FrameClass`, `RuleStepAx`, `ClosedTabAx`, `TabProofAx`, `completeness_frameClass_set`, `tabProofAx_tchflkPrimeAtBot_iff_validOnFrames`, `validOnFrames_iff_valid_pureAxConj`, `completeness_frameClass`, `frameClass_acyclic_infinite_witness`, `frameClass_irrefl_witness` | `FrameClassRules.lean`, `Completeness.lean`, `Interpolation.lean`, `NonVacuity.lean` | `Ax : Set (Form Pred Cons Nom)` of `IsPureHybrid` sentences, `[Infinite Nom]`, `φ.NoFreeBinders` | Exact zero-premise rule $\frac{}{@_{\bm{j}}\alpha}$ for $\alpha \in \mathrm{Ax}$ and arbitrary (possibly infinite) `Ax`, witnessed unconditionally on infinite acyclic `Ax`, alongside finite-list conjunction relativization |
| Proposition 8 (Cut admissibility) | `main.tex:740-742` | Disproved literally; Repaired & Formalized | `not_cut_admissible_tchflk`, `not_cut_admissible_tchflkAtBot`, `closedTab_to_closedTabWithCut`, `cut_admissible_tchflkPrimeAtBot`, `cut_admissible_tchflkCutAtBot`, `cut_admissible_tchflkPrimeAtBot_witness` | `Incompleteness.lean`, `Completeness.lean`, `NonVacuity.lean` | `[Infinite Nom]`, `φ.NoFreeBinders` | Literal `(cut)`-admissibility fails in `.tchflk`/`.tchflkAtBot` (`phiObj`, `phiTense`); holds in `.tchflkPrimeAtBot` and `.tchflkCutAtBot` with explicit `ClosedTabWithCut.cut` witness |
| Lemma 9 (Calculus equivalence) & Figure 4 | `main.tex:745-808` | Disproved literally; Repaired & Formalized | `not_equiv_tchflk_tchflkPrime`, `not_equiv_tchflkAtBot_tchflkPrimeAtBot`, `closedTab_tchflkAtBot_to_primeAtBot`, `closedTab_tchflkPrimeAtBot_to_cutAtBot`, `tabProof_tchflkPrimeAtBot_iff_tchflkCutAtBot` | `Incompleteness.lean`, `Derivations.lean`, `Completeness.lean` | `[Infinite Nom]`, `φ.NoFreeBinders` | `.tchflkAtBot` embeds into `.tchflkPrimeAtBot` and `.tchflkPrimeAtBot` embeds into `.tchflkCutAtBot`, yielding equivalence between `.tchflkPrimeAtBot` and `.tchflkCutAtBot` |
| Theorem 10 (Craig interpolation) | `main.tex:811-932` | Disproved clauses; Repaired & Formalized | `not_valid_lIota2_claimedInterp`, `not_valid_rIota2_claimedInterp`, `not_valid_lNegAtIota_claimedInterp`, `not_valid_rNegAtIota_claimedInterp`, `biasedInterp_of_closedTab`, `craig_interpolation`, `craig_interpolation_sentence` | `InterpolationErrata.lean`, `BiasedTableau.lean`, `BiasedEliminators.lean`, `BiasedHelpers.lean`, `BiasedOnePremise.lean`, `BiasedTwoPremise.lean`, `BiasedFreshPremise.lean`, `BiasedIotaRules.lean`, `Interpolation.lean` | `[Infinite Nom]`, `NoFreeBinders` / `IsSentence` | Explicit counterexamples to the 4 `↓_x`-clauses; repaired via definable world quantifiers `Form.univWorld`/`Form.exWorld` |
| Frame-class interpolation extension | `main.tex:934` | Formalized (arbitrary axiom sets) | `craig_interpolation_frameClass_set`, `craig_interpolation_frameClass`, `frameClass_acyclic_infinite_witness`, `frameClass_irrefl_witness` | `FrameClassRules.lean`, `Interpolation.lean`, `NonVacuity.lean` | `Ax : Set (Form Pred Cons Nom)` of `IsPureHybrid` sentences, `[Infinite Nom]`, `NoFreeBinders` | Uses `closedTabAx_finite_ax_subset` compactness on `completeness_frameClass_set` and preserves shared signature of `φ` and `ψ` since `Ax` is symbol-free |
| Russell's principle $(\mathsf{R}_\lambda)$ | `main.tex:947-949` | Formalized | `sat_russell_lambdaIota` | `WorldQuantifiers.lean` | `x ≠ y`, `x ∉ φ.freeBVars` | Exact semantic equivalence $(\lambda x\psi)(\imath y\varphi) \leftrightarrow \exists x(\forall y(\varphi \leftrightarrow y = x) \land \psi)$ |
| Definable world quantifiers & rigidification | `main.tex:956` | Formalized | `Form.exWorld`, `Form.univWorld`, `sat_exWorld`, `sat_univWorld` | `WorldQuantifiers.lean` | Arbitrary `Form Pred Cons Nom` | Hybrid encodings $\mathsf{E}_{\bm{x}}$ and $\mathsf{A}_{\bm{x}}$ used to repair temporal interpolation elimination |

## Module Inventory

All modules live under `Papers/arxiv_2412_01484/`:

- `Syntax.lean`, `SymbolOccurrences.lean`, `Substitution.lean`, `Renaming.lean`, `PartialReplacement.lean`: syntax, free/all variable and symbol sets, substitutions, renamings, and partial object replacements.
- `Semantics.lean`, `Coincidence.lean`, `SubstSemantics.lean`, `WorldQuantifiers.lean`, `Examples.lean`: relational tense frames/models, satisfaction, coincidence, substitution lemmas, Russell's principle, definable world quantifiers, and Example 1.
- `TableauRules.lean`, `AlphaRenaming.lean`, `NominalRenaming.lean`, `Derivations.lean`, `Soundness.lean`: tableau rule definitions, finite alpha/nominal renaming, branch weakening, example proofs (Example 2, `(DD)`, Barcan), calculus simulations, and soundness (general and frame-preserving).
- `HintikkaBranch.lean`, `BranchModel.lean`, `FormulaEncoding.lean`, `FrameClassRules.lean`, `Completeness.lean`, `Incompleteness.lean`: Hintikka saturation, branch quotient model, zero-premise axiom rule extension and compactness, countable enumeration and completeness/cut-admissibility/equivalence for `.tchflkPrimeAtBot`, and refutations for `.tchflk`, `.tchflkAtBot`, `.tchflkCut`, `.tchflkPrime`.
- `BiasedTableau.lean`, `BiasedEliminators.lean`, `BiasedHelpers.lean`, `BiasedOnePremise.lean`, `BiasedTwoPremise.lean`, `BiasedFreshPremise.lean`, `BiasedIotaRules.lean`, `InterpolationErrata.lean`, `Interpolation.lean`: biased interpolants, object/nominal quantifier eliminators, rule-by-rule interpolation steps, refutations of the four $\downarrow_{\bm{x}}$ interpolation clauses, constructive Craig interpolation, and arbitrary/finite pure-hybrid frame-class extensions.
- `NonVacuity.lean`: unconditional non-degenerate joint-hypothesis witnesses for `IsHintikkaBranch` (2-world, 2-object branch), `ClosedTabWithCut .tchflkPrimeAtBot` (explicit `ClosedTabWithCut.cut` derivation), and `completeness_frameClass_set`/`craig_interpolation_frameClass_set` on an infinite acyclic pure-hybrid axiom set (`frameClass_acyclic_infinite_witness`).
