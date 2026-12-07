# `arxiv-2405.09162` — Complete and Terminating Tableau Calculus for Undirected Graph

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuki Nishimura and Tsubasa Takagi, *Complete and Terminating Tableau Calculus for Undirected Graph* (`arXiv:2405.09162v3`, 2024-05-15; later updated on arXiv on 2024-11-25).

All definitions, lemmas, theorems, corollaries, figures, and worked examples of the compiled manuscript (`main.tex`) are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_09162`.

## Scope & Summary

The paper introduces a terminating and complete tableau calculus $\mathbf{TAB}_{\mathbf{IB}}$ for the hybrid logic $\mathbf{IB(@)}$ over **orthoframes** (irreflexive, symmetric Kripke frames, equivalently undirected graphs `SimpleGraph`), and deduces decidability of $\mathbf{IB(@)}$ validity.

This formalization covers:

1. **Hybrid logic syntax and semantics** (Section 2.1): universe-polymorphic `HybridFormula P N`, derived connectives ($\lor, \to, \square$), subformulas, quasi-subformulas, `ModalFormula` embedding (`PaperLib.Logic.Modal.Defs`), Kripke frames/models (`SetRel`), orthoframes/orthomodels, exact equivalence with `SimpleGraph` validity (`Mathlib.Combinatorics.SimpleGraph.Basic`, `PaperLib.Combinatorics.Digraph.Basic`), frame correspondence and validity for `(irr)` and `(sym)` (`isIrrefl_iff_valid_axiomIrr`, `isSymm_iff_valid_axiomSym`, `isOrthoValid_axiomIrr`, `isOrthoValid_axiomSym`), and bulldozed models (`BulldozeWorld`, `bulldozeModel`).
2. **Tableau calculus $\mathbf{TAB}$ for $\mathbf{K(@)}$** (Section 2.2): branch items/states, rules of $\mathbf{TAB}$, well-founded tableaux, soundness (`soundness_K`), termination (`hasTermination_K`, Theorem `thmterm`), finite model property, and completeness (`completeness_K`, `isValid_iff_isProvableTAB`, Theorem `thmcomplete`).
3. **Tableau calculus $\mathbf{TAB}_{\mathbf{IB}}$ for $\mathbf{IB(@)}$** (Sections 3.1–3.3):
   - Soundness over all orthoframes and `SimpleGraph` frames (`soundness_IB`, via `isOrthoValid_iff_isSimpleGraphValid`).
   - Termination (Section 3.2): quasi-subformula invariant (`TableauBranch.quasiSubformula_or_acc_or_irest`, Lemma `lemquasi`), finiteness of $T^\Theta(i)$ (`TableauBranch.trueSet_finite`), finite-forest structure of $G = (N^\Theta, \prec_\Theta)$ (Lemma `lemG`), König-path characterization of infinite branches (`TableauBranch.isInfinite_iff_exists_genRel_chain`, Lemma `leminf`), and termination of $\mathbf{TAB}_{\mathbf{IB}}$ (`hasTermination_IB`).
   - Completeness & finite model property (Section 3.3): identity urfathers $v_\Theta$ and domain lemmas (Lemmas `lemrightiur`, `lemiursucc`, `lemiurcl`, `lemiureq`, `lemiurid`), branch model $\mathcal{M}^\Theta$ and Model Existence Lemma (`branchModel_satisfies_of_mem`, Lemma `lemmodelexistIB`), non-namedness of reflexive worlds (`not_isNamedByRoot_of_refl`, Lemma `lemnotnamed`), copy-invariance (`bulldozeModel_refl_iff`, Lemma `lemwrequiv`), Bulldozing Lemma (`bulldozeModel_satisfies_iff`, Lemma `lembulldozepreserve`), completeness and `SimpleGraph` equivalence (`completeness_IB`, `isOrthoValid_iff_isProvableIB`, `isSimpleGraphValid_iff_isProvableIB`, Theorem `thmcompleteIB`), and explicit bounded finite orthomodel property (`finite_model_property_IB`, size $\le 2 \cdot 2^{|\mathrm{QSub}(\neg \varphi)|}$).
   - Decidability (Section 3.3, Corollary `cordecidable`): computable terminating decision procedure `decideIB`, soundness/completeness equivalence (`decideIB_eq_true_iff_isOrthoValid`, `decideIB_eq_true_iff_isSimpleGraphValid`), and `DecidablePred` realizations (`decidableIsProvableIB`, `decidableIsOrthoValid`, `decidableIsSimpleGraphValid`).
4. **Worked examples, figures, and rule-formulation analysis** (Sections 3.1–3.3):
   - Example 1 / Figure 2 (`tabsym`): explicit infinite branch for $\mathbf{TAB} + [\square_{\mathit{sym}}]$ without restriction $(D)$ (`fig2Tableau`, `Θ_fig2`, `Θ_fig2_isInfinite`, `not_hasTermination_KBoxSymStep`).
   - Example 3: 15-item prefix halted by restriction $(D)$ (`fig2Prefix15`, `isTwin_fig2Prefix15`, `not_isQuasiUrfather_fig2Prefix15_i3`).
   - Example 2 / Figure 3 (`tabirr`): closed $\mathbf{TAB}_{\mathbf{IB}}$ tableau via $(I)$ (`fig3Tableau`, `isProvableIB_fig3Theorem`, `isOrthoValid_fig3Theorem`).
   - Examples 4–5 / Figures 4–5 (`figrefpoint`, `figbulldoze`): 3-world reflexive branch model, its 4-world bulldozed orthomodel, and non-preservation of $\diamondsuit i_1$ (`fig4SatState`, `fig4_natCard_urfatherWorld`, `fig4_branchModel_R_edges`, `fig4_satisfies_dia_nom2`, `fig5_bulldozeModel_isOrthomodel`, `fig5_not_satisfies_dia_nom2`).
   - Section 3.1 $[\square_{\mathit{sym}}]$ premise-form counterexample and repair: formal separation showing that the literal $\square \varphi$-only display of $[\square_{\mathit{sym}}]$ in Section 3.1 (`main.tex:328–332`) fails to prove the valid symmetry axiom $p_0 \to \square \diamondsuit p_0$ (`not_isProvableIBLiteral_symAxiom0`, `not_completeness_IBLiteral`), whereas the general negated-diamond form used in Lemma `lemmodelexistIB` (`main.tex:659`) restores completeness (`isProvableIB_symAxiom0`, `completeness_IB`). See [`## Formalization Notes`](#formalization-notes).

## Formalization Notes

### Premise Form of $[\square_{\mathit{sym}}]$ (Section 3.1, `main.tex:328–332`, `arXiv:2405.09162v3`)

In Section 3.1 (`main.tex:328–332`, `arXiv:2405.09162v3`), the symmetry rule $[\square_{\mathit{sym}}]$ is displayed with premise $@_i \square \varphi$ and conclusion $@_j \varphi$:
\[
  \frac{@_i \square \varphi \quad @_j \diamondsuit i}{@_j \varphi} \; [\square_{\mathit{sym}}],
\]
where $\square \varphi$ is defined as the abbreviation $\neg \diamondsuit \neg \varphi$ (Section 2.1, `main.tex:180`). Under this literal positive-box display, the rule matches only negated-diamond formulas whose body begins with an explicit outer negation ($\neg \diamondsuit \neg \varphi$) and does not fire on a general negated-diamond formula $@_i \neg \diamondsuit \psi$ when $\psi$ is not itself a negation (such as $\psi = p_0 \in \mathbf{Prop}$).

In the proof of the Model Existence Lemma (Lemma `lemmodelexistIB`, Section 3.3, `main.tex:659`), however, the case $\varphi = \neg \diamondsuit \psi$ applies $[\square_{\mathit{sym}}]$ to $@_i \neg \diamondsuit \psi$ together with $@_j \diamondsuit i$ to obtain $@_j \neg \psi$.

- **Counterexample to the literal positive-box display (`Papers/arxiv_2405_09162/ErratumCounterexample.lean`)**:
  - `Papers.arxiv_2405_09162.IBStepLiteral` and `Papers.arxiv_2405_09162.IsProvableIBLiteral` formalize the calculus using only the literal $\square \varphi$-premise form `boxSymPos` (non-vacuity on $\mathbf{IB(@)}$ theorems requiring $\Irest$ is proved in `Papers.arxiv_2405_09162.isProvableIBLiteral_fig3Theorem`).
  - For `Papers.arxiv_2405_09162.symAxiom0` ($p_0 \to \square \diamondsuit p_0$), `Papers.arxiv_2405_09162.isOrthoValid_symAxiom0` proves semantic validity across all orthomodels (while `Papers.arxiv_2405_09162.not_isValid_symAxiom0` shows it fails on general non-symmetric Kripke models), and `Papers.arxiv_2405_09162.not_isProvableIBLiteral_symAxiom0` proves that `symAxiom0` is unprovable in `IBStepLiteral`, yielding `Papers.arxiv_2405_09162.not_completeness_IBLiteral`.
- **Sharp repair and downstream proofs**:
  - Including the general negated-diamond rule `Papers.arxiv_2405_09162.IBStep.boxSym` (`@_i ¬◇ψ, @_j ◇i ⊢ @_j ¬ψ`, matching `main.tex:659`) alongside `Papers.arxiv_2405_09162.IBStep.boxSymPos` (used in Figure 2) in `Papers/arxiv_2405_09162/TableauCalculus.lean` preserves soundness, the quasi-subformula invariant, and termination, and establishes `Papers.arxiv_2405_09162.isProvableIB_symAxiom0` together with all main results (`Papers.arxiv_2405_09162.soundness_IB`, `Papers.arxiv_2405_09162.hasTermination_IB`, `Papers.arxiv_2405_09162.branchModel_satisfies_of_mem`, `Papers.arxiv_2405_09162.completeness_IB`, `Papers.arxiv_2405_09162.isOrthoValid_iff_isProvableIB`, `Papers.arxiv_2405_09162.isSimpleGraphValid_iff_isProvableIB`, `Papers.arxiv_2405_09162.finite_model_property_IB`, and `Papers.arxiv_2405_09162.decidableIsOrthoValid`).

## Module Map

- `Papers/arxiv_2405_09162.lean` — Umbrella export re-exporting all 14 modules below.
- `Papers/arxiv_2405_09162/Syntax.lean` — Hybrid logic syntax, abbreviations, subformulas, nominal occurrences, quasi-subformulas, and `ModalFormula` translation.
- `Papers/arxiv_2405_09162/Semantics.lean` — Kripke models, satisfaction, validity, orthoframes/orthomodels, `SimpleGraph` equivalence, `(irr)`/`(sym)` correspondence, and bulldozing construction.
- `Papers/arxiv_2405_09162/TableauCalculus.lean` — Branch items/states, closure, $\prec_\Theta$, $T^\Theta(i)$, twins, quasi-urfathers, $\mathbf{TAB}$ / $\mathbf{TAB}_{\mathbf{IB}}$ rules, and saturation predicates.
- `Papers/arxiv_2405_09162/TableauInvariants.lean` — Reachability invariants, `GenRel` monotonicity, `trueSet` finiteness, and saturation-vs-step equivalences.
- `Papers/arxiv_2405_09162/TableauTree.lean` — Well-founded tableaux, branches, closure, termination predicates, and invariant open-branch existence.
- `Papers/arxiv_2405_09162/TableauSoundness.lean` — Finite tableaux, greedy tableaux, provability predicates (`IsProvableTAB`, `IsProvableIB`), and soundness of $\mathbf{TAB}$ and $\mathbf{TAB}_{\mathbf{IB}}$.
- `Papers/arxiv_2405_09162/TabK.lean` — Termination and completeness of $\mathbf{TAB}$ for $\mathbf{K(@)}$ (Section 2.2).
- `Papers/arxiv_2405_09162/TerminationIB.lean` — Quasi-subformula invariant, forest lemma, infinite-branch characterization, and termination of $\mathbf{TAB}_{\mathbf{IB}}$ (Section 3.2).
- `Papers/arxiv_2405_09162/UrfathersModel.lean` — Identity urfathers $v_\Theta$, branch model $\mathcal{M}^\Theta$, and Model Existence Lemma (Section 3.3, Part 1).
- `Papers/arxiv_2405_09162/CompletenessIB.lean` — Reflexive non-namedness, copy-invariance, Bulldozing Lemma, completeness, `SimpleGraph` equivalence, and bounded finite model property (Section 3.3, Part 2).
- `Papers/arxiv_2405_09162/DecidabilityIB.lean` — Computable terminating decision procedure `decideIB` and decidability of $\mathbf{IB(@)}$ validity (Section 3.3, Corollary `cordecidable`).
- `Papers/arxiv_2405_09162/TableauExamples.lean` — Non-terminating tableau for $\mathbf{TAB} + [\square_{\mathit{sym}}]$ without $(D)$ (Example 1, Figure 2).
- `Papers/arxiv_2405_09162/TableauExamplesIB.lean` — Worked examples for $(D)$-blocking, $(I)$-closure, reflexive branch models, and bulldozing (Examples 2–5, Figures 3–5).
- `Papers/arxiv_2405_09162/ErratumCounterexample.lean` — Formal counterexample separating the literal $\square \varphi$-only $[\square_{\mathit{sym}}]$ rule (`IBStepLiteral`) from the general rule (`IBStep`).

## Source & Attribution

- **Title**: *Complete and Terminating Tableau Calculus for Undirected Graph*
- **Author(s)**: Yuki Nishimura, Tsubasa Takagi
- **Copyright**: Copyright © 2024 Yuki Nishimura, Tsubasa Takagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09162 (`arXiv:2405.09162v3`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
